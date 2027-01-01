//! Authorization models of OpenFGA and their tuples, read as they are: who may do what, who can, and why. `README.md` in this folder says what it is for and how it is used.

pub mod ask;
pub mod model;
pub mod reasons;
pub mod rules;
pub mod store;
pub mod trial;
pub mod yaml;

use ask::Rules;
use store::{Store, Who, kind_of};
use streamlog_apps_common::http::{self, Request, Response};
use streamlog_apps_common::json::Json;

/// What answers the questions of the [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) (AuthZEN).
pub struct Service {
    pub store: Store,
    pub rules: Rules,
    /// What a request has to bring as `Authorization: Bearer …`.
    pub token: Option<String>,
    /// Whether an answer says why.
    pub reasons: bool,
}

impl Service {
    /// What can be said to a request before its body is read, if that is all.
    pub fn refuse(&self, request: &Request) -> Option<Response> {
        http::refuse(self.token.as_deref(), &["/access/v1/evaluation"], request)
    }

    /// The answer to a request that has passed [`Service::refuse`].
    pub fn respond(&self, request: &Request) -> Response {
        let question = match Json::parse(&request.body).and_then(|body| self.question(&body)) {
            Ok(question) => question,
            Err(why) => return Response::error(400, why),
        };
        self.evaluate(&question).unwrap_or_else(|why| Response::error(500, why))
    }

    /// The user, the relation and the object. What the model does not know is a malformed question, as it is for OpenFGA: a refusal would hide that the question makes no sense.
    fn question(&self, body: &Json) -> Result<(Who, String, String), String> {
        if !matches!(body, Json::Object(_)) {
            return Err("the question has to be an object".into());
        }
        let part = |object: &str, member: &str| {
            let text = body.get(object).and_then(|object| object.text_at(member));
            text.ok_or_else(|| format!("`{object}` without a text `{member}`"))
        };
        let whole = |object: &str| {
            let (kind, id) = (part(object, "type")?, part(object, "id")?);
            // Else the type `a:b` with `c` would be the same as the type `a` with `b:c`.
            if kind.contains(':') {
                return Err(format!("`{object}` has a type with a colon"));
            }
            Ok(format!("{kind}:{id}"))
        };
        let (user, object) = (Who::parse(&whole("subject")?)?, whole("resource")?);
        let relation = part("action", "name")?;
        self.rules.proper(Some(&user), relation, kind_of(&object)?)?;
        Ok((user, relation.into(), object))
    }

    fn evaluate(&self, (user, relation, object): &(Who, String, String)) -> Result<Response, String> {
        let tuples = &self.store.tuples;
        if !self.reasons {
            let decision = self.rules.check(tuples, user, relation, object)?;
            return Ok(Response::ok(Json::object([("decision", Json::Bool(decision))])));
        }
        let why = self.rules.why(tuples, user, relation, object)?;
        let steps = Json::List(why.steps.into_iter().map(Json::Text).collect());
        Ok(Response::ok(Json::object([
            ("decision", Json::Bool(why.yes)),
            ("context", Json::object([("reason", Json::Text(why.answer)), ("because", steps)])),
        ])))
    }
}
