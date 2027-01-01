//! A gate for the tool calls of AI agents. `README.md` in this folder says what it is for and how it is used.

pub mod gate;
pub mod hook;
pub mod policy;
pub mod rights;

use gate::Gate;
use streamlog_apps_common::http::{self, Request, Response};
use streamlog_apps_common::json::Json;

/// What can be said to a request before its body is read, if that is all.
pub fn refuse(token: Option<&str>, request: &Request) -> Option<Response> {
    http::refuse(token, &["/hook", "/access/v1/evaluation"], request)
}

/// What the gate answers to a request that has passed [`refuse`].
pub fn respond(gate: &Gate, request: &Request) -> Response {
    let body = match Json::parse(&request.body) {
        Ok(body) => body,
        Err(why) => return Response::error(400, why),
    };
    if request.path == "/hook" {
        return hook::answer(gate, &body).map_or_else(|why| Response::error(400, why), Response::ok);
    }
    match gate.rights.evaluate(&body) {
        None => Response::error(404, "this gate has no table of rights"),
        Some(Err(why)) => Response::error(400, why),
        Some(Ok(decision)) => Response::ok(Json::object([("decision", Json::Bool(decision))])),
    }
}
