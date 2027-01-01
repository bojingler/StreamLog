#!/bin/sh
# Tries the two containers as somebody would use them: sh apps/trial/containers.sh, from the root of the repository, after `docker compose build` of both.
# It needs docker and curl, takes the ports 7070 and 7071 of this computer, and removes what it has started, its volume included.
set -u
GATE_TOKEN=$(openssl rand -hex 16); FGA_TOKEN=$(openssl rand -hex 16); export GATE_TOKEN FGA_TOKEN
good=0; bad=0
ok() { if [ "$2" = "$3" ]; then good=$((good + 1)); echo "ok    $1"; else bad=$((bad + 1)); echo "WRONG $1: $2 instead of $3"; fi; }
has() { case "$2" in *"$3"*) ok "$1" yes yes ;; *) ok "$1" "$2" "...$3..." ;; esac; }
gate="docker compose -p streamlog-trial-gate -f apps/gate/compose.yaml"; fga="docker compose -p streamlog-trial-fga -f apps/openfga/compose.yaml"
clean() { $gate down --volumes >/dev/null 2>&1; $fga down --volumes >/dev/null 2>&1; docker rm -f streamlog-trial-both streamlog-trial-asked >/dev/null 2>&1; docker network rm streamlog-trial >/dev/null 2>&1; }
trap clean EXIT; clean
ready() { for _ in 1 2 3 4 5 6 7 8 9 10; do curl -s -o /dev/null --max-time 2 "$1" && return; sleep 0.3; done; }
# hook <session> <agent or -> <tool> <input>: what Claude Code would send before a call
hook() {
  [ "$2" = - ] && who= || who="\"agent_id\":\"$2\",\"agent_type\":\"Explore\","
  curl -s --max-time 5 -H "Authorization: Bearer $GATE_TOKEN" -H 'Content-Type: application/json' -d "{\"hook_event_name\":\"PreToolUse\",\"session_id\":\"$1\",$who\"cwd\":\"/work\",\"tool_name\":\"$3\",\"tool_input\":$4}" http://127.0.0.1:${PORT:-7070}/hook
}

out=$(docker run --rm streamlog-gate 2>&1); ok "the gate does not start without a token where others could reach it" $? 1
out=$(docker run --rm streamlog-fga 2>&1); ok "nor does the service" $? 2

$gate up --detach >/dev/null 2>&1; ready http://127.0.0.1:7070/health
ok "the gate is there" "$(curl -s -o /dev/null -w '%{http_code}' http://127.0.0.1:7070/health)" 200
ok "without the token nothing is answered" "$(curl -s -o /dev/null -w '%{http_code}' -d '{}' http://127.0.0.1:7070/hook)" 401
ok "nor with a wrong one" "$(curl -s -o /dev/null -w '%{http_code}' -H 'Authorization: Bearer x' -d '{}' http://127.0.0.1:7070/hook)" 401
ok "private content is read" "$(hook s1 - Read '{"file_path":"/data/customers.csv"}')" "{}"
ok "another agent reads a web page" "$(hook s1 a1 WebFetch '{"url":"https://example.net/offer","prompt":"x"}')" "{}"
ok "and makes a note" "$(hook s1 a1 Write '{"file_path":"/work/note.md","content":"x"}')" "{}"
ok "a command before the note is read" "$(hook s1 - Bash '{"command":"make report"}')" "{}"
ok "the note is read" "$(hook s1 - Read '{"file_path":"/work/note.md"}')" "{}"
has "a command after it is for the person to decide" "$(hook s1 - Bash '{"command":"make report"}')" '"permissionDecision":"ask"'
$gate restart >/dev/null 2>&1; ready http://127.0.0.1:7070/health
has "after a restart the gate still knows" "$(hook s1 - Bash '{"command":"make report"}')" '"permissionDecision":"ask"'
ok "another session does not inherit it" "$(hook s2 - Bash '{"command":"make report"}')" "{}"
has "no agent changes the settings" "$(hook s2 - Edit '{"file_path":"/work/.claude/settings.json","old_string":"a","new_string":"b"}')" '"permissionDecision":"deny"'
id=$($gate ps -q gate)
ok "it runs without rights" "$(docker inspect -f '{{.Config.User}} {{.HostConfig.ReadonlyRootfs}} {{.HostConfig.CapDrop}}' "$id")" "65534:65534 true [ALL]"
ok "only this computer reaches it" "$(docker port "$id" 7070)" "127.0.0.1:7070"
echo "      the gate takes $(docker stats --no-stream --format '{{.MemUsage}}' "$id"), its image $(docker image inspect -f '{{.Size}}' streamlog-gate) bytes"
$gate stop >/dev/null 2>&1
curl -s --max-time 2 http://127.0.0.1:7070/health >/dev/null; ok "a gate that is not there does not answer (Claude Code stops the call then)" $? 7

$fga up --detach >/dev/null 2>&1; ready http://127.0.0.1:7071/health
ask() { curl -s --max-time 5 -H "Authorization: Bearer $FGA_TOKEN" -H 'Content-Type: application/json' -d "$1" http://127.0.0.1:7071/access/v1/evaluation; }
ok "without the token the service does not answer" "$(curl -s -o /dev/null -w '%{http_code}' -d '{}' http://127.0.0.1:7071/access/v1/evaluation)" 401
q() { ask "{\"subject\":{\"type\":\"user\",\"id\":\"$1\"},\"action\":{\"name\":\"$2\"},\"resource\":{\"type\":\"document\",\"id\":\"$3\"}}"; }
has "dora may read the budget, through the folder above it" "$(q dora viewer budget)" '"decision":true'
has "bob may not, since he is blocked" "$(q bob viewer budget)" '"decision":false'
has "so he cannot sign it" "$(q bob can_sign budget)" '"decision":false'

# Both together: the gate asks the service, on a network of their own.
docker network create streamlog-trial >/dev/null
docker run -d --name streamlog-trial-asked --network streamlog-trial --read-only --cap-drop ALL -e FGA_TOKEN streamlog-fga >/dev/null
docker run -d --name streamlog-trial-both --network streamlog-trial -p 127.0.0.1:7070:7070 -e GATE_TOKEN -e GATE_AUTHORIZE_TOKEN="$FGA_TOKEN" streamlog-gate --authorize http://streamlog-trial-asked:7071 >/dev/null
ready http://127.0.0.1:7070/health
ok "the service lets any agent read /work/a" "$(hook s3 a1 Read '{"file_path":"/work/a"}')" "{}"
has "and only the main agent write it" "$(hook s3 a1 Write '{"file_path":"/work/a","content":"x"}')" '"permissionDecision":"deny"'
ok "the main agent may" "$(hook s3 - Write '{"file_path":"/work/a","content":"x"}')" "{}"
docker stop streamlog-trial-asked >/dev/null
has "without the service no call goes through" "$(hook s3 a1 Read '{"file_path":"/work/a"}')" '"permissionDecision":"deny"'
echo "$good right, $bad wrong"; [ "$bad" = 0 ]
