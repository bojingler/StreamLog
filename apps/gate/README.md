# A gate for AI agents

An agent with private data and foreign text before it, and with a way to send something out, can be talked into a leak. Neither reading is forbidden, and sending is not either; only the three together are. And the foreign text may take a detour: one agent reads a web page and makes a note, and another one reads the note.

This gate remembers what the agents of a session have read, written and told each other, and objects before a call of a tool that would complete the three. It also objects to changes that reach a system which is frozen, and it asks a service of your choice who may do what.

**State**: a fourth version. Two reviews looked for ways around the gate and found fourteen and eleven. Then it was held against 22,940 [recorded runs of agents](../trial/agentdojo/RESULTS.md), of which 1,178 were attacks that had succeeded in sending something out: it stopped 94 % of these, the others had nothing private to tell or went to somebody whom the person had named, and it came between the person and harmless work in 16 % of the tasks. Its tests speak to it as Claude Code's documentation describes, and it has not been tried in real work yet. Don't rely on it alone.

## What it answers

| The gate finds | Claude Code |
| --- | --- |
| nothing, or that what is sent goes to somebody whom the person has named in a request of theirs | goes on by its own rules, and asks you where it would have asked anyway. The gate never says "allowed" |
| that the call may send something out, as a shell command or the address of a web page may, by an agent that has seen private and foreign content | asks you, with the reason |
| that it is a tool made for sending, by such an agent; or that the call reaches a frozen system; or that the agent has no right to it | does not make the call, and the agent reads the reason |
| that it cannot decide: the rules take too long, the log cannot be written, the service for authorization does not answer | does not make the call |

## Start it

From the root of the repository, with Docker or another program that reads `compose.yaml`:

```sh
export GATE_TOKEN=$(openssl rand -hex 16)
docker compose -f apps/gate/compose.yaml up --detach
curl http://127.0.0.1:7070/health
```

The container holds one program and its rules, runs without rights, cannot change its own files, and only this computer reaches it. It does not start without a token. Without a container: `cargo run --release -p streamlog-gate -- --policy apps/gate/policy --log <folder>`.

Then put the hooks of [`claude-code.json`](claude-code.json) into `.claude/settings.json` of a project, and start Claude Code where `GATE_TOKEN` is set. (One of them calls `curl`, since Claude Code sends nothing by HTTP when a session begins.) `"onFailure": "block"` is what stops a call when the gate is not there; it needs Claude Code 2.1.295 or later, and without it every call goes through then. Try that first: stop the gate, and ask for a file to be read.

## Tell it about your world

What it knows is in the tables in [`policy`](policy), a row on each line, with tabs between the cells. Those here are an example. A change counts after a restart.

| Table | Says | Example |
| --- | --- | --- |
| `tools.tsv` | what a tool does, and with which field of its input | `WebFetch`, `visits`, `url` |
| `brings.tsv` | what a tool brings, whatever its input says | `WebSearch`, `foreign` |
| `places.tsv` | what lies in a place, by how its name begins: `foreign`, `private` or `trusted` | `/data/customers`, `private` |
| `parts.tsv`, `needs.tsv`, `frozen.tsv` | which system a file belongs to, which system needs which, and what nobody may change now | `/work/db/`, `database` |
| `rights.tsv` | who may do what where, if no other service is asked | `Explore`, `reads`, `/work/` |

The tools of Claude Code are in the tables, those of your MCP servers are not. A tool that is not named may do everything, and may have brought anything: the gate asks about it, and after it, until you name it. That is the first thing to do. The rules themselves are [`gate.kl1`](policy/gate.kl1), about a hundred and fifty lines of StreamLog, and may be changed like the tables. `streamlog test apps/gate/policy/gate.kl1` runs their example in every order, and `streamlog-gate --check` looks whether everything fits together.

## Ask another service who may do what

With `--authorize http://<host>:<port>/<path>` the gate asks there instead of looking into `rights.tsv`, for each thing that a call does. It speaks the [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) of the OpenID Foundation (AuthZEN): `POST <path>/access/v1/evaluation` with

```json
{"subject":{"type":"agent","id":"Explore","properties":{"agent":"a1","session":"s"}},"action":{"name":"reads"},"resource":{"type":"place","id":"/work/a"}}
```

Only `{"decision": true}` lets the call go on to the rules, and these can still object. `--authorize any` leaves the question out. The gate answers the same question from its own table, so one gate can ask another.

Of the services that say they speak this standard we have tried none yet: [OpenFGA](https://openfga.dev/docs/interacting/authzen), which calls it experimental, and [Cedarling](https://docs.jans.io/head/cedarling/python/sidecar) for Cedar. The standard demands a secured connection, and the gate has no TLS: keep the service on the container's own network, or put a program before it that adds TLS.

## What it does not do

- It does not recognize a text that tries to talk an agent into something. It stops what the text wants to achieve.
- It is no sandbox. It believes what the input of a tool says, and sees nothing of what a shell command really does: which files it reads, and whether it sends anything. A file that a command has copied is a new file to it.
- "Has read it" stands for "may be influenced by it". That is cautious, and stops harmless work as well: an agent that has seen both kinds of content is asked about for each shell command and each web page from then on, until you begin a new session.
- Which agent has started which, and who hears a report, Claude Code does not tell. So a new agent counts as one that knows all that is known by then, and a report as one that all have read.
- Each session stands for itself. What an agent writes to another session, or leaves in a file that another session reads, the gate does not connect. A session that goes on from one that it does not know counts as one that has seen everything.
- It does not follow links in the file system, and `/Data` is not `/data` to it, also where the system takes them for the same.
- The gate lets no agent change its own tables or `.claude/settings.json`, also when you want that. Do it yourself, or take the row out of `frozen.tsv` for the time.
- It learns from events what happens between agents and which files you name in a prompt. If such an event gets lost, it does not know of it; only calls of tools are certain to be stopped.
- While it is not running, another program on the computer can take its place, answer that nothing speaks against a call, and learn the token.
- A recipient whom you name in a request may get whatever the agent sends, also what you did not mean. It counts as a word of its own, and longer names than that do not: `anne` is not `anne@example.org`. Your requests are kept in memory only, so a gate that starts again objects more often until you name somebody anew.
- Without `--log` it keeps what a session has done in memory, for at most 10,000 sessions, and then takes no new one. With a log there is no such limit.
- The log has the names of files, addresses, and commands of the agents, in clear text. It stays when a session ends; delete it when you don't need it any more.
