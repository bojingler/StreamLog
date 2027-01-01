# Applications

Programs made with StreamLog that are of use by themselves. They use nothing of its inside: what they can do, a program outside of this repository can do as well.

| Folder | What it is | State |
| --- | --- | --- |
| [`gate`](gate/README.md) | a gate for the tool calls of AI agents: it stops an agent that has read private content and foreign text from sending something out | held against 22,940 [recorded runs](trial/agentdojo/RESULTS.md); not used by anybody yet |
| [`openfga`](openfga/README.md) | reads authorization models of OpenFGA, answers who may do what, and says why | agrees with the 36 of OpenFGA's sample stores that it can read; not used by anybody yet |

Both run as a container, built without access to a network: `docker compose -f apps/gate/compose.yaml up`, and the same with `apps/openfga`. Neither needs Kubernetes, and no image of them is published. The gate can ask the second one, or another service that speaks the
[Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) (AuthZEN), who may do what. [`trial/containers.sh`](trial/containers.sh) tries both as somebody would use them.
