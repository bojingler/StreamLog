# Public data sets

Programs of release 0.3 (ROADMAP, *0.3 — Knowledge at scale*) on public data. The data
is not part of the repository: `sh public-data/fetch.sh` fetches each set at a pinned
release, checks its SHA-256 and converts it into `cache/` (ignored by git), and the
programs here read it from there. The test `cargo test -p streamlog --test public_data`
runs each program whose data has been fetched and says which it skipped.

Small sets whose licence allows it are committed with the examples instead
(`examples/knowledge/data/`, with `NOTICE.md`): the FOAF vocabulary (CC BY 1.0).

| Program | Data | Source | Licence |
| --- | --- | --- | --- |
| [`rdfs-schemaorg.kl1`](rdfs-schemaorg.kl1) | the schema.org vocabulary, release 30.1, 11,469 triples between IRIs | <https://schema.org/version/30.1/schemaorg-current-https.nt> | Creative Commons Attribution-ShareAlike 3.0, as the schema.org terms of service state (<https://schema.org/docs/terms.html>) |

The licence of every set was read from its source before the set was used. A set under a
share-alike licence is not committed, since its terms would then extend to the files made
from it; fetching it leaves those terms with the copy on your machine.

Conversion: `examples/knowledge/tools/triples.py` (Python 3, standard library) keeps the
triples whose subject and object are IRIs and writes them tab-separated, the IRIs of
well-known namespaces with their prefixes (`schema:Hospital`).
