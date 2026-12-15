# Data from elsewhere

Every file in this directory was written for these examples, except the following.

## `foaf.tsv`

The triples between IRIs of the FOAF vocabulary:

- Source: FOAF Vocabulary Specification 0.99, 14 January 2014,
  <http://xmlns.com/foaf/spec/index.rdf>, retrieved 2026-12-15.
- Copyright (c) 2000-2014 Dan Brickley and Libby Miller.
- Licence: Creative Commons Attribution 1.0,
  <http://creativecommons.org/licenses/by/1.0/>, as the specification states.
- Changed: converted from RDF/XML to tab-separated triples by `../tools/triples.py`,
  which keeps the triples whose subject and object are IRIs (literals such as labels and
  comments, and blank nodes, are left out) and writes the IRIs of well-known namespaces
  with their prefixes (`foaf:Person`). Nothing else was changed or added.
