#!/usr/bin/env python3
"""Triples of an RDF file as tab-separated text, for a table `triple(-string, -string,
-string)` of a StreamLog program (docs/reference/files.md, *Tables read from files*).

    python3 -I triples.py <file.nt | file.rdf> > triples.tsv

N-Triples (`.nt`) and the plain form of RDF/XML (`.rdf`, `.owl`: typed nodes and
`rdf:Description` with `rdf:about`, property elements with `rdf:resource` or a nested node)
are read. Only the triples whose subject and object are IRIs are kept: literals (labels,
comments) and blank nodes say nothing that the RDFS rules use. IRIs in the namespaces below
are written with their prefix (`rdfs:subClassOf`), any other in angle brackets. The rows are
sorted and distinct. Standard library only; it reads nothing but the file it is given.
"""

import re
import sys
import xml.etree.ElementTree as ET

PREFIXES = [
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#"),
    ("foaf", "http://xmlns.com/foaf/0.1/"),
    ("dc", "http://purl.org/dc/elements/1.1/"),
    ("dcterms", "http://purl.org/dc/terms/"),
    ("geo", "http://www.w3.org/2003/01/geo/wgs84_pos#"),
    ("skos", "http://www.w3.org/2004/02/skos/core#"),
    ("wot", "http://xmlns.com/wot/0.1/"),
    ("vs", "http://www.w3.org/2003/06/sw-vocab-status/ns#"),
    ("schema", "https://schema.org/"),
]

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"


def short(iri):
    for prefix, ns in PREFIXES:
        if iri.startswith(ns) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]*", iri[len(ns):]):
            return f"{prefix}:{iri[len(ns):]}"
    return f"<{iri}>"


def ntriples(path):
    line_re = re.compile(r"^<([^>]*)>\s+<([^>]*)>\s+(<([^>]*)>|_:\S+|\".*)\s*\.\s*$")
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            m = line_re.match(line)
            if not m:
                continue  # a blank node subject, or a form not used here
            if m.group(4) is not None:
                yield m.group(1), m.group(2), m.group(4)


def tag_iri(tag):
    # ElementTree writes a qualified name as {namespace}local.
    ns, local = tag[1:].split("}", 1)
    return ns + local


def rdfxml(path):
    root = ET.parse(path).getroot()

    def node(el):
        """The triples of a node element, and its IRI (None for a blank node)."""
        subject = el.get(f"{{{RDF}}}about")
        if subject is None:
            return None
        if el.tag != f"{{{RDF}}}Description":
            yield subject, RDF + "type", tag_iri(el.tag)
        for prop in el:
            if not isinstance(prop.tag, str):
                continue  # a comment
            resource = prop.get(f"{{{RDF}}}resource")
            if resource is not None:
                yield subject, tag_iri(prop.tag), resource
                continue
            for child in prop:
                if isinstance(child.tag, str):
                    obj = child.get(f"{{{RDF}}}about")
                    if obj is not None:
                        yield subject, tag_iri(prop.tag), obj
                        yield from node(child) or ()

    for el in root:
        if isinstance(el.tag, str):
            yield from node(el) or ()


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: triples.py <file.nt | file.rdf>")
    path = sys.argv[1]
    read = ntriples if path.endswith(".nt") else rdfxml
    rows = sorted({(short(s), short(p), short(o)) for s, p, o in read(path)})
    out = sys.stdout
    out.write("# subject\tpredicate\tobject\n")
    for s, p, o in rows:
        out.write(f"{s}\t{p}\t{o}\n")


if __name__ == "__main__":
    main()
