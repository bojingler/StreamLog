# packages.py <out folder> <index file>...: a Debian package index as facts. A dependency is a group of alternatives in a fixed order.
#   Package(p)  Dep(p, g)  First(g, q)  Next(g, q, r): r is the alternative after q  Last(g, q)  Any(g, q): all alternatives, those by Provides too
import re, sys, os
out, files = sys.argv[1], sys.argv[2:]; pk = {}; prov = {}
for f in files:
    for para in open(f, encoding='utf-8').read().split('\n\n'):
        d = dict(re.findall(r'^(Package|Depends|Pre-Depends|Provides): (.*)$', para, flags=re.M))
        if 'Package' in d: pk[d['Package']] = d      # a later file (updates) replaces an earlier one
name = lambda s: re.split(r'[\s(:]', s.strip(), maxsplit=1)[0]
for p, d in pk.items():
    for v in filter(None, map(name, d.get('Provides', '').split(','))): prov.setdefault(v, []).append(p)
rows = {k: [] for k in ('Package', 'Dep', 'First', 'Next', 'Last', 'Any')}; groups = {}
for p, d in pk.items():
    rows['Package'].append((p,))
    for g in filter(None, map(str.strip, (d.get('Pre-Depends', '') + ',' + d.get('Depends', '')).split(','))):
        alts = []
        for a in map(name, g.split('|')):
            for q in ([a] if a in pk else []) + sorted(prov.get(a, [])):
                if q not in alts: alts.append(q)
        if not alts: continue                        # nothing in the index satisfies it: not a question about packages
        key = ' | '.join(alts); new = key not in groups; g = groups.setdefault(key, f'g{len(groups)}'); rows['Dep'].append((p, g))
        if new:
            rows['First'].append((g, alts[0])); rows['Last'].append((g, alts[-1]))
            rows['Next'] += [(g, a, b) for a, b in zip(alts, alts[1:])]; rows['Any'] += [(g, a) for a in alts]
os.makedirs(out, exist_ok=True)
for k, r in rows.items(): open(f'{out}/{k}.facts', 'w', encoding='utf-8').write(''.join('\t'.join(x) + '\n' for x in sorted(set(r)))); print(k, len(set(r)), end='  ')
print()
