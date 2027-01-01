import collections, glob, itertools, subprocess, sys
tools={t:f'{t.lower()}/check.py' for t in 'ABCDE'}
for d in sys.argv[1:]:
    alt=d.startswith('alt'); files=sorted(glob.glob(d+('/*.json' if alt else '/hidden/*.json'))); got=collections.defaultdict(dict)
    ours={l.split('\t')[0]: l.split('\t')[2 if alt else 1] for l in open(d+('.tsv' if alt else '/hidden.tsv'))}
    for t,p in tools.items():
        for i in range(0,len(files),300):
            for l in subprocess.run([sys.executable,'-I',p,*files[i:i+300]],capture_output=True,text=True).stdout.splitlines():
                n,v=l.split('\t')[:2]; got[n][t]=v
    N=len(files); agree=lambda a,b: sum(got[n][a]==got[n][b] for n in ours)
    # the verdict of the three, where they agree, is what the controls are measured by
    right={n:g['A'] for n,g in got.items() if g['A']==g['B']==g['C']}
    wrong={t:{n for n in right if got[n][t]!=right[n]} for t in 'DE'}
    both=wrong['D']&wrong['E']
    print(f"{d}: {N}; three alike {len(right)}; D with them {100*(1-len(wrong['D'])/len(right)):.1f} %, E {100*(1-len(wrong['E'])/len(right)):.1f} %, D and E {100*agree('D','E')/N:.1f} %; wrong D {len(wrong['D'])}, E {len(wrong['E'])}, both {len(both)}, by chance {len(wrong['D'])*len(wrong['E'])/len(right):.1f}")
