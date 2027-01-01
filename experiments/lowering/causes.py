import collections, glob, re, subprocess, sys, os
tools={'A':'a/check.py','B':'b/check.py','C':'c/check.py'}
tot=collections.Counter(); kinds=collections.defaultdict(list)
for d in sys.argv[1:]:
    files=sorted(glob.glob(d+'/*.json')); got=collections.defaultdict(dict)
    for t,p in tools.items():
        for i in range(0,len(files),200):
            for l in subprocess.run([sys.executable,'-I',p,*files[i:i+200]],capture_output=True,text=True).stdout.splitlines():
                n,v,*w=l.split('\t'); got[n][t]=(v,' '.join(w))
    for l in open(d+'.tsv'):
        n,core,text,w1,w2=l.rstrip('\n').split('\t'); g=got[n]; vs=[g[t][0] for t in tools]
        tot['all']+=1
        if len(set(vs))>1: tot['three differ']+=1
        if set(vs)!={text}: tot['three alike, ours otherwise' if len(set(vs))==1 else 'x']+=1
        else: continue
        why=' / '.join(f'{t}: {g[t][1][:150]}' for t in tools if g[t][0]=='reject')
        key=re.sub(r'`[^`]*`','…',re.sub(r'^\d+:\d+: ','',w2))[:70]
        kinds[(''.join(v[0] for v in vs),core[0],text[0],key)].append((d+'/'+n,w2[:230],why))
print(dict(tot))
for k,v in sorted(kinds.items(),key=lambda x:-len(x[1])):
    print(len(v),k); print('     ',v[0][0],'| ours:',v[0][1]); 
    if v[0][2]: print('     ',v[0][2])
