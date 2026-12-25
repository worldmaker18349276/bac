"""Search for non-trivial regroupings when the refinement Q may also split the upper stratum T.
For each example (K, P={S,T}) and several candidate splits of T, enumerate all partitions of S,
form Q = (S-partition, T-split)^c, and test: Q a stratification with connected strata and the
transport property, whose S-part does NOT refine the algorithm output O on S."""
import random, sys, time, pickle, itertools
from strat import *
from exhaust import complexes, set_partitions
mode=sys.argv[1]; seeds=int(sys.argv[2]); maxS=int(sys.argv[3]); ncuts=int(sys.argv[4])
n=tests=hits=0; t0=time.time()
fmt=lambda s:''.join(map(str,sorted(s,key=str)))
for seed in range(seeds):
    r=random.Random(seed)
    for name,K in complexes(r):
        low=sorted([s for s in K if 2<=len(s)<=3],key=lambda x:(len(x),sorted(map(str,x))))
        L=closure(r.sample(low,r.randint(1,3)))
        if len(L)>maxS or len(L)==len(K): continue
        cof=Strat(K,{s:0 for s in K}).cof
        P={s:(1 if s in L else 0) for s in K}
        if not (is_strat(K,P,cof) and connected_ok(K,P,cof)): continue
        O=algorithm_c_closed(K,P,cof,mode); OS=canon({s:O[s] for s in L})
        if len(OS)==1: continue           # nothing to regroup
        n+=1
        Tset=sorted([s for s in K if s not in L],key=lambda x:(len(x),sorted(map(str,x))))
        verts=sorted({v for s in K for v in s},key=str)
        cuts=[]
        for _ in range(ncuts):
            kind=r.random()
            if kind<0.5:
                W=set(r.sample(verts,r.randint(1,max(1,len(verts)//2))))
                cuts.append({s:(-1 if s&W else -2) for s in Tset})
            else:   # membrane: random lower-dim simplices of T, with their T-faces
                cand=[s for s in Tset if any(s<t for t in K)]
                M=set(r.sample(cand,min(len(cand),r.randint(1,4))))
                M={s for s in Tset if any(s<=m for m in M)}
                cuts.append({s:(-1 if s in M else -2) for s in Tset})
        Ls=sorted(L,key=lambda x:(len(x),sorted(map(str,x))))
        for cut in cuts:
            for p in set_partitions(Ls):
                if refines(frozenset(frozenset(b) for b in p),OS): continue   # only non-refining S-parts
                lab=dict(cut)
                for i,blk in enumerate(p):
                    for s in blk: lab[s]=i+1
                tests+=1
                lab=conn_refine(K,lab,cof)
                QS=canon({s:lab[s] for s in L})
                if refines(QS,OS): continue
                if transport_ok(K,lab,cof,mode):
                    hits+=1
                    print('HIT',mode,seed,name,'S-part',[sorted(map(fmt,b),key=len) for b in QS]); sys.stdout.flush()
                    pickle.dump((K,L,O,lab),open(f'upper_{mode}_{seed}_{name}_{hits}.pkl','wb'))
print(mode,'examples',n,'tests',tests,'hits',hits,'time',round(time.time()-t0)); sys.stdout.flush()
