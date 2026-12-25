"""Search for yw's pattern: a valid connected refinement Q in which a bad simplex b
(bad in P) shares a stratum with a GOOD simplex c ⊋ b (c not bad in P)."""
import random, sys, time, pickle
from strat import *
from exhaust import complexes, set_partitions
mode=sys.argv[1]; seeds=int(sys.argv[2]); maxS=int(sys.argv[3])
n=hits=0; t0=time.time(); best=None
for seed in range(seeds):
    r=random.Random(seed)
    for name,K in complexes(r):
        low=sorted([s for s in K if 2<=len(s)<=3],key=lambda x:(len(x),sorted(map(str,x))))
        L=closure(r.sample(low,r.randint(1,3)))
        if len(L)>maxS or len(L)==len(K): continue
        cof=Strat(K,{s:0 for s in K}).cof
        P={s:(1 if s in L else 0) for s in K}
        if not (is_strat(K,P,cof) and connected_ok(K,P,cof)): continue
        B=bad_simplices(K,P,cof,1,mode)
        if not B: continue
        n+=1
        Ls=sorted(L,key=lambda x:(len(x),sorted(map(str,x))))
        for p in set_partitions(Ls):
            if not any(any(b<c and c not in B for c in blk) for blk in p for b in blk if b in B): continue
            lab={s:0 for s in K}
            for i,blk in enumerate(p):
                for s in blk: lab[s]=i+1
            if connected_ok(K,lab,cof) and is_strat(K,lab,cof) and transport_ok(K,lab,cof,mode):
                hits+=1
                if best is None or len(K)<len(best[0]): best=(K,L,B,p)
print(mode,'examples with bad simplices',n,'pattern hits',hits,'time',round(time.time()-t0))
if best:
    K,L,B,p=best; fmt=lambda s:''.join(map(str,sorted(s,key=str)))
    print(' maxK',sorted(fmt(s) for s in K if not any(s<t for t in K)),' L',sorted(map(fmt,L),key=len),' bad',sorted(map(fmt,B)))
    print(' Q',[sorted(map(fmt,b),key=len) for b in p])
    pickle.dump(best,open(f'pattern_{mode}.pkl','wb'))
