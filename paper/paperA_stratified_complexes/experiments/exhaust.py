"""Exhaustive check on small examples: enumerate ALL partitions of the low stratum S
(T kept whole), keep those that are stratifications with connected strata and the
transport property, and test whether each refines the algorithm output O = P^{c,E}.
A valid partition not refining O would be a non-trivial (connected) regrouping."""
import random, sys, itertools, time, os
CLOSED=os.environ.get("CLOSED")=="1"
from strat import *
from grid import tri_grid
from run import octa_bd
def set_partitions(lst):
    if not lst: yield []; return
    x=lst[0]
    for p in set_partitions(lst[1:]):
        for i in range(len(p)): yield p[:i]+[p[i]+[x]]+p[i+1:]
        yield p+[[x]]
def complexes(r):
    out=[('cone_octa',cone(octa_bd(),'o')),('grid4',tri_grid(4)),('cone_grid2',cone(tri_grid(2),'o'))]
    for k in range(3):
        V=list(range(7)); out.append((f'rand{k}',closure([r.sample(V,r.choice([3,4])) for _ in range(r.randint(3,6))])))
    return out
if __name__=="__main__":
    mode=sys.argv[1]; seeds=int(sys.argv[2]); maxS=int(sys.argv[3]) if len(sys.argv)>3 else 9
    n=nsplit=nval=ncex=ncoarse=nmaxfail=0; t0=time.time()
    for seed in range(seeds):
        r=random.Random(seed)
        for name,K in complexes(r):
            low=sorted([s for s in K if 2<=len(s)<=3],key=lambda x:(len(x),sorted(map(str,x))))
            L=closure(r.sample(low,r.randint(1,3)))
            if len(L)>maxS or len(L)==len(K): continue
            cof=Strat(K,{s:0 for s in K}).cof
            P={s:(1 if s in L else 0) for s in K}
            if not (is_strat(K,P,cof) and connected_ok(K,P,cof)): continue
            O=(algorithm_c_closed if CLOSED else algorithm_c)(K,P,cof,mode); Oc=canon(O)
            # only examples where T stays whole in O
            if len([c for c in Oc if not (c<=L)])!=1: continue
            n+=1
            if len(Oc)>2: nsplit+=1
            Ls=sorted(L,key=lambda x:(len(x),sorted(map(str,x))))
            coarser=False
            for p in set_partitions(Ls):
                lab={s:0 for s in K}
                for i,blk in enumerate(p):
                    for s in blk: lab[s]=i+1
                if not connected_ok(K,lab,cof) or not is_strat(K,lab,cof) or not transport_ok(K,lab,cof,mode): continue
                nval+=1
                if canon(lab)!=Oc and refines(Oc,canon(lab)): ncoarse+=1; coarser=True
                if not refines(canon(lab),Oc):
                    ncex+=1
                    import pickle; pickle.dump((K,L,O,p),open(f'nontriv_{mode}_{seed}_{name}_{ncex}.pkl','wb'))
                    pass #print('NONTRIVIAL',mode,seed,name,[sorted(''.join(map(str,sorted(s))) for s in b) for b in p]); sys.stdout.flush()
            if coarser: nmaxfail+=1
    print(mode,'CLOSED' if CLOSED else 'B only','outputs not maximal',nmaxfail,'examples',n,'with splits',nsplit,'valid partitions checked',nval,'not refining O',ncex,'time',round(time.time()-t0))
