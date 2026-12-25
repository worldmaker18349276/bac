import random, sys, time
from strat import *
from grid import tri_grid

def octa_bd():
    a,b,c,d,e,f='a','b','c','d','e','f'
    tris=[]
    for x in (a,b):
        for y in (c,d):
            for z in (e,f): tris.append([x,y,z])
    return closure(tris)

def complexes(rng):
    out=[]
    out.append(('cone_octa',cone(octa_bd(),'o')))
    path=closure([['p','q'],['q','r']]); c4=closure([[1,2],[2,3],[3,4],[4,1]])
    out.append(('path*C4',join(path,c4)))
    out.append(('path*C5',join(path,closure([[1,2],[2,3],[3,4],[4,5],[5,1]]))))
    out.append(('cone_grid3',cone(tri_grid(3),'o')))
    for k in range(6):
        V=list(range(7)); tets=[rng.sample(V,4) for _ in range(rng.randint(3,6))]
        out.append((f'rand{k}',closure(tets)))
    return out

def random_P(K,rng):
    simps=sorted(K,key=lambda s:(len(s),sorted(map(str,s))))
    low=[s for s in simps if 2<=len(s)<=3]
    L1=closure(rng.sample(low,rng.randint(1,4)))
    if rng.random()<0.5:
        return {s:(1 if s in L1 else 0) for s in K}
    L2=L1|closure(rng.sample(low,rng.randint(1,4)))
    return {s:(2 if s in L1 else 1 if s in L2 else 0) for s in K}

def trial(name,K,P,mode,rng,runs=6):
    cof=Strat(K,{s:0 for s in K}).cof
    O=algorithm(K,P,cof,mode); Oc=canon(O)
    assert is_strat(K,O,cof) and transport_ok(K,O,cof,mode)
    found=set()
    for r in range(runs):
        Q=greedy_max(K,P,cof,mode,random.Random(rng.random()))
        found.add(canon(Q))
    bad=[q for q in found if not refines(q,Oc)]
    return O,Oc,found,bad

if __name__=='__main__':
    mode=sys.argv[1]; seeds=int(sys.argv[2])
    rng=random.Random(1)
    t0=time.time(); n=0
    for seed in range(seeds):
        r=random.Random(seed)
        for name,K in complexes(r):
            P=random_P(K,r)
            O,Oc,found,bad=trial(name,K,P,mode,r)
            n+=1
            if bad:
                print('COUNTEREXAMPLE',mode,seed,name,len(K)); 
                import pickle; pickle.dump((K,P,O,bad),open(f'cex_{mode}_{seed}_{name}.pkl','wb'))
                sys.stdout.flush()
    print('trials',n,'time',round(time.time()-t0,1))
