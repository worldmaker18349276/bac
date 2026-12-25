import random, sys, time, pickle
from strat import *
from run import complexes, random_P
mode=sys.argv[1]; seeds=int(sys.argv[2]); runs=int(sys.argv[3]) if len(sys.argv)>3 else 6
t0=time.time(); n=0; ncex=0; nsplit=0
for seed in range(seeds):
    r=random.Random(seed)
    for name,K in complexes(r):
        P=random_P(K,r)
        cof=Strat(K,{s:0 for s in K}).cof
        O=algorithm_c(K,P,cof,mode); Oc=canon(O)
        assert is_strat(K,O,cof) and transport_ok(K,O,cof,mode) and connected_ok(K,O,cof)
        if len(Oc)>len(canon(conn_refine(K,P,cof))): nsplit+=1
        found=set()
        for i in range(runs):
            Q=greedy_max_c(K,P,cof,mode,random.Random(r.random())); found.add(canon(Q))
        bad=[q for q in found if not refines(q,Oc)]
        n+=1
        if bad:
            ncex+=1
            print('COUNTEREXAMPLE',mode,seed,name,len(K)); sys.stdout.flush()
            pickle.dump((K,P,O,bad),open(f'cexc_{mode}_{seed}_{name}.pkl','wb'))
print('trials',n,'with transport splits',nsplit,'counterexamples',ncex,'time',round(time.time()-t0,1))
