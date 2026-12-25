import random, sys
from strat import *
from run import complexes, random_P
mode=sys.argv[1]; seeds=int(sys.argv[2])
eq=0; finer=0; n=0; cexnat=0
for seed in range(seeds):
    r=random.Random(seed)
    for name,K in complexes(r):
        P=random_P(K,r); cof=Strat(K,{s:0 for s in K}).cof
        O=canon(algorithm_c(K,P,cof,mode))
        Qs={canon(greedy_max_c(K,P,cof,mode,random.Random(r.random()))) for _ in range(4)}
        n+=1; eq+= (Qs=={O}); finer+= all(refines(q,O) and q!=O for q in Qs)
        On=canon(algorithm(K,P,cof,mode))
        Qn={canon(greedy_max(K,P,cof,mode,random.Random(r.random()))) for _ in range(4)}
        cexnat+= any(not refines(q,On) for q in Qn)
print(mode,'trials',n,'greedy always = output',eq,'greedy strictly finer only',finer,'natural-case counterexamples',cexnat)
