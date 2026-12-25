"""Frontier level, connected strata: two valid refinements Q1, Q2 whose only common
coarsening refining P is P itself, so no coarsest connected refinement exists."""
from strat import *
from exhaust import set_partitions
fs=lambda x:frozenset(int(c) for c in x)
def check(maxs,Lmax='014',mode='surj',verbose=False):
    K=closure([[int(c) for c in m] for m in maxs]); L=closure([[int(c) for c in Lmax]])
    cof=Strat(K,{s:0 for s in K}).cof
    P={s:(1 if s in L else 0) for s in K}
    if not is_strat(K,P,cof) or transport_ok(K,P,cof,mode): return None
    Ls=sorted(L,key=lambda x:(len(x),sorted(x)))
    valid=[]
    for p in set_partitions(Ls):
        lab={s:0 for s in K}
        for i,b in enumerate(p):
            for s in b: lab[s]=i+1
        if connected_ok(K,lab,cof) and is_strat(K,lab,cof) and transport_ok(K,lab,cof,mode): valid.append(canon(lab))
    # maximal valid ones
    mx=[q for q in valid if not any(q!=r and refines(q,r) for r in valid)]
    return K,mx
if __name__=='__main__':
    import itertools
    fmt=lambda s:''.join(map(str,sorted(s)))
    for maxs in (['0146','124'],['0146','0246','124'],['0146','124','126'],['0146','0246','124','126']):
        r=check(maxs)
        if r is None: print(maxs,'P already fine or not a stratification'); continue
        K,mx=r
        print(maxs,'#maximal connected refinements:',len(mx))
        for q in mx: print('   ',[sorted(map(fmt,b),key=lambda x:(len(x),x)) for b in q if not (frozenset([6]) in b or len(b)>8)])
