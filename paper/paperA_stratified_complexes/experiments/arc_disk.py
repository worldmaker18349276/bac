"""Hand-made counterexample: an arc u-a-v in the interior of a triangulated disk,
strata allowed to be disconnected (Psi = natural refinement)."""
from strat import *
from grid import tri_grid
K=tri_grid(4)
u,a,v=(1,1),(1,2),(2,1)   # interior vertices, u-a-v ... check adjacency
fs=frozenset
L={fs([u]),fs([a]),fs([v]),fs([u,a]),fs([a,v])}
assert all(s in K for s in L)
cof=Strat(K,{s:0 for s in K}).cof
P={s:(1 if s in L else 0) for s in K}
fmt=lambda s:''.join(str(x) for x in sorted(s))
for mode in ('surj','bij'):
    O=algorithm(K,P,cof,mode)
    print(mode,'output O:',[sorted(map(fmt,c)) for c in canon(O) if len(c)<10])
B={fs([u]),fs([v])}; X=L-B
O={s:(0 if s not in L else 1 if s in B else 2) for s in K}
Q={s:(0 if s not in L else 1 if (s in B or s==fs([a])) else 2) for s in K}
for name,lab in (('P',P),('O',O),('Q',Q)):
    print(name,'stratification',is_strat(K,lab,cof),'branch transport',transport_ok(K,lab,cof,'bij'),'frontier',transport_ok(K,lab,cof,'surj'))
