"""Frontier-level counterexample: triangles uab and ucd meeting at u, joined by the edge bc; S = edge ua (closed)."""
from strat import *
fs=frozenset
K=closure([['u','a','b'],['u','c','d'],['b','c']])
cof=Strat(K,{s:0 for s in K}).cof
S={fs('u'),fs('a'),fs('ua')}
P={s:(1 if s in S else 0) for s in K}
O={s:(0 if s not in S else 1 if s==fs('u') else 2) for s in K}
Q={s:(0 if s not in S else 1 if len(s)==1 else 2) for s in K}
for name,lab in (('P',P),('O',O),('Q',Q)):
    print(name,'strat',is_strat(K,lab,cof),'frontier',transport_ok(K,lab,cof,'surj'),'branch',transport_ok(K,lab,cof,'bij'))
print('algorithm surj:',sorted(sorted(''.join(sorted(s)) for s in c) for c in canon(algorithm(K,P,cof,'surj'))))
