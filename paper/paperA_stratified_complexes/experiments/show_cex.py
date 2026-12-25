import pickle, sys, itertools
from strat import *
K,P,O,bad=pickle.load(open(sys.argv[1],'rb'))
cof=Strat(K,{s:0 for s in K}).cof
fmt=lambda s:''.join(map(str,sorted(s)))
def show(X):
  for c in sorted(X,key=lambda c:(len(c),sorted(map(fmt,c)))): print('   ',sorted(map(fmt,c),key=lambda x:(len(x),x)))
def lab_of(C): return {s:i for i,c in enumerate(C) for s in c}
def pjoin(A,B):
  # finest partition coarser than both
  items=list(K); par={s:s for s in items}
  def f(x):
    while par[x]!=x: x=par[x]
    return x
  for c in list(A)+list(B):
    c=list(c)
    for x in c[1:]: par[f(x)]=f(c[0])
  d=defaultdict(set)
  for s in items: d[f(s)].add(s)
  return frozenset(frozenset(v) for v in d.values())
mode=sys.argv[2] if len(sys.argv)>2 else 'bij'
Oc=canon(O); print('O');show(Oc)
for q in bad:
  print('Q');show(q)
  print(' Q strat',is_strat(K,lab_of(q),cof),'transport',transport_ok(K,lab_of(q),cof,mode))
  J=pjoin(Oc,q); print('join');show(J)
  # all coarsenings of J refining P
  Pc=canon(P); blocks=list(J); ok=[]
  def parts(lst):
    if not lst: yield []; return
    x=lst[0]
    for p in parts(lst[1:]):
      for i in range(len(p)): yield p[:i]+[p[i]+[x]]+p[i+1:]
      yield p+[[x]]
  n=0
  for pp in parts(blocks):
    C=frozenset(frozenset().union(*g) for g in pp)
    if not refines(C,Pc): continue
    n+=1; L=lab_of(C)
    if is_strat(K,L,cof) and transport_ok(K,L,cof,mode): ok.append(C)
  print(' coarsenings of join refining P:',n,' valid:',len(ok))
