import itertools, random
from collections import defaultdict

def closure(maxsimps):
    K=set()
    for s in maxsimps:
        s=tuple(sorted(s,key=str))
        for r in range(1,len(s)+1):
            for c in itertools.combinations(s,r): K.add(frozenset(c))
    return K

def join(A,B):  # simplicial join of complexes (sets of frozensets, proper), vertex sets disjoint
    J=set(A)|set(B)
    for a in A:
        for b in B: J.add(a|b)
    return J

def cone(K,apex):
    return join(K,{frozenset([apex])})

class Strat:
    def __init__(self,K,lab):
        self.K=K; self.lab=dict(lab)
        self.cof=defaultdict(list)  # proper cofaces
        for s in K:
            for t in K:
                if s<t: self.cof[s].append(t)
    def pieces(self):
        d=defaultdict(set)
        for s,l in self.lab.items(): d[l].add(s)
        return d

def is_strat(K,lab,cof):
    d=defaultdict(set)
    for s,l in lab.items(): d[l].add(s)
    # cl[A] = set of simplices that are faces of simplices of A
    for A,SA in d.items():
        # labels B with A meeting closure(B)
        below=defaultdict(set)  # B -> set of a in A that are faces of B-simplices
        for a in SA:
            for t in cof[a]:
                B=lab[t]
                if B!=A: below[B].add(a)
        for B,s in below.items():
            if len(s)!=len(SA): return False
    return True

def fibre(K,lab,cof,sig,T):
    return [t-sig for t in cof[sig] if lab[t]==T]

def comps(F):
    Fs=set(F); parent={x:x for x in F}
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    L=sorted(F,key=len)
    for x in L:
        for y in L:
            if x<y: parent[find(x)]=find(y)
    return {x:find(x) for x in F}

def branch_ok_pair(K,lab,cof,sig,sigp,mode='bij'):
    S=lab[sig]
    alpha=sigp-sig
    labs=set(lab[t] for t in cof[sig])-{S}
    for T in labs:
        F=fibre(K,lab,cof,sig,T); Fp=fibre(K,lab,cof,sigp,T)
        c=comps(F); cp=comps(Fp)
        img=defaultdict(set)
        for x in Fp: img[cp[x]].add(c[alpha|x])
        imgs=set()
        for k,v in img.items():
            assert len(v)==1
            imgs|=v
        n=len(set(c.values())); np_=len(set(cp.values()))
        if len(imgs)!=n: return False   # not surjective
        if mode=='bij' and np_!=n: return False
    return True

def bad_simplices(K,lab,cof,S,mode='bij'):
    B=set()
    for s in K:
        if lab[s]!=S: continue
        for t in cof[s]:
            if lab[t]==S:   # all proper cofaces in S, not only one-vertex steps
                if not branch_ok_pair(K,lab,cof,s,t,mode): B.add(s); break
    return B

def transport_ok(K,lab,cof,mode='bij'):
    for s in K:
        for t in cof[s]:
            if lab[t]==lab[s] and len(t)==len(s)+1:
                if not branch_ok_pair(K,lab,cof,s,t,mode): return False
    return True

def natural(K,lab,cof):
    lab=dict(lab); nxt=[max(lab.values())+1]
    changed=True
    while changed:
        changed=False
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        for A,SA in list(d.items()):
            below=defaultdict(set)
            for a in SA:
                for t in cof[a]:
                    B=lab[t]
                    if B!=A: below[B].add(a)
            for B,s in below.items():
                if len(s)!=len(SA):
                    for a in s: lab[a]=nxt[0]
                    nxt[0]+=1; changed=True; break
            if changed: break
    return lab

def above(lab,cof,A,B):  # A < B ?
    return any(lab[t]==B for s,l in lab.items() if l==A for t in cof[s])

def algorithm(K,lab,cof,mode='bij'):
    lab=natural(K,lab,cof); settled=set()
    while True:
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        # strata above relation
        up=defaultdict(set)
        for s,l in lab.items():
            for t in cof[s]:
                if lab[t]!=l: up[l].add(lab[t])
        cand=[A for A in d if A not in settled and up[A]<=settled]
        if not cand:
            assert all(A in settled for A in d); return lab
        A=cand[0]
        B=bad_simplices(K,lab,cof,A,mode)
        if not B: settled.add(A)
        else:
            n=max(lab.values())+1
            for s in B: lab[s]=n
            lab=natural(K,lab,cof)
            # settled strata keep their labels (natural only relabels split parts)

def canon(lab):
    d=defaultdict(set)
    for s,l in lab.items(): d[l].add(s)
    return frozenset(frozenset(v) for v in d.values())

def refines(Q,O):
    # Q,O canon partitions
    for q in Q:
        if not any(q<=o for o in O): return False
    return True

def greedy_max(K,P,cof,mode='bij',rng=random):
    lab={s:i for i,s in enumerate(sorted(K,key=lambda x:(len(x),sorted(map(str,x)))))}
    while True:
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        labs=list(d)
        pairs=[(a,b) for a,b in itertools.combinations(labs,2) if P[next(iter(d[a]))]==P[next(iter(d[b]))]]
        rng.shuffle(pairs)
        merged=False
        for a,b in pairs:
            new=dict(lab)
            for s in d[b]: new[s]=a
            if is_strat(K,new,cof) and transport_ok(K,new,cof,mode):
                lab=new; merged=True; break
        if not merged: return lab

def connected_ok(K,lab,cof):
    d=defaultdict(set)
    for s,l in lab.items(): d[l].add(s)
    for A,SA in d.items():
        c=comps(list(SA))
        if len(set(c.values()))>1: return False
    return True

def conn_refine(K,lab,cof):
    lab=dict(lab)
    while True:
        lab=natural(K,lab,cof)
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        nxt=max(lab.values())+1; changed=False
        for A,SA in d.items():
            c=comps(list(SA)); roots=sorted(set(c.values()),key=lambda x:sorted(map(str,x)))
            if len(roots)>1:
                changed=True
                for r in roots[1:]:
                    for s in SA:
                        if c[s]==r: lab[s]=nxt
                    nxt+=1
        if not changed: return lab

def algorithm_c(K,lab,cof,mode='bij'):
    lab=conn_refine(K,lab,cof); settled=set()
    while True:
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        up=defaultdict(set)
        for s,l in lab.items():
            for t in cof[s]:
                if lab[t]!=l: up[l].add(lab[t])
        cand=[A for A in d if A not in settled and up[A]<=settled]
        if not cand: return lab
        A=cand[0]
        B=bad_simplices(K,lab,cof,A,mode)
        if not B: settled.add(A)
        else:
            n=max(lab.values())+1
            for s in B: lab[s]=n
            lab=conn_refine(K,lab,cof)

def greedy_max_c(K,P,cof,mode='bij',rng=random):
    lab={s:i for i,s in enumerate(sorted(K,key=lambda x:(len(x),sorted(map(str,x)))))}
    while True:
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        labs=list(d)
        pairs=[(a,b) for a,b in itertools.combinations(labs,2) if P[next(iter(d[a]))]==P[next(iter(d[b]))]]
        rng.shuffle(pairs)
        merged=False
        for a,b in pairs:
            new=dict(lab)
            for s in d[b]: new[s]=a
            if connected_ok(K,{s:new[s] for s in d[a]|d[b]} ,cof) and is_strat(K,new,cof) and transport_ok(K,new,cof,mode):
                lab=new; merged=True; break
        if not merged: return lab

def closed_bad(K,lab,cof,S,mode='bij'):
    """Faces in S of bad simplices: the closure of B(S) in S (splitting rule of yw, 2026-12-20)."""
    B=bad_simplices(K,lab,cof,S,mode)
    return {s for s in K if lab[s]==S and any(s<=b for b in B)}

def algorithm_c_closed(K,lab,cof,mode='bij'):
    lab=conn_refine(K,lab,cof); settled=set()
    while True:
        d=defaultdict(set)
        for s,l in lab.items(): d[l].add(s)
        up=defaultdict(set)
        for s,l in lab.items():
            for t in cof[s]:
                if lab[t]!=l: up[l].add(lab[t])
        cand=[A for A in d if A not in settled and up[A]<=settled]
        if not cand: return lab
        A=cand[0]
        B=closed_bad(K,lab,cof,A,mode)
        if not B: settled.add(A)
        else:
            n=max(lab.values())+1
            for s in B: lab[s]=n
            lab=conn_refine(K,lab,cof)
