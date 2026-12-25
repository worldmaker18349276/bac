"""Sanity tests for stratify.py:  python3 tests.py"""
from stratify import closure, relative_acyclic, components

def poset(maxs):
    return list(closure(maxs))

# RP^2 (6 vertices): H = Z, Z/2, 0 -> rationally acyclic, not integrally
RP2 = [(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,2),(2,3,5),(3,4,6),(4,5,2),(5,6,3),(6,2,4)]
P = poset(RP2)
v = [frozenset([1])]
assert not relative_acyclic(P, v), 'RP2 torsion must be detected'
disk = poset([(1,2,3),(1,3,4)])
assert relative_acyclic(disk, [frozenset([1])]), 'disk is contractible'
circle = poset([(1,2),(2,3),(3,1)])
assert not relative_acyclic(circle, [frozenset([1])]), 'circle has H_1'
two_pts = poset([(1,), (2,)])
c = components(two_pts)
assert len(set(c.values())) == 2
print('all tests passed')
