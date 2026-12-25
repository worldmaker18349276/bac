from strat import *
def tri_grid(n):
    tris=[]
    for i in range(n):
        for j in range(n-i):
            tris.append([(i,j),(i+1,j),(i,j+1)])
            if i+j+2<=n: tris.append([(i+1,j),(i,j+1),(i+1,j+1)])
    return closure(tris)
