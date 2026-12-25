# (3,2) orbit relative to Q2: which (3,2)-elements lie in V(0)+V(1)+V(2) (A_{Q2}-weights 0,1,2), and is the V(1)-part forced nonzero?
import sympy as sp, random
from itertools import combinations
random.seed(3)
S5 = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S5*v).T
sy = lambda u,v: op(u,v)+op(v,u) if u!=v else op(u,u)
def jtype(M):
    r=[5]+[(M**k).rank() for k in range(1,6)]; cnt=[r[k-1]-r[k] for k in range(1,6)]; parts=[]
    for k in range(5,0,-1): parts += [k]*(cnt[k-1]-(cnt[k] if k<5 else 0))
    return tuple(parts) if parts else (1,1,1,1,1)
V1 = {'e1':sy(E[0],E[2]), 'e2':sy(E[1],E[2])}
V2 = {'2e1':sy(E[0],E[0]), '2e2':sy(E[1],E[1]), 'e1+e2':sy(E[0],E[1])}
V0 = {'0':sp.zeros(5,5), 'Levi-nilp(e1-e2)':sy(E[0],E[3]), 'Levi-nilp(e2-e1)':sy(E[1],E[4])}
coords = dict(V1); coords.update(V2)
found = {}
for g0n, g0 in V0.items():
    for k in range(len(coords)+1):
        for S in combinations(coords, k):
            t = max(jtype(g0 + sum((random.choice([1,2,3,-1,5])*coords[s] for s in S), sp.zeros(5,5))) for _ in range(2))
            if t == (3,2): found.setdefault(g0n, []).append(S)
for g0n, L in found.items():
    minimal = [S for S in L if not any(set(T) < set(S) for T in L)]
    print(g0n, ": minimal supports giving (3,2):", minimal)
    print("    every (3,2)-support meets V(1)?", all(any(s in V1 for s in S) for S in L))
