# Cusp analysis for every nilpotent orbit of Spin5 on V14: for each cusp (B, Q1, Q2), each Levi-nilpotent V0-part gamma0,
# and each support S (set of nonzero V_+ coordinates), compute the Jordan type of gamma0 + generic element with support S.
# For orbit O, candidate exponents of T-dependent terms = sum_{i in S''} w_i - 2rho_P for S'' subset of a support S of type O.
import sympy as sp, random
from itertools import combinations
random.seed(1)
S5 = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S5*v).T
sy = lambda u,v: op(u,v)+op(v,u) if u!=v else op(u,u)
def jtype(M):
    r = [5] + [ (M**k).rank() for k in range(1,6)]
    cnt = [r[k-1]-r[k] for k in range(1,6)]          # number of blocks of size >= k
    parts = []
    for k in range(5,0,-1):
        n_k = cnt[k-1] - (cnt[k] if k < 5 else 0)
        parts += [k]*n_k
    return tuple(parts) if parts else (1,1,1,1,1)
def rnd(): return random.choice([1,2,3,-1,-2,5,7])
V = {'2e1':sy(E[0],E[0]),'2e2':sy(E[1],E[1]),'e1+e2':sy(E[0],E[1]),'e1-e2':sy(E[0],E[3]),'e1':sy(E[0],E[2]),'e2':sy(E[1],E[2])}
W = {'2e1':(2,0),'2e2':(0,2),'e1+e2':(1,1),'e1-e2':(1,-1),'e1':(1,0),'e2':(0,1)}
cusps = {
  'B':  dict(coords=['2e1','2e2','e1+e2','e1-e2','e1','e2'], g0={'0':sp.zeros(5,5)}, rho=(3,1), rays=[(1,0),(1,1),(3,1)]),
  'Q1': dict(coords=['2e1','e1+e2','e1','e1-e2'], g0={'0':sp.zeros(5,5),'Levi-min':sy(E[1],E[1]),'Levi-reg':sy(E[1],E[2])}, rho=(3,1), rays=[(1,0)]),
  'Q2': dict(coords=['2e1','2e2','e1+e2','e1','e2'], g0={'0':sp.zeros(5,5),'Levi-nilp':sy(E[0],E[3])}, rho=(3,1), rays=[(1,1)]),
}
results = {}
for cname, c in cusps.items():
    for gname, g0 in c['g0'].items():
        for k in range(len(c['coords'])+1):
            for Sset in combinations(c['coords'], k):
                types = {jtype(g0 + sum((rnd()*V[s] for s in Sset), sp.zeros(5,5))) for _ in range(2)}
                t = max(types)                    # generic type (largest partition seen)
                results.setdefault(t, []).append((cname, gname, Sset))
def ev(w, ray): return w[0]*ray[0] + w[1]*ray[1]
for O in sorted(results, reverse=True):
    print("ORBIT", O)
    zeros = set()
    for (cname, gname, Sset) in results[O]:
        c = cusps[cname]
        exps = set()
        for k in range(len(Sset)+1):
            for Ssub in combinations(Sset, k):
                for ray in c['rays']:
                    val = sum(ev(W[s], ray) for s in Ssub) - ev(c['rho'], ray)
                    exps.add((ray, val))
                    if val == 0: zeros.add((cname, gname, Ssub, ray))
    maxsupp = {}
    for (cname, gname, Sset) in results[O]:
        key=(cname,gname)
        if not any(set(Sset) < set(T) for T in maxsupp.get(key,[])):
            maxsupp.setdefault(key,[]).append(Sset)
    for key, L in maxsupp.items():
        L = [s for s in L if not any(set(s) < set(t) for t in L)]
        print("   ", key, "maximal supports:", L)
    print("    zero exponents (cusp, gamma0, zero-moded subset, ray):", sorted(zeros) if zeros else "NONE")

print("\n==== Refined: inclusion-exclusion coefficients c_{S'} = sum_{S >= S', type(S)=O} (-1)^{|S\\S'|}; exponents only for c != 0 ====")
from itertools import chain
typeof = {}
for O, L in results.items():
    for (cname, gname, Sset) in L: typeof[(cname, gname, frozenset(Sset))] = O
for O in sorted(results, reverse=True):
    zeros = []
    for cname, c in cusps.items():
        for gname in c['g0']:
            coords = c['coords']
            allS = [frozenset(s) for k in range(len(coords)+1) for s in combinations(coords, k)]
            for Sp in allS:
                cS = sum((-1)**len(S - Sp) for S in allS if S >= Sp and typeof.get((cname,gname,S)) == O)
                if cS == 0: continue
                for ray in c['rays']:
                    val = sum(ev(W[s], ray) for s in Sp) - ev(c['rho'], ray)
                    if val == 0: zeros.append((cname, gname, tuple(sorted(Sp)), ray, cS))
    print("ORBIT", O, " vanishing exponents with c!=0:", zeros if zeros else "NONE")
