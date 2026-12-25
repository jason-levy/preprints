# For nilpotent orbits whose H-weights on W are distinct (so K_0 is a torus),
# compute the character of the Jacobson-Morozov density phi on p_{>=2}
# (chi_phi = det(p_{>=2})^{-1} * det(k_{>0})) and solve for exponents on p_2 coordinates.
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, combinations
import sympy as sp

def analyse(lam):
    # basis of W: (block, index) with H-weight m-1-2i; form pairs i <-> m-1-i inside a block
    basis = [(b, i, m-1-2*i) for b, m in enumerate(lam) for i in range(m)]
    wts = [w for _,_,w in basis]
    assert len(set(wts)) == len(wts), "K_0 not a torus"
    # torus characters: one parameter per pair {w,-w} with w>0; weight-0 vector has trivial character
    pos = sorted({w for w in wts if w > 0}, reverse=True)
    def char(w):
        v = [0]*len(pos)
        if w > 0: v[pos.index(w)] = 1
        elif w < 0: v[pos.index(-w)] = -1
        return v
    add = lambda a,b: [x+y for x,y in zip(a,b)]
    P = [ (wa+wb, add(char(wa),char(wb))) for wa,wb in combinations_with_replacement(wts,2)]
    # remove one zero-weight trace direction (character trivial)
    for idx,(h,c) in enumerate(P):
        if h == 0 and all(x==0 for x in c): del P[idx]; break
    K = [ (wa+wb, add(char(wa),char(wb))) for wa,wb in combinations(wts,2)]
    detp = [sum(c[i] for h,c in P if h>=2) for i in range(len(pos))]
    detk = [sum(c[i] for h,c in K if h>0) for i in range(len(pos))]
    chi = [-a+b for a,b in zip(detp,detk)]
    p2 = [c for h,c in P if h == 2]
    s = sp.symbols(f's0:{len(p2)}')
    eqs = [sp.Eq(sum(s[j]*p2[j][i] for j in range(len(p2))), chi[i]) for i in range(len(pos))]
    sol = sp.solve(eqs, s, dict=True)
    return pos, p2, chi, sol

for lam in [(3,), (2,1), (5,), (4,1), (3,2)]:
    pos, p2, chi, sol = analyse(lam)
    print(lam, "torus params for W-weights", pos, "| p_2 characters", p2, "| chi_phi", chi, "| exponents", sol)
