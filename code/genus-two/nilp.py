from fractions import Fraction as Fr
from itertools import combinations_with_replacement, combinations
from collections import Counter

def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n-k, k): yield (k,)+p

def data(lam):
    # H-weights on W: block of size m has weights m-1, m-3, ..., 1-m
    W = [m-1-2*i for m in lam for i in range(m)]
    n = len(W)
    p = Counter(a+b for a,b in combinations_with_replacement(W,2)); p[0] -= 1   # traceless Sym^2
    k = Counter(a+b for a,b in combinations(W,2))                             # so(W) = Lambda^2
    # k_X graded: dim k_j - dim p_{j+2}, j >= 0 (j=-1 piece is 0)
    kX = {j: k[j]-p[j+2] for j in range(0, 2*n) if k[j]-p[j+2] != 0}
    trace = sum(j*v for j,v in kX.items())
    d = Fr(trace, 2)
    dimk = sum(k.values()); dimkX = sum(kX.values())
    pge2 = sum(v for j,v in p.items() if j >= 2)
    closed = Fr(sum(min(a,b)*(max(a,b)-1) for a,b in combinations(lam,2)), 2)
    return dict(d=d, closed=closed, dimO=dimk-dimkX, pge2=pge2, a=d-pge2, kX=kX)

for n in (3,5,7):
    dimV = n*(n+1)//2 - 1
    print(f"n={n}  dim V={dimV}")
    for lam in partitions(n):
        r = data(lam)
        assert r['d'] == r['closed'], (lam, r)
        print(f"  {str(lam):18s} d={str(r['d']):5s} dimO={r['dimO']:3d} dim p>=2={r['pge2']:3d}  a=d-dim p>=2={str(r['a']):6s} exponent dimV-d={str(dimV-r['d'])}")
