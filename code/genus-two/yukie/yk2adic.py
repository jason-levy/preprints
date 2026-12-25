# 2-adic Levi test functions in Yukie's coordinates x = (x0,x1,x2) (form x0 u^2 + x1 uv + x2 v^2), K_ch-averaged (15 lattices),
# overall vol factored out.  Phi_2(x) = (1/15) sum_j c_j 1_{L_j}(x);  FT w.r.t. [x,y] = x0 y2 - x1 y1/2 + x2 y0 (equivariant).
import pickle
from fractions import Fraction as Fr
import sympy as sp
R = pickle.load(open('lat_restrict.pkl', 'rb'))
def M(rows): return sp.Matrix([[sp.Rational(x) for x in r] for r in rows])
def v2(q):
    q = sp.Rational(q)
    if q == 0: return 10**9
    n, d = q.p, q.q; v = 0
    while n % 2 == 0: n //= 2; v += 1
    while d % 2 == 0: d //= 2; v -= 1
    return v
Phi221, Phi311 = [], []
for r in R:
    H = M(r['H221']); P = M(r['P311']); m = v2(M(r['line'])[0, 0])
    Phi221.append((sp.Integer(1), sp.diag(1, 2, 1)*H))             # x = (A, 2B, C)
    Phi311.append((sp.Rational(2)**(-m), sp.diag(1, 2, -2)*P))      # x = (w1, 2 w2, -2 w3)
Mpair = sp.Matrix([[0, 0, 1], [0, -sp.Rational(1, 2), 0], [1, 0, 0]])
def absdet2(B): return sp.Rational(2)**(-v2(B.det()))
def FT(fun):   # 1_L -> |det B|_2 1_{L^perp},  L^perp = (B^T M)^{-1} Z^3
    return [(c*absdet2(B), (B.T*Mpair).inv()) for c, B in fun]
def member(B, x):
    y = B.inv()*sp.Matrix(x)
    return all(v2(t) >= 0 for t in y)
def val(fun, x): return sum(c for c, B in fun if member(B, x))/15
def rho(g):
    a, b, c, d = g
    # (g.f)(u,v) = f(a u + c v, b u + d v)
    return sp.Matrix([[a*a, a*b, b*b], [2*a*c, a*d + b*c, 2*b*d], [c*c, c*d, d*d]])
gens = [(1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 0, 0, -1), (3, 0, 0, 1), (1, 0, 0, 5)]
def check_invariance(fun):
    """Check a permutation of the weighted lattices, not a sample of points."""
    for g in gens:
        remaining = list(fun)
        for c, basis in fun:
            image = rho(g)*basis
            for i, (d, target) in enumerate(remaining):
                if c != d:
                    continue
                change = target.inv()*image
                if v2(change.det()) == 0 and all(v2(a) >= 0 for a in change):
                    remaining.pop(i)
                    break
            else:
                raise AssertionError((g, c, basis))

if __name__ == "__main__":
    for name, fun in (("Phi221", Phi221), ("Phi311", Phi311), ("hatPhi221", FT(Phi221)), ("hatPhi311", FT(Phi311))):
        check_invariance(fun)
        print(f"{name}: all {len(gens)} generators permute the weighted lattices; value at 0 = {val(fun, [0, 0, 0])}")
    pickle.dump(dict(Phi221=Phi221, Phi311=Phi311), open('yk2adic.pkl', 'wb'))
