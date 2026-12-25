"""Algebraic and numerical checks for the companion paper C6 (invariant-grouping-examples.tex); the list of what is checked is at the end of its Section 1. Requires SymPy and SciPy.

The model calculations of C5 (invariant-grouping-theory.tex) are checked by check-invariant-grouping-theory.py."""
from fractions import Fraction as Fr
from itertools import product
from math import exp, log, pi
from scipy.integrate import quad
from sympy import Matrix

def check_chamber_prime(p):
    # Centered image line. Test all reduced rank-one matrices.
    residues = range(p)
    def line_weight(a, b, c, d):
        if (a*d-b*c) % p or not (a or b or c or d):
            return 0
        return int(a == b == 0) - Fr(1, p+1)
    assert sum(line_weight(*X) for X in product(residues, repeat=4)) == 0
    for r, s in product(residues, repeat=2):
        if r or s:
            assert sum(line_weight(a*r%p, a*s%p, b*r%p, b*s%p)
                       for a, b in product(residues, repeat=2)) == 0
    assert sum(1-p*(i == 0) for i in residues) == 0
    rows = [(c,d) for c,d in product(range(p*p), repeat=2)
            if c%p or d%p]
    covariance = sum(((d%p == 0)-Fr(1,p+1)) *
                     (-1 if d%p else int(d == 0)) for c,d in rows)
    assert covariance / len(rows) == Fr(1,p+1)
    assert sum(bool(x and b*y%p) for b,x,y in
               product(residues, repeat=3)) == (p-1)**3

    def B(u):
        t = exp(2*abs(u))
        tail = 2*sum(exp(-pi*t*n*n) for n in range(1,7))
        return exp(u)*tail if u >= 0 else 1-exp(u)+tail
    a = log(p)
    def r(u):
        return B(u)-B(u-a)
    def integrate(f):
        return quad(f, -38, 9, points=[0, a, 2*a], epsabs=1e-12,
                    epsrel=1e-12)[0]
    assert abs(integrate(r)+a) < 1e-11
    assert abs(integrate(lambda u: r(u-a)-r(u))) < 1e-11
    assert abs(integrate(lambda u: u*(r(u-a)-r(u)))+a*a) < 1e-11

for prime in (2,3,5):
    check_chamber_prime(prime)

# Labels in the order O, R, X0, Y0, D, G, F.
O, R, X0, Y0, D, G, F = Matrix.eye(7).tolist()
O, R, X0, Y0, D, G, F = map(Matrix, (O, R, X0, Y0, D, G, F))
eqs = Matrix.hstack(R-X0, G-2*F, G, F)
assert [7-eqs[:, :j].rank() for j in (0,1,2,4)] == [7,6,5,4]

def check_rank_two_pair():
    import sympy as sp
    U, W, s, a, b, c, v, V = sp.symbols("U W s a b c v V", real=True)
    E = sp.exp
    vol = V-2*v*E(-3*U)/3-v*E(-2*W)/2+E(-2*U-W)/2
    assert sp.simplify(vol.diff(U)-E(-3*U)*(2*v-E(U-W))) == 0
    assert sp.simplify(vol.diff(W)-E(-2*W)*(v-E(W-2*U)/2)) == 0
    B = sp.integrate(E(2*s)*vol.subs({U:a+b-s, W:a+b+c-s}),
                     (s, -sp.oo, a))
    rates = [2*a, 2*a-3*b, 2*a-2*b-2*c, 2*a-3*b-c]
    coeffs = [V/2, -2*v/15, -v/8, sp.Rational(1, 10)]
    assert sp.simplify(B-sum(k*E(t) for k,t in zip(coeffs,rates))) == 0
    assert [t.subs({a:6, b:4, c:3}) for t in rates] == [12,0,-2,-3]
    # The line wall moves both residual bounds, in Cartesian heights.
    coroots = Matrix([[1,0,0], [-1,1,0], [0,-1,2]])
    omega = coroots.inv()
    shift = Matrix([s-a,0,0])
    displacement = coroots[:,1:] * omega[1:,:] * shift
    residual = Matrix([0,b,c]) - displacement
    assert residual[1] == a+b-s
    assert sp.expand(sum(residual)) == a+b+c-s
    # Mixed coroot differences of the resonant exponential.
    r1, r2 = sp.symbols("r1 r2")
    rate = rates[1]
    def moved(i,j):
        point = Matrix([a,b,c]) + coroots * Matrix([i,j,0])
        return E(sp.expand(rate.xreplace(dict(zip((a,b,c),point))) - rate))
    mixed = moved(r1,r2)-moved(r1,0)-moved(0,r2)+1
    assert sp.simplify(mixed-(E(5*r1)-1)*(E(-3*r2)-1)) == 0
    r, u, x, L = sp.symbols("r u x L")
    assert sp.expand((-4*u-x+2*r).subs(x,2*r-u)) == -3*u
    assert -(a-L)+(a-L/2) == L/2

check_rank_two_pair()
