"""Finite descent, coalescing residues and cutoff examples. Run with Python, SymPy and mpmath."""

from fractions import Fraction
from itertools import product

for q in (2, 3, 5, 6, 7):
    def weight(a, b, c, d):
        return (a + 2*b + 3*c + b*d + d*d) % q - 1

    direct = Fraction(sum(weight(0,b,0,d)
                          for b,d in product(range(q), repeat=2)), q*q)
    # L fixes the new neutral slot at zero in the descent.
    # R averages the new neutral slot in the descent.
    for face in product("LIR", repeat=2):
        def projected(x, y):
            def fibre(side, z):
                if side == "R":
                    return [(0,z)]
                return [(z if side == "L" else 0, i) for i in range(q)]
            u, v = map(fibre, face, (x,y))
            return Fraction(sum(weight(*a,*b) for a,b in product(u,v)),
                            len(u)*len(v))
        args = [range(q) if side == "R" else [0] for side in face]
        values = [projected(*z) for z in product(*args)]
        assert sum(values)/len(values) == direct


import sympy as sp
z, x, y, e, L, A, B1, B2 = sp.symbols("z x y e L A B1 B2")
X, Y = e*x, e*y
def triangle(p, q, r):
    return 1/((z-p)*(z-q)*(z-r))
common = (2*z-X-Y)/(z*(z-X)*(z-Y)*(z-X-Y))
assert sp.cancel(triangle(0,X,X+Y)+triangle(0,Y,X+Y)-common)==0
assert sp.cancel(triangle(0,X,Y)+triangle(X,Y,X+Y)-common)==0
def g(t):
    return (A+B1*t+B2*t**2)*(1+t*L+t**2*L**2/2)
total = sp.expand((g(X+Y)-g(X)-g(Y)+g(0))/(X*Y))
assert [total.coeff(e,j) for j in (-2,-1,0)] == [0,0,A*L**2+2*B1*L+2*B2]


import sympy as sp
s, z, a, b, b0, b1, L, B, T, v = sp.symbols("s z a b b0 b1 L B T v")
for j,den in [(1,b0),(2,b0*b1)]:
    jet = sp.residue(1/(z**(j+1)*den*(s-a+z*b)),z,0)
    assert sp.simplify(jet-(-b)**j/(den*(s-a)**(j+1)))==0
    inv = sp.residue(sp.exp(s*L)*jet,s,a)
    assert sp.simplify(inv-sp.exp(a*L)*(-b*L)**j/(den*sp.factorial(j)))==0
compact = (v-sp.exp(-2*B)/2)*sp.exp(4*L)
cusp = sp.exp(2*L)*((sp.exp(2*(L-B))-1)/2+T-L)
assert sp.simplify(compact+cusp-v*sp.exp(4*L)-sp.exp(2*L)*(T-L-sp.Rational(1,2)))==0
X, D1, D3, B1, B2 = sp.symbols("X D1 D3 B1 B2")
product = (D3+sp.exp(3*L+B1)*X)*(D1-sp.exp(L-B2)/X)
assert sp.simplify(sp.expand(product).coeff(X,0)-D3*D1+sp.exp(4*L+B1-B2))==0

import mpmath as mp
with mp.workdps(32):
    def theta2(x):
        return mp.jtheta(3,0,mp.exp(-mp.pi*mp.exp(2*x)))**2
    ctheta = mp.quad(lambda x:(1+mp.exp(2*x))*(theta2(x)-1),[0,1,2,3])
    assert abs(ctheta-mp.mpf("0.050439849463957")) < mp.mpf("1e-15")
    for r in (mp.mpf("0.5"),mp.mpf("1.25")):
        def lognorm(t):
            return mp.log(abs(mp.cosh(r)+mp.sinh(r)*mp.exp(2j*t)))
        avg = mp.quad(lognorm,[0,mp.pi/2,mp.pi])/mp.pi
        assert abs(avg-mp.log(mp.cosh(r))) < mp.mpf("1e-28")


def chamber_vertices(variables, walls, weights, modulus):
    """Intersect independent root and mesh walls in exact arithmetic."""
    from itertools import combinations

    rates = {}
    cuts = walls + [w - 1 for w in weights]
    for equations in combinations(cuts, len(variables)):
        matrix, rhs = sp.linear_eq_to_matrix(equations, variables)
        if not matrix.det():
            continue
        point = tuple(matrix.inv() * rhs)
        values = dict(zip(variables, point))
        if all(w.subs(values) >= 0 for w in walls):
            rates[point] = sum(max(0, 1 - w.subs(values)) for w in weights) - modulus.subs(values)
    return rates


R, U, V = sp.symbols("R U V")
rectangular = [row + col for row in (R, -R) for col in (U, V-U, -V)]
assert chamber_vertices((R, U, V), [R, 2*V-U, 2*U-V], 3*rectangular, 2*(R+U+V)) == {
    (0, 0, 0): 18, (1, 0, 0): 16, (0, 1, sp.Rational(1, 2)): 15,
    (0, 1, 2): 12, (3, 4, 2): 18,
}

p, q = sp.symbols("p q")
roots = [p-q, p+2*q, 2*p+q]
adjoint = roots + [-root for root in roots] + [sp.Integer(0)]*2
third = sp.Rational(1, 3)
assert chamber_vertices((p, q), roots[:2], [p, q, -p-q] + 2*adjoint, 2*roots[2]) == {
    (0, 0): 19, (third, third): 17, (2*third, -third): 17,
    (1, -sp.Rational(1, 2)): 18, (1, 0): 17, (1, 1): 21, (2, 1): 24,
}

# Exact dilation §9.1. For SL2 the least entry valuation of n(u)a_j
# is min(-j,j,j+ord(u)), where a_j = diag(p^-j,p^j).
# Integrate the indicator of Cartan radius k by subtracting balls.
for prime in (2, 3, 5):
    for radius in range(1, 6):
        def ball(k, j):
            return prime**(k+j) if abs(j) <= k else 0

        satake = {j: Fraction(prime)**(-j)*(ball(radius, j)-ball(radius-1, j))
                  for j in range(-radius, radius+1)}
        assert all(value == satake[-j] for j, value in satake.items())
        # Trivial character gives the size of the sphere at distance 2k.
        assert sum(value*Fraction(prime)**(-j) for j, value in satake.items()) == (
            (prime+1)*prime**(2*radius-1))

# Compare the geometric deficit, central action and opposite Weyl root.
for degree in range(3, 33):
    weights = range(degree, -degree-1, -2)
    for slot in range(degree, 0, -2):
        v = Fraction(1, slot)
        high = [w for w in weights if w > slot]
        rate = sum(max(0, 1-w*v) for w in weights) - 2*v
        deficit = degree+1-rate
        twist = len(high)-sum(high)*v+v
        assert twist+v == deficit and twist-v < deficit
        if degree == 5:
            assert deficit == {5: Fraction(2, 5), 3: 0, 1: -4}[slot]

# C3, section 9.1. Compare the two operators on nonsingular binary tests.
# Exponents of the roots are measured in units of b log p.
for degree in range(3, 33):
    roots = [Fraction(0)]
    for slot in (degree, degree - 2):
        v = Fraction(1, slot)
        deficit = 2*v - sum(w*v - 1 for w in range(degree, slot, -2))
        roots.extend((deficit, deficit - 2*v))
    assert sorted(roots) == [-Fraction(2, degree-2), 0, 0, 0, Fraction(2, degree)]
    # T_{-c} on exp(-du) gives p^{bd}. Check both simple scalar roots.
    b = degree * (degree - 2)
    for d in (Fraction(0), Fraction(2, degree)):
        eigenvalue = Fraction(3)**int(b*d)
        assert (eigenvalue-1)*(eigenvalue-3**(2*(degree-2))) == 0
