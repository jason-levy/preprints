"""Exact arithmetic checks for the revised Selmer paper and its appendix. Requires SymPy."""
from fractions import Fraction
from itertools import product
import sympy as sp

x, y, z = sp.symbols("x y z")
a, b, c, d, e, f = sp.symbols("a b c d e f")


def symmetric(a, b, c, d, e, f):
    return sp.Matrix([[a,b,d],[b,c,e],[d,e,f]])


def quartic_checks():
    i = 12*a*e - 3*b*d + c**2
    j = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*e*b**2 - 2*c**3
    disc = sp.Poly(sp.expand((4*i**3 - j**2)/27), a,b,c,d,e, domain=sp.ZZ)
    # The monic resolvent after trace normalization, and the two discriminants.
    A = symmetric(0,0,-2,1,0,0)/2
    B = symmetric(2*a,b,2*c,0,d,2*e)/2
    assert sp.expand(4*((x-c/3)*A-B).det() - x**3 + i*x/3 + j/27) == 0
    assert sp.expand(sp.discriminant(z**3-3*i*z-j,z) - 729*disc.as_expr()) == 0
    r, t = sp.symbols("r t")
    assert sp.expand(sp.discriminant((z-r)*(z*z+r*z+t),z)
                     - (2*r*r+t)**2*(r*r-4*t)) == 0
    print("Depressed cubic and both discriminant identities passed")
    # For each lower bound linear in r, check the value at r=1 and its slope.
    for mon in disc.monoms():
        assert mon[0] >= 1 or mon[1] >= 2
        for slope,offset in [((0,0,0,1,2),(1,1,0,1,1)),
                             ((2,1,0,0,0),(0,0,1,1,0))]:
            s = sum(m*n for m,n in zip(mon,slope))
            assert s >= 2 and s+sum(m*n for m,n in zip(mon,offset)) >= 4
    print("Discriminant valuation checks for all r >= 1 passed")


def counterexample():
    A = symmetric(2,0,10,0,5,10)/2
    B = symmetric(4,1,-4,-2,-2,-2)/2
    g = sp.Poly(sp.expand(4*(A*x+B).det()), x, domain=sp.ZZ)
    assert g.all_coeffs() == [75,110,-111,21]
    assert g.set_modulus(2).is_irreducible and A.is_positive_definite
    assert sp.factorint(g.discriminant()) == {3:1,5:2,17:1,27011:1}
    assert all(v%5 == 0 for v in (2*A).adjugate()) and (2*A)[0,0]%5
    assert sp.gcd(sp.Poly(x**2+x+1,x,modulus=5),
                  sp.Poly(2*x**2+2*x+1,x,modulus=5)).degree() == 0
    print("Example:", g.as_expr(), sp.factorint(g.discriminant()))


def rank_checks():
    A = symmetric(a,b,c,d,e,f)
    k = A.det()
    assert sp.expand(a*k - (a*c-b**2)*(a*f-d**2) + (a*e-b*d)**2) == 0
    assert sp.expand(c*k.subs(a,0) + (c*d-b*e)**2 - b**2*(e**2-c*f)) == 0
    # Check root counts of the determinant constraint in small boxes by direct minors.
    for p in (3,5):
        n = 0
        for row in product(range(p), repeat=6):
            A1,B1,C1,D1,E1,F1 = row
            if any(t%p for t in (A1*C1-B1**2,A1*F1-D1**2,C1*F1-E1**2,
                                 A1*E1-B1*D1,B1*E1-C1*D1,B1*F1-D1*E1)):
                continue
            n += 1
            val = A1*C1*F1+2*B1*D1*E1-A1*E1**2-C1*D1**2-F1*B1**2
            assert val % (p*p) == 0
        assert n == p**3
    print("Determinant identities and rank at most one mod 3 and 5 passed")


def normal_forms():
    for A, v, w, p in [
        (sp.eye(3),(0,-1,1,-2,-2),(2,-2,0,2,-2),11),
        (sp.eye(3)[::-1,:],(2,-1,-2,-2,1),(1,-2,-1,-2,2),17),
    ]:
        B = symmetric(y,*(z*i+j for i,j in zip(v,w)))
        g = sp.discriminant((x*A+B).det(),x)
        r = sp.Poly(g.subs(y,0),z,modulus=p)
        s = sp.Poly(g.diff(y).subs(y,0),z,modulus=p)
        assert r.degree() == 6 and r.gcd(s).degree() == 0
        assert (int(r.LC()) % p, s.degree(), int(r.resultant(s)) % p) == {
            11: (3,4,3), 17: (14,5,5)}[p]
        print(f"Characteristic-zero certificate mod {p}: degree {r.degree()}, gcd {r.gcd(s).as_expr()}")
    # Rank-two radical case with B_11 = 0. Differentiate in A_11.
    A = sp.diag(y,1,1)
    B = symmetric(0,1,0,0,0,0)
    assert sp.discriminant((x*A+B).det(),x).diff(y).subs(y,0) == 4


def exponents():
    Y = Fraction(3,5)
    assert Fraction(7,12)+Y/4 == Fraction(4,3)-Y == Fraction(11,15)
    # Monomials given by (degree in L, exponent of u, exponent of v).
    P,Q,R,S,T,F = [(1,-4,-2),(1,-1,-2),(1,2,-2),(1,-1,1),(1,2,1),(1,2,4)]
    def mul(*args):
        return tuple(map(sum,zip(*args)))
    assert mul(P,T) == mul(Q,S)
    assert mul(P,T,T) == (3,0,0)
    assert mul(Q,T,T) == (3,3,0)
    assert mul(P,R,S,S,F,F) == (6,0,6)
    assert mul(P,F,F) == (3,0,6)
    assert mul(R,S) == mul(Q,T)
    assert mul(T,F) == (2,4,5)
    print("Torus weights and exponent balance passed")


if __name__ == "__main__":
    quartic_checks()
    counterexample()
    rank_checks()
    normal_forms()
    exponents()

