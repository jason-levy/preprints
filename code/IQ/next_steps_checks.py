"""Exact checks for the working note. No analytic estimates are tested."""
from fractions import Fraction as F
from math import isqrt
from sympy import Matrix, Poly, expand, sqrt, symbols


def certificate(sequence, expected):
    q = len(sequence)
    nmax, scale = 10000*q, 10**9
    assert sum(sequence) == 0
    bound = max(abs(sum(sequence[1:j+1])) for j in range(q))
    total = sum(sequence[n % q]*isqrt(scale**2 // n)
                for n in range(1, nmax+1))
    assert (bound, total) == expected
    err = F(nmax, scale) + F(bound, isqrt(nmax))
    return F(total, scale)-err, F(total, scale)+err

chi4, chi5 = (0, 1, 0, -1), (0, 1, -1, -1, 1)
chi20 = [chi4[n % 4]*chi5[n % 5] for n in range(20)]
eta = certificate((-1, 1), (1, 601363088))
beta = certificate(chi4, (1, 665191477))
five = certificate(chi5, (1, 231750931))
twenty = certificate(chi20, (4, 1675199046))
assert eta[0] > F(59,100) and F(142,100)**2 > 2
assert F(59,42) > F(14,10)
assert 0 < beta[0] < beta[1] < F(68,100)
assert 0 < five[0] < five[1] < F(24,100)
assert twenty[0] > F(166,100)
assert -F(14,10)*twenty[0]+beta[1]*five[1] < -2
print("Discriminant -20 certificate passed")

T, S, B = F(1,6), F(1,4), F(1,9)
D = 1-4*B  # cubic discriminant norm cutoff
target = F(11,18)
assert D == F(5,9)
assert 2*T+2*S-2*B == target
assert max(D, 2*T+D/2) == target < F(2,3) < F(15,22)
for V in (F(0), B):
    U, R = T-V, S-2*V
    assert min(U, R) > 0
    assert 4*V+2*U+R == F(7,12) < target  # log absorbed
    assert 4*V+2*R+2*U/3 == target-2*V/3  # geometric sum
print("Marked-root and cubic-tail powers passed")

# Nonprincipal cusp in Z[s], s^2=-5. The ideal a=(2,1+s) has
# a^2=(2), since 2 = 2(1+s)-(1+s)^2-4. Test the full fourth
# symmetric power including the term removed by the marking.
x, y = symbols("x y")
s = sqrt(-5)
Z, W = (1-s)*x/2 + y, 2*x + (1+s)*y
basis = [x**(4-i)*y**i for i in range(5)]
columns = []
for i in range(5):
    scale = F(2)**(2-i)
    f = Poly(expand(scale * Z**(4-i) * W**i), x, y)
    column = [f.coeff_monomial(m) for m in basis]
    for z in column:
        assert z.as_real_imag()[0].is_Integer
        assert (z.as_real_imag()[1]/sqrt(5)).simplify().is_Integer
    columns.append(column)
assert Matrix(columns).det().expand() == 1

# Translation by u=1/2 preserves all four coefficient ideals.
b, c, d, e = symbols("b c d e")
u = F(1,2)
coeff = (2*b, c, d/2, e/4)
shift = (2*b, c+6*b*u, d/2+2*c*u+6*b*u**2,
         e/4+d*u/2+c*u**2+2*b*u**3)
assert all(Poly(expand(z), b,c,d,e).domain.is_ZZ
           for z in (shift[0]/2, shift[1], 2*shift[2], 4*shift[3]))

def invariants(b,c,d,e):
    return c**2-3*b*d, 9*b*c*d-27*b**2*e-2*c**3

I, J = invariants(*coeff)
assert all(expand(a-z) == 0 for a,z in zip((I,J), invariants(*shift)))
disc = c**2*d**2-4*b*d**3-4*c**3*e-27*b**2*e**2+18*b*c*d*e
assert expand(4*I**3-J**2-27*b**2*disc) == 0
print("Nonprincipal cusp basis, translation and discriminant passed")
