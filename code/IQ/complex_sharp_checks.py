"""Exact checks for complex_sharp_extension.tex. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from math import isqrt
import sympy as s
from central_values import certificate


def zero(expr):
    assert s.cancel(expr) == 0, s.factor(expr)


# In the trace metric of t=(u,-u/2+v,-u/2-v), gradient and
# covector coordinates differ by diag(2/3,1/2).
u, v, w = s.symbols("u v w")
p2 = 3*u**2/2 + 2*v**2
p3 = u**3/4-u*v**2
x, y = s.diff(p3, u), s.diff(p3, v)
zero(2*x**2/3+y**2/2-p2**2/6)
zero(s.hessian(p3, (u, v)).det()+2*p2)
G = s.Matrix([3*u**2/2+2*w, u**3/4-u*w])
zero(G.jacobian([u, w]).det()-(2*w-9*u**2/2))
# The corner ratio has critical slopes at the three walls
# away from p2*p3=0. Check in the u=1 chart.
ratio = (p3**2/p2**3).subs(u, 1)
assert s.factor(s.diff(ratio, v).subs(v, s.Rational(3, 2))) == 0
zero(s.diff(ratio, v).subs(v, -s.Rational(3, 2)))
print("Cartan Jacobian, branch locus, dual quadratic and wall slopes passed")

L, cutoff, target = F(1, 12), F(3, 44), F(15, 22)
assert F(3, 4)-cutoff == F(9, 2)*(L+cutoff) == target
assert 5*L+3*cutoff == F(41, 66) < target
assert 7*L+cutoff == F(43, 66) < target
# Powers of M in the thin-wall argument.
r, width = F(1, 2), F(-3, 2)
assert 10+2*width == 7
assert 10-6+r*(11-6) == F(13, 2)
assert 8+2*r+F(3, 2)*width == F(27, 4)
assert 8+r+width == 7
assert F(16+32, 5832) == F(2, 243) and F(8, 5832) == F(1, 729)
print("Both regular terms, singular contribution, wall bootstrap and constants passed")

# Integral arithmetic in O_{-23} = Z[alpha], alpha^2-alpha+6=0.
norm = lambda a, b: a*a+a*b+6*b*b
assert norm(0, 1) == 6 and norm(1, 1) == 8
# 4N=(2a+b)^2+23b^2 precludes norm 2.
assert 23 > 4*2 and isqrt(2)**2 != 2
for p in (2, 3):
    assert [a for a in range(p) if (a*a-a+6) % p == 0] == [0, 1]
assert [(1+a) % 2 for a in (0, 1)] == [1, 0]
certificate(23)
