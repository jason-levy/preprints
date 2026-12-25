"""Exact checks for the discriminant -56 example in imaginary_quartics.tex."""
from fractions import Fraction as F
from math import factorial
from sympy import Matrix, I
from sympy.matrices.normalforms import hermite_normal_form


def product(left, right):
    """Column bases of ideals in coordinates (1, sqrt(-14))."""
    columns = [Matrix([a*c - 14*b*d, a*d + b*c])
               for a, b in left.columnspace() for c, d in right.columnspace()]
    return hermite_normal_form(Matrix.hstack(*columns))


unit = Matrix.eye(2)
p = Matrix.diag(2, 1)
q = Matrix([[3, 2], [0, 1]])
q_bar = Matrix([[3, 2], [0, -1]])
assert product(p, p) == 2*unit
assert product(q, q_bar) == 3*unit
assert hermite_normal_form(q) != hermite_normal_form(q_bar)
assert product(p, product(q, q)) == hermite_normal_form(Matrix([[2, -14], [1, 2]]))
# 3.14 < pi, so the Minkowski bound is less than 5.
assert 4*56 < (5*F(314, 100))**2
assert all(x*x + 14*y*y != 2 for x in range(-1, 2) for y in [0])
for ideal, diagonal in [(unit, [1, 14]), (p, [2, 7])]:
    form = ideal.T * Matrix.diag(1, 14) * ideal / ideal.det()
    assert form == Matrix.diag(*diagonal)
    swap = Matrix([[0, 1], [1, 0]])
    assert 14*form.inv() == swap*form*swap
print("Ideal products and normalized norm forms passed")

characters = Matrix(4, 4, lambda r, j: I**(r*j))
assert characters[0, :] + characters[2, :] == Matrix([[2, 0, 2, 0]])
assert sum((characters.row(j) for j in range(4)), Matrix.zeros(1, 4)) == Matrix([[4, 0, 0, 0]])
for j in [1, 3]:
    row = characters.row(j)
    assert (row[0], row[1]+row[3], row[2]) == (1, 0, -1)
print("Quadratic and quartic projections passed")

lower, upper = F(4, 5), F(9, 20)
assert F(314, 100)**2 > 14*lower**2
assert sum(lower**n / factorial(n) for n in range(5)) > 1/upper


def U(r):
    return 2*r / (1-r**3)


for b, c, bound in [(1, 14, 3), (2, 7, 4)]:
    u, v = U(upper**b), U(upper**c)
    assert u + v + u*v < bound * upper**b
assert 4*upper < 2 and 6*upper/lower < 4
print("Rational bounds for the theta series and Mellin integral passed")
