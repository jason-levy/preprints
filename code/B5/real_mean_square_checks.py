"""Exact algebra and exponent checks for mean_squares_and_logarithmic_terms.tex.

These verify identities, not the analytic estimates.
"""
import sympy as s

a,b,c,d,e = s.symbols("a b c d e")
# Self-adjoint for diag(1,1,-1). Pairing on the rescaled model is tr(XY)/36.
X = s.Matrix([[a,b,c],[b,d,e],[-c,-e,-a-d]])
I = s.trace(X*X)/6
J = X.det()
# Convert both arguments of the Paper IV pairing to the model in section 8.
Z = X.xreplace(dict(zip((a,b,c,d,e), s.symbols("a1 b1 c1 d1 e1"))))
X0, Z0 = -X/12, -Z/12
assert s.expand(24*s.trace(X0**2)-I) == 0
assert s.expand(-1728*X0.det()-J) == 0
assert s.expand(4*s.trace(X0*Z0)-s.trace(X*Z)/36) == 0
E = s.eye(3)
Y = X*X-2*I*E
assert s.expand(s.trace(Y*Y)/6-I**2) == 0
assert s.expand(Y.det()-(J**2-2*I**3)) == 0
assert ((Y-I*E)*X-J*E).expand() == s.zeros(3)
for v in (a,b,c,d,e):
    assert s.expand(s.trace(Y*X.diff(v))-J.diff(v)) == 0
H = s.hessian(J,(a,b,c,d,e))
assert s.expand(H.det(method='berkowitz')-96*I*J) == 0
print('det Hess J / IJ =',s.factor(H.det()/(I*J)))
# Check the inverse for arbitrary traceless matrix with I = u^2.
u,j,z = s.symbols('u j z')
poly = z**3-3*u**2*z-j
# (Y-u)^(-1) = (Y^2+uY-2u^2)/(J_y+2u^3)
assert s.expand((z-u)*(z*z+u*z-2*u*u)-(j+2*u**3)-poly)==0
# For the quadratic gradient at a corner, the normalized angular ratio
# I/|J|^(2/3) is unchanged. For the cubic gradient compute
# gives the following signed invariant ratio in terms of x=I^3/J^2.
x = s.symbols('x')
assert s.factor(s.diff(x**2/(1-2*x)**2,x)-2*x/(1-2*x)**3)==0
# Dyadic exponents. Frequencies P, t=P/L, inverse angular width r^2.
R=s.Rational
assert R(1,2)-R(7,3)-R(2,3)==-R(5,2)
assert R(7,6)*R(7,2)-5==-R(11,12)
assert R(7,6)-3*R(3,8)==R(1,24)
assert R(3,8)*(R(7,4)+R(3,5))<1
assert (2-R(3,5))*R(3,8)>R(1,2)
assert R(1,2)+2*R(1,2)-R(1,4)==R(5,4)
print('algebra and exponent checks passed')
