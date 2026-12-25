"""Algebra, normalization and quadrature checks for real_root_logarithms.tex."""
import sympy as sy
import numpy as np
from scipy.special import zeta
from numpy.polynomial.legendre import leggauss

a,b,c,d,e,h = sy.symbols("a b c d e h")
f = sy.Matrix([a*d, a*e+b*d, a*h+b*e+c*d, b*h+c*e, c*h])
A,B,C,D,E = f
I = 12*A*E - 3*B*D + C**2
J = 72*A*C*E + 9*B*C*D - 27*A*D**2 - 27*B**2*E - 2*C**3
x = b*e-2*a*h-2*c*d
P = (b*b-4*a*c)*(e*e-4*d*h)
z = sy.Symbol('z')
res = sy.resultant(a*z*z+b*z+c,d*z*z+e*z+h,z)
assert sy.expand(res-(x*x-P)/4)==0
assert sy.expand(3*res-(x*x-I))==0
assert sy.expand(4*I-x*x-3*P)==sy.expand(4*J-x**3+9*P*x)==0
assert sy.expand(f.jacobian([b,c,d,e,h]).det()-a*res)==0
s,t = sy.symbols('s t')
ij = sy.Matrix([(s*s+3*t)/4,(s**3-9*t*s)/4])
assert sy.expand(ij.jacobian([s,t]).det()+sy.Rational(9,4)*(s*s-ij[0]))==0
p,q = sy.symbols('p q')
x0 = p*b+2*q*a
P0 = p**2*(b**2-4*a*c)
assert sy.expand(x0*x0-P0-4*a*(a*q*q+b*p*q+c*p*p))==0
assert sy.Matrix([x0,P0]).jacobian([b,c]).det()==-4*a*p**3
unit = sy.zeta(2)/108  # common 1/zeta(3) suppressed
for sigma in (2,4):
    products = sy.pi/6*12*2*sy.pi/(27*sigma)/4/6/unit
    triples = sy.Rational(2,4)*sy.Rational(4,9)*sy.zeta(2)/6/unit
    cutoff = triples/4
    assert (cutoff,triples,products) == (1,4,sy.Rational(4,sigma))
    assert -cutoff+triples/2-products == (-1 if sigma==2 else 0)
print("Product, triple and coefficient identities passed.")

def check_weight(kind,n):
    # Paper III's W1 (type 1) and W2 (type 0).
    i,di,dj = (-.5,.4,1.8) if kind==1 else (.625,.325,.3)
    u,w = leggauss(n)
    w *= np.exp(-1/(1-u*u))
    I,J = i+di*u[:,None],dj*u[None,:]
    if kind==1:
        assert np.all(4*I**3-J**2 < 0)
        x = 2*np.sqrt(-I)*np.sinh(np.arcsinh(J/(2*(-I)**1.5))/3)
        kernel = 1/(x*x-I)
    else:
        assert np.all(4*I**3-J**2 > 0)
        angle = np.arccos(J/(2*I**1.5))/3
        roots = [2*np.sqrt(I)*np.cos(angle-2*np.pi*k/3) for k in range(3)]
        kernel = sum(1/np.abs(x*x-I) for x in roots)
        assert np.allclose(kernel,2/(I-roots[1]**2))
    value = di*dj*(w @ kernel @ w)
    return value, value*zeta(2)/(108*zeta(3))

for kind in (1,0):
    v,u = check_weight(kind,192)
    assert np.allclose((v,u),check_weight(kind,128),rtol=1e-9,atol=1e-13)
    print(f"Type {kind}: K={v:.10f}, U={u:.10f}, U log 10={u*np.log(10):.10f}")
    if kind==1:
        assert round(u*np.log(10),4)==.0067
