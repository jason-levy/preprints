"""Algebra and exponent checks for real_triples.tex. Requires SymPy."""
from fractions import Fraction as F
import sympy as s


def zero(expr):
    assert s.cancel(expr) == 0, s.factor(expr)


def invariants(a, b, c, d, e):
    return (12*a*e-3*b*d+c**2,
            72*a*c*e+9*b*c*d-27*a*d**2-27*e*b**2-2*c**3)


a, b, c, d, e, x, y = s.symbols("a b c d e x y")
B = s.diag(1, 1, -1)
X = s.Matrix([[a, b, c], [b, d, e], [-c, -e, -a-d]])
f = s.Matrix([x*x-y*y, 2*x*y, x*x+y*y])
q = s.Poly((f.T*B*X*f)[0].subs(y, 1), x)
I, J = invariants(*q.all_coeffs())
zero(I-24*(X*X).trace())
zero(J+1728*X.det())
print("Lorentz quartic invariants passed")


# The coefficient pairing is the polarization of I/6.
a1, b1, c1, d1, e1 = s.symbols("a1 b1 c1 d1 e1")
X1 = X.xreplace(dict(zip((a,b,c,d,e), (a1,b1,c1,d1,e1))))
coeffs = q.all_coeffs()
other = s.Poly((f.T*B*X1*f)[0].subs(y, 1), x).all_coeffs()
zero(sum((-1)**j*coeffs[j]*other[4-j]/s.binomial(4, j)
         for j in range(5)) - 4*(X*X1).trace())

# Compute the order j-1 radial symbol before conjugation at a diagonal
# matrix. The Hessian of a linear combination of eigenvalues is diagonal
# in the three off-diagonal directions, by second-order perturbation.
coords = (a, d, b, c, e)
basis = [X.diff(t) for t in coords]
gram = s.Matrix([[(U*V).trace() for U in basis] for V in basis])
covars = (a1, d1, b1, c1, e1)
dual = sum((U*t for U, t in zip(basis, gram.inv()*s.Matrix(covars))),
           s.zeros(3))
diag = {b1: 0, c1: 0, e1: 0}
roots = [a, d, -a-d]
phase_weights = [dual[i,i] for i in range(3)]
delta = s.prod(roots[i]-roots[j] for i,j in [(0,1),(0,2),(1,2)])
for symbol in [(dual**2).trace(), dual.det()]:
    radial = 0
    for t, (i,j) in zip(covars[2:], [(0,1),(0,2),(1,2)]):
        radial += (s.diff(symbol,t,2).subs(diag)*B[i,i]*B[j,j]
                   *(phase_weights[i]-phase_weights[j])/(roots[i]-roots[j]))
    conjugation = sum(s.diff(symbol,t).subs(diag)*s.diff(delta,r)/(2*delta)
                      for t,r in zip(covars[:2],coords[:2]))
    zero(radial-conjugation)
print("Trace pairing and both radial subprincipal cancellations passed")

# Quadratic squares, including both signs of the quadratic discriminant.
w = s.Matrix([(a-c)/2, b/2, -(a+c)/2])
disc = b*b-4*a*c
square = w*w.T*B - disc*s.eye(3)/12
zero((w.T*B*w)[0]-disc/4)
zero(square.trace())
zero((f.T*B*square*f)[0]-(a*x*x+b*x*y+c*y*y)**2)
zero(square.det()-2*(disc/12)**3)
zero((square**2).trace()-6*(disc/12)**2)
shift, scale = s.symbols("shift scale")
u0, v0 = scale*x+shift*y/scale, y/scale
zero(a*u0**2+b*u0*v0+c*v0**2 -
     (a*scale**2*x**2+
      (b+2*shift*a)*x*y+(c+shift*b+shift**2*a)*y**2/scale**2))
print("Closed quadric normalization and quadratic cusp constraints passed")

p, r, u, v, z = s.symbols("p r u v z")
lam = [u, v, -u-v]
weights = [p, r, 1-p-r]
T = sum(t*w for t, w in zip(lam, weights))
D = 2*sum(t*t for t in lam)-4*sum(t*t*w for t, w in zip(lam, weights))+T*T
vand = s.prod(lam[i]-lam[j] for i in range(3) for j in range(i+1, 3))
jac = s.Matrix([T, D]).jacobian([p, r]).det()
zero(jac**2-16*vand**2)
for i, t in enumerate(lam):
    zero((T+2*t)**2-D-4*weights[i]*s.prod(t-k for k in lam if k != t))
for sign in [1, -1]:
    gap = v-lam[2]
    zero(3*u*(x+y)/4+sign*gap*(x-y)/4
         -((u-lam[2])*x+(u-v)*y if sign == 1 else (u-v)*x+(u-lam[2])*y)/2)
# Boost action in a null basis, s = exp(2r).
hp, kp, h, k = s.symbols("hp kp h k")
def block(H, K):
    return s.Matrix([[H+K,H-K],[K-H,-H-K]])/4
zero((block(h*z, k/z)*block(hp,kp)).trace() - (h*kp*z+k*hp/z)/4)
print("Boost trace pairing passed")
print("Projection, signed-square Jacobian and separated frequencies passed")

for v2 in [v, s.I*v]:
    ts = [u, -u/2+v2, -u/2-v2]
    quad = sum(t*t for t in ts)
    cubic = s.prod(ts)
    zero(s.hessian(cubic, (u, v)).det()+2*quad*(v2/v)**2)
    zero(sum((t*t-quad/3)**2 for t in ts)-quad**2/6)
G = s.Matrix([3*u**2/2+2*v, u**3/4-u*v])
zero(G.jacobian([u, v]).det() - (2*v-9*u**2/2))
print("Double-root quotient Jacobian passed")
print("Both Cartan curvatures and cubic normals passed")

I, J = invariants(a, b, c, d, e)
S = c/6-b*b/(16*a)
dS = s.diff(S, a)*b+s.diff(S, b)*(2*c-4*a)+s.diff(S, c)*(3*d-3*b)
zero(8*(6*S)**3-6*I*(6*S)+J+108*a*dS**2)
zero(c/6-z*b/2+z*z*a-S-a*(z-b/(4*a))**2)
print("Angular change of variables and Fresnel square passed")

L, M, target = F(1, 6), F(1, 9), F(5, 9)
assert 5*L-(L+M) == 2*L+2*M == target
assert 9*L/4+5*M/4 == F(37, 72) < target
assert (5-F(7, 4))*L == F(13, 24) < target
assert 2+(F(11, 2)-3)/2 == F(13, 4) < F(7, 2)
assert F(7, 2)+F(3, 2) == 5
print("Shell, wall bootstrap and singular term exponents passed")
