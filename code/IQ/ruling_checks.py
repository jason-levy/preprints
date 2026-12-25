"""Exact checks in the diagonal matrix model. Run with Python and SymPy."""
import sympy as sp

z, a, b, n, mu = sp.symbols("z a b n mu")
lam = (a, b, -a-b)
x = sp.diag(*lam)
f = sp.Matrix([1-z**2, sp.I*(1+z**2), 2*z])
g = f.diff(z)/2
assert (g.cross(f) + sp.I*f).expand() == sp.zeros(3, 1)
assert sp.Matrix.hstack(g, g.diff(z), f).det().expand() == -2*sp.I
q = (f.T*x*f)[0].expand()
D = ((g.T*x*g)[0]*q - (f.T*x*g)[0]**2).expand()
assert (D + (f.T*x.adjugate()*f)[0]).expand() == 0
A, B, C, E, F = sp.Poly(q, z).all_coeffs()
I = 12*A*F - 3*B*E + C**2
J = 72*A*C*F + 9*B*C*E - 27*A*E**2 - 27*B**2*F - 2*C**3
assert (I - 24*(x*x).trace()).expand() == 0
assert (J + 1728*x.det()).expand() == 0
for i, t in enumerate(lam):
    c = sp.prod(t-u for u in lam if u != t)
    assert (D-t*q+c*f[i]**2).expand() == 0
W = D.diff(z)*q-D*q.diff(z)
assert (W+8*(a-b)*c*z*(1-z**4)).expand() == 0
assert (16*sp.prod(D-t*q for t in lam)+W**2).expand() == 0
vand = (a-b)*(a-lam[2])*(b-lam[2])
assert (sp.resultant(D, q, z)-256*vand**4).expand() == 0
v = sp.Matrix([-1, sp.I, 0])
w = sp.Matrix([0, 0, 1])-n*v
y = 3*w*w.T-sp.eye(3)+3*mu*v*v.T
assert ((f.T*y*f)[0]-12*((z+n)**2+mu)).expand() == 0
print("Model, ruling, branch, resultant and fibre identities passed.")
