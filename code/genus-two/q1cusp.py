# Subregular elements at the Q1-cusp: gamma = q + gamma_+, q in Levi (Sym^2_0 W', W'=<E2,E3,E4>), gamma_+ in V_+ (a_{Q1}-weight > 0).
import sympy as sp
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
def op(u, v):            # u (x) B(v, .)  as a 5x5 matrix
    return u * (S*v).T
def sym(u, v): return op(u,v) + op(v,u) if u != v else op(u,u)
a, x2, x3, x4, b, c = sp.symbols('a x2 x3 x4 b c')
x = x2*E[1] + x3*E[2] + x4*E[3]
gplus = a*op(E[0],E[0]) + op(E[0],x) + op(x,E[0])          # weights 2e1 and e1+(e2,0,-e2)
# Levi orbits in Sym^2_0(W'): regular J3 (scaled), minimal w(x)w with w=E2 isotropic in W'
qreg = b*op(E[1],E[2]) + b*op(E[2],E[1]) + c*op(E[1],E[1])   # Levi p_{>=2}: weights e2 (b) and 2e2 (c); regular iff b != 0
qmin = b*op(E[1],E[1])
for name, q in [('Levi-regular', qreg), ('Levi-minimal', qmin)]:
    g = q + gplus
    assert sp.simplify(S*g - (S*g).T) == sp.zeros(5,5)
    g3 = sp.expand(g**3); g4 = sp.expand(g**4)
    I4 = sorted({sp.factor(e) for e in g4 if e != 0}, key=str)
    I3 = sorted({sp.factor(e) for e in g3 if e != 0}, key=str)
    print(name, " gamma^4 entries:", I4)
    print("      gamma^3 entries:", I3)
