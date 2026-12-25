# Genus-2 direct count of distinguished orbits (slice T(X0) in X0^perp) and the Jacobian J_V.
# Parts: (1) slice + invariants, (2) unipotent/torus action on slice coords, (3) Jacobian onto (c2..c5), (4) J_V.

# Genus-2 distinguished slice: T self-adjoint (B antidiagonal), traceless, with T(X0) in X0^perp, X0=<E0,E1>.
import sympy as sp
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
x = sp.symbols('x0:25'); M = sp.Matrix(5,5,x)
eqs = list((S*M.T*S - M)) + [M.trace(), M[3,0], M[4,0], M[3,1], M[4,1]]
sol = sp.solve(eqs, x, dict=True)[0]
T = M.subs(sol); free = sorted(T.free_symbols, key=lambda s:int(str(s)[1:]))
print("free coords:", free, len(free))
print(T)
lam = sp.symbols('lam'); cp = sp.Poly((lam*sp.eye(5)-T).det(), lam)
cs = [sp.expand(cp.coeff_monomial(lam**(5-k))) for k in range(2,6)]
import pickle; pickle.dump((T,free,cs), open('g2slice.pkl','wb'))
for k,c in zip(range(2,6),cs): print(f"c{k}: {len(c.args)} terms; vars:", sorted(c.free_symbols,key=lambda s:int(str(s)[1:])))
import sympy as sp, pickle
T,free,cs = pickle.load(open('g2slice.pkl','rb'))
x = {str(s):s for s in free}; m,k = sp.symbols('m k', nonzero=True)
E = [sp.Matrix([1 if i==j else 0 for i in range(5)]) for j in range(5)]
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
op = lambda u,v: u*(S*v).T
K = lambda u,v: op(u,v)-op(v,u)                      # skew-adjoint w.r.t. B
gens = {'l_r (Levi, stab of v)': K(E[1],E[4]) , 'N_e1': K(E[0],E[2]), 'N_e2': K(E[1],E[2]), 'N_e1+e2': K(E[0],E[1])}
Ts = T.subs({x['x22']:m, x['x17']:0})
rest = [x[n] for n in ['x24','x19','x23','x18','x14','x13','x4','x8','x9']]
coords = {(i,j):None for i in range(5) for j in range(5)}
def coordvec(Mt):  # read off the 9 slice coordinates from a matrix in the tangent space
    pos = {'x24':(0,0),'x19':(0,1),'x23':(1,0),'x18':(1,1),'x14':(0,2),'x13':(1,2),'x4':(0,4),'x8':(1,3),'x9':(0,3)}
    return [sp.simplify(Mt[pos[n]]) for n in ['x24','x19','x23','x18','x14','x13','x4','x8','x9']]
print("coords order: x24 x19 x23 x18 | x14 x13 | x4 x8 x9   (deg0 | deg1 | deg2)")
for name,X in gens.items():
    D = X*Ts - Ts*X
    assert D[2,0]==0 and D[2,1]==0, name           # stabilizes v=(m,0)
    print(f"{name:24s}", coordvec(D))
Ttor = sp.diag(1,1/k,1,k,1)                          # Levi torus fixing v: scales E1 by 1/k (s-direction)
print("torus (E1 -> E1/k) acts:", coordvec(Ttor*Ts*Ttor.inv()))
pickle.dump((Ts,rest),open('g2slice2.pkl','wb'))
import sympy as sp, pickle
T,free,cs = pickle.load(open('g2slice.pkl','rb'))
x = {str(s):s for s in free}; m,n = sp.symbols('m n', nonzero=True)
sub = {x['x22']:m, x['x17']:0, x['x19']:n}
fv = [x['x14'], x['x4'], x['x8'], x['x9']]
C = [sp.expand(c.subs(sub)) for c in cs]
Jm = sp.Matrix([[sp.diff(c, v) for v in fv] for c in C])
detJ = sp.factor(Jm.det())
print("Jacobian d(c2,c3,c4,c5)/d(x14,x4,x8,x9) =", detJ)
# check whether the map is 'triangular/affine' enough: degrees in free vars
for k,c in zip(range(2,6),C): print(f"c{k} degree in (x14,x4,x8,x9):", sp.Poly(c, *fv).total_degree())
# Jacobian J_V of (g, c) -> g.s(c) at g=1, w.r.t. Z-basis of so(B)(Z) and Z-basis of V(Z) (14 coords), Lebesgue dc.
import sympy as sp, pickle, itertools, random
T,free,cs = pickle.load(open('g2slice.pkl','rb'))
x = {str(s):s for s in free}
E = [sp.Matrix([1 if i==j else 0 for i in range(5)]) for j in range(5)]
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
op = lambda u,v: u*(S*v).T
K = lambda u,v: op(u,v)-op(v,u)
so = [K(E[i],E[j]) for i in range(5) for j in range(i+1,5)]
so = [X for X in so if X!=sp.zeros(5,5)]; assert len(so)==10
# Z-basis of V(Z): independent entries of traceless self-adjoint integer matrices
y = sp.symbols('y0:25'); M = sp.Matrix(5,5,y)
sol = sp.solve(list(S*M.T*S-M)+[M.trace()], y, dict=True)[0]; TV = M.subs(sol)
vfree = sorted(TV.free_symbols, key=lambda s:int(str(s)[1:])); assert len(vfree)==14
def vcoords(A): return [A[int(str(s)[1:])//5, int(str(s)[1:])%5] for s in vfree]
# section: slice with m=1 (x22), x17=0, n=1 (x19), others fixed generic integers; free (x14,x4,x8,x9) affine in c with Jac 4
random.seed(1); fix = {x['x22']:1, x['x17']:0, x['x19']:1, x['x24']:2, x['x23']:-1, x['x18']:3, x['x13']:5}
fv = [x['x14'],x['x4'],x['x8'],x['x9']]
T0 = T.subs(fix).subs({v:random.randint(-5,5) for v in fv})
Cmat = sp.Matrix([[sp.diff(c.subs(fix), v) for v in fv] for c in cs])          # dc/d(free)
dT_dfree = [T.subs(fix).diff(v) for v in fv]
Cinv = Cmat.inv()
dT_dc = [sum((dT_dfree[a]*Cinv[a,b] for a in range(4)), sp.zeros(5,5)) for b in range(4)]
cols = [vcoords(X*T0 - T0*X) for X in so] + [vcoords(D) for D in dT_dc]
J = sp.Matrix(cols).T.det()
print("J_V (so(B)(Z) basis, V(Z) basis, dc) =", sp.nsimplify(J))
