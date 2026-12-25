# Independent J_V: (g,c) -> g.T, w.r.t. Z-basis of so(B)(Z) = {S A : A skew integral} and Z-basis of V(Z) = {T : Y=ST symmetric
# integral, Y22=-2(Y04+Y13)}, coordinates Y_ij (i<=j, (i,j)!=(2,2)).  Also report which coordinates the writeup's script treats as free.
import sympy as sp, random
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
idx = [(i,j) for i in range(5) for j in range(i,5) if (i,j)!=(2,2)]
def Ycoords(T):  Y = S*T; return [Y[i,j] for (i,j) in idx]
def randT(seed):
    random.seed(seed); Y = sp.zeros(5,5)
    for (i,j) in idx: Y[i,j] = Y[j,i] = random.randint(-6,6)
    Y[2,2] = -2*(Y[0,4]+Y[1,3]); return S*Y
so = []
for i in range(5):
    for j in range(i+1,5):
        A = sp.zeros(5,5); A[i,j], A[j,i] = 1, -1; so.append(S*A)
lam = sp.Symbol('lam'); ysym = sp.symbols('q0:14')
Yg = sp.zeros(5,5)
for s,(i,j) in zip(ysym, idx): Yg[i,j] = Yg[j,i] = s
Yg[2,2] = -2*(Yg[0,4]+Yg[1,3]); Tg = S*Yg
cp = sp.Poly((lam*sp.eye(5)-Tg).det(), lam)
cs = [cp.coeff_monomial(lam**(5-k)) for k in range(2,6)]
grad = sp.Matrix([[sp.diff(c, s) for s in ysym] for c in cs])          # 4 x 14
for seed in (1, 2, 3):
    T = randT(seed); sub = dict(zip(ysym, Ycoords(T)))
    Dc = grad.subs(sub); W = Dc.T*(Dc*Dc.T).inv()                        # transversal with dc(W)=I
    M = sp.Matrix.hstack(*[sp.Matrix(Ycoords(X*T - T*X)) for X in so], W)
    print(f"seed {seed}: |J_V| = {abs(M.det())}")
# which coordinates does the writeup's genus2_distinguished_check.py use?
y = sp.symbols('y0:25'); Mm = sp.Matrix(5,5,y)
sol = sp.solve(list(S*Mm.T*S-Mm)+[Mm.trace()], y, dict=True)[0]
vfree = sorted(Mm.subs(sol).free_symbols, key=lambda s:int(str(s)[1:]))
print("writeup free coords:", vfree, "\n  y0 (T00) expressed as:", sol.get(y[0]), "  y12 (T22) expressed as:", sol.get(y[12]))
