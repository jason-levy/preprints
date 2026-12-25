# Is K_c (Euclidean, theta_E(X)=-X^T) the Chevalley-compatible maximal compact for the hyperspecial lattice L_ch=<E0,E1,E2,E3/2,E4/2>?
import sympy as sp
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S*v).T
K = lambda i,j: op(E[i],E[j]) - op(E[j],E[i])
D = sp.diag(1,1,1,sp.Rational(1,2),sp.Rational(1,2))            # columns = basis of L_ch in E-coords
GQ = D.T*S*D                                                       # Gram of B on L_ch: antidiag(1/2,1/2,1,1/2,1/2)
GQ2 = 2*GQ                                                         # bilinear form of Q = y0y4+y1y3+y2^2 : antidiag(1,1,2,1,1)
print("Q-Gram on L_ch:", list(GQ2))
w = {0:(1,0),1:(0,1),2:(0,0),3:(0,-1),4:(-1,0)}
def weight(i,j): return (w[i][0]+w[j][0], w[i][1]+w[j][1])
# Z-generator of Lie(Stab L_ch) in each root space: X_f = GQ2^{-1} A, A skew integral, X_f integral; root space of K_ij
roots = {}
for i in range(5):
    for j in range(i+1,5):
        wt = weight(i,j)
        if wt == (0,0): continue
        Xf = D.inv()*K(i,j)*D                                       # K_ij in L_ch coordinates
        # smallest c>0 with c*Xf integral and c*Xf in so(Q)(Z) (G Q2 * X alternating integral automatically)
        dens = [sp.fraction(sp.nsimplify(x))[1] for x in Xf]
        c = sp.Integer(sp.ilcm(*dens)) if dens else sp.Integer(1)
        Af = GQ2*(c*Xf)
        # need G X alternating: integral skew with zero diagonal (automatic for scalar multiples); find minimal c with both integral
        while not all(x.is_integer for x in (c*Xf)) or not all(x.is_integer for x in Af): c *= 2; Af = GQ2*(c*Xf)
        # minimality: try c/2
        while all(x.is_integer for x in (c/2*Xf)) and all(x.is_integer for x in GQ2*(c/2*Xf)): c = sp.Rational(c,2)
        roots[wt] = (c, (i,j))
for wt,(c,ij) in sorted(roots.items()): print(f"root {wt}: generator = {c} * K{ij[0]}{ij[1]}")
X = {wt: c*K(*ij) for wt,(c,ij) in roots.items()}
br = lambda A,B: A*B-B*A
def coef(M, N):                     # scalar a with M = a N (or None)
    nz = [(m,n) for m,n in zip(M,N) if n!=0]
    a = nz[0][0]/nz[0][1]
    return a if M == a*N else None
# Chevalley checks
for a in [(1,0),(0,1),(1,1),(1,-1)]:
    na = (-a[0],-a[1]); H = br(X[a],X[na])
    print(f"alpha={a}: alpha(H_alpha) = {coef(br(H,X[a]),X[a])}")
for a,b in [((1,0),(0,1)), ((1,-1),(0,1)), ((0,1),(1,-1)), ((1,-1),(1,1))]:
    s = (a[0]+b[0],a[1]+b[1]); M = br(X[a],X[b])
    print(f"[X{a},X{b}] =", (f"{coef(M,X[s])} * X{s}" if s in X else ("0" if M==sp.zeros(5,5) else M)))
# Euclidean Cartan involution theta_E(X) = -X^T versus Chevalley theta(X_alpha) = -X_{-alpha}
t1, t2 = sp.symbols('t1 t2', positive=True)
for a in [(1,0),(0,1),(1,1),(1,-1)]:
    ca = coef(-X[a].T, X[(-a[0],-a[1])]); print(f"theta_E(X_{a}) = {ca} * X_-{a}")
print("need t^(2 alpha)=|c_alpha|:  t1^2=2 (e1), t2^2=2 (e2), t1^2 t2^2=4 (e1+e2), t1^2/t2^2=1 (e1-e2)  ->  t0=(sqrt2,sqrt2)")
print("delta_B(t0) = t1^3 t2 =", sp.sqrt(2)**3*sp.sqrt(2), "   delta_Q1(t0) = t1^3 =", sp.sqrt(2)**3)
