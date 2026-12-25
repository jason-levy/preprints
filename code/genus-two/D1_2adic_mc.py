# Check of the 2-adic cell structure for the Tate coordinates of D_1 (Prop. D1const).  Random elements of K_2 = Stab(L_ch) are
# products of Chevalley root elements x_alpha(c) (exact integers in the basis f = (E0,E1,E2,E3/2,E4/2), mod 2^R).  For the
# frame a_j = k f_j we compute, from the 14 rows (as in RL_flags.py, scaled by 4):  U = Q(A0), W = Pol(A1,A0), Z = Q(A1),
# W2 = Pol(A2,A0);  d1 = minval U, d2 = minval 2x2 minors(U,W), d3 = minval 3x3 minors(U,W,Z) [Psi], d3' = ... (U,W,W2) [Z311].
# Cell prediction (a,b) with prob 1,2,4,8 /15:  (d2,d1,d3_Psi,d3_311) = (1,0,1,2), (0,0,-2,1), (-2,-2,-2,-2), (-3,-2,-5,-3).
import numpy as np, itertools
from fractions import Fraction as Fr
R = 18; MOD = 1 << R
S5 = [[1 if i + j == 4 else 0 for j in range(5)] for i in range(5)]
def op(i, j):                           # op(E_i,E_j) = E_i (S5 E_j)^T as a matrix of Fractions
    M = [[Fr(0)]*5 for _ in range(5)]
    for c in range(5): M[i][c] += S5[j][c]
    return M
def lin(*terms):
    M = [[Fr(0)]*5 for _ in range(5)]
    for c, A in terms:
        for i in range(5):
            for j in range(5): M[i][j] += c*A[i][j]
    return M
K = lambda i, j: lin((1, op(i, j)), (-1, op(j, i)))
gens = [lin((2, K(0, 2))), lin((2, K(1, 2))), lin((2, K(0, 1))), K(0, 3), K(2, 4), K(2, 3), lin((Fr(1, 2), K(3, 4))), K(1, 4)]
D = [Fr(1)]*3 + [Fr(1, 2)]*2
mul = lambda A, B: [[sum(A[i][k]*B[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
mats = []
for X in gens:
    Xf = [[X[i][j]*D[j]/D[i] for j in range(5)] for i in range(5)]           # D^-1 X D
    X2 = mul(Xf, Xf); assert all(v == 0 for row in mul(X2, Xf) for v in row)
    for c in (1, -1):
        E = [[(1 if i == j else 0) + c*Xf[i][j] + c*c*X2[i][j]/2 for j in range(5)] for i in range(5)]
        assert all(v.denominator == 1 for row in E for v in row)
        mats.append(np.array([[int(v) % MOD for v in row] for row in E], dtype=np.int64))
rng = np.random.default_rng(7); N = 30000; Lsteps = 90
k = np.broadcast_to(np.eye(5, dtype=np.int64), (N, 5, 5)).copy()
for _ in range(Lsteps):
    G = np.stack(mats)[rng.integers(0, len(mats), N)]
    k = np.einsum('nij,njk->nik', k, G) % MOD
def Avec(y): return np.column_stack([2*y[:, 0], 2*y[:, 1], 2*y[:, 2], y[:, 3], y[:, 4]])
A0, A1, A2 = Avec(k[:, :, 0]), Avec(k[:, :, 1]), Avec(k[:, :, 2])
def Q(A):
    out = [A[:, i]*A[:, i] for i in (0, 1, 3, 4)]
    out += [2*A[:, i]*A[:, j] for i, j in itertools.combinations(range(5), 2) if (i, j) not in ((0, 4), (1, 3))]
    out += [2*A[:, i]*A[:, j] - 2*A[:, 2]**2 for i, j in ((0, 4), (1, 3))]
    return np.stack(out, 1) % MOD
def Pol(B, A):
    out = [2*B[:, i]*A[:, i] for i in (0, 1, 3, 4)]
    out += [2*(B[:, i]*A[:, j] + B[:, j]*A[:, i]) for i, j in itertools.combinations(range(5), 2) if (i, j) not in ((0, 4), (1, 3))]
    out += [2*(B[:, i]*A[:, j] + B[:, j]*A[:, i]) - 4*B[:, 2]*A[:, 2] for i, j in ((0, 4), (1, 3))]
    return np.stack(out, 1) % MOD
def v2(x):
    x = x % MOD; out = np.full(x.shape, R)
    nz = x != 0; xx = x[nz]; out[nz] = np.log2(xx & -xx).astype(int); return out
U, W, Z, W2 = Q(A0), Pol(A1, A0), Q(A1), Pol(A2, A0)
d1 = v2(U).min(1)
d2 = np.full(N, R)
for i, j in itertools.combinations(range(14), 2): d2 = np.minimum(d2, v2(U[:, i]*W[:, j] - U[:, j]*W[:, i]))
def det3(X, Y, Zz, i, j, l):
    return (X[:, i]*(Y[:, j]*Zz[:, l] - Y[:, l]*Zz[:, j]) - X[:, j]*(Y[:, i]*Zz[:, l] - Y[:, l]*Zz[:, i])
            + X[:, l]*(Y[:, i]*Zz[:, j] - Y[:, j]*Zz[:, i])) % MOD
d3p, d3s = np.full(N, R), np.full(N, R)
for i, j, l in itertools.combinations(range(14), 3):
    d3p = np.minimum(d3p, v2(det3(U, W, Z, i, j, l))); d3s = np.minimum(d3s, v2(det3(U, W, W2, i, j, l)))
obs = np.column_stack([d2 - 4, d1 - 2, d3p - 6, d3s - 6])
pred = {(1, 0, 1, 2): 1, (0, 0, -2, 1): 2, (-2, -2, -2, -2): 4, (-3, -2, -5, -3): 8}
keys, counts = np.unique(obs, axis=0, return_counts=True)
print("observed joint (d2, d1, d3_Psi, d3_311): frequency x15   [predicted x15]")
for kk, c in zip(map(tuple, keys), counts):
    print(f"   {kk}: {15*c/N:6.3f}   [{pred.get(tuple(int(x) for x in kk), 'NOT PREDICTED')}]")
# e_2 at s0 and log-derivatives from the sample
m311 = obs[:, 0] - obs[:, 3]; mPsi = obs[:, 0] - obs[:, 2]; mPh1 = obs[:, 1] - obs[:, 0]
vL, v1 = 2.0**obs[:, 0], 2.0**obs[:, 1]
for name, v, m in (("311", vL, m311), ("Psi", vL, mPsi), ("Phi1", v1*2.0**(-mPh1), mPh1)):
    e0 = np.mean(v); der = np.mean(-m*v)/e0
    print(f"   {name:4s}: e2(s0) = {e0:.4f} (2/5)   e2'/e2 / log2 = {der:+.4f}")
