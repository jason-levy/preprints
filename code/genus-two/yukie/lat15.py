# Exact enumeration of the 15 lattices k V(Z_2)^dual, k in K_ch,2 = Stab(L_ch), as Z-lattices in Y-coordinates
# (T = S Y, Y symmetric, Y22 = -2(Y04+Y13); 14 coordinates Y_ij, i<=j, (i,j) != (2,2)).  K acts by Y -> h Y h^T, h = g^{-T}.
import cypari2, pickle
from fractions import Fraction as Fr
pari = cypari2.Pari(); pari.allocatemem(4*10**8)
IDX = [(i, j) for i in range(5) for j in range(i, 5) if (i, j) != (2, 2)]
def Y_of(v):
    Y = [[Fr(0)]*5 for _ in range(5)]
    for c, (i, j) in zip(v, IDX): Y[i][j] = Y[j][i] = Fr(c)
    Y[2][2] = -2*(Y[0][4] + Y[1][3]); return Y
def v_of(Y):
    assert Y[2][2] == -2*(Y[0][4] + Y[1][3]); return [Y[i][j] for (i, j) in IDX]
S = [[1 if i + j == 4 else 0 for j in range(5)] for i in range(5)]
def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def tr(A): return sum(A[i][i] for i in range(len(A)))
basis = [Y_of([1 if k == m else 0 for k in range(14)]) for m in range(14)]
G = [[tr(mul(mul(S, basis[a]), mul(S, basis[b]))) for b in range(14)] for a in range(14)]
Gp = pari.matrix(14, 14, [int(G[a][b]) for a in range(14) for b in range(14)])
Ginv = Gp**-1
print("[V^dual:V] = |det G| =", pari.matdet(Gp))
def op(i, j):
    M = [[Fr(0)]*5 for _ in range(5)]
    for c in range(5): M[i][c] += S[j][c]
    return M
def lin(*terms):
    M = [[Fr(0)]*5 for _ in range(5)]
    for c, A in terms:
        for i in range(5):
            for j in range(5): M[i][j] += c*A[i][j]
    return M
K_ = lambda i, j: lin((1, op(i, j)), (-1, op(j, i)))
gens = [lin((2, K_(0, 2))), lin((2, K_(1, 2))), lin((2, K_(0, 1))), K_(0, 3), K_(2, 4), K_(2, 3), lin((Fr(1, 2), K_(3, 4))), K_(1, 4)]
I5 = [[Fr(int(i == j)) for j in range(5)] for i in range(5)]
gmats = []
for X in gens:
    X2 = mul(X, X)
    for c in (1, -1):
        g = [[I5[i][j] + c*X[i][j] + Fr(c*c, 2)*X2[i][j] for j in range(5)] for i in range(5)]
        assert mul(mul(T(g), S), g) == [[Fr(x) for x in r] for r in S]
        gmats.append(g)
def inv5(g):
    M = pari.matrix(5, 5, [pari(str(g[i][j])) for i in range(5) for j in range(5)])**-1
    return [[Fr(str(M[i, j])) for j in range(5)] for i in range(5)]
hmats = [T(inv5(g)) for g in gmats]
def act(h, v): return v_of(mul(mul(h, Y_of(v)), T(h)))
def canon(cols):
    den = 1
    for c in cols:
        for x in c: den = den*x.denominator//int(pari.gcd(den, x.denominator))
    M = pari.matrix(14, len(cols), [int(cols[b][a]*den) for a in range(14) for b in range(len(cols))])
    H = pari.mathnf(M)
    return (den, tuple(int(H[a, b]) for a in range(14) for b in range(14)))
def cols_from_key(key):
    den, flat = key
    return [[Fr(flat[a*14 + b], den) for a in range(14)] for b in range(14)]
L0 = [[Fr(str(Ginv[a, b])) for a in range(14)] for b in range(14)]
k0 = canon(L0); lat = {k0: cols_from_key(k0)}; frontier = [k0]
while frontier:
    new = []
    for key in frontier:
        cols = lat[key]
        for h in hmats:
            k2 = canon([act(h, c) for c in cols])
            if k2 not in lat: lat[k2] = cols_from_key(k2); new.append(k2)
    frontier = new
    print("lattices so far:", len(lat), flush=True)
pickle.dump(list(lat.keys()), open('lat15.pkl', 'wb'))
print("IDX =", IDX)
