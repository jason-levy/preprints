# Image of SO(M_2) in GL5(Z/4), M = (Z_2^5, B antidiagonal).  vol_omega(SO(M_2)) = |image mod 4| / 2^20,
# omega normalized by so(B)(Z_2) (Gamma(4) = exp(4 so(B)(Z_2)) has volume 2^-20).
import numpy as np, itertools
S = np.fliplr(np.eye(5, dtype=np.int64))
B = lambda u, v: int(u @ S @ v)
MOD = 4
def inv_odd(a, m=MOD):  # inverse of odd a mod m
    return pow(int(a) % m, -1, m)
def refl(u):            # s_u(w) = w - 2B(w,u)/B(u,u) u ; requires v2(B(u,u)) <= 1
    q = B(u, u)
    assert q % 4 != 0
    if q % 2:  c = (2 * inv_odd(q)) % MOD            # 2/q
    else:      c = inv_odd(q // 2)                   # 2/q = 1/(q/2)
    R = np.eye(5, dtype=np.int64) - c * np.outer(u, u @ S)
    return R % MOD
gens = []
vecs = [np.array(v) for v in itertools.product(range(-1, 2), repeat=5) if any(v)]
for u in vecs:
    if B(u, u) % 4 != 0:
        gens.append(refl(u))
print("reflection generators:", len(gens))
# encode matrices mod 4 as int (2 bits per entry)
W = (4 ** np.arange(25)).astype(np.int64)
enc = lambda A: int((A.reshape(-1) % MOD) @ W)
def dec(c):
    return np.array([(c >> (2 * i)) & 3 for i in range(25)], dtype=np.int64).reshape(5, 5)
G = np.stack(gens)
seen = {enc(np.eye(5, dtype=np.int64))}
frontier = np.eye(5, dtype=np.int64)[None]
while len(frontier):
    new = []
    for g in G:
        P = np.einsum('nij,jk->nik', frontier, g) % MOD
        codes = P.reshape(len(P), -1) @ W
        for c, Mx in zip(codes.tolist(), P):
            if c not in seen:
                seen.add(c); new.append(Mx)
    frontier = np.array(new) if new else np.zeros((0, 5, 5), dtype=np.int64)
    print("group size so far:", len(seen), flush=True)
O = len(seen)
# det mod 4 splits O(M) into SO and the det=-1 coset
dets = {}
for c in seen:
    d = int(round(np.linalg.det(dec(c)))) % 4
    dets[d] = dets.get(d, 0) + 1
print("|O(M) mod 4| =", O, " det distribution:", dets)
so = dets.get(1, 0)
from fractions import Fraction as F
print("|SO(M) mod 4| =", so, "  lambda_2 =", F(so, 2**20), "=", F(so, 2**20) * 1024, "/1024")
print("writeup value 45/1024; value needed for match 45/512 = 90/1024; hyperspecial would give 720/1024 /4 =", F(720,1024)/4)
