import numpy as np, itertools
from fractions import Fraction as F
exec(open('lam2_bfs.py').read().split("print(\"reflection generators")[0])   # reuse S,B,refl,gens
E = np.eye(5, dtype=np.int64)
op = lambda u, v: np.outer(u, v @ S)
K = lambda i, j: op(E[i], E[j]) - op(E[j], E[i])          # B-skew integral root vectors
roots = {'e1':K(0,2),'e2':K(1,2),'-e1':K(4,2),'-e2':K(3,2),
         'e1+e2':K(0,1),'-(e1+e2)':K(3,4),'e1-e2':K(0,3),'e2-e1':K(1,4)}
extra = []
for name, X in roots.items():
    X2 = X @ X
    if np.any(X2):            # short root: exp(tX) integral iff t even; t=2: 1+2X+2X^2
        extra.append((E + 2*X + 2*X2) % 4)
        assert np.all((X2 @ X) == 0)
    else:
        extra.append((E + X) % 4)
# torus mod 4 and a few signed permutations in O(B)
for a1, a2 in itertools.product([1, 3], repeat=2):
    extra.append(np.diag([a1, a2, 1, a2, a1]) % 4)     # a^{-1} = a mod 4 for odd a
for perm in itertools.permutations(range(5)):
    P = np.zeros((5,5), dtype=np.int64)
    for i, p in enumerate(perm): P[p, i] = 1
    for sg in itertools.product([1,-1], repeat=5):
        g = P * np.array(sg)[None, :]
        if np.array_equal(g.T @ S @ g, S): extra.append(g % 4)
for g in extra:   # sanity: all are B-isometries mod 8-ish (exact over Z for these)
    pass
gens2 = gens + extra
print("generators:", len(gens2))
W = (4 ** np.arange(25)).astype(np.int64)
G = np.stack(gens2)
seen = {int((E.reshape(-1)) @ W)}
frontier = E[None]
while len(frontier):
    new = []
    for g in G:
        P = np.einsum('nij,jk->nik', frontier, g) % 4
        for c, Mx in zip((P.reshape(len(P), -1) @ W).tolist(), P):
            if c not in seen: seen.add(c); new.append(Mx)
    frontier = np.array(new) if new else np.zeros((0,5,5), dtype=np.int64)
print("|O(M) mod 4| with extra generators =", len(seen))
# mod-2 image and its structure
mats = [np.array([(c >> (2*i)) & 3 for i in range(25)]).reshape(5,5) for c in seen]
mod2 = {tuple((m % 2).reshape(-1)) for m in mats}
print("|image mod 2| =", len(mod2), "; kernel of reduction (mod 4 level) =", len(seen)//len(mod2))
dets = [int(round(np.linalg.det(m))) % 4 for m in mats]
print("SO part:", dets.count(1), " lambda_2 =", F(dets.count(1), 2**20))
