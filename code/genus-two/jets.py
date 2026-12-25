from fractions import Fraction as Fr
from itertools import combinations_with_replacement, combinations
from collections import Counter
import nilp
def slice_weights(lam):
    W = [m-1-2*i for m in lam for i in range(m)]
    p = Counter(a+b for a,b in combinations_with_replacement(W,2)); p[0] -= 1
    k = Counter(a+b for a,b in combinations(W,2))
    # normal slice p^Y: dim(p^Y in weight j) = dim p_j - dim k_{j-2}  for j <= 0  (ad Y : p_j -> k_{j-2} onto)
    return {j: p[j]-k[j-2] for j in range(-12, 1) if p[j]-k[j-2] > 0}
print("orbit, d_O, normal-slice weights {mu: mult}, and invariant-jet candidates with 0 <= a < 3/2 (a = d + mu/2 - j)")
for lam in nilp.partitions(5):
    d = nilp.data(lam)['d']; sw = slice_weights(lam)
    cands = []
    for j in (1, 2):
        for combo in combinations_with_replacement(sorted(sw), j):
            if any(combo.count(m) > sw[m] and j == 1 for m in combo): continue
            mu = sum(combo); a = d + Fr(mu, 2) - j
            if 0 <= a < Fr(3, 2): cands.append((j, combo, a))
    print(f"{str(lam):12s} d={str(d):4s} slice={sw}  candidates={cands}")
