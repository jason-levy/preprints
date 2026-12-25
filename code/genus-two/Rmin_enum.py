# Direct check of the 2-adic K-average factor for the minimal orbit: R_min = E_w[ 2^{3 m(w)/2} ], w uniform primitive isotropic in L_ch,
# m(w) = min valuation of { w^T Y' w : Y' in Sym(Z_2), Y'22 = -2(Y'04+Y'13) } (w in E-coords), i.e. {u: u op(w,w) in V(Z_2)^dual} = 2^{-m} Z_2.
import itertools, numpy as np
from fractions import Fraction as F
def v2(x):
    if x == 0: return 99
    x = F(x); n, d = x.numerator, x.denominator; k = 0
    while n % 2 == 0: n //= 2; k += 1
    while d % 2 == 0: d //= 2; k -= 1
    return k
N = 8                                                    # work mod 2^3
tot = F(0); cnt = 0; hist = {}
for wf in itertools.product(range(N), repeat=5):
    if all(x % 2 == 0 for x in wf): continue             # primitive
    if (wf[0]*wf[4] + wf[1]*wf[3] + wf[2]**2) % N: continue  # isotropic for Q = y0y4+y1y3+y2^2 (mod 8)
    w = [F(wf[0]), F(wf[1]), F(wf[2]), F(wf[3],2), F(wf[4],2)]
    gens = [w[i]**2 for i in (0,1,3,4)] + [2*w[i]*w[j] for i in range(5) for j in range(i+1,5) if (i,j) not in ((0,4),(1,3))]
    gens += [2*w[0]*w[4] - 2*w[2]**2, 2*w[1]*w[3] - 2*w[2]**2]
    m = min(v2(g) for g in gens); m = min(m, 3)          # values are only known mod 2^3 * (bounded denominators)
    hist[m] = hist.get(m, 0) + 1; cnt += 1
print("histogram of m(w):", dict(sorted(hist.items())), " total", cnt)
R = sum(c * 2**(1.5*m) for m, c in hist.items()) / cnt
print(f"R_min = E[2^(3m/2)] = {R:.6f}   (cell argument: 3/10 = 0.3)")
