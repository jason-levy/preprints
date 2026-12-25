# Minimal-orbit Fourier transform on regular T (split case): 
#   hat mu_min(T) ~ sum over intervals I_j of cos(pi*sigma_j/4) * int_{I_j} dx/sqrt|f_T(x)|,
# sigma_j = signature of w -> B(w,(T-x)w) for x in I_j = sum_i eps_i sgn(t_i - x).
from itertools import combinations
import math
def table(nreal, npos):
    rows = []
    for neg in combinations(range(nreal), nreal-npos):
        eps = [(-1 if i in neg else 1) for i in range(nreal)]
        sig = [sum(eps[j:]) - sum(eps[:j]) for j in range(nreal+1)]   # interval j: t_j < x < t_{j+1}
        coef = [round(math.sqrt(2)*math.cos(math.pi*s/4)) for s in sig]
        fsign = ['+' if (nreal-j)%2==0 else '-' for j in range(nreal+1)]  # sign of prod (x - t_i) on I_j
        rows.append((''.join('+' if e>0 else '-' for e in eps), sig, coef, fsign))
    return rows
print("n=3, signature (2,1), 3 real eigenvalues")
for r in table(3,2): print("  eps", r[0], " sigma", r[1], " coef(sqrt2*cos)", r[2], " sign f", r[3])
print("n=5, signature (3,2), 5 real eigenvalues")
for r in table(5,3): print("  eps", r[0], " sigma", r[1], " coef", r[2], " sign f", r[3])
print("n=5, 3 real eigenvalues (complex pair carries (1,1)); real part signature (2,1)")
for r in table(3,2): print("  eps", r[0], " sigma", r[1], " coef", r[2], " sign f", r[3])
print("n=5, 1 real eigenvalue; real part signature (1,0)")
for r in table(1,1): print("  eps", r[0], " sigma", r[1], " coef", r[2], " sign f", r[3])
