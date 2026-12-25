# Gaussian test of the archimedean constants of Prop 9.1 (minimal) and Thm 9.2 (subregular), in the writeup's K_E normalization.
# Exact Tate sides for Phi = exp(-pi|T|_F^2) (self-dual):  E[mu_min] = zeta_inf(3/2);  E[mu_sub] = 2^{-1/2} zeta_inf(-1) zeta_inf(-1/2).
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
S = np.fliplr(np.eye(5)); n = 48
ch = np.cos((2*np.arange(1,n+1)-1)*np.pi/(2*n))          # Chebyshev-Gauss nodes
gl_x, gl_w = leggauss(n); phi = (gl_x+1)*np.pi/4; wphi = gl_w*np.pi/4
def g_abs(x, lam, excl):                                   # prod_{k not in excl} |x - lam_k|
    out = np.ones_like(x)
    for k, l in enumerate(lam):
        if k not in excl: out *= np.abs(x - l)
    return out
from scipy.integrate import quad
def periods(lam, ridx):                                    # adaptive, with breakpoints at real parts of complex roots
    t = [lam[i].real for i in ridx]; A = []; cre = [l.real for k, l in enumerate(lam) if k not in ridx]
    c = np.real(np.poly(lam)); f = lambda x: abs(np.polyval(c, x))**-0.5
    for j in range(len(t)+1):
        if j == 0:
            br = sorted(np.sqrt(t[0]-x) for x in cre if x < t[0])
            A.append(sum(quad(lambda w: 2*w*f(t[0]-w*w), a, b, limit=200)[0] for a, b in zip([0]+br, br+[np.inf])))
        elif j == len(t):
            br = sorted(np.sqrt(x-t[-1]) for x in cre if x > t[-1])
            A.append(sum(quad(lambda w: 2*w*f(t[-1]+w*w), a, b, limit=200)[0] for a, b in zip([0]+br, br+[np.inf])))
        else:
            a, b = t[j-1], t[j]; br = sorted(np.arcsin(np.sqrt((x-a)/(b-a))) for x in cre if a < x < b)
            h = lambda th: 2*(b-a)*np.sin(th)*np.cos(th)*f(a+(b-a)*np.sin(th)**2)
            A.append(sum(quad(h, u, v, limit=200)[0] for u, v in zip([0]+br, br+[np.pi/2])))
    return np.array(A)
def one(T):
    lam, v = np.linalg.eig(T)
    re = np.where(np.abs(lam.imag) < 1e-9*(1+np.abs(lam).max()))[0]
    ridx = list(re[np.argsort(lam[re].real)]); r = len(ridx)
    eps = [int(np.sign(v[:,i].real @ S @ v[:,i].real)) for i in ridx]
    A = periods(lam, ridx)
    sig = [sum(eps[j:]) - sum(eps[:j]) for j in range(r+1)]
    mu_min = sum(np.cos(np.pi*s/4)*a for s, a in zip(sig, A))/(2*np.pi**2)
    sgnfp = [(-1)**(r-1-i) for i in range(r)]              # sign f'(t_i): (-1)^{#real roots above}
    R = [j for j in range(r+1) if len({eps[i]*(1 if i >= j else -1)*sgnfp[i] for i in range(r)}) == 1]
    J2 = 2**((r+3)//2)
    mu_sub = 0.5*J2*sum(A[j] for j in R)
    alt = {1: [1], 3: [1,-1,1], 5: [1,-1,1,-1,1]}[r] == eps
    return mu_min, mu_sub, J2*alt
if __name__ == "__main__":
    seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(seed)
    acc = np.zeros(3); acc2 = np.zeros(3); out = open(f"gms_{seed}.txt", "w")
    for it in range(1, N+1):
        A = rng.normal(scale=np.sqrt(1/(2*np.pi)), size=(5,5)); Y = (A+A.T)/2
        Y -= np.trace(S@Y)/5*S; vals = np.array(one(S@Y)); acc += vals; acc2 += vals**2
        if it % 2000 == 0:
            m = acc/it; se = np.sqrt((acc2/it - m**2)/it)
            out.write(f"n={it} min={m[0]:.4f}+-{se[0]:.4f} sub={m[1]:.3f}+-{se[1]:.3f} reg={m[2]:.4f}+-{se[2]:.4f}\n"); out.flush()
