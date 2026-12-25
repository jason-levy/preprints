# Gaussian test of the archimedean regular-orbit constant.  Phi(T)=exp(-pi|T|_F^2) is self-dual on V(R) for psi(tr TT').
# Tate side: Z_inf = 2 zeta_inf(-1) zeta_inf(-3).  Writeup: mu_reg = -(4pi^3/3)|J[2](R)| 1_alt = (1/2) zeta(-1)zeta(-3)|J[2]|1_alt.
# Hence E_inf := E_Gauss[|J[2](R)| 1_alt] must be 4 if the writeup is right, 1 if kappa_inf = 2.
import numpy as np, sys
from collections import Counter
S = np.fliplr(np.eye(5))
def sample(N, rng):
    A = rng.normal(scale=np.sqrt(1/(2*np.pi)), size=(N,5,5))
    Y = (A + A.transpose(0,2,1))/2                                    # diag var 1/2pi, offdiag var 1/4pi
    tr = np.einsum('ij,nji->n', S, Y)
    Y = Y - (tr/5)[:,None,None]*S                                      # orthogonal projection onto tr(SY)=0
    return S @ Y                                                        # T = S Y
def types(T):
    w, v = np.linalg.eig(T)
    out = []
    for n in range(len(T)):
        re = np.abs(w[n].imag) < 1e-9*(1+np.abs(w[n]).max())
        idx = np.where(re)[0]; idx = idx[np.argsort(w[n][idx].real)]
        eps = tuple(int(np.sign(v[n][:,i].real @ S @ v[n][:,i].real)) for i in idx)
        out.append(eps)
    return out
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cnt = Counter(); N = 0
for _ in range(20):
    T = sample(50000, rng); N += len(T); cnt.update(types(T))
alt = {(1,): 4, (1,-1,1): 8, (1,-1,1,-1,1): 16}
vals = np.array([alt.get(k, 0) for k in cnt for _ in range(cnt[k])])
E = vals.mean(); se = vals.std()/np.sqrt(N)
print(f"N={N}  E_inf = E[|J[2](R)| 1_alt] = {E:.4f} +- {se:.4f}   (writeup needs 4, product formula needs 1)")
for k in sorted(cnt, key=lambda k: (len(k), k)): print(f"   r={len(k)} eps={''.join('+' if e>0 else '-' for e in k):6s} P={cnt[k]/N:.4f}")
