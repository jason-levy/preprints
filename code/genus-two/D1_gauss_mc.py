# End-to-end Gaussian test of Thm. log1 using ONLY the intrinsic moment-map densities, all real types:
#   E_Gauss[ D2hat ] = 2^{-1/2} (control, Thm. log2);   E_Gauss[ D2hat^log - pi D2hat(-eps) ] = -(gamma + log 4 pi)/(2 sqrt 2),
# the latter being equivalent (via int Phi_G E = (5/2) 2^{-1/2}(gamma - log 4pi) - (3 gamma - 2 log 2pi) 2^{-1/2}) to the Gaussian value
# of the Y^12 log Y coefficient.  D2hat^log(T) = |J2|/(32 pi^3) int_{P(T)} |Res|^{-1/2} log|disc p| dsig.
import numpy as np, sys, time
sys.path.insert(0, '.')
import E_intrinsic as EI
from numpy.polynomial.legendre import leggauss
EI.NG = 48; gx, gw = leggauss(EI.NG); EI.PHI = (gx + 1)*np.pi/4; EI.WPHI = gw*np.pi/4
S = np.fliplr(np.eye(5))
def sample(N, rng):
    A = rng.normal(scale=np.sqrt(1/(2*np.pi)), size=(N, 5, 5)); Y = (A + A.transpose(0, 2, 1))/2
    tr = np.einsum('ij,nji->n', S, Y); Y = Y - (tr/5)[:, None, None]*S; return S @ Y
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
vals = []; t0 = time.time()
while time.time() - t0 < 240:
    for T in sample(200, rng):
        w, v = np.linalg.eig(T); re = np.abs(w.imag) < 1e-9*(1 + np.abs(w).max())
        idx = np.where(re)[0]; idx = idx[np.argsort(w[idx].real)]
        eps = [int(np.sign(v[:, i].real @ S @ v[:, i].real)) for i in idx]
        r = len(idx); c = 2**((r + 3)//2)/(32*np.pi**3)
        M0, M1 = EI.sheet(w, eps); N0, _ = EI.sheet(w, [-e for e in eps])
        vals.append((c*M0, c*M1 - np.pi*c*N0))
v = np.array(vals); m = v.mean(0); se = v.std(0)/np.sqrt(len(v))
g = 0.5772156649015329
print(f"N={len(v)}:  E[D2hat] = {m[0]:.4f} +- {se[0]:.4f}   (exact {2**-0.5:.4f})")
print(f"        E[D2hat^log - pi D2hat(-eps)] = {m[1]:.4f} +- {se[1]:.4f}   (predicted {-(g + np.log(4*np.pi))/(2*np.sqrt(2)):.4f})")
