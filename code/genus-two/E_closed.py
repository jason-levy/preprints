# Closed form, for totally real T, of the G(R)-invariant archimedean density E = 2 I_l + I_C - P entering D_1 (Prop. Eclosed).
# Compute in the compact K' adapted to T (T symmetric for the Euclidean structure with B = diag(eps) in an eigenbasis).
# Moment map: on supp d(Q0)d(Q1) the isotropic line x has x_i^2 = kappa*eps_i*pt(t_i)/f'(t_i), pt monic quadratic, Q2 = kappa > 0;
# |Q_l| = 2 sqrt(Q2); on the kE1-circle R^2 - C^2 = 2 Q2.  Per line x (16 per pt) the circle contributes
#   E-weight / D2-weight = (1/2)*Lam,  Lam = -4 log 2 - 2 log kappa + log|QC+ QC-| + 4 log R,
# and lines with Q2 < 0 contribute -P only, giving -pi * D2hat(T; -eps).   So
#   E(T) = c * sum_nodes w <Lam/2>_sigma  -  pi * D2hat(T; -eps),   D2hat(T; eps) = c * sum_nodes w   (same measure as D2closed.py).
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
NG = 160
gx, gw = leggauss(NG); PHI = (gx + 1)*np.pi/4; WPHI = gw*np.pi/4
def interval_nodes(t, j):
    r = len(t)
    def g(s, excl): return np.prod([np.abs(s - l) for k, l in enumerate(t) if k not in excl], axis=0)
    if j == 0:   s = t[0] - np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {0}))
    elif j == r: s = t[-1] + np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {r - 1}))
    else:        a, b = t[j - 1], t[j]; s = a + (b - a)*np.sin(PHI)**2; w = WPHI*2/np.sqrt(g(s, {j - 1, j}))
    return s, w
def allowed(eps, r):
    sg = [(-1)**(r - 1 - i) for i in range(r)]
    return [(a, b) for a in range(r + 1) for b in range(a, r + 1)
            if all(eps[i]*sg[i]*(-1 if a <= i < b else 1) > 0 for i in range(r))]
def is_alt(eps, r): return all(e*(-1)**(r - 1 - i) > 0 for i, e in enumerate(eps))
def node_sets(t, eps):
    """yields (pt values at t_i [n_nodes x 5], weights) for real ordered pairs and complex pairs (D2closed measure)."""
    r = len(t)
    for a, b in allowed(eps, r):
        sa, wa = interval_nodes(t, a); sb, wb = interval_nodes(t, b)
        S1, S2 = np.meshgrid(sa, sb, indexing='ij'); W = (wa[:, None]*wb[None, :]*np.abs(sa[:, None] - sb[None, :])).ravel()
        W = W*(1 if a == b else 2)
        yield (t[None, :] - S1.ravel()[:, None])*(t[None, :] - S2.ravel()[:, None]), W
    if is_alt(eps, r):
        x, wx = leggauss(2*NG); th1 = x*np.pi/2*0.999; w1 = wx*np.pi/2*0.999; th2 = (x + 1)*np.pi/4*0.999; w2 = wx*np.pi/4*0.999
        X = np.tan(th1)[:, None]*np.ones_like(th2)[None, :]; Y = np.ones_like(th1)[:, None]*np.tan(th2)[None, :]
        J = (1/np.cos(th1)**2)[:, None]*(1/np.cos(th2)**2)[None, :]
        F = np.prod([np.abs(X + 1j*Y - l) for l in t], axis=0)
        W = 4*(w1[:, None]*w2[None, :]*J*2*Y/F).ravel()      # d(sig1)d(sig2) = 4 Im s d^2s for complex roots; real pairs are ordered (x2)
        yield (t[None, :] - X.ravel()[:, None])**2 + Y.ravel()[:, None]**2, W
SIGMAS = np.array([[1] + list(b) for b in np.ndindex(2, 2, 2, 2)])*2 - 1; SIGMAS[:, 0] = 1     # 16 lines
def D2_measure(t, eps):
    """sum of D2closed weights over the sign sheet eps (any signature); D2hat(T;eps) = |J2|/(32 pi^3) * this"""
    t = np.asarray(t, float); return sum(W.sum() for _, W in node_sets(t, list(eps)))
def E_closed(t, eps, checks=False):
    t = np.asarray(t, float); eps = np.asarray(eps); fp = np.array([np.prod([ti - tj for tj in t if tj != ti]) for ti in t])
    Pidx, Nidx = np.where(eps > 0)[0], np.where(eps < 0)[0]; Lp, Lm = t[Pidx], t[Nidx]
    den = num = 0.; worst = 0.
    for ptv, W in node_sets(t, eps):
        q = eps[None, :]*ptv/fp[None, :]; q = np.clip(q, 0, None); kap = 1/q.sum(1); xa = np.sqrt(kap[:, None]*q)
        den += W.sum(); acc = np.zeros(len(W))
        for sgm in SIGMAS:
            x = xa*sgm[None, :]; p = np.sqrt(2)*x[:, Pidx]; n = np.sqrt(2)*x[:, Nidx]
            mp = p*Lp[None, :]; Jn = np.column_stack([-n[:, 1], n[:, 0]])
            C = -np.einsum('ij,ij->i', Jn, Lm[None, :]*n)
            e = np.where(np.abs(p[:, :1]) < 0.9, np.array([[1., 0, 0]]), np.array([[0., 1, 0]]))
            u = np.cross(p, e); u /= np.linalg.norm(u, axis=1)[:, None]; v = np.cross(p, u)
            A = np.einsum('ij,ij->i', u, mp); B = np.einsum('ij,ij->i', v, mp); R = np.hypot(A, B)
            if checks: worst = max(worst, np.max(np.abs(R**2 - C**2 - 2*kap)/(1 + 2*kap)))
            d = np.arccos(np.clip(-C/R, -1, 1)); ph = np.arctan2(B, A); QC = []
            for sg2 in (1, -1):
                th = ph + sg2*d; pp = np.cos(th)[:, None]*u + np.sin(th)[:, None]*v
                QC.append(0.5*(np.einsum('ij,ij->i', pp, Lp[None, :]*pp) - np.einsum('ij,ij->i', Jn, Lm[None, :]*Jn)))
                if checks:
                    Ql = np.sqrt(2)*np.einsum('ij,ij->i', np.cross(p, pp), mp)
                    worst = max(worst, np.max(np.abs(np.abs(Ql) - 2*np.sqrt(kap))/(1 + np.sqrt(kap))))
            Lam = -4*np.log(2) - 2*np.log(kap) + np.log(np.maximum(np.abs(QC[0]*QC[1]), 1e-300)) + 4*np.log(R)
            acc += Lam/2
        good = np.isfinite(acc) & (W > 0); bad = int(np.sum(~good & (W > 0)))
        if bad: print(f'   [warning] {bad} nodes with non-finite Lam dropped')
        num += np.sum(W[good]*acc[good]/len(SIGMAS))
    return num, den, worst
if __name__ == "__main__":
    sys.path.insert(0, '.')
    import subreg as sr, D2hat, D1_invariance as D1
    t5 = np.array([-2.1, -0.9, 0.3, 1.0, 1.7]); t5 -= t5.mean()
    for eps in ([1, -1, 1, -1, 1], [1, 1, -1, 1, -1], [1, -1, 1, 1, -1], [-1, 1, 1, -1, 1]):
        T = sr.make_T(t5, eps, 0)
        num, den, worst = E_closed(t5, eps, checks=True); den_m = D2_measure(t5, [-e for e in eps])
        D2d = D2hat.D2hat(T); c = D2d/den                             # calibrate the D2closed constant from D2hat (measure-level check below)
        print(f"eps={eps}: identities max rel. err {worst:.1e};  D2hat={D2d:.5f}  den={den:.5f}  D2hat/den={c:.5f}  (|J2|/(32 pi^3)={16/(32*np.pi**3):.5f})")
        cst = 16/(32*np.pi**3)
        E_pos = cst*num; D2neg = cst*den_m if den_m else 0.0; E = E_pos - np.pi*D2neg
        d = D1.densities(T, NP=240000, NT=1536)
        print(f"     closed: E={E:+.5f}  (E_pos={E_pos:+.5f}, D2hat(-eps)={D2neg:.5f})   direct K-integral: E={2*d['Il']+d['IC']-d['P']:+.5f}"
              f"  D2={d['D2']:.5f}  Pneg/pi={d['Pneg']/np.pi:.5f}", flush=True)
