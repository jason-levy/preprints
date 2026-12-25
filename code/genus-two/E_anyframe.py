# Per-flag identity  (1/2)Lambda_K = log|s1-s2| - 2 log 2  in an ARBITRARY maximal compact K (Prop. Eintr, general proof):
# random conjugates gTg^-1 (any real type) with K_c; points x = kE0 on supp delta(Q0) found by root finding on the n-circle;
# (s1,s2) recovered from x through the moment map  B(v_i,v_i) c_i^2 f'(t_i) = kappa p(t_i)  (c_i = eigen-coordinates of x).
import numpy as np, sys
sys.path.insert(0, '.')
import subreg as sr, D1_invariance as D1
from subreg_complex import make_T as make_Tc
S5 = np.fliplr(np.eye(5)); Pm, Dg = D1.Pm, D1.Dg
def check(T, N=400, seed=0):
    rng = np.random.default_rng(seed); M = Dg @ (Pm.T @ T @ Pm); M = (M + M.T)/2
    Mpp, Mpn, Mnp, Mnn = M[:3, :3], M[:3, 3:], M[3:, :3], M[3:, 3:]
    lam, V = np.linalg.eig(T); beta = np.array([V[:, i] @ S5 @ V[:, i] for i in range(5)])
    fp = np.array([np.prod([lam[i] - lam[j] for j in range(5) if j != i]) for i in range(5)])
    q = lambda p, th: 0.5*(p @ Mpp @ p + 2*np.array([np.cos(th), np.sin(th)]) @ (Mnp @ p)
                           + np.array([np.cos(th), np.sin(th)]) @ Mnn @ np.array([np.cos(th), np.sin(th)]))
    errs, kerr, cnt = [], [], 0
    while cnt < N:
        p = rng.normal(size=3); p /= np.linalg.norm(p); ths = np.linspace(0, 2*np.pi, 241); qs = np.array([q(p, t) for t in ths])
        for i in np.where(np.sign(qs[:-1]) != np.sign(qs[1:]))[0]:
            a, b = ths[i], ths[i + 1]
            for _ in range(60):
                m = (a + b)/2
                if np.sign(q(p, m)) == np.sign(q(p, a)): a = m
                else: b = m
            th = (a + b)/2; n = np.array([np.cos(th), np.sin(th)]); Jn = np.array([-n[1], n[0]])
            mp = Mpp @ p + Mpn @ n; mn = Mnp @ p + Mnn @ n
            e0 = np.array([1., 0, 0]) if abs(p[0]) < 0.9 else np.array([0., 1, 0])
            u = np.cross(p, e0); u /= np.linalg.norm(u); v = np.cross(p, u)
            A, B, C = u @ mp, v @ mp, Jn @ mn; R = np.hypot(A, B)
            if R <= abs(C): continue                                   # Q2 < 0: no isotropic y with Q1 = 0
            d = np.arccos(-C/R); ph = np.arctan2(B, A); QC = []
            for s in (1, -1):
                pp = np.cos(ph + s*d)*u + np.sin(ph + s*d)*v
                QC.append(0.5*(pp @ Mpp @ pp + 2*pp @ Mpn @ Jn + Jn @ Mnn @ Jn))
            Q2 = (R**2 - C**2)/2
            half = -2*np.log(2) - np.log(Q2) + 0.5*np.log(abs(QC[0]*QC[1])) + 2*np.log(R)
            xE = Pm @ np.concatenate([p, n])/np.sqrt(2); c = np.linalg.solve(V, xE.astype(complex))
            vals = beta*c**2*fp
            coef = np.linalg.lstsq(np.stack([lam**2, lam, np.ones(5)], 1), vals, rcond=None)[0]
            kap = coef[0]; s1s2sum, s1s2prod = -coef[1]/kap, coef[2]/kap
            intr = 0.5*np.log(abs(s1s2sum**2 - 4*s1s2prod)) - 2*np.log(2)
            errs.append(abs(half - intr)); kerr.append(abs(kap - Q2)/abs(Q2)); cnt += 1
    return np.max(errs), np.median(errs), np.max(kerr)
t5 = np.array([-2.1, -0.9, 0.3, 1.0, 1.7]); t5 -= t5.mean()
cases = [("r5 ++-+- seed 0", sr.make_T(t5, [1, 1, -1, 1, -1], 0)), ("r5 +-+-+ seed 5", sr.make_T(t5, [1, -1, 1, -1, 1], 5)),
         ("r3 -++", make_Tc([-1.3, 0.2, 1.4], [-1, 1, 1], [(0.1, 1.2, -0.2)], 2)),
         ("r3 +-+", make_Tc([-1.3, 0.2, 1.4], [1, -1, 1], [(0.1, 1.2, -0.2)], 4)),
         ("r1 +", make_Tc([0.4], [1], [(0.1, 1.1, -0.3), (-0.6, 1.3, 0.0)], 1))]
for name, T in cases:
    mx, md, ke = check(T)
    print(f"{name:16s}: max |Lam_K/2 - (log|s1-s2| - 2log2)| = {mx:.1e} (median {md:.1e});  max |kappa/Q2 - 1| = {ke:.1e}")
