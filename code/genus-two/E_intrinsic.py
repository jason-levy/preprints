# Intrinsic form of the D_1 density (Prop. Eclosed / Thm. log1):  for every real type,
#   E(T) = |J2|/(16 pi^3) int_{P(T)} (1/2 log|disc p| - 2 log 2) |Res(p,f)|^{-1/2} dsig  -  pi * D2hat(T; -eps)
# (proved for all real types in Paper I, Prop. 11.4, via the pencil identity on Y = (v^perp cap (xv)^perp)/<v>; this script checks it numerically).
# Measure exactly as in D2closed.py / E_closed.py: ordered real pairs (x2 off-diagonal) and complex pairs with weight 4 Im s.
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
NG = 160
gx, gw = leggauss(NG); PHI = (gx + 1)*np.pi/4; WPHI = gw*np.pi/4
def nodes(lam, t, j):
    r = len(t); idx = {x: int(np.argmin(np.abs(lam - x))) for x in t}
    def g(s, excl): return np.prod([np.abs(s - l) for k, l in enumerate(lam) if k not in excl], axis=0)
    if j == 0:   s = t[0] - np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {idx[t[0]]}))
    elif j == r: s = t[-1] + np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {idx[t[-1]]}))
    else:        a, b = t[j - 1], t[j]; s = a + (b - a)*np.sin(PHI)**2; w = WPHI*2/np.sqrt(g(s, {idx[a], idx[b]}))
    return s, w
def allowed(eps, r):
    sg = [(-1)**(r - 1 - i) for i in range(r)]
    return [(a, b) for a in range(r + 1) for b in range(a, r + 1) if all(eps[i]*sg[i]*(-1 if a <= i < b else 1) > 0 for i in range(r))]
def is_alt(eps, r): return all(e*(-1)**(r - 1 - i) > 0 for i, e in enumerate(eps))
def sheet(lam, eps):
    """returns (measure total M0, log-weighted total M1) with M0 -> D2hat = |J2|/(32 pi^3) M0, weight log|s1-s2|"""
    lam = np.asarray(lam); t = np.sort(lam[np.abs(lam.imag) < 1e-9].real); r = len(t); M0 = M1 = 0.
    for a, b in allowed(eps, r):
        sa, wa = nodes(lam, t, a); sb, wb = nodes(lam, t, b)
        d = np.abs(sa[:, None] - sb[None, :]); W = wa[:, None]*wb[None, :]*d*(1 if a == b else 2)
        M0 += W.sum(); M1 += np.sum(W[d > 0]*np.log(d[d > 0]))
    if is_alt(eps, r):
        x, wx = leggauss(2*NG); th1 = x*np.pi/2*0.999; w1 = wx*np.pi/2*0.999; th2 = (x + 1)*np.pi/4*0.999; w2 = wx*np.pi/4*0.999
        X = np.tan(th1)[:, None]; Y = np.tan(th2)[None, :]; J = (1/np.cos(th1)**2)[:, None]*(1/np.cos(th2)**2)[None, :]
        F = np.prod([np.abs(X + 1j*Y - l) for l in lam], axis=0); W = 4*w1[:, None]*w2[None, :]*J*2*Y/F
        M0 += W.sum(); M1 += np.sum(W*np.log(2*Y*np.ones_like(X)))
    return M0, M1
def E_intrinsic(lam, eps):
    lam = np.asarray(lam, complex); r = int(np.sum(np.abs(lam.imag) < 1e-9)); J2 = 2**((r + 3)//2); c = J2/(32*np.pi**3)
    M0, M1 = sheet(lam, eps); N0, _ = sheet(lam, [-e for e in eps])
    D2, D2m = c*M0, c*N0
    return dict(D2=D2, D2neg=D2m, E=c*M1 - 2*np.log(2)*D2 - np.pi*D2m)
def identity_check():
    """G_+ rho_{+-} = -w: the polynomial identity that reduces Lambda/2 to log|s1-s2| - 2 log 2 (totally real T)."""
    import sympy as sp
    t1, t2, t3, t4, t5, s1, s2 = sp.symbols('t1 t2 t3 t4 t5 s1 s2'); P, N = (t1, t2, t3), (t4, t5)
    gp = lambda x: sp.prod([x - u for u in P]); gm = lambda x: sp.prod([x - u for u in N]); pt = lambda x: (x - s1)*(x - s2)
    a = {u: pt(u)/sp.prod([u - o for o in P + N if o != u]) for u in P + N}
    sig = [sum(u**k*a[u] for u in P) for k in range(3)]
    w = sp.cancel((gp(s1)*gm(s2) - gp(s2)*gm(s1))/(s1 - s2))
    Gp = sp.together(sig[0]*sig[2] - sig[1]**2)
    return sp.factor(sp.cancel(Gp*gp(t4)*gp(t5)/w))
if __name__ == "__main__":
    sys.path.insert(0, '.')
    print("identity G_+ * rho_{+-} / w =", identity_check())
    import subreg as sr, D1_invariance as D1, E_closed as EC
    from subreg_complex import make_T as make_Tc
    t5 = np.array([-2.1, -0.9, 0.3, 1.0, 1.7]); t5 -= t5.mean()
    for eps in ([1, -1, 1, -1, 1], [1, 1, -1, 1, -1]):              # totally real: agreement with the frame-based closed form
        num, den, _ = EC.E_closed(t5, eps); c = 16/(32*np.pi**3); Ef = c*num - np.pi*c*EC.D2_measure(t5, [-e for e in eps])
        print(f"r5 {eps}: intrinsic E = {E_intrinsic(t5, eps)['E']:+.7f}   frame-based E = {Ef:+.7f}", flush=True)
    cases = [("r3 -++", make_Tc([-1.3, 0.2, 1.4], [-1, 1, 1], [(0.1, 1.2, -0.2)], 0), [-1, 1, 1]),
             ("r3 +-+ alt", make_Tc([-1.3, 0.2, 1.4], [1, -1, 1], [(0.1, 1.2, -0.2)], 0), [1, -1, 1]),
             ("r1 + alt", make_Tc([0.4], [1], [(0.1, 1.1, -0.3), (-0.6, 1.3, 0.0)], 0), [1])]
    for name, T, eps in cases:
        lam = np.linalg.eigvals(T); res = E_intrinsic(lam, eps)
        d = D1.densities(T, NP=720000, NT=2048)
        print(f"{name:10s} intrinsic: D2={res['D2']:.5f} E={res['E']:+.5f} D2(-eps)={res['D2neg']:.5f}  |  direct: D2={d['D2']:.5f}"
              f" E={2*d['Il']+d['IC']-d['P']:+.5f} Pneg/pi={d['Pneg']/np.pi:.5f}", flush=True)
