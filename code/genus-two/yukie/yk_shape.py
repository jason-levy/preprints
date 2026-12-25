# Yukie's Thm 4.2 for O(2)-invariant Gaussian test functions of general SHAPE:
#   F_inf(x) = C exp(-pi (a t^2 + b |S0|^2)),  t = tr S_x = x0 + x2,  |S0|^2 = ((x0-x2)^2 + x1^2)/2,
# with the finite parts of yk_elem.pkl ('Phi311', 'hatPhi311', 'Phi221', 'hatPhi221'; vol factored out).
# FT under [x,y] = x0y2 - x1y1/2 + x2y0 (Lebesgue at inf):  (C,a,b) -> (C (a b^2)^{-1/2}, 1/(4a), 1/b).
import pickle, numpy as np, mpmath as mp, sympy as sp
from scipy.special import erfc, gammaincc, gamma as Gm
from numpy.polynomial.legendre import leggauss
import yk_Tplus as TP
T = pickle.load(open('yk_tables.pkl', 'rb')); E = pickle.load(open('yk_elem.pkl', 'rb'))
HAT = {'Phi311': 'hatPhi311', 'hatPhi311': 'Phi311', 'Phi221': 'hatPhi221', 'hatPhi221': 'Phi221'}
V2 = mp.pi/6
def dual(C, a, b): return C/np.sqrt(a*b*b), 1/(4*a), 1/b
def F_of(fin, C, a, b, s, xs, ys, EXP=45.0):
    K, D, W = T[fin]['K'], T[fin]['D'], T[fin]['W']; sc = 2**K; mod = 2**D
    lam_min = min(2*a, b/2)       # Q(S) >= lam_min |S|^2  (|S|^2 = t^2/2 + |S0|^2)
    Nmax = EXP/(np.pi*lam_min)
    out = np.zeros(len(xs))
    for idx, (x, y) in enumerate(zip(xs, ys)):
        tot = 0.0
        cmax = int(np.floor(sc*np.sqrt(Nmax)/y))
        for mc in range(-cmax, cmax + 1):
            if mc == 0: continue
            c = mc/sc; rem = Nmax - (c*y)**2
            if rem <= 0: continue
            blo = int(np.ceil(sc*(-2*c*x - np.sqrt(2*rem)))); bhi = int(np.floor(sc*(-2*c*x + np.sqrt(2*rem))))
            mb = np.arange(blo, bhi + 1); bb = mb/sc
            rem_b = rem - (bb + 2*c*x)**2/2; okb = rem_b > 0
            mb, bb, rem_b = mb[okb], bb[okb], rem_b[okb]
            if len(mb) == 0: continue
            half = y*np.sqrt(rem_b); center = -(bb*x + c*x*x)
            alo = np.ceil(sc*(center - half)).astype(int); ahi = np.floor(sc*(center + half)).astype(int)
            L = int((ahi - alo).max()) + 1
            if L <= 0: continue
            ma = alo[:, None] + np.arange(L)[None, :]; mask = ma <= ahi[:, None]
            aa = ma/sc
            X0 = (aa + bb[:, None]*x + c*x*x)/y; X1 = (bb + 2*c*x)[:, None]; X2 = c*y
            Q = a*(X0 + X2)**2 + 0.5*b*((X0 - X2)**2 + X1**2)
            Dq = mb[:, None]**2 - 4*ma*mc
            r = np.sqrt(np.maximum(Dq, 0)).round()
            stable = (Dq != 0) & ~((Dq > 0) & (r*r == Dq))
            w = W[ma % mod, (mb % mod)[:, None], mc % mod]
            z = np.pi*Q
            if s == 1: G = 0.5*C*np.sqrt(np.pi)*erfc(np.sqrt(z))/np.sqrt(z)
            elif s == 2: G = 0.5*C*np.exp(-z)/z
            else: G = 0.5*C*z**(-s/2)*gammaincc(s/2, z)*Gm(s/2)
            tot += np.sum(np.where(mask & stable, w*G, 0.0))
        out[idx] = tot
    return out
def Zplus(fin, C, a, b, s, nx=16, ny=12, Ymax=None):
    lam_min = min(2*a, b/2); K = T[fin]['K']
    if Ymax is None: Ymax = max(8.0, 2**K*np.sqrt(60/(np.pi*lam_min)))
    gx, wx = leggauss(nx); gy, wy = leggauss(ny)
    X = 0.25*(gx + 1); WX = 0.25*wx; total = 0.0
    for x, wxi in zip(X, WX):
        y0 = np.sqrt(1 - x*x)
        segs = [y0] + [v for v in (1.6, 2.6, 4.0, 6.0, 8.5, 12.0, 17.0, 24.0, 34.0) if v < Ymax] + [Ymax]
        for lo, hi in zip(segs[:-1], segs[1:]):
            Y = 0.5*(hi - lo)*(gy + 1) + lo; WY = 0.5*(hi - lo)*wy
            total += wxi*np.sum(WY*F_of(fin, C, a, b, s, np.full(len(Y), x), Y)/Y**2)
    return total
def Tplus(fin, C, a, b, s):
    # Psi_inf(x1,x2) = F_inf(0,x1,x2) = C exp(-pi(p x1^2 + q x2^2)),  p = b/2, q = a + b/2
    p, q = mp.mpf(b)/2, mp.mpf(a) + mp.mpf(b)/2; C = mp.mpf(C)
    Y0 = E[fin]['Y0']
    rmax = mp.sqrt(60/(mp.pi*p))
    A = lambda r: 2*C/mp.sqrt(q)*mp.quad(lambda t: t**(s - 2)*mp.exp(-mp.pi*p*t*t), [r, mp.inf])
    def Ad(r):
        inner = lambda t: mp.quad(lambda u: mp.log(1 + u*u)*mp.exp(-mp.pi*q*t*t*u*u), [-mp.inf, 0, mp.inf])
        return 2*mp.quad(lambda t: t**(s - 1)*(-0.5)*inner(t)*C*mp.exp(-mp.pi*p*t*t), [r, mp.inf])
    tot = mp.mpf(0)
    for v in range(-6, 14):
        if mp.mpf(2)**v > rmax: break
        f2, f2d = TP.F2avg(Y0, v)
        if f2 == 0 and f2d == 0: continue
        n = 1
        while mp.mpf(2)**v*n <= rmax:
            r = mp.mpf(2)**v*n
            fv, fd = TP.Ff(Y0, v, n)
            tot += r**(-s)*(fd*A(r) + fv*Ad(r)); n += 2
    return tot
def Sig(fin, C, q):           # Laurent data at s=1 of the Tate integral of R1 F = C exp(-pi q x2^2) (x) E2-factor; exact to ~1e-30
    sv = sp.symbols('s'); E2 = sp.lambdify(sv, E[fin]['E2'], 'mpmath')
    f = lambda ss: mp.mpf(C)*mp.mpf(q)**(-ss/2)*mp.pi**(-ss/2)*mp.gamma(ss/2)*mp.zeta(ss)*E2(ss)
    with mp.workdps(50):
        r = mp.mpf('1e-15'); res = (f(1 + r) - f(1 - r))*r/2; ct = (f(1 + r) + f(1 - r))/2
    return +res, +ct
def phi2_0(fin): return mp.mpf(str(sp.Rational(E[fin]['phi0'])))
def Zad_parts(base, C, a, b, s):
    """Yukie's Thm 4.2 RHS at s (regular) or constant term at s = 1 (s == 'CT1'); returns (value, parts)"""
    hat = HAT[base]; Ch, ah, bh = dual(C, a, b)
    if base.startswith('hat'): Ch *= 0.5    # FT(FT(F_2)) = F_2/2 at p=2 (pairing with 1/2); FT(FT(F_inf)) = 2 F_inf
    q, qh = a + b/2, ah + bh/2
    s0 = 1 if s == 'CT1' else s
    zp, zph = Zplus(base, C, a, b, s0), Zplus(hat, Ch, ah, bh, 3 - s0)
    tp, tph = Tplus(base, C, a, b, s0), Tplus(hat, Ch, ah, bh, 3 - s0)
    m1, c0 = Sig(base, C, q); m1h, c0h = Sig(hat, Ch, qh)
    P0, Ph0 = mp.mpf(C)*phi2_0(base), mp.mpf(Ch)*phi2_0(hat)
    if s == 'CT1':
        val = zp + zph - (tp + tph)/2 - V2*(P0 + Ph0/2) - (m1h + c0h)/2
    else:
        val = (zp + zph - (tp + tph)/2 + V2*(Ph0/(s - 3) - P0/s)
               + (-m1h/(s - 2)**2 + c0h/(s - 2))/2 - (m1/(s - 1)**2 + c0/(s - 1))/2)
    return val, dict(Zp=zp, Zph=zph, Tp=tp, Tph=tph, m1=m1, c0=c0, m1h=m1h, c0h=c0h, P0=P0, Ph0=Ph0)
if __name__ == "__main__":
    import sys
    base, C, a, b = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    s = sys.argv[5]; s = s if s == 'CT1' else float(s)
    v, parts = Zad_parts(base, C, a, b, s)
    print(f"{base} C={C} a={a} b={b} s={s}: {mp.nstr(v, 15)}   " + " ".join(f"{k}={mp.nstr(x, 12)}" for k, x in parts.items()), flush=True)
