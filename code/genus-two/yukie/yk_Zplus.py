# Z_+(Phi, s) = int_{lambda>=1} int_{G^1/G_Q} lambda^s sum_{x stable} Phi(lambda g x)   (Yukie Def. 1.2), vol factored out.
# Wright's measure pushes forward to dmu_hyp on PGL2(Z)\H (both total volume pi/6), so
#   Z_+ = int_0^{1/2} int_{sqrt(1-x^2)}^inf F(x+iy) dy dx / y^2,  F = sum_{x stable} Phi_2(x) (C/2)(pi k N)^{-s/2} Gamma(s/2, pi k N),
# N = |g_z S_x g_z^T|^2 = ((a+bx+cx^2)/y)^2 + (b+2cx)^2/2 + (cy)^2.
import pickle, numpy as np, sys
from scipy.special import erfc, gammaincc, gamma as Gm
from numpy.polynomial.legendre import leggauss
T = pickle.load(open('yk_tables.pkl', 'rb')); E = pickle.load(open('yk_elem.pkl', 'rb'))
def F_of(name, s, xs, ys, EXP=45.0):
    K, D, W = T[name]['K'], T[name]['D'], T[name]['W']; sc = 2**K; mod = 2**D
    C, k = float(E[name]['C']), float(E[name]['k'])
    Nmax = EXP/(np.pi*k)
    out = np.zeros(len(xs))
    for idx, (x, y) in enumerate(zip(xs, ys)):
        tot = 0.0
        cmax = int(np.floor(sc*np.sqrt(Nmax)/y))
        for mc in range(-cmax, cmax + 1):
            if mc == 0: continue
            c = mc/sc
            rem = Nmax - (c*y)**2
            if rem <= 0: continue
            blo = int(np.ceil(sc*(-2*c*x - np.sqrt(2*rem)))); bhi = int(np.floor(sc*(-2*c*x + np.sqrt(2*rem))))
            mb = np.arange(blo, bhi + 1); b = mb/sc
            rem_b = rem - (b + 2*c*x)**2/2
            okb = rem_b > 0
            mb, b, rem_b = mb[okb], b[okb], rem_b[okb]
            if len(mb) == 0: continue
            half = y*np.sqrt(rem_b)                       # |a + b x + c x^2| <= half
            center = -(b*x + c*x*x)
            alo = np.ceil(sc*(center - half)).astype(int); ahi = np.floor(sc*(center + half)).astype(int)
            L = int((ahi - alo).max()) + 1
            if L <= 0: continue
            ma = alo[:, None] + np.arange(L)[None, :]
            mask = ma <= ahi[:, None]
            a = ma/sc
            N = ((a + b[:, None]*x + c*x*x)/y)**2 + ((b + 2*c*x)**2/2)[:, None] + (c*y)**2
            Dq = mb[:, None]**2 - 4*ma*mc
            r = np.sqrt(np.maximum(Dq, 0)).round()
            stable = (Dq != 0) & ~((Dq > 0) & (r*r == Dq))
            w = W[ma % mod, (mb % mod)[:, None], mc % mod]
            z = np.pi*k*N
            if s == 1: G = 0.5*C*np.sqrt(np.pi)*erfc(np.sqrt(z))/np.sqrt(z)
            elif s == 2: G = 0.5*C*np.exp(-z)/z
            else: G = 0.5*C*z**(-s/2)*gammaincc(s/2, z)*Gm(s/2)
            tot += np.sum(np.where(mask & stable, w*G, 0.0))
        out[idx] = tot
    return out
def Zplus(name, s, nx=24, ny=20, Ymax=12.0):
    gx, wx = leggauss(nx); gy, wy = leggauss(ny)
    X = 0.25*(gx + 1); WX = 0.25*wx
    total = 0.0
    for x, wxi in zip(X, WX):
        y0 = np.sqrt(1 - x*x)
        segs = [y0, 1.6, 2.6, 4.0, 6.0, 8.5, Ymax]
        for lo, hi in zip(segs[:-1], segs[1:]):
            Y = 0.5*(hi - lo)*(gy + 1) + lo; WY = 0.5*(hi - lo)*wy
            Fv = F_of(name, s, np.full(len(Y), x), Y)
            total += wxi*np.sum(WY*Fv/Y**2)
    return total
if __name__ == "__main__":
    name, s = sys.argv[1], int(sys.argv[2])
    nx, ny = int(sys.argv[3]), int(sys.argv[4])
    v = Zplus(name, s, nx, ny)
    print(f"Z_+({name}, {s}) = {v:.13f}   (nx={nx}, ny={ny})", flush=True)
