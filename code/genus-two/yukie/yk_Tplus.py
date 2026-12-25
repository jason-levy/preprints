# T_+(R0 Phi, s) = d/ds1|_0 int_{|t|>=1} int_A |t|^s alpha(u)^{s1} Phi(0,t,tu) d^x t du   (Yukie Def. 2.7, 2.11), vol factored out.
import pickle, sympy as sp, mpmath as mp
from fractions import Fraction as Fr
from yk2adic import v2
mp.mp.dps = 20
E = pickle.load(open('yk_elem.pkl', 'rb'))
LOG2 = mp.log(2)
def coset_int(c, e):        # (value at s1=0, derivative at s1=0) of int_{c + 2^e Z_2} max(1,|u|)^{-s1} du
    if c != 0 and v2(c) < e:
        vc = v2(c); return (mp.mpf(2)**(-e), -mp.mpf(2)**(-e)*max(0, -vc)*LOG2)
    if e >= 0: return (mp.mpf(2)**(-e), mp.mpf(0))
    return (mp.mpf(2)**(-e), -sum(mp.mpf(2)**(j - 1)*j for j in range(1, -e + 1))*LOG2)
def F2(Y0, t):              # sum_j c_j/15 * int max(1,|u|)^{-s1} 1_{L_j}(t, t u) du  at s1 = 0 and derivative
    val = mp.mpf(0); der = mp.mpf(0)
    for c, B in Y0:
        if B is None or B.shape[1] < 2: continue
        Bi = B.inv(); a = Bi*sp.Matrix([1, 0]); b = Bi*sp.Matrix([0, 1])
        cos = None; ok = True
        for i in range(2):
            ai, bi = sp.Rational(a[i]), sp.Rational(b[i])
            if bi == 0:
                if v2(t*ai) < 0: ok = False
                continue
            cc, ee = -ai/bi, -v2(t*bi)          # u in -a_i/b_i + (t b_i)^{-1} Z_2
            if cos is None: cos = (cc, ee)
            else:
                (c1, e1), (c2, e2) = cos, (cc, ee)
                if c1 != c2 and v2(c1 - c2) < min(e1, e2): ok = False; break
                cos = (c1, e1) if e1 >= e2 else (c2, e2)
        if not ok: continue
        if cos is None: raise ValueError("unbounded u")
        v, d = coset_int(*cos)
        val += mp.mpf(sp.Rational(c).p)/sp.Rational(c).q/15*v; der += mp.mpf(sp.Rational(c).p)/sp.Rational(c).q/15*d
    return val, der
def F2avg(Y0, v, M=6):
    eps = [e for e in range(1, 2**M, 2)]
    vals = [F2(Y0, sp.Rational(2)**v*e) for e in eps]
    return mp.fsum(x[0] for x in vals)/len(eps), mp.fsum(x[1] for x in vals)/len(eps)
def factor_odd(n):
    return sp.factorint(n)
def Ff(Y0, v, n, cache={}):
    key = (id(Y0), v)
    if key not in cache: cache[key] = F2avg(Y0, v)
    f2, f2d = cache[key]
    val = f2*n; der = f2d*n
    for p, k in factor_odd(n).items():
        Fpd = -(1 - mp.mpf(1)/p)*mp.fsum(j*mp.mpf(p)**j for j in range(1, k + 1))*mp.log(p)
        der += f2*Fpd*n/mp.mpf(p)**k
    return val, der
def Tplus(name, s, rmax=None):
    C, k = mp.mpf(sp.N(E[name]['C'], 30)), mp.mpf(sp.N(E[name]['k'], 30)); Y0 = E[name]['Y0']
    if rmax is None: rmax = mp.sqrt(2*45/(mp.pi*k))
    A = lambda r: 2*C/mp.sqrt(k)*mp.quad(lambda t: t**(s - 2)*mp.exp(-mp.pi*k*t*t/2), [r, mp.inf])
    def Ad(r):
        inner = lambda t: mp.quad(lambda u: mp.log(1 + u*u)*mp.exp(-mp.pi*k*t*t*u*u), [-mp.inf, 0, mp.inf])
        return 2*mp.quad(lambda t: t**(s - 1)*(-0.5)*inner(t)*C*mp.exp(-mp.pi*k*t*t/2), [r, mp.inf])
    tot = mp.mpf(0); terms = 0
    # minimal 2-adic valuation of t with Phi_2(0,t,.) != 0
    vmin = -6
    for v in range(vmin, 12):
        if mp.mpf(2)**v > rmax: break
        f2, f2d = F2avg(Y0, v)
        if f2 == 0 and f2d == 0: continue
        n = 1
        while mp.mpf(2)**v*n <= rmax:
            r = mp.mpf(2)**v*n
            fv, fd = Ff(Y0, v, n)
            tot += r**(-s)*(fd*A(r) + fv*Ad(r)); terms += 1
            n += 2
    return tot, terms
if __name__ == "__main__":
    res = {}
    for name, s in (('Phi311', 1), ('hatPhi311', 2), ('Phi221', 2), ('hatPhi221', 1)):
        val, nt = Tplus(name, s)
        res[(name, s)] = val
        print(f"T_+(R0 {name}, s={s}) = {mp.nstr(val, 15)}   ({nt} terms)", flush=True)
    pickle.dump({k: str(v) for k, v in res.items()}, open('yk_Tplus.pkl', 'wb'))
