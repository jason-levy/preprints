# Full split term T(R0 F, s) = d/ds1|_0 T(R0 F, s, s1),  T = T_inf * T_2 * prod_{p odd} T_p  (Yukie Def. 2.7, Prop. 2.8),
# with T_2 an exact rational function of X = 2^{-s}, Y = 2^{-s1} from the 2-adic lattices (yk_elem.pkl), and
# prod_{p odd} T_p = zeta^(2)(s) zeta^(2)(s+s1-1) / zeta^(2)(s+s1).  Archimedean: Psi_inf = C exp(-pi(p x1^2 + q x2^2)).
import pickle, sympy as sp, mpmath as mp
from yk2adic import v2
E = pickle.load(open('yk_elem.pkl', 'rb'))
X, Yv = sp.symbols('X Y')       # X = 2^{-s}, Y = 2^{-s1}
def coset_sym(c, e):
    if c != 0 and v2(c) < e: return sp.Integer(2)**(-e)*Yv**max(0, -v2(c))
    if e >= 0: return sp.Integer(2)**(-e)
    return 1 + sum(sp.Integer(2)**(j - 1)*Yv**j for j in range(1, -e + 1))
def coset_of(B, t):
    Bi = B.inv(); a = Bi*sp.Matrix([1, 0]); b = Bi*sp.Matrix([0, 1]); cos = None
    for i in range(2):
        ai, bi = sp.Rational(a[i]), sp.Rational(b[i])
        if bi == 0:
            if v2(t*ai) < 0: return None
            continue
        cc, ee = -ai/bi, -v2(t*bi)
        if cos is None: cos = (cc, ee)
        else:
            (c1, e1), (c2, e2) = cos, (cc, ee)
            if c1 != c2 and v2(c1 - c2) < min(e1, e2): return None
            cos = (c1, e1) if e1 >= e2 else (c2, e2)
    return cos
def T2_sym(fin, V0=40, vmin=-8):
    Y0 = E[fin]['Y0']; tot = 0
    for c, B in Y0:
        cr = sp.Rational(c)/15
        # explicit part
        for v in range(vmin, V0):
            cs = coset_of(B, sp.Integer(2)**v)
            if cs is None: continue
            tot += cr*X**v*coset_sym(*cs)
        # tail: check stabilized form coset = 2^{e} Z_2 with e = -v + d for v >= V0-5
        ds = []
        for v in range(V0 - 5, V0 + 1):
            cs = coset_of(B, sp.Integer(2)**v)
            assert cs is not None and (cs[0] == 0 or v2(cs[0]) >= cs[1]) and cs[1] < 0, (fin, v, cs)
            ds.append(cs[1] + v)
        assert len(set(ds)) == 1; d = ds[0]
        # sum_{v >= V0} X^v [1 + Y (1 - (2Y)^{v-d})/(1-2Y)]
        tail = X**V0/(1 - X)*(1 + Yv/(1 - 2*Yv)) - Yv/(1 - 2*Yv)*(2*Yv)**(-d)*(2*X*Yv)**V0/(1 - 2*X*Yv)
        tot += cr*tail
    return sp.simplify(sp.together(tot))
def make_T(fin, C, p, q):
    T2 = sp.lambdify((X, Yv), T2_sym(fin), 'mpmath')
    C, p, q = mp.mpf(C), mp.mpf(p), mp.mpf(q)
    z2 = lambda z: (1 - mp.mpf(2)**(-z))*mp.zeta(z)
    def J(s, s1):    # int_R (1+u^2)^{-s1/2} (p + q u^2)^{-s/2} du, continued past s + s1 = 1
        f0 = mp.quad(lambda u: (1 + u*u)**(-s1/2)*(p + q*u*u)**(-s/2), [0, 1])
        g = lambda u: u**(-(s + s1))*((1 + u**-2)**(-s1/2)*(1 + (p/q)*u**-2)**(-s/2) - 1)
        f1 = q**(-s/2)*(1/(s + s1 - 1) + mp.quad(g, [1, mp.inf]))
        return 2*(f0 + f1)
    def Tfun(s, s1):
        Tinf = C*mp.gamma(s/2)*mp.pi**(-s/2)*J(s, s1)
        return Tinf*T2(mp.mpf(2)**(-s), mp.mpf(2)**(-s1))*z2(s)*z2(s + s1 - 1)/z2(s + s1)
    def Tder(s):
        return mp.diff(lambda s1: Tfun(s, s1), 0)
    return Tfun, Tder
def laurent(f, s0, kmin=-2, kmax=0, r=mp.mpf('0.05'), n=48):
    pts = [s0 + r*mp.expjpi(2*mp.mpf(j)/n) for j in range(n)]
    vals = [f(z) for z in pts]
    return {k: mp.fsum(v*(z - s0)**(-k) for v, z in zip(vals, pts))/n for k in range(kmin, kmax + 1)}
if __name__ == "__main__":
    mp.mp.dps = 20
    # check odd-prime factor formula: sum_k p^{-ks} F_p(k) = (1-p^{-(s+s1)})/((1-p^{-s})(1-p^{-(s+s1-1)}))
    pp, s, s1 = 3, mp.mpf('2.7'), mp.mpf('0.3')
    lhs = mp.nsum(lambda k: pp**(-k*s)*(1 + (1 - mp.mpf(1)/pp)*mp.fsum(pp**(j*(1 - s1)) for j in range(1, int(k) + 1))), [0, mp.inf])
    rhs = (1 - pp**(-(s + s1)))/((1 - pp**(-s))*(1 - pp**(-(s + s1 - 1))))
    print("T_p check:", mp.nstr(lhs, 15), mp.nstr(rhs, 15))
    for fin in ('Phi311', 'hatPhi221'):
        print(fin, "T_2 =", T2_sym(fin))
