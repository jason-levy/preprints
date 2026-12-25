# Exact closed form of E_0^{ch}(f')/vol with the TRUE 2-adic cell factors (cf. E0_ch.py, numerical 0.790555312554387).
import sympy as sp
s, sg, ta, u = sp.symbols('s sigma tau u')
g1, zpp = sp.symbols('gamma1 zeta2_0')
def zeta0(x): return -sp.Rational(1, 2) - x*sp.log(2*sp.pi)/2 + zpp*x**2/2
def zeta1(v): return 1/v + sp.EulerGamma - g1*v                 # zeta(1+v)
zinf = lambda x, a: a**(-x/2)*sp.pi**(-x/2)*sp.gamma(x/2)
cL = 2*sp.sqrt(2)
e2_32 = (2**(sg + 1) + 1)*(1 + 4**(-ta))/15
e2_311 = lambda x: sp.Rational(2, 15)*(2**(x + 1) + 1)
e2_Psi = lambda x: (1 + 4**(-x))/5
e2_Phi1 = lambda x: (2**x + 3 + 2**(1 - x))/15
ZPsi = cL*zinf(s, sp.Rational(1, 4))*zeta0(s)*e2_Psi(s)
ZPhi1 = 2*zinf(1 + u, sp.Rational(1, 2))*zeta1(u)*e2_Phi1(1 + u)
Z32 = cL*zinf(sg, 1)*zinf(ta, sp.Rational(1, 4))*zeta0(sg)*zeta0(ta)*e2_32
z1 = sp.series(ZPsi, s, 0, 2).removeO().coeff(s, 1)
k1 = sp.series(ZPhi1, u, 0, 2).removeO().coeff(u, 1)
h00 = sp.expand(sp.series(sp.series(Z32, sg, 0, 1).removeO(), ta, 0, 1).removeO()).coeff(sg, 0).coeff(ta, 0)
E0 = sp.expand(h00/4 + k1/4 - z1/8)
E0 = E0.subs(zpp, g1 + sp.EulerGamma**2/2 - sp.pi**2/24 - sp.log(2*sp.pi)**2/2)
L2, Lp = sp.symbols('log2 logpi')
E0s = sp.expand(sp.expand_log(sp.expand(E0), force=True)).subs({sp.log(2): L2, sp.log(sp.pi): Lp})
E0s = sp.expand(E0s/sp.sqrt(2))
print("E_0^ch/vol = sqrt2 * (", sp.collect(E0s, [g1, sp.EulerGamma, L2, Lp]), ")")
val = sp.N((E0s*sp.sqrt(2)).subs({L2: sp.log(2), Lp: sp.log(sp.pi), g1: sp.stieltjes(1)}), 20)
print("numeric:", val, "   (contour value 0.790555312554387)")
