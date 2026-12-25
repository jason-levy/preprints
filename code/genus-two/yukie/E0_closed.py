# Closed forms of E_0 = h00/4 + k1/4 - z1/8 for the Gaussian (Paper II, Prop 5.1 and Thm 6.1),
# with the TRUE 2-adic cell factors (twisted) and with constant factor e_0 = 2/5 (untwisted), for K_c and K_ch.
# Checked against the contour-integral values of E0_ch.py.
import sympy as sp
s, t, u = sp.symbols('s t u'); g1 = sp.symbols('gamma1')
G = sp.EulerGamma
def zser(v, n=4):     # zeta(v) near v=0 and near v=1 (as series in the local variable)
    return None
z0 = -sp.Rational(1, 2) - sp.log(2*sp.pi)/2*u + (G**2/2 + g1 - sp.pi**2/24 - sp.log(2*sp.pi)**2/2)*u**2/2   # zeta(u), u->0 (zeta''(0)/2 u^2)
z1 = 1/u + G - g1*u                                                                                         # zeta(1+u)
zinf = lambda v, a: a**(-v/2)*sp.pi**(-v/2)*sp.gamma(v/2)
def E0(twisted, chev):
    if chev: cL, aL, aC, c1, a1 = 2*sp.sqrt(2), 1, sp.Rational(1, 4), 2, sp.Rational(1, 2)
    else:    cL, aL, aC, c1, a1 = 1/sp.sqrt(2), 2, 1, 1, 2
    e311 = (lambda v: sp.Rational(2, 15)*(2**(v + 1) + 1)) if twisted else (lambda v: sp.Rational(2, 5))
    ePsi = (lambda v: (1 + 4**(-v))/5) if twisted else (lambda v: sp.Rational(2, 5))
    ePhi1 = (lambda v: (2**v + 3 + 2**(1 - v))/15) if twisted else (lambda v: sp.Rational(2, 5))
    e32 = (lambda a, b: (2**(a + 1) + 1)*(1 + 4**(-b))/15) if twisted else (lambda a, b: sp.Rational(2, 5))
    ser = lambda f, k: sp.series(f, u, 0, k + 1).removeO().coeff(u, k)
    a1c = ser(cL*zinf(u, aL)*z0*e311(u), 1)
    z1c = ser(cL*zinf(u, aC)*z0*ePsi(u), 1)
    k1c = ser(c1*zinf(1 + u, a1)*z1*ePhi1(1 + u), 1)
    a0 = ser(cL*zinf(u, aL)*z0*e311(u), 0); zz0 = ser(cL*zinf(u, aC)*z0*ePsi(u), 0)
    FL = cL*sp.Rational(2, 5)
    # h00 = value at (0,0) of Z32 + Z(Psi,tau)/sigma + Z(Psi2,sigma)/tau + F_L/(sigma tau)
    sg, ta = sp.symbols('sg ta')
    Z32 = cL*zinf(sg, aL)*zinf(ta, aC)*z0.subs(u, sg)*z0.subs(u, ta)*e32(sg, ta)
    ZPsi = cL*zinf(ta, aC)*z0.subs(u, ta)*ePsi(ta); ZPsi2 = cL*zinf(sg, aL)*z0.subs(u, sg)*e311(sg)
    R = Z32 + ZPsi/sg + ZPsi2/ta + FL/(sg*ta)
    Rs = sp.series(sp.series(R, sg, 0, 1).removeO(), ta, 0, 1).removeO()
    h00 = Rs.subs({sg: 0, ta: 0}) if not Rs.has(1/sg) else None
    h00 = sp.limit(sp.limit(sp.series(R, sg, 0, 1).removeO(), ta, 0), sg, 0) if h00 is None else h00
    return sp.simplify(sp.expand(h00/4 + k1c/4 - z1c/8))
num = {g1: sp.stieltjes(1)}
for tw in (False, True):
    for ch in (False, True):
        e = E0(tw, ch)
        print(f"twisted={tw!s:5} K_ch={ch!s:5}: E0 = {sp.N(e.subs(num), 15)}")
        print("    closed form / sqrt2:", sp.nsimplify(sp.expand(sp.expand_log(e/sp.sqrt(2), force=True))))
