# Final Gaussian D_0: exact closed-form part (E_0, Phi(0), hatPhi(0), V_2, Sigma_{1,(-1)}, Sigma_{1,(0)}) + numerical incomplete part.
import pickle
from pathlib import Path

import sympy as sp, mpmath as mp
mp.mp.dps = 30
u = sp.symbols('u'); g1 = sp.symbols('gamma1')
zeta1 = lambda v: 1/v + sp.EulerGamma - g1*v
def CT1(C, k, E2):
    f = C*k**(-(1 + u)/2)*sp.pi**(-(1 + u)/2)*sp.gamma((1 + u)/2)*zeta1(u)*E2(1 + u)
    ser = sp.series(f, u, 0, 1).removeO(); return sp.simplify(ser.coeff(u, -1)), sp.expand(ser.coeff(u, 0))
V2 = sp.pi/6
m1, c0 = CT1(1, sp.Rational(1, 4), lambda s: (1 + 4**(1 - s))/5)                 # R1 Phi221
m1h, c0h = CT1(8, 2, lambda s: (2**s*(2**s + 10) + 16)/(60*2**s))                  # R1 hatPhi311
expl221 = -V2*sp.sqrt(2) - V2/2 - (m1 + c0)/2                                       # CT_{s=2} Z_ad(Phi221), explicit terms
expl311 = -V2*sp.Rational(4, 5) - V2*sp.Rational(18, 5)/2 - (m1h + c0h)/2           # CT_{s=1} Z_ad(Phi311), explicit terms
E0 = sp.sqrt(2)*(sp.Rational(7, 80)*(sp.EulerGamma - sp.log(4*sp.pi))**2 - sp.Rational(3, 20)*sp.EulerGamma**2
                 + sp.Rational(17, 120)*sp.log(2)**2 - sp.Rational(3, 10)*g1 + 3*sp.pi**2/160)
num = {g1: sp.stieltjes(1)}
ev = lambda e: mp.mpf(str(sp.N(e.subs(num), 30)))
# Use the quadratures from yk_assemble.py at c = 1, before display rounding.
with Path(__file__).with_name("yk_assemble_c1.0.pkl").open("rb") as stream:
    assembly = pickle.load(stream)

def incomplete(name):
    parts = assembly[name]["parts"]
    zp, zph, tp, tph = (mp.mpf(parts[key]) for key in ("Zp", "Zph", "Tp", "Tph"))
    return zp + zph - (tp + tph)/2

inc311 = incomplete("Phi311")
inc221 = incomplete("Phi221")
CT221 = ev(expl221) + inc221; CT311 = ev(expl311) + inc311
for name, value in (("Phi311", CT311), ("Phi221", CT221)):
    if abs(value - mp.mpf(assembly[name]["CT"])) > mp.mpf("1e-12"):
        raise ArithmeticError(f"Closed form disagrees with assembled constant for {name}")
b0, b0p, e0 = CT221/2, CT311, ev(E0)
D0 = e0 + b0 + b0p
print("Sigma_{1,(0)}(R1 Phi221) =", sp.N(c0.subs(num), 20), "  Sigma_{1,(0)}(R1 hatPhi311) =", sp.N(c0h.subs(num), 20))
print("E_0       =", mp.nstr(e0, 15))
print("CT_{s=2} Z_ad(Phi221) =", mp.nstr(CT221, 14), "  (explicit", mp.nstr(ev(expl221), 15), ", incomplete", mp.nstr(inc221, 13), ")")
print("CT_{s=1} Z_ad(Phi311) =", mp.nstr(CT311, 14), "  (explicit", mp.nstr(ev(expl311), 15), ", incomplete", mp.nstr(inc311, 13), ")")
print("beta_0 =", mp.nstr(b0, 13), " beta_0' =", mp.nstr(b0p, 13))
print("D_0^ch/vol =", mp.nstr(D0, 13), "   5 D_0^ch/vol =", mp.nstr(5*D0, 13))
closed = sp.nsimplify(sp.expand(E0 + expl221/2 + expl311))
print("closed-form part of D_0^ch/vol:", mp.nstr(ev(closed), 15))
print("   =", closed)
print("incomplete part:", mp.nstr(inc221/2 + inc311, 13))
