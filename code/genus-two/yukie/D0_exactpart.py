# Split the Gaussian D_0^ch/vol into a closed-form part and the 'incomplete Shintani' part (Z_+, T_+).
import sympy as sp, mpmath as mp
u = sp.symbols('u'); g1 = sp.symbols('gamma1')
zeta1 = lambda v: 1/v + sp.EulerGamma - g1*v
def CT1(C, k, E2):      # constant term at s=1 of C k^{-s/2} zeta_inf(s) zeta(s) E2(s)
    f = C*k**(-(1 + u)/2)*sp.pi**(-(1 + u)/2)*sp.gamma((1 + u)/2)*zeta1(u)*E2(1 + u)
    ser = sp.series(f, u, 0, 1).removeO()
    return sp.simplify(ser.coeff(u, -1)), sp.expand(ser.coeff(u, 0))
V2 = sp.pi/6
# (2,2,1): CT_{s=2} Z_ad(Phi221) explicit part: -V2 hatPhi(0) - V2 Phi(0)/2 - (Sm1 + S0)/2 with R1 Phi221
m1, c0 = CT1(1, sp.Rational(1, 4), lambda s: (1 + 4**(1 - s))/5)
expl221 = -V2*sp.sqrt(2) - V2/2 - (m1 + c0)/2
# (3,1,1): CT_{s=1} Z_ad(Phi311) explicit part: -V2 Phi(0) - V2 hatPhi(0)/2 - (Sm1 + S0)/2 with R1 hatPhi311
m1h, c0h = CT1(8, 2, lambda s: (2**s*(2**s + 10) + 16)/(60*2**s))
expl311 = -V2*sp.Rational(4, 5) - V2*sp.Rational(18, 5)/2 - (m1h + c0h)/2
E0 = sp.sqrt(2)*(sp.Rational(7, 80)*(sp.EulerGamma - sp.log(4*sp.pi))**2 - sp.Rational(3, 20)*sp.EulerGamma**2
                 + sp.Rational(17, 120)*sp.log(2)**2 - sp.Rational(3, 10)*g1 + 3*sp.pi**2/160)
closed = sp.simplify(E0 + expl221/2 + expl311)
num = {g1: sp.stieltjes(1)}
print("Sigma checks: Sm1(R1 Phi221) =", m1, "  Sm1(R1 hatPhi311) =", m1h)
print("E0 =", sp.N(E0.subs(num), 15))
print("explicit part of beta0 =", sp.N((expl221/2).subs(num), 15), "   of beta0' =", sp.N(expl311.subs(num), 15))
cl = sp.N(closed.subs(num), 15)
inc = 0.5*(0.006526131146 + 0.002665365811 + 0.5*(0.0343221953295 + 0.00687825289342)) + (0.038975812678 + 0.000193012461 + 0.5*(0.0673501763446 + 0.000932198443633))
print("closed-form part of D0^ch/vol =", cl)
print("incomplete-zeta part        =", inc)
print("total D0^ch/vol             =", float(cl) + inc, "   (Thm D0gauss: -0.487325211040)")
print("closed form: ", sp.nsimplify(sp.expand(closed)))
