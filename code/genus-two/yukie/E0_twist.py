# Paper II, Prop 5.1: E_0 = h00/4 + k1/4 - z1/8 with general archimedean Laurent data and general 2-adic factors
#   e311(s) = e0(1 + a s + b s^2/2), ePsi(t) = e0(1 + c t + d t^2/2), ePhi1(1+u) = e0(1 + p u + q u^2/2),
#   e2(sigma,tau) = e311(sigma) ePsi(tau)/e0  (factorization of the 15-lattice average).
# Prints E_0 = (formula with constant e0) + (2-adic correction), and checks the Gaussian values of E0_ch.py.
import sympy as sp
sg, ta, u = sp.symbols('sigma tau u'); g1, G = sp.symbols('gamma1'), sp.EulerGamma
A, B0, B1, C0, C1, D, AP, BP, CP, P0, P1, P2, e0 = sp.symbols('A B0 B1 C0 C1 D A_Psi B_Psi C_Psi P0 P1 P2 e0')
a, b, c, d, p, q = sp.symbols('a b c d p q')
zpp0 = G**2/2 + g1 - sp.pi**2/24 - sp.log(2*sp.pi)**2/2               # zeta''(0)
zeta0 = lambda v: -sp.Rational(1, 2) - sp.log(2*sp.pi)/2*v + zpp0/2*v**2
zeta1 = lambda v: 1/v + G - g1*v
e311 = lambda v: e0*(1 + a*v + b*v**2/2); ePsi = lambda v: e0*(1 + c*v + d*v**2/2); ePhi1 = lambda v: e0*(1 + p*v + q*v**2/2)
Z32inf = A/(sg*ta) + (B0 + B1*ta)/sg + (C0 + C1*sg)/ta + D
# consistency: Z_inf(Psi,tau) = (A/tau + B0 + B1 tau)/2, i.e. A_Psi = A/2, B_Psi = B0/2, C_Psi = B1/2
ZPsiinf = lambda v: AP/v + BP + CP*v
ZPhi1inf = lambda v: P0 + P1*v + P2*v**2
def coeff(expr, var, k, order=3):
    return sp.expand(sp.series(expr, var, 0, order).removeO()).coeff(var, k)
def E0(gen=True):
    sub = {} if gen else {a: 0, b: 0, c: 0, d: 0, p: 0, q: 0}
    Z32 = Z32inf*zeta0(sg)*zeta0(ta)*e311(sg)*ePsi(ta)/e0
    ZPsi = -sp.residue(sp.series(Z32, sg, 0, 2).removeO(), sg, 0)         # Z(Psi, tau) = -Res_{sigma=0} Z32
    ZPsi2 = -sp.residue(sp.series(Z32, ta, 0, 2).removeO(), ta, 0)       # Z(Psi_2, sigma) = -Res_{tau=0} Z32
    FL = sp.residue(sp.series(sp.residue(sp.series(Z32, ta, 0, 2).removeO(), ta, 0), sg, 0, 2).removeO(), sg, 0)
    R = sp.expand(Z32 + ZPsi/sg + ZPsi2/ta + FL/(sg*ta))
    R = sp.series(sp.series(R, sg, 0, 1).removeO(), ta, 0, 1).removeO()
    h00 = sp.expand(R).subs({sg: 0, ta: 0})
    z1 = coeff(ZPsi, ta, 1)
    k1 = coeff(ZPhi1inf(u)*zeta1(u)*ePhi1(u), u, 1)
    return sp.expand((h00/4 + k1/4 - z1/8).subs(sub)), FL
E, FL = E0(True); E00, _ = E0(False)
print("F_L =", sp.factor(FL))
E00 = E00.subs(B1, 2*CP); E = E.subs(B1, 2*CP)
print("check vs Prop 5.1 formula:", sp.simplify(E00 - e0/16*(D + sp.log(2*sp.pi)*(B0 + C0 + B0/2) + sp.log(2*sp.pi)**2*A + CP - zpp0*A/2 + 4*(P2 + G*P1 - g1*P0))))
print("E_0 (constant 2-adic factor):", sp.collect(sp.expand(E00/e0), [A, D, B0, C0, BP, CP, AP, P0, P1, P2]))
corr = sp.expand((E - E00)/e0)
print("2-adic correction / e0:", sp.collect(corr, [a, b, c, d, p, q]))
# Gaussian check (K_c): archimedean data of E0_ch.py, 2-adic factors of [L1, Prop. 11.6]
zinf = lambda v, al: al**(-v/2)*sp.pi**(-v/2)*sp.gamma(v/2)
Z32g = (1/sp.sqrt(2))*zinf(sg, 2)*zinf(ta, 1)
lp = lambda f, v, k: sp.expand(sp.series(f, v, 0, 3).removeO()).coeff(v, k)
gA = lp(lp(Z32g*sg*ta, sg, 0), ta, 0); gB0 = lp(sp.series(Z32g*sg, sg, 0, 2).removeO().subs(sg, 0)*ta, ta, 1)
gC0 = lp(sp.series(Z32g*ta, ta, 0, 2).removeO().subs(ta, 0)*sg, sg, 1)
gP = [lp(zinf(1 + u, 2), u, k) for k in range(3)]
ev = lambda f, k: lp(f, u, k)/f.subs(u, 0) if k == 1 else 2*lp(f, u, 2)/f.subs(u, 0)
f311 = sp.Rational(2, 15)*(2**(u + 1) + 1); fPsi = (1 + 4**(-u))/5; fPhi1 = (2**(1 + u) + 3 + 2**(-u))/15
vals = {A: gA, B0: gB0, C0: gC0, P0: gP[0], P1: gP[1], P2: gP[2], a: ev(f311, 1), b: ev(f311, 2), c: ev(fPsi, 1), d: ev(fPsi, 2),
        p: ev(fPhi1, 1), q: ev(fPhi1, 2), g1: sp.stieltjes(1)}
print("Gaussian K_c: correction =", sp.N((corr*sp.Rational(2, 5)).subs(vals), 15), " vs E0_ch.py difference", 0.146926812269972 - 0.177821152394584)
