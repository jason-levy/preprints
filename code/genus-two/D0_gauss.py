# Self-dual (K_c-invariant) Frobenius Gaussian f(X) = exp(-pi |X|_F^2): the slice functions are product Gaussians,
#   Phi32(l,C) = 2^-1/2 exp(-pi(2 l^2 + C^2)),  Psi = Phi32(0,.),  Psi2 = Phi32(.,0),  Phi1(b) = exp(-2 pi b^2),  F_L,inf = 2^-1/2
# (|op|_F^2 = 1, |sy|_F^2 = 2; L = <op00, sy01> contributes int exp(-pi(a^2+2b^2)) = 2^-1/2).
# Global Tate integrals (chi = 1, untwisted 2-adic factor e0): Z = Z_inf * zeta * e0, Z_inf(exp(-pi a x^2), s) = a^{-s/2} zeta_inf(s).
# Checks: D_2 and D_1 against Theorems log2 / log1;  output: E_0 (elementary part of D_0) in closed form.
import sympy as sp
s, sg, ta = sp.symbols('s sigma tau')
u = sp.symbols('u')
e0 = sp.Symbol('e0')
zinf = lambda x: sp.pi**(-x/2)*sp.gamma(x/2)
g1, zpp = sp.symbols('gamma1 zeta2_0')
def zeta(x):      # Laurent/Taylor stand-ins: near 0 (x = s or sigma, tau) and near 1 (x = 1 + u)
    if x.has(u):
        return 1/u + sp.EulerGamma - g1*u
    return -sp.Rational(1, 2) - x*sp.log(2*sp.pi)/2 + zpp*x**2/2
r2 = sp.sqrt(2)
ZPsi2 = e0*zinf(s)*2**(-s/2)/r2*zeta(s)            # Psi2(l) = 2^-1/2 exp(-2 pi l^2)
ZPsi = e0*zinf(s)/r2*zeta(s)                        # Psi(C) = 2^-1/2 exp(-pi C^2)
ZPhi1 = (e0*zinf(1 + u)*2**(-(1 + u)/2)*zeta(1 + u)).subs(u, s - 1)                # Phi1(b) = exp(-2 pi b^2)
Z32 = e0/r2*2**(-sg/2)*zinf(sg)*zinf(ta)*zeta(sg)*zeta(ta)
def lau(expr, var, at, n=3):
    return sp.series(expr, var, at, n)
def coeff(expr, var, at, k):
    ser = sp.series(expr, var, at, 3).removeO()
    return sp.simplify(sp.expand(ser).coeff(var - at if at else var, k)) if at else sp.simplify(sp.expand(ser).coeff(var, k))
F = e0/r2
# residue checks
print("Res_{s=0} Z(Psi)  = -F_L :", sp.simplify(sp.residue(ZPsi, s, 0) + F) == 0)
print("Res_{s=0} Z(Psi2) = -F_L :", sp.simplify(sp.residue(ZPsi2, s, 0) + F) == 0)
print("Res_{s=1} Z(Phi1) = +F_L :", sp.simplify(sp.residue(ZPhi1, s, 1) - F) == 0)
a0 = sp.simplify(sp.limit(ZPsi2 + F/s, s, 0)); z0 = sp.simplify(sp.limit(ZPsi + F/s, s, 0))
k0 = sp.simplify(sp.limit(ZPhi1.subs(s, 1 + u) - F/u, u, 0))
D1 = sp.simplify(a0/4 + k0/4 + z0/8)
pred = e0*5*r2/32*(sp.EulerGamma - sp.log(4*sp.pi))       # Thm log1: N_b coeff (5 sqrt2/4)(gamma - log 4 pi) vol = 20 D1, e0 = 2/5 vol
print("D_1 (Gaussian) =", sp.nsimplify(D1), "   matches Thm log1:", sp.simplify(D1 - pred) == 0, float((D1 - pred)/e0))
# second-order data
a1 = sp.series(ZPsi2, s, 0, 2).removeO().coeff(s, 1)
z1 = sp.series(ZPsi, s, 0, 2).removeO().coeff(s, 1)
k1 = sp.series(ZPhi1.subs(s, 1 + u), u, 0, 2).removeO().coeff(u, 1)
# h00: double constant term of Z32 at (0,0) after removing the polar parts of Prop. (Z32 = F/(st) - (Z(Psi,t)+F/t)/s - (Z(Psi2,s)+F/s)/t + h00)
Zs = sp.series(sp.series(Z32, sg, 0, 1).removeO(), ta, 0, 1).removeO()
h00 = sp.expand(Zs).coeff(sg, 0).coeff(ta, 0)
E0 = sp.simplify(h00/4 + k1/4 - z1/8)
vals = {g1: sp.Float("-0.0728158454836767248605863758749547", 30), zpp: sp.Float("-2.00635645590858485121010002673", 30)}
print("   numeric E_0/e0:", sp.N((E0/e0).subs(vals), 15))
print("   closed form:", sp.simplify(sp.expand_log(sp.expand(sp.simplify(E0/e0)), force=True)))
print("   check of the polar structure of Z32: Res_sigma = -Z(Psi,tau):",
      sp.simplify(sp.residue(sp.series(Z32, ta, 0, 2).removeO(), sg, 0) + sp.series(ZPsi.subs(s, ta), ta, 0, 2).removeO()) == 0)
L2, Lp = sp.symbols('log2 logpi')
ex = (E0/e0).subs(zpp, g1 + sp.EulerGamma**2/2 - sp.pi**2/24 - sp.log(2*sp.pi)**2/2)
ex = sp.expand(sp.expand_log(sp.expand(ex), force=True)).subs({sp.log(2): L2, sp.log(sp.pi): Lp})
ex = sp.expand(ex/r2)
print("E_0 = sqrt2 * e0 * (", sp.collect(ex, [g1, sp.EulerGamma]), ")")
print("   numeric:", sp.N((ex*r2).subs({L2: sp.log(2), Lp: sp.log(sp.pi), g1: vals[g1]}), 15))
