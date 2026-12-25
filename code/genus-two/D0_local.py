# Local factorization of the elementary part E_0 = h00/4 + k1/4 - z1/8 of D_0 (chi = 1 only, Prop. D1two).
# Global Tate integrals = (archimedean) x zeta x (2-adic factor e_2); 2-adic factors from the cell average of Prop. D1two,
# extended to the two-variable (3,2) slice:  e_2(sigma,tau) = (1/15) sum_w |cell_w| 2 delta_B(t_w) 2^{-(a-1)sigma} 2^{-2b tau}.
import sympy as sp
s, sg, ta = sp.symbols('s sigma tau')
cells = [(0, 0, 1), (0, 1, 2), (1, 0, 4), (1, 1, 8)]           # (a, b, size)
dB = lambda a, b: sp.Integer(2)**(-(3*a + b))
e2_32 = sp.nsimplify(sum(n*2*dB(a, b)*2**(-(a - 1)*sg)*2**(-2*b*ta) for a, b, n in cells)/15)
print("e2_(3,2)(sigma,tau) =", sp.factor(sp.simplify(e2_32)))
print("  reductions: e2(sigma,0) = (2/15)(2^{sigma+1}+1):", sp.simplify(e2_32.subs(ta, 0) - sp.Rational(2, 15)*(2**(sg + 1) + 1)) == 0,
      "; e2(0,tau) = (1/5)(1+4^{-tau}):", sp.simplify(e2_32.subs(sg, 0) - sp.Rational(1, 5)*(1 + 4**(-ta))) == 0)
UNTW = __import__("sys").argv[1:] == ["untwisted"]
if UNTW: e2_32 = sp.Rational(2, 5)
e2Psi = sp.Rational(2, 5) if UNTW else sp.Rational(1, 5)*(1 + 4**(-s)); e2Phi1 = sp.Rational(2, 5) if UNTW else sp.Rational(1, 15)*(2**s + 3 + 2**(1 - s))
# zeta Laurent data
g, g1, zp0, zpp0 = sp.symbols('gamma gamma1 zeta1_0 zeta2_0')     # zeta(s)=1/(s-1)+gamma-gamma1(s-1)+..; zeta'(0), zeta''(0)
zeta0 = -sp.Rational(1, 2) + zp0*s + zpp0/2*s**2
zeta1 = 1/(s - 1) + g - g1*(s - 1)
# archimedean Laurent data (symbols): Psi at s=0, Phi1 at s=1, (3,2) double at (0,0)
AP, BP, CP = sp.symbols('A_Psi B_Psi C_Psi')
P0, P1, P2 = sp.symbols('P0 P1 P2')
A, B0, B1, C0, C1, D = sp.symbols('A B0 B1 C0 C1 D')
ZPsi = (AP/s + BP + CP*s)*zeta0*e2Psi
z1 = sp.series(ZPsi, s, 0, 2).removeO().coeff(s, 1)
u = sp.symbols('u')
ZPhi1 = ((P0 + P1*u + P2*u**2)*(1/u + g - g1*u)*e2Phi1.subs(s, 1 + u))
k1 = sp.series(ZPhi1, u, 0, 2).removeO().coeff(u, 1)
Z2 = (A/(sg*ta) + (B0 + B1*ta)/sg + (C0 + C1*sg)/ta + D)*zeta0.subs(s, sg)*zeta0.subs(s, ta)*e2_32
ser = sp.expand(sp.series(sp.series(Z2, sg, 0, 1).removeO(), ta, 0, 1).removeO())
h00 = ser.coeff(sg, 0).coeff(ta, 0)
E0 = sp.expand(h00/4 + k1/4 - z1/8)
log2 = sp.log(2)
E0 = sp.expand(sp.expand_log(E0, force=True))
print("E0 =", sp.collect(E0, [A, B0, B1, C0, C1, D, AP, BP, CP, P0, P1, P2]))
# consistency of first-order data with the one-variable families: residues of Z2 along sigma=0 / tau=0 vs Z(Psi), Z(Psi2)
