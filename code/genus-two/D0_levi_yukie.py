# Levi constants = Yukie constant terms.  Ansatz (H1),(H2): M_b = kappa*Z + c1*T + c2*T0, where Z = Yukie's zeta over k-stable forms,
# T = d/ds1 T(R0 Phi, s, s1)|_{s1=0}, T0 = T(R0 Phi, s, 0) (split slice, weighted / unweighted), kappa, c1, c2 universal constants.
# Yukie: Z = Z_ad + T/2.  Our proven principal part: M_b = kappa_tot * PP(Z_ad) with kappa_tot = 1/2 at s=2 [(2,2,1)],
# = 1 at s=1 [(3,1,1)].  Distributions are symbols; we impose vanishing of the principal part of M_b - kappa_tot*Z_ad.
import sympy as sp
u = sp.symbols('u')                     # u = s - s0
k, c1, c2 = sp.symbols('kappa c1 c2')
# ---- (2,2,1), s0 = 2:  I = int_{Y0} Phi (= Sigma_{1,(-1)}(R1 hatPhi) = T_P(2,0)); S0 = Sigma_{1,(0)}(R1 hatPhi) depends on Phi OFF Y0;
#      T has double pole -I/u^2 (from zeta'(s-1) T_P(s,0)) and simple pole t1 (functional of Phi|Y0 only); T0 = T_P(s,0) zeta(s-1): I/u
I, S0, t1 = sp.symbols('I S0 t1')
PP_Zad = sp.Rational(1, 2)*(-I/u**2 + S0/u)
PP_T = -I/u**2 + t1/u
PP_T0 = I/u
PP_Z = PP_Zad + PP_T/2
diff = sp.expand(k*PP_Z + c1*PP_T + c2*PP_T0 - sp.Rational(1, 2)*PP_Zad)
eqs = [diff.coeff(u, -2).coeff(I), diff.coeff(u, -1).coeff(S0), diff.coeff(u, -1).coeff(t1), diff.coeff(u, -1).coeff(I)]
print("(2,2,1):", sp.solve(eqs, [k, c1, c2], dict=True), " -> M_b = (1/2) Z_ad exactly")
# ---- (3,1,1), s0 = 1:  J = int_{Y1} Psi; S1 = Sigma_{1,(0)}(R1 Psi) (GLOBAL Tate constant, not a local weighted integral of Psi|Y1);
#      T double pole -J/u^2*a, simple pole (a1*J + w1), w1 = height-log weighted integral over Y1; T0 = residue b*J (a,b != 0 constants)
J, S1, w1, a, a1, b = sp.symbols('J S1 w1 a a1 b')
PP_Zad = -sp.Rational(1, 2)*(J/u**2 + S1/u)
PP_T = -a*J/u**2 + (a1*J + w1)/u
PP_T0 = b*J/u
PP_Z = PP_Zad + PP_T/2
diff = sp.expand(k*PP_Z + c1*PP_T + c2*PP_T0 - PP_Zad)
eqs = [diff.coeff(u, -2).coeff(J), diff.coeff(u, -1).coeff(S1), diff.coeff(u, -1).coeff(w1), diff.coeff(u, -1).coeff(J)]
print("(3,1,1):", sp.solve(eqs, [k, c1, c2], dict=True), " -> M_b' = Z_ad exactly")
# ---- constant terms from Yukie Thm 4.2 (trivial characters); check CT_{s=2} Z_ad(Phi) = CT_{s=1} Z_ad(hatPhi) symbolically
s = sp.symbols('s')
Zp, Zph, Tp, Tph, V2, P0, Ph0, Sm1, S0_, Sm1h, S0h = sp.symbols('Zp Zph Tp Tph V2 Phi0 hatPhi0 Sm1 S0 Sm1h S0h')
def Zad(Zp_s, Zph_3s, Tp_s, Tph_3s, P0, Ph0, Sm1h, S0h, Sm1, S0_):
    return (Zp_s + Zph_3s - (Tp_s + Tph_3s)/2 + V2*(Ph0/(s - 3) - P0/s)
            + (-Sm1h/(s - 2)**2 + S0h/(s - 2))/2 - (Sm1/(s - 1)**2 + S0_/(s - 1))/2)
CT = lambda e, s0: sp.series(e, s, s0, 1).removeO().subs(s, s0) if False else sp.limit(e - sum(sp.residue(e*(s - s0)**(j - 1), s, s0)/(s - s0)**j for j in (1, 2)), s, s0)
A_, B_, C_, D_ = sp.symbols('Zplus_Phi_2 Zplus_hatPhi_1 Tplus_Phi_2 Tplus_hatPhi_1')
e2 = Zad(A_, B_, C_, D_, P0, Ph0, Sm1h, S0h, Sm1, S0_)
e1 = Zad(B_, A_, D_, C_, Ph0, P0, Sm1, S0_, Sm1h, S0h)      # Phi -> hatPhi (hat hat Phi = Phi for even Phi)
ct2, ct1 = sp.simplify(CT(e2, 2)), sp.simplify(CT(e1, 1))
print("CT_{s=2} Z_ad(Phi)    =", ct2)
print("CT_{s=1} Z_ad(hatPhi) = CT_{s=2} Z_ad(Phi):", sp.simplify(ct2 - ct1) == 0)
