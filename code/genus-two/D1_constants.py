# Constants in the Y^12 log Y coefficient (Thm. log1).
# (A) 2-adic factors e_2(s) = (1-2^-s) Z_2(psi_2, s) from the cell structure of the 15 lattices kV(Z_2)^dual
#     (cells t_w = (2^a,2^b), sizes 1,2,4,8, weight N_w*delta_B(t_w)); identity lattice: a in Z_2 (2e1), b,lambda in Z_2/2
#     (e1+e2, e1), C in Z_2 (2e2).  Check e_2(s0) = 2/5 for all three and the cancellation of log 2 in D_1.
# (B) archimedean Laurent data of gamma(s)|x|^-s checked on Gaussians; assembly of c_1; Gaussian value.
import sympy as sp, mpmath as mp
s = sp.symbols('s'); L2 = sp.log(2)
cells = [((0, 0), 1), ((0, 1), 2), ((1, 0), 4), ((1, 1), 8)]
dB = lambda a, b: sp.Rational(1, 2)**(3*a + b)
def e2(vol, m, s0=0):            # vol(a,b): fibre volume of the cell lattice, m(a,b): valuation shift of the Tate coordinate
    return sp.simplify(sum(N*vol(a, b)*2**(-m(a, b)*s) for (a, b), N in cells)/15)
E311 = e2(lambda a, b: 2*dB(a, b), lambda a, b: a - 1)          # Tate coordinate lambda (weight e1), fibre L (vol 2 delta_B)
EPsi = e2(lambda a, b: 2*dB(a, b), lambda a, b: 2*b)            # Tate coordinate C (weight 2e2)
EPh1 = e2(lambda a, b: sp.Rational(1, 4)**a, lambda a, b: a + b - 1)   # Tate coordinate b (weight e1+e2), fibre a (weight 2e1)
lg = lambda e, s0: sp.nsimplify(sp.simplify(sp.diff(e, s).subs(s, s0)/e.subs(s, s0)/L2))
print("(A) e2_311 =", sp.factor(E311), "  e2_Psi =", sp.factor(EPsi), "  e2_Phi1 =", sp.factor(EPh1))
print("    values at s0:", E311.subs(s, 0), EPsi.subs(s, 0), EPh1.subs(s, 1), "  (all must be 2/5 = 2 R_L)")
eps311, epsPsi, eps1 = lg(E311, 0), lg(EPsi, 0), lg(EPh1, 1)
print("    log-derivatives / log 2:", eps311, epsPsi, eps1,
      "  weighted in D_1:", sp.Rational(-1, 4)*eps311 - sp.Rational(1, 8)*epsPsi + sp.Rational(1, 4)*eps1)
# (B) archimedean: gamma(s)|x|^-s = FT of |lambda|^{s-1}; test on phi = exp(-pi x^2): int gamma(s)|x|^-s phi = pi^{-s/2} Gamma(s/2)
mp.mp.dps = 30
g = lambda t: mp.pi**(-t/2)*mp.gamma(t/2)
Pf = 2*(mp.quad(lambda x: (mp.exp(-mp.pi*x*x) - 1)/x, [0, 1]) + mp.quad(lambda x: mp.exp(-mp.pi*x*x)/x, [1, mp.inf]))
Ilog = 2*mp.quad(lambda x: mp.log(x)*mp.exp(-mp.pi*x*x), [0, mp.inf])
h = mp.mpf('1e-12')
pred0 = -2*Ilog - 2*mp.euler - 2*mp.log(2*mp.pi)                      # constant term at s=0 (phi(0)=1)
pred1 = -(Pf/2 + (mp.log(2*mp.pi) + mp.euler))                       # d/ds at s=1
print("(B) s=0 constant: Gaussian %s  predicted %s" % (mp.nstr(g(h) - 2/h, 12), mp.nstr(pred0, 12)))
print("    s=1 derivative: Gaussian %s  predicted %s" % (mp.nstr(mp.diff(g, 1), 12), mp.nstr(pred1, 12)))
# assembly (K_c densities, F = F_L,inf, e0 = F_L,fin):  Z311 = e0[I_l + (gamma - eps311 log2) F],  Z0_Psi = e0[I_C + (gamma - epsPsi log2) F],
#   Z1 = e0[-P/2 + (eps1 log2 - log 2pi) F];   D_1 = Z311/4 + Z1/4 + Z0_Psi/8 = e0[E/8 + const*F]
ga, l2p = sp.EulerGamma, sp.log(2*sp.pi)
const = sp.Rational(1, 4)*(ga - eps311*L2) + sp.Rational(1, 4)*(eps1*L2 - l2p) + sp.Rational(1, 8)*(ga - epsPsi*L2)
c1 = sp.simplify(8*const)        # N_b coefficient = 5*4*D_1^c with e0 = (2/5) vol  ->  vol*int Phi (E + c1 D2hat)
print("    const per F_L:", sp.simplify(const), "   => c_1 = 8*const =", c1, "=", sp.N(c1, 10))
# Gaussian value: int Phi E = (2L_l + L_C - 2L_t)/2 + F(-gamma/2 - 3 log2 - log(pi)/2), with 2L_l+L_C-2L_t = 0 for the Frobenius Gaussian
F = 1/sp.sqrt(2)
gaussE = F*(-ga/2 - 3*L2 - sp.log(sp.pi)/2)
tot = sp.simplify(gaussE + c1*F)
print("    Gaussian: int Phi E =", sp.N(gaussE, 8), "; Y^12 log Y coefficient / vol =", sp.simplify(tot), "=", sp.N(tot, 10),
      "; ratio to log^2 coefficient (F/2):", sp.simplify(tot/(F/2)))
