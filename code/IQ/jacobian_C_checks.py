"""Jacobian constant for V(C) = binary quartic forms over C, with the Haar
measure of imag_quadratic_secondary.tex §2.1:

  int_G f dg = int_C int_{C^x} int_K f(n(x) a(t) k) |t|_C^{-2} dx d^x t dk,
  dx = 2 d^2x,  d^x t = 2 d^2t/|t|^2,  |t|_C = |t|^2,  vol(K = SU(2)) = 1.

Claims checked:
  (1) L(I,J) = x^3 y - (I/3) x y^3 - (J/27) y^4 has invariants (I,J).
  (2) The holomorphic Jacobian of (xi, I, J) -> exp(xi).L(I,J) at xi = 0,
      in the basis (e,h,f) of sl2 and coefficients (a,b,c,d,e), is J0 = 2/27
      (a constant).
  (3) Haar density at the identity in Lie-algebra coordinates (Lebesgue on
      C^3 in the basis e,h,f): dg = (4/pi) d^6 xi.
  (4) The generic stabilizer in SL2(C) has order 8.
  (5) Hence  int_{V(C)} F df = c_J/8 * int_{C^2} int_G F(g.L(I,J)) dg d^2I d^2J,
      c_J = (pi/4)|J0|^2 = pi/729.
  (6) Independent numerical check of (3) by finite differences of the
      parametrisation (x, r, kappa) -> n(x) a(r) exp(kappa).
"""
import itertools
import numpy as np
import sympy as sp

ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)

x, y, I, J, s = sp.symbols('x y I J s')
def coeffs(f):
    P = sp.Poly(sp.expand(f), x, y)
    return [P.coeff_monomial(x**(4-i) * y**i) for i in range(5)]
def inv(cf):
    a, b, c, d, e = cf
    return (sp.expand(12*a*e - 3*b*d + c**2),
            sp.expand(72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*e*b**2 - 2*c**3))

L = x**3*y - I/3*x*y**3 - J/27*y**4
check("(1) invariants of L(I,J)", inv(coeffs(L)) == (I, J))

# action (g.f)(x,y) = f((x,y) g); derivative along X in sl2
def act(f, M):
    X = M[0, 0]*x + M[1, 0]*y
    Y = M[0, 1]*x + M[1, 1]*y
    return f.subs({x: X, y: Y}, simultaneous=True)
E = sp.Matrix([[0, 1], [0, 0]]); H = sp.Matrix([[1, 0], [0, -1]]); F = sp.Matrix([[0, 0], [1, 0]])
cols = []
for X in (E, H, F):
    cols.append([sp.diff(c, s).subs(s, 0) for c in coeffs(act(L, sp.eye(2) + s*X))])
cols.append([sp.diff(c, I) for c in coeffs(L)])
cols.append([sp.diff(c, J) for c in coeffs(L)])
J0 = sp.simplify(sp.Matrix(cols).T.det())
print("   J0 =", J0)
check("(2) J0 = 2/27 constant", sp.simplify(J0 - sp.Rational(2, 27)) == 0)

# (3) Haar density at identity.  Coordinates of the parametrisation:
# x = x1 + i x2 (dx = 2 dx1 dx2), t = r e^{i theta} (theta absorbed in K),
# kappa in su(2) with the basis iH, E-F, i(E+F), orthonormal for -1/2 tr(XY);
# SU(2) is then the unit S^3, volume 2 pi^2, so dk = dkappa/(2 pi^2) at 1.
# d^x t = 2 (dr/r) dtheta; theta integrates over 2 pi since a(e^{i theta}) in K.
# => dg = 2 * 2 * 2pi * r^{-4} dx1 dx2 (dr/r) dkappa / (2 pi^2)  at r = 1.
haar_param = 2 * 2 * 2*sp.pi / (2*sp.pi**2)          # = 4/pi
# tangent vectors in real coordinates of (xi_e, xi_h, xi_f)
def realvec(z3):
    return [float(sp.re(z)) for z in z3 for _ in [0]] and \
        [v for z in z3 for v in (float(sp.re(z)), float(sp.im(z)))]
tang = [(1, 0, 0), (sp.I, 0, 0), (0, 1, 0), (0, sp.I, 0), (1, 0, -1), (sp.I, 0, sp.I)]
Tm = np.array([realvec(v) for v in tang]).T
detT = abs(np.linalg.det(Tm))
print("   |det tangent map| =", detT, " Haar density =", sp.nsimplify(haar_param / detT))
check("(3) dg = (4/pi) d^6 xi at identity", abs(float(haar_param)/detT - 4/np.pi) < 1e-12)

# (6) finite-difference check of the tangent map of the parametrisation
def expm2(Mx):
    from scipy.linalg import expm
    return expm(Mx)
Ec = np.array([[0, 1], [0, 0]], complex); Hc = np.diag([1, -1]).astype(complex); Fc = Ec.T.copy()
su2 = [1j*Hc, Ec - Fc, 1j*(Ec + Fc)]
def param(p):
    x1, x2, lr, k1, k2, k3 = p
    n = np.array([[1, x1 + 1j*x2], [0, 1]])
    a = np.diag([np.exp(lr), np.exp(-lr)])
    k = expm2(k1*su2[0] + k2*su2[1] + k3*su2[2])
    return n @ a @ k
def logcoords(g):
    from scipy.linalg import logm
    Xi = logm(g)
    return np.array([Xi[0, 1].real, Xi[0, 1].imag, Xi[0, 0].real, Xi[0, 0].imag,
                     Xi[1, 0].real, Xi[1, 0].imag])
h = 1e-6
Jac = np.zeros((6, 6))
for i in range(6):
    dp = np.zeros(6); dp[i] = h
    Jac[:, i] = (logcoords(param(dp)) - logcoords(param(-dp))) / (2*h)
check("(6) finite-difference tangent determinant = 1", abs(abs(np.linalg.det(Jac)) - 1) < 1e-6)
# also check that -1/2 tr makes the su(2) basis orthonormal
G = np.array([[(-0.5*np.trace(A @ B)).real for B in su2] for A in su2])
check("(6b) su(2) basis orthonormal for -1/2 tr", np.allclose(G, np.eye(3)))

# (4) stabilizer order: for random f with roots r1..r4, PGL2 elements permuting
# the roots in double transpositions; lift to SL2 and test g.f = f.
rng = np.random.default_rng(1)
def quartic_from_roots(rts, lc):
    return lc * np.poly(rts)          # coefficients a..e in x (y=1)
def act_num(cf, g):
    # (g.f)(x,1) = f(g11 x + g21, g12 x + g22)
    p = np.array([g[0, 0], g[1, 0]]); q = np.array([g[0, 1], g[1, 1]])
    res = np.zeros(5, complex)
    for i in range(5):
        term = np.array([cf[i]], complex)
        for _ in range(4 - i): term = np.polymul(term, p)
        for _ in range(i): term = np.polymul(term, q)
        term = np.r_[np.zeros(5 - len(term)), term]
        res += term
    return res
def mobius_from_3(src, dst):
    # matrix M (acting z -> (M00 z + M01)/(M10 z + M11)) sending src_i -> dst_i
    def to_std(z):
        z1, z2, z3 = z
        return np.array([[z2 - z3, -z1*(z2 - z3)], [z2 - z1, -z3*(z2 - z1)]])
    return np.linalg.inv(to_std(dst)) @ to_std(src)
count_ok = True
for trial in range(5):
    rts = rng.normal(size=4) + 1j*rng.normal(size=4)
    cf = quartic_from_roots(rts, rng.normal() + 1j*rng.normal())
    # recount distinct
    found = []
    for perm in [(1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0), (0, 1, 2, 3)]:
        M = mobius_from_3(rts[:3], rts[list(perm)][:3])
        for cand in (np.linalg.inv(M).T, M.T, np.linalg.inv(M), M):
            g = cand / np.sqrt(np.linalg.det(cand))
            for sgn in (1, -1):
                gg = sgn*g
                if np.allclose(act_num(cf, gg), cf, rtol=1e-8, atol=1e-8*np.abs(cf).max()):
                    if not any(np.allclose(gg, f2) for f2 in found):
                        found.append(gg)
    count_ok &= (len(found) == 8)
check("(4) generic SL2(C)-stabilizer has order 8 (5 random quartics)", count_ok)

cJ = sp.pi/4 * sp.Abs(J0)**2
print("   c_J = (pi/4)|J0|^2 =", sp.nsimplify(cJ))
check("(5) c_J = pi / 729", sp.simplify(cJ - sp.pi/729) == 0)

print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
