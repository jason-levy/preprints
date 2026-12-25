#!/usr/bin/env python3
"""Checks for B5, "Binary quartic forms: mean squares and logarithmic terms in sharp counts".

Checks the constants A_i, B_i (periods 128/5, 64/5, 72.3812423), c_1, c_2,
the floor 25A^2/32 of the numerical section, the invariants of the strip,
M-section, depressed and section forms and of squares of quadratics, the
square-root count rho_n(m) << sqrt(m) of section 7, the Hessian determinants
det J'' ~ IJ and det (log|J|)'' ~ IJ^{-4}, and two exponent identities.

Run:  python3 b5_constants_checks.py      (numpy, scipy, sympy)
Every check asserts; the script prints PASS lines.
"""
from fractions import Fraction as F
import math, random
import numpy as np
import sympy as sp
from scipy import integrate, special

zeta2, zeta3 = math.pi**2 / 6, float(sp.zeta(3))
zeta_half = float(sp.zeta(sp.Rational(1, 2)))
ok = lambda msg: print("PASS", msg)

# ---------------------------------------------------------------- B5 constants
# B1 (9.3): A_i = 2 zeta(2)/(27 sigma_i) (1+n_i/2) * area, B_i = zeta(1/2)/(54 sigma_i) * int Pi_i.
area_pos = F(8, 5)                    # {H<1, Delta>0} = {0<I<1, |J|<2 I^{3/2}}
area_neg = F(8) - area_pos            # |I|<1, |J|<2 has area 8
assert area_neg == F(32, 5)
sig = {"0": 4, "1": 2, "2": 4}
n = {"0": 4, "1": 2, "2": 0}
A = {i: F(2, 27 * sig[i]) * (1 + F(n[i], 2)) * (area_pos if i != "1" else area_neg) for i in sig}
assert A == {"0": F(12, 135), "1": F(64, 135), "2": F(4, 135)}, A
ok("A_i = zeta(2)/135 * (12, 64, 4)  [B1 (9.3)]")


def roots(I, J):
    return np.sort_complex(np.roots([1, 0, -I / 3, -J / 27]))


def omega(I, J):
    """Omega(E^{I,J}) = int_{E(R), y>0} dx/y for y^2 = x^3 - I x/3 - J/27."""
    r = roots(I, J)
    if np.all(abs(r.imag) < 1e-12 * (1 + abs(r))):
        e1, e2, e3 = sorted(r.real)
        m = (e2 - e1) / (e3 - e1)
        return 4 * special.ellipk(m) / math.sqrt(e3 - e1)   # both components
    e = r[abs(r.imag) == min(abs(r.imag))][0].real
    b = [z for z in r if abs(z.imag) > 1e-12][0]
    Aq = abs(e - b)
    m = 0.5 - (e - b.real) / (2 * Aq)
    return 2 * special.ellipk(m) / math.sqrt(Aq)


def omega_direct(I, J):
    """Direct quadrature (x = e + u^2 on the unbounded component, sine sub on the oval)."""
    r = roots(I, J)
    real = sorted(z.real for z in r if abs(z.imag) < 1e-9)
    p = lambda x: x**3 - I * x / 3 - J / 27
    e = real[-1]
    tot = integrate.quad(lambda u: 2 / math.sqrt(max(p(e + u * u) / (u * u), 1e-300)) if u > 0
                         else 2 / math.sqrt(3 * e * e - I / 3), 0, np.inf, limit=400)[0]
    if len(real) == 3:
        e1, e2, e3 = real
        tot += integrate.quad(lambda t: 2 / math.sqrt(e3 - (e1 + (e2 - e1) * math.sin(t)**2)),
                              0, math.pi / 2)[0]
    return tot


random.seed(1)
for _ in range(20):
    I, J = random.uniform(-1, 1), random.uniform(-2, 2)
    if abs(4 * I**3 - J**2) < 1e-3:
        continue
    assert abs(omega(I, J) - omega_direct(I, J)) < 1e-7 * omega(I, J), (I, J)
ok("closed-form periods agree with direct quadrature")


def period_integral(kind):
    def inner(J):
        I0 = (J * J / 4) ** (1 / 3)
        if kind == "neg":       # Delta<0: Pi_1 = Om(I,J)+Om(I,-J)
            f, a, b = (lambda I: omega(I, J) + omega(I, -J)), -1, I0
        elif kind == "pos0":    # Delta>0, type 0
            f, a, b = (lambda I: omega(I, J) + omega(I, -J)), I0, 1
        else:                   # Delta>0, type 2+: Om(I,J) only
            f, a, b = (lambda I: omega(I, J)), I0, 1
        return integrate.quad(f, a, b, limit=200, epsabs=1e-10)[0]
    return integrate.quad(inner, -2, 2, points=[0], limit=200, epsabs=1e-9)[0]


Cneg, Cpos0, Cpos2 = (period_integral(k) for k in ("neg", "pos0", "pos2"))
print(f"     int_(H<1,D<0) Pi_1 = {Cneg:.9f};  int_(D>0) Pi_0 = {Cpos0:.9f};  int Pi_2+ = {Cpos2:.9f}")
assert abs(Cpos0 - 128 / 5) < 1e-5 and abs(Cpos2 - 64 / 5) < 1e-5
assert abs(Cneg - 72.381242277) < 1e-5
ok("B_0 = zeta(1/2)/216*128/5 = 16 zeta(1/2)/135, B_2+ = 8 zeta(1/2)/135")
ok("B_1 = zeta(1/2)/108 * 72.3812423  (agrees with P_1 of A1 Section 7)")
assert abs(zeta_half / 216 * Cpos0 - 16 * zeta_half / 135) < 1e-6

# c_1 (B3 Theorem 3.1)
a = float(sp.nsolve(sp.Symbol("a")**3 + 3 * sp.Symbol("a") - 2, 0.6))
K1 = 6 * (a**3 / 9 + a - 2 / 9 + 2 / 3 * math.log(2 / a))
c1 = zeta2 / (18 * zeta3) * (K1 / 6)
assert abs(c1 - 0.09156402866) < 1e-10 and abs(c1 - zeta2 * K1 / (108 * zeta3)) < 1e-15
ok(f"c_1 = {c1:.11f} = U_1 of B3 Thm 3.1")
c2 = math.pi**2 / (324 * zeta3)
assert abs(c2 - 0.0253414) < 1e-6
ok(f"c_2 = pi^2/(324 zeta(3)) = {c2:.7f} (B3 Thm 3.1 definite constant)")
assert abs(integrate.quad(lambda t: t, 1, 2)[0] - 1.5) < 1e-14
ok("Corollary limit constant int_1^2 u du = 3/2")

# lower-bound floor for the numerical table
floor = 0.78125 * (4 * zeta2 / 135) ** 2
assert abs(floor - 0.0018558) < 1e-6
ok(f"lower-bound floor 0.78125*A^2 = {floor:.6f} (< observed 0.0036..0.0069)")

# ---------------------------------------------------------------- invariants
a_, b_, c_, d_, e_ = sp.symbols("a b c d e")
x, y = sp.symbols("x y")
Iq = lambda a, b, c, d, e: 12 * a * e - 3 * b * d + c**2
Jq = lambda a, b, c, d, e: 72 * a * c * e + 9 * b * c * d - 27 * a * d**2 - 27 * e * b**2 - 2 * c**3


def coeffs(f):
    P = sp.Poly(sp.expand(f), x, y)
    return [P.coeff_monomial(x**(4 - k) * y**k) for k in range(5)]


# B5 strip (M-section family x^4 + s x^2y^2 + y^4): J/I^{3/2} <= 2 with equality at s = 2
s = sp.Symbol("s", real=True)
r = sp.simplify(Jq(1, 0, s, 0, 1) / Iq(1, 0, s, 0, 1) ** sp.Rational(3, 2))
grid = np.linspace(-1.9, 6, 2000)
vals = [float(r.subs(s, t)) for t in grid]
assert max(vals) <= 2 + 1e-12 and abs(float(r.subs(s, 2)) - 2) < 1e-12
ok("max_s J/I^{3/2}(x^4+s x^2y^2+y^4) = 2 at s=2  [B5 Lemma strip]")
# M-section lambda(eps x^4 + x^2y^2 + y^4)
lam, eps = sp.symbols("lambda epsilon")
cf = coeffs(lam * (eps * x**4 + x**2 * y**2 + y**4))
assert sp.expand(Iq(*cf) - lam**2 * (1 + 12 * eps)) == 0
assert sp.expand(Jq(*cf) - lam**3 * (72 * eps - 2)) == 0
ok("M-section invariants I = lam^2(1+12eps), J = lam^3(72eps-2)")
# depressed invariants (B5 (ball)): a=A0, b=0, c=p, d=q, e=d
A0, p, q, dd = sp.symbols("A0 p q dd")
I_dep = Iq(A0, 0, p, q, dd)
assert sp.expand(I_dep - (12 * A0 * dd + p**2)) == 0
assert sp.expand(Jq(A0, 0, p, q, dd) - (6 * I_dep * p - 8 * p**3 - 27 * A0 * q**2)) == 0
ok("depressed invariants I=12A0 d+p^2, J=6Ip-8p^3-27A0 q^2")
# type-1 jump section L(I,J) = x^3y - I xy^3/3 - J y^4/27
Ii, Jj = sp.symbols("I J")
cf = coeffs(x**3 * y - Ii * x * y**3 / 3 - Jj * y**4 / 27)
assert sp.simplify(Iq(*cf) - Ii) == 0 and sp.simplify(Jq(*cf) - Jj) == 0
ok("section L(I,J) has invariants (I,J)")

# squares of quadratics (B5 Lemma loc, low lambda): I(q^2) = disc^2 != 0, J = -2 disc^3 sign-adjusted
qa, qb, qc = sp.symbols("qa qb qc")
cf = coeffs((qa * x**2 + qb * x * y + qc * y**2)**2)
dq = 4 * qa * qc - qb**2
assert sp.expand(Iq(*cf) - dq**2) == 0 and sp.expand(Jq(*cf) - 2 * dq**3) == 0
ok("I(q^2) = (4ac-b^2)^2, J(q^2) = 2(4ac-b^2)^3: squares of irreducible quadratics have I != 0")
# a root of multiplicity >= 3 forces I = J = 0
uu, vv_ = sp.symbols("uu vv")
cf = coeffs(x**3 * (uu * x + vv_ * y))
assert Iq(*cf) == 0 and Jq(*cf) == 0
ok("x^3(ux+vy) has I = J = 0")

# rho_n(m) = #{c mod m : c^2 = n mod m} (B5 section 7)
def rho(n, m):
    return sum(1 for c in range(m) if (c * c - n) % m == 0)
for p in (5, 7, 11, 13):
    for e in range(1, 5 if p < 11 else 4):
        m = p**e
        worst = max(rho(n, m) for n in range(m))
        assert worst <= p ** (e / 2) + 1e-9, (p, e, worst)
ok("rho_n(p^e) <= p^{e/2} for p in {5,7,11,13}, all n")
worst23 = max(rho(n, p**e) / p ** (e / 2) for p in (2, 3) for e in range(1, 9) for n in range(p**e))
assert worst23 <= 4
ok(f"rho_n(p^e)/p^(e/2) <= {worst23:.3f} for p = 2, 3, e <= 8 (bounded factor)")

# B5 matrix model Hessian: det Hess(log J) proportional to I J^{-4} 
def basis():
    B = []
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        E = np.zeros((3, 3)); E[i, j] = E[j, i] = 1; B.append(E)
    B.append(np.diag([1, -1, 0.])); B.append(np.diag([1, 1, -2.]))
    return B


Bs = basis()


def hess(fun, X, h=1e-4):
    H = np.zeros((5, 5))
    for i in range(5):
        for j in range(5):
            H[i, j] = (fun(X + h * Bs[i] + h * Bs[j]) - fun(X + h * Bs[i] - h * Bs[j])
                       - fun(X - h * Bs[i] + h * Bs[j]) + fun(X - h * Bs[i] - h * Bs[j])) / (4 * h * h)
    return H


rat_J, rat_L = [], []
rng = np.random.default_rng(3)
for _ in range(6):
    M = rng.normal(size=(3, 3)); X = (M + M.T) / 2; X -= np.trace(X) / 3 * np.eye(3)
    I0, J0 = np.trace(X @ X) / 6, np.linalg.det(X)
    rat_J.append(np.linalg.det(hess(np.linalg.det, X)) / (I0 * J0))
    rat_L.append(np.linalg.det(hess(lambda Y: math.log(abs(np.linalg.det(Y))), X)) / (I0 * J0**-4))
assert np.ptp(rat_J) < 1e-4 * abs(np.mean(rat_J)) and np.ptp(rat_L) < 1e-4 * abs(np.mean(rat_L))
print(f"     det Hess J/(IJ) = {np.mean(rat_J):.4f},  det Hess log|J| /(I J^-4) = {np.mean(rat_L):.4f}")
ok("det Hess J ~ IJ, det Hess log|J| ~ I J^{-4} (both in the same Gram basis)")

# ---------------------------------------------------------------- B5 exponents
assert F(141, 160) < 1 and F(5, 4) == F(1, 2) + 1 - F(1, 4)
ok("B5 exponent identities 141/160<1, 5/4 = 1/2+1-1/4")

print("ALL B5 CHECKS PASSED")
