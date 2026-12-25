#!/usr/bin/env python3
"""Checks for IQ, "Secondary terms in the sharp count of binary quartic forms
over imaginary quadratic fields": marked roots and exponent bookkeeping.

Checks the marked-form invariants and Delta(Wg) = b^2 Delta(g), the family
(ux+vy)(x^3+y^3), the marked-mass summand and N_red = 2 C_k S_2(2) X^{5/6},
H(f) >= 1/64, the exponents of Lemma wall and of the summation (15/22,
41/66, 43/66), the marked-root powers 11/18, 7/12, 5/9 and the planar disc
discrepancy U^{2/3}.

Run:  python3 marked_root_checks.py      (sympy)
Every check asserts; the script prints PASS lines.
"""
from fractions import Fraction as F
import sympy as sp

ok = lambda msg: print("PASS", msg)

a_, b_, c_, d_, e_ = sp.symbols("a b c d e")
x, y = sp.symbols("x y")
Iq = lambda a, b, c, d, e: 12 * a * e - 3 * b * d + c**2
Jq = lambda a, b, c, d, e: 72 * a * c * e + 9 * b * c * d - 27 * a * d**2 - 27 * e * b**2 - 2 * c**3


def coeffs(f):
    P = sp.Poly(sp.expand(f), x, y)
    return [P.coeff_monomial(x**(4 - k) * y**k) for k in range(5)]



# ---------------------------------------------------------------- IQ
# marked-root invariants and discriminant (IQ section "Marked roots")
cf = [0, b_, c_, d_, e_]
assert sp.expand(Iq(*cf) - (c_**2 - 3 * b_ * d_)) == 0
assert sp.expand(Jq(*cf) - (9 * b_ * c_ * d_ - 27 * b_**2 * e_ - 2 * c_**3)) == 0
disc3 = sp.discriminant(b_ * x**3 + c_ * x**2 + d_ * x + e_, x)
assert sp.expand((4 * Iq(*cf)**3 - Jq(*cf)**2) / 27 - b_**2 * disc3) == 0
ok("marked form: I=c^2-3bd, J=9bcd-27b^2e-2c^3, Delta(Wg)=b^2 Delta(g)")
u, v = sp.symbols("u v")
cf = coeffs((u * x + v * y) * (x**3 + y**3))
assert sp.expand(Iq(*cf) - 9 * u * v) == 0 and sp.expand(Jq(*cf) + 27 * (u**3 + v**3)) == 0
ok("(ux+vy)(x^3+y^3): I=9uv, J=-27(u^3+v^3)")
# marked-mass summand: (9|b|^2/n^2)(pi U^2 n^2/v)(pi R^2 n^4/v), U=T/(3|b|), R=2S/(27|b|^2)
T, S, B, nn, vv = sp.symbols("T S B n v", positive=True)
summand = (9 * B**2 / nn**2) * (sp.pi * (T / (3 * B))**2 * nn**2 / vv) * (sp.pi * (2 * S / (27 * B**2))**2 * nn**4 / vv)
assert sp.simplify(summand - 4 * sp.pi**2 * T**2 * S**2 * nn**4 / (729 * vv**2 * B**4)) == 0
ok("marked-mass summand 4 pi^2 T^2 S^2 n^4/(729 v^2 |b|^4)")
D = sp.Symbol("D", positive=True)
Nred = 4 * sp.pi**2 * T**2 * S**2 / (729 * (sp.sqrt(D) / 2)**2)
Ck = 2 * 4 * sp.pi**2 / (729 * D)          # A_k(1_{H<1}) with iint = 4 pi^2, coefficient of zeta_k(2)
assert sp.simplify(Nred - 2 * Ck * T**2 * S**2) == 0
ok("N_red = 16 pi^2 S_2(2)/(729 D) X^{5/6} = 2 C_k S_2(2) X^{5/6}, C_k = 8 pi^2/(729 D)")
# H >= 1/64 for integral forms over O_k: 4|I|^3+|J|^2 >= 1 => max(|I|^3,|J|^2/4) >= 1/8
assert F(1, 8)**2 == F(1, 64)
ok("H(f) >= 1/64")
# exponents (Y-powers), L = Y^{1/12}, M1 = Y^{alpha}, delta = Y^{-1/12-alpha}
al = F(3, 44)
assert F(3, 8) + F(9, 2) * al == F(3, 4) - al == F(15, 22)
assert F(5, 12) + 3 * al == F(41, 66) and F(7, 12) + al == F(43, 66)
assert F(1, 12) + al == F(5, 33) and F(5, 6) - F(5, 33) == F(15, 22)
assert max(F(41, 66), F(43, 66)) < F(15, 22)
L, Mm = sp.symbols("L M", positive=True)
assert sp.simplify(L**10 * (L * Mm)**sp.Rational(-11, 2) * Mm**10 - (L * Mm)**sp.Rational(9, 2)) == 0
assert sp.simplify(L**10 * (L * Mm)**sp.Rational(-11, 2) * (L * Mm)**sp.Rational(1, 2) * Mm**8 - L**5 * Mm**3) == 0
ok("IQ shell exponents 15/22, 41/66, 43/66, smoothing 5/6-5/33=15/22")
# Lemma wall: M^{10} sum_N (MN)^{-6} N^{11} with N <= M^{1/2} -> M^{13/2}; wallsing ratios
assert F(10) - 6 + F(5, 2) == F(13, 2)
assert -1 + F(3, 4) == F(-1, 4)            # M^{-1} w^{-1/2} at w = M^{-3/2}
assert F(8) + F(1, 2) == F(17, 2) and F(17, 2) == 5 + F(7, 2)
ok("Lemma wall exponents 13/2, -1/4, 17/2 = 5 + 7/2")
# marked roots: X^{11/18} bookkeeping, T=X^{1/6}, S=X^{1/4}, B=X^{1/9}
TT, SS, BB = F(1, 6), F(1, 4), F(1, 9)
assert 2 * SS + F(2, 3) * TT == F(11, 18)               # S^2 T^{2/3}
assert 2 * TT + 2 * SS - 2 * BB == F(11, 18)             # tail T^2S^2/B^2
assert 2 * TT + SS == F(7, 12) < F(11, 18)               # e-count error T^2 S
assert 1 - 4 * BB == F(5, 9) and F(1, 3) + F(5, 18) == F(11, 18) and F(5, 9) < F(11, 18)
assert F(11, 18) < F(15, 22)
assert 2 * BB < SS                                         # R = 2S/(27|b|^2) >= 1 for |b| <= B
assert BB < TT                                             # U = T/(3|b|) >= 1
ok("IQ marked-root exponents 11/18, 7/12, 5/9 and radii >= 1 on |b| <= B")
# disc discrepancy U h + U^{1/2} h^{-1/2} at h = U^{-1/3}
assert 1 - F(1, 3) == F(1, 2) + F(1, 6) == F(2, 3)
ok("planar disc discrepancy U^{2/3}")
print("ALL IQ MARKED-ROOT CHECKS PASSED")
