"""Checks for the model calculations of C5 (invariant-grouping-theory.tex).
The checks for the companion paper C6 are in check-invariant-grouping.py.

Each block names the statement it tests.  Run: python3 check-invariant-grouping-theory.py
Requires sympy, mpmath.
"""
import itertools
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
ok = lambda msg: print("PASS", msg)

# ---------------------------------------------------------------------------
# 1. Theorem 4.3 ("An independent check of the sign"), computed from the box
#    integral itself rather than from the moment formula.
#    Omega(s,t) = t^j 1_{[-1,2]}(s - m t); J(sigma,tau) = int_0^sigma int_0^tau.
# ---------------------------------------------------------------------------
def box(sig, tau, m, j):
    # inner s-length at fixed t: |[m t - 1, m t + 2] cap [0, sig]|
    def length(t):
        lo, hi = max(0, m*t - 1), min(sig, m*t + 2)
        return max(0, hi - lo)
    brk = sorted({0, 1/m, (sig - 2)/m, (sig + 1)/m, tau})
    brk = [b for b in brk if 0 <= b <= tau]
    return mp.quad(lambda t: t**j*length(t), brk)

def constant_term(xs, ys, deg):
    # exact polynomial interpolation through deg+1 points, return value at 0
    return mp.mpf(
        sum(ys[i]*mp.fprod([(0 - xs[k])/(xs[i] - xs[k]) for k in range(deg+1) if k != i])
            for i in range(deg+1)))

for m in (mp.mpf(1), mp.mpf(3)/2, mp.mpf(5)/2):
    for j in (0, 1, 2):
        # sector 1: sigma >> m tau; J is a polynomial in tau of degree j+1 there
        taus = [mp.mpf(10 + 3*k) for k in range(j+2)]
        c1 = constant_term(taus, [box(m*t + 50, t, m, j) for t in taus], j+1)
        # sector 2: tau >> sigma/m; polynomial in sigma of degree j+1
        sigs = [mp.mpf(10 + 3*k) for k in range(j+2)]
        c2 = constant_term(sigs, [box(s, s/m + 50, m, j) for s in sigs], j+1)
        paper = (-1)**j*(2**(j+2) - (-1)**(j+2))/(m**(j+1)*(j+1)*(j+2))
        moment = (-1)**j/((j+1)*m**(j+1))*mp.quad(lambda u: u**(j+1), [-1, 2])
        assert abs((c1 - c2) - paper) < 1e-20 and abs(paper - moment) < 1e-20, (m, j, c1-c2, paper)
ok("Thm 4.3 sign check: box-integral intercept difference = paper formula = (4.4) moment, m in {1,3/2,5/2}, j in {0,1,2}")
m = sp.symbols('m', positive=True)
assert sp.simplify(sp.Rational(3, 2)/m - (2**2 - 1)/(m*1*2)) == 0
assert sp.simplify(-sp.Rational(3, 2)/m**2 - (-1)*(2**3 + 1)/(m**2*2*3)) == 0
ok("Thm 4.3 sign check: j=0,1 values 3/(2m), -3/(2m^2)")

# ---------------------------------------------------------------------------
# 2. Example 4.1: density r(s-t) with r = phi', jump N = -int phi, M = 0,
#    and the transition formula (4.2) against the box integral.
# ---------------------------------------------------------------------------
phi = lambda u: mp.e**(-u**2)*(1 + u/2)
r = lambda u: mp.e**(-u**2)*(mp.mpf(1)/2 - 2*u*(1 + u/2))  # = phi'
assert abs(mp.diff(phi, mp.mpf('0.7')) - r(mp.mpf('0.7'))) < 1e-20
M = mp.quad(r, [-mp.inf, 0, mp.inf])
N = mp.quad(lambda u: u*r(u), [-mp.inf, 0, mp.inf])
assert abs(M) < 1e-20 and abs(N + mp.quad(phi, [-mp.inf, mp.inf])) < 1e-20
S = mp.mpf(0)

def box41(sig, tau):
    # int_S^sig ds int_S^tau dt r(s-t) = int over u=s-t of r(u) * (length in t)
    def length(u):
        return max(0, min(tau, sig - u) - S - max(0, -u))
    return mp.quad(lambda u: r(u)*length(u), sorted([S - tau, -2, 0, 2, sig - tau, sig - S]))

def transition(sig, tau):
    d = sig - tau
    return (tau - S)*M + mp.quad(lambda u: u*r(u), [-mp.inf, 0]) \
        - mp.quad(lambda u: (u - d)*r(u), [d, mp.inf])

for sig, tau in [(30, 20), (20, 30), (25, 25.3), (25, 24.1)]:
    assert abs(box41(mp.mpf(sig), mp.mpf(tau)) - transition(mp.mpf(sig), mp.mpf(tau))) < 1e-15
b_plus = box41(mp.mpf(40), mp.mpf(20)) - (20 - S)*M
b_minus = box41(mp.mpf(20), mp.mpf(40)) - (20 - S)*M  # sigma - S = 20 on this side
assert abs((b_plus - b_minus) - N) < 1e-15
ok("Example 4.1: transition formula (4.2) matches the box; intercept jump = N = -int phi with M = 0")

# ---------------------------------------------------------------------------
# 3. Proposition 4.4 (matrix and adjoint vector): D even, positive, and the jump is negative.
# ---------------------------------------------------------------------------
def D(u, cut=40):
    s = mp.mpf(0)
    for xi in range(1, cut):
        for eta in range(1, cut):
            s += (xi*eta)**2*mp.e**(-mp.pi*(mp.e**(-2*u)*xi**2 + mp.e**(2*u)*eta**2))
    return 4*s  # four sign choices

mp.mp.dps = 15
for u in (0.3, 1.1, 2.0):
    assert abs(D(u) - D(-u)) < 1e-12*D(u) and D(u) > 0
jump = mp.quad(lambda u: u*(mp.e**(-u) - mp.e**u)*D(u), [0, 1, 2, 3, 4])
z1 = -mp.quad(lambda u: u*mp.e**(-u)*D(u), [-4, -2, -1, 0, 1, 2, 4])  # Z_W'(1)
assert jump < 0 and abs(jump - (-z1)) < 1e-8*abs(jump)
print("      jump (c=1) =", mp.nstr(jump, 10))
# exponent bookkeeping e^{s+t+2t-2s-2t} = e^{-(s-t)}
s_, t_ = sp.symbols('s t')
assert sp.simplify((s_ + t_ + 2*t_ - 2*s_ - 2*t_) + (s_ - t_)) == 0
ok("Prop 4.4: D even and positive, -z_1 = int_0^inf u(e^-u - e^u) D < 0, mesh factor e^{-u}")
mp.mp.dps = 30

# ---------------------------------------------------------------------------
# 4. Proposition 3.17 / Corollary 3.18 / following Remark: two binary cubics.
# ---------------------------------------------------------------------------
idx = [(i, j) for i in range(3) for j in range(3)]
W = sp.symbols('w00 w01 w02 w10 w11 w12 w20 w21 w22')
w = dict(zip(idx, W))
ww = lambda i, j: w.get((i, j), 0)
c = {(i, j): ww(i, j) - ww(i+1, j) - ww(i, j+1) + ww(i+1, j+1) for (i, j) in idx}

def row(expr):
    return [sp.Poly(expr, *W).coeff_monomial(x) for x in W]

def space(eqs):
    A = sp.Matrix([row(e) for e in eqs])
    return A, A.nullspace()

def mult_algebra_dim(eqs):
    # diagonal multipliers d with d*K subset K: linear conditions on d
    A, K = space(eqs)
    dvars = sp.symbols('d0:9')
    conds = []
    for v in K:
        dv = sp.Matrix([dvars[k]*v[k] for k in range(9)])
        conds += list(A*dv)
    sol = sp.linsolve(conds, dvars)
    (s,) = sol
    free = set().union(*[sp.sympify(x).free_symbols for x in s])
    return len(free), s

eqs = [c[(0, 1)], c[(1, 0)]]
A, K = space(eqs)
assert len(K) == 7
dim, s = mult_algebra_dim(eqs)
assert dim == 3
blocks = {}
for k, val in enumerate(s):
    blocks.setdefault(val, []).append(idx[k])
assert sorted(map(len, blocks.values())) == [1, 1, 7]
assert [(0, 0)] in blocks.values() and [(2, 2)] in blocks.values()
ind = lambda S: sp.Matrix([1 if x in S else 0 for x in idx])
inK = lambda S: all(e == 0 for e in A*ind(S))
S1, S2 = {(0, 1), (1, 1), (1, 0)}, {(0, 1), (0, 2)}
assert inK(S1) and inK(S2) and not inK(S1 & S2)
adm = [S for n in range(10) for S in map(set, itertools.combinations(idx, n)) if inK(S)]
print("      admissible index sets:", len(adm))
ok("Prop 3.17/Cor 3.18: dim K = 7, multiplier algebra dim 3 with blocks {00},{22},rest; {01,11,10} and {01,02} admissible, {01} not")

eqs5 = eqs + [c[(0, 2)], c[(2, 0)]]
A5, K5 = space(eqs5)
assert len(K5) == 5
sol = sp.linsolve(list(A5*sp.Matrix(W)), W)
(s5,) = sol
sw = dict(zip(W, s5))
assert sw[w[(0, 2)]] == sw[w[(1, 2)]] and sw[w[(2, 0)]] == sw[w[(2, 1)]]
assert sw[w[(0, 1)]] == sw[w[(1, 1)]] == sw[w[(1, 0)]]
# closed under pointwise product and contains 1 => algebra of dim 5
for u_ in K5:
    for v_ in K5:
        assert all(e == 0 for e in A5*sp.Matrix([u_[k]*v_[k] for k in range(9)]))
assert all(e == 0 for e in A5*sp.ones(9, 1))
ok("Remark after Cor 3.18: c02=c20=0 added gives w02=w12, w20=w21, w01=w11=w10; dim 5, closed under products")

# rates of the three cusp spaces and the zero-rate product exponentials
rates = {0: -2, 1: -2 + 3, 2: -2 + 3 + 1}
assert list(rates.values()) == [-2, 1, 2]
zero_rate = [(a, b) for a in rates for b in rates
             if rates[a]*rates[b] < 0 and 2 not in (a, b)]  # mean of last space vanishes
assert sorted(zero_rate) == [(0, 1), (1, 0)]
ok("Prop 3.17 proof: rates -2,1,2; only e^{-2T1+T2}, e^{T1-2T2} can reach rate zero")

# ---------------------------------------------------------------------------
# 5. Example (binary forms) in Section 5: quintic v^3 u^2.
# ---------------------------------------------------------------------------
a, b, cc, x, tt, lam = sp.symbols('a b c x t lam', nonzero=True)
u, v = sp.symbols('u v')
f = v**3*(a*u**2 + b*u*v + cc*v**2)

def coeffs(F):
    P = sp.Poly(sp.expand(F), u, v)
    return [P.coeff_monomial(u**2*v**3), P.coeff_monomial(u*v**4), P.coeff_monomial(v**5)]

inv = lambda A, B, C: (C - B**2/(4*A))/A**5
for F in (f.subs(u, u + x*v), f.subs({u: tt*u, v: v/tt}, simultaneous=True)):
    A_, B_, C_ = coeffs(F)
    assert sp.simplify(inv(A_, B_, C_) - inv(a, b, cc)) == 0
A_, B_, C_ = coeffs(lam*f)
assert sp.simplify(inv(A_, B_, C_) - lam**-4*inv(a, b, cc)) == 0
assert 2 - (3 - 1) - (5 - 1) == -4
ok("Sec 5 binary forms example: (c-b^2/4a)/a^5 Borel-invariant, scalar weight -4 = d")

# ---------------------------------------------------------------------------
# 6. Formula (3.2) [eq:B2] of the boundary formula (Prop 3.8): the box
#    integral int_R^inf x^n e^{-(z l - e) x} dx in closed form.
# ---------------------------------------------------------------------------
xx, R, zl, e_, n = sp.symbols('x R z e n', positive=True)
for nn in range(4):
    lhs = sp.integrate(xx**nn*sp.exp(-(zl - e_)*xx), (xx, R, sp.oo), conds='none')
    rhs = sp.exp(-(zl - e_)*R)*sum(sp.factorial(nn)/sp.factorial(k)*R**k/(zl - e_)**(nn - k + 1)
                                   for k in range(nn + 1))
    assert sp.simplify(lhs - rhs) == 0
ok("(3.2) [eq:B2] tail integrals int_R^inf x^n e^{-(z l - e) x} dx (n<=3)")

print("all C5 checks passed")
