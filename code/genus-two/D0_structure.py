# Y^12 constant term D_0: per-orbit constant parts q0_O via Mellin residues (same conventions as log2_regions.py (G),(H)),
# with the non-elementary Levi constants beta0 (2,2,1) and beta0' (3,1,1) kept symbolic.  Checks:
#  (1) the T-dependent parts reproduce q2_O, q1_O of Props q2, q1_32, D1red, q1_311;  (2) they FORCE the principal
#  parts of the Mellin transforms of the X-regularized Levi periods b, b';  (3) assembly D0 = sum_O q0_O;
#  (4) second-order dilation covariance  D0(f_c) = c^-2 (D0 + D1 l + D2 l^2),  l = log c, per orbit and in total.
import sympy as sp
sg, tau, T1, T2, l, W = sp.symbols('sigma tau T1 T2 l W')
F = sp.symbols('F_L')
a0, a1, a2 = sp.symbols('a0 a1 a2')      # Z(Psi2,s) = -F/s + a0 + a1 s + a2 s^2,  Psi2 = Phi32(.,0),  a0 = Z311
z0, z1, z2 = sp.symbols('z0 z1 z2')      # Z(Psi,s)  = -F/s + z0 + z1 s + z2 s^2,  Psi  = Phi32(0,.)
k0, k1, k2 = sp.symbols('k0 k1 k2')      # Z(Phi1,1+s) = F/s + k0 + k1 s + k2 s^2,  k0 = Z^(1)(Phi1)
h00, h10, h01 = sp.symbols('h00 h10 h01')  # regular part of the (3,2) double Tate integral at (0,0)
bm2, bm1, b0 = sp.symbols('beta_m2 beta_m1 beta_0')     # Mellin (in w) of b  [(2,2,1)]
cm2, cm1, c0 = sp.symbols('betap_m2 betap_m1 betap_0')  # Mellin (in h1) of b' [(3,1,1)]
N = 6
def pp(M, k, Lv, var=sg):   # polynomial part of the k-fold iterated integral int^{Lv} of a function with Laplace transform M
    return sp.expand(sp.residue(sp.expand(M)*sp.exp(var*Lv)/var**k, var, 0))
def series0(expr, var, n=N):
    return sp.series(expr, var, 0, n).removeO()
# ---- Mellin transforms (chi = 1 only; Prop. D1two) ----
def Z2(s, t, sh=0):          # (3,2) double Tate, Laurent at (0,0); sh = dilation log c (e^{-(s+t) l})
    A = -z0 - z1*t - z2*t**2; B = -a0 - a1*s - a2*s**2
    return sp.exp(-(s + t)*sh)*(F/(s*t) + A/s + B/t + h00 + h10*s + h01*t)
def MPsi2(s, sh=0): return sp.exp(-s*sh)*(-F/s + a0 + a1*s + a2*s**2)                  # psi2(h1), Mellin in h1
def MF(s, sh=0):    return sp.exp(-s*sh)*(F/s + k0 + k1*s + k2*s**2)                    # F_1 in l=2w
def Mpsi(s, sh=0):  return sp.exp(-s*sh/2)*(-F/s + z0/2 + z1*s/4 + z2*s**2/8)           # psi(h2) = (1/2) Z(Psi, s/2)
def Mb(s, sh=0):    return sp.exp(-s*sh/2)*(bm2/s**2 + bm1/s + b0)                       # b(w)
def Mbp(s, sh=0):   return sp.exp(-s*sh)*(cm2/s**2 + cm1/s + c0)                         # b'(h1)
def laur(f, var, lo=-2, hi=0):   # truncate a Laurent expansion to powers lo..hi  (enough for the residues used)
    e = sp.expand(sp.series(sp.expand(f), var, 0, hi + 1).removeO())
    return sum(e.coeff(var, j)*var**j for j in range(lo, hi + 1))
W_T = (T1 + T2)/2
def q32(sh=0):
    M_diag = sp.expand(sp.series(Z2(2*tau, tau, sh), tau, 0, 3).removeO())
    R0 = sp.expand(sp.series(sp.residue(Z2(sg, tau, sh), sg, 0), tau, 0, 3).removeO())
    t1 = sp.residue(M_diag*sp.exp(2*tau*(T1 + T2))/tau, tau, 0)
    t2 = sp.residue(R0*sp.exp(2*tau*T2)/(2*tau**2), tau, 0)
    return sp.expand(sp.Rational(1, 4)*(t1 - t2))
def q221(sh=0):
    MFs = laur(MF(sg, sh), sg, -1, 3); Mps = laur(Mpsi(sg, sh), sg, -1, 3); Mbs = laur(Mb(sg, sh), sg, -2, 3)
    S = sp.Rational(1, 4)*(2*T1*pp(MFs, 1, 2*W_T) - pp(-sp.diff(MFs, sg), 1, 2*W_T))
    Bpart = pp(Mbs, 1, W_T)
    R = -sp.Rational(1, 2)*pp(Mps, 2, T2)
    return sp.expand(S + Bpart + R)
def q311(sh=0):
    M2 = laur(MPsi2(sg, sh), sg, -1, 3); Mbps = laur(Mbp(sg, sh), sg, -2, 3)
    A = sp.Rational(1, 2)*((T1 + T2)*pp(M2, 1, T1) - pp(-sp.diff(M2, sg), 1, T1))
    return sp.expand(A + pp(Mbps, 1, T1))
q = {'(3,2)': q32(), '(2,2,1)': q221(), '(3,1,1)': q311()}
def parts(e):
    P = sp.Poly(e, T1, T2); d = {}
    for m, c in zip(P.monoms(), P.coeffs()): d[sum(m)] = d.get(sum(m), 0) + c*T1**m[0]*T2**m[1]
    return {k: sp.expand(d.get(k, 0)) for k in (2, 1, 0)}
# ---- (1),(2): match known quadratic and linear parts ----
known = {'(3,2)':   (F*(T1**2/4 + T1*T2/2), -a0/2*(T1 + T2) - z0/4*T1),
         '(2,2,1)': (F*T1**2/4, (k0/2 + z0/4)*T1),
         '(3,1,1)': (-F*(T1**2 + T1*T2)/2, (a0/2 - k0/2)*T1 + a0/2*T2)}
sol = {}
for O in q:
    pq = parts(q[O]); eqs = []
    for j, kn in ((2, known[O][0]), (1, known[O][1])):
        diff = sp.expand(pq[j] - kn)
        eqs += [c for c in sp.Poly(diff, T1, T2).coeffs()] if diff != 0 else []
    unknowns = [u for u in (bm2, bm1, cm2, cm1) if any(u in sp.sympify(e).free_symbols for e in eqs)]
    s = sp.solve(eqs, unknowns, dict=True) if unknowns else [{}]
    ok = (len(s) == 1) and all(sp.simplify(e.subs(s[0])) == 0 for e in eqs)
    sol.update(s[0] if s else {})
    print(f"(1) {O:8s} quadratic+linear parts reproduce Props q2/q1: {ok};  forced principal parts: {s[0] if s else 'none'}")
q0 = {O: sp.expand(parts(q[O])[0].subs(sol)) for O in q}
for O in q0: print(f"(3) q0_{O:8s} =", q0[O])
D0 = sp.expand(sum(q0.values()))
print("(3) D0 = sum_O q0_O =", sp.collect(D0, [F]))
# ---- (4) dilation covariance ----
HO = {'(3,2)': (1, sp.Rational(1, 2)), '(2,2,1)': (sp.Rational(1, 2), sp.Rational(1, 2)), '(3,1,1)': (1, 0)}
D2 = F/16; D1 = a0/4 + k0/4 + z0/8
qs = {'(3,2)': q32(l), '(2,2,1)': q221(l), '(3,1,1)': q311(l)}
tot = 0
for O in qs:
    lhs = sp.expand(parts(qs[O])[0].subs(sol))
    full = sp.expand(q[O].subs(sol))
    rhs = sp.expand(full.subs({T1: -HO[O][0]*l, T2: -HO[O][1]*l}, simultaneous=True))   # q^O(-H^O l; f)
    print(f"(4) {O:8s} q0(f_c) == q^O(-H^O l; f): {sp.simplify(lhs - rhs) == 0}")
    tot += lhs
print("(4) total D0(f_c) - (D0 + D1 l + D2 l^2) =", sp.simplify(sp.expand(tot - (D0 + D1*l + D2*l**2))))

# Simultaneous shift of log dilation and cutoff in Paper II, Section 2.
u, v = sp.symbols('u v')
increments = []
for orbit, (h1, h2) in HO.items():
    poly = q[orbit].subs(sol)
    before = poly.subs({T1: T1-u*h1, T2: T2-u*h2})
    after = poly.subs({T1: T1+v-(u+v)*h1, T2: T2-(u+v)*h2})
    increments.append(sp.expand(after-before))
assert increments == [
    sp.expand(-v*F*(T1-u)/4+v*a0/4),
    sp.expand(v*F*(T1-u/2)/4+v**2*F/16+v*(k0/4+z0/8)),
    0,
]
assert sp.expand(sum(increments)-v*D1-(2*u*v+v**2)*D2) == 0
print("(5) simultaneous shift recovers D1 and D2")
