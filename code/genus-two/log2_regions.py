# log^2 Y coefficient of the d=2 layer: (A) orbit types of the pieces, (B) exact areas of the three regions by
# half-plane clipping (rational arithmetic), (C) the T-independence constraints sum q2_O = 0, sum B_O(T,H^O) = 0,
# (D) the total log^2 coefficient sum_O q2_O(H^O) = F_L/16.  Coordinates: H=(h1,h2) (SO torus), Langlands/Spin measure = dh1 dh2 / 2.
import sympy as sp
from fractions import Fraction as Fr

# ---------------- (A) orbit types ----------------
S5 = sp.Matrix(5, 5, lambda i, j: 1 if i + j == 4 else 0)
E = [sp.Matrix([1 if k == i else 0 for k in range(5)]) for i in range(5)]
op = lambda u, v: u * (S5 * v).T
sy = lambda u, v: op(u, v) + op(v, u) if u != v else op(u, u)
def jtype(M):
    r = [5] + [(M**k).rank() for k in range(1, 6)]
    cnt = [r[k-1] - r[k] for k in range(1, 6)]; parts = []
    for k in range(5, 0, -1): parts += [k] * (cnt[k-1] - (cnt[k] if k < 5 else 0))
    return tuple(parts)
v0, v1, A, B, C, y, w1, w2, w3 = sp.symbols('v0 v1 A B C y w1 w2 w3')
# Q2 grading: V(1)=<sy(E0,E2) (e1), sy(E1,E2) (e2)>, V(2)=<op(E0,E0) (2e1), sy(E0,E1) (e1+e2), op(E1,E1) (2e2)>
T = v0*sy(E[0], E[2]) + v1*sy(E[1], E[2]) + A*op(E[0], E[0]) + B*sy(E[0], E[1]) + C*op(E[1], E[1])
T2 = sp.expand(T*T); T3 = sp.expand(T2*T)
print("Q2: T^3 =", sp.simplify(T3) == sp.zeros(5, 5), "; nonzero entries of T^2:", sorted({sp.factor(e) for e in T2 if e != 0}, key=str))
qJ = A*v1**2 - 2*B*v0*v1 + C*v0**2
samples = {'(3,2) generic': {v0: 2, v1: 3, A: 1, B: 5, C: -2},
           '(3,1,1): v!=0, q(Jv)=0': {v0: 1, v1: 0, A: 3, B: 2, C: 0},
           '(3,1,1): v!=0, q(Jv)=0 (b)': {v0: 1, v1: 1, A: 1, B: 1, C: 1},
           '(2,2,1): v=0, disc!=0': {v0: 0, v1: 0, A: 1, B: 0, C: 2},
           '(2,2,1): z in L (C=0,B!=0)': {v0: 0, v1: 0, A: 7, B: 3, C: 0}}
for name, sub in samples.items():
    print(f"  {name:30s} q(Jv)={qJ.subs(sub)}  type {jtype(T.subs(sub))}")
# Q1 grading: V(1)=E0 (x) W0 = <sy(E0,E1),sy(E0,E2),sy(E0,E3)> (e1+e2,e1,e1-e2), V(2)=<op(E0,E0)>; q(w)=2 w1 w3 + w2^2
U = w1*sy(E[0], E[1]) + w2*sy(E[0], E[2]) + w3*sy(E[0], E[3]) + y*op(E[0], E[0])
for name, sub in {'(3,1,1) generic q!=0': {w1: 1, w2: 2, w3: 3, y: 5},
                  'isotropic w=E1 (=L)': {w1: 3, w2: 0, w3: 0, y: 4},
                  'isotropic w (other)': {w1: 1, w2: 2, w3: -2, y: 1}}.items():
    print(f"  Q1 {name:24s} q(w)={(2*w1*w3 + w2**2).subs(sub)}  type {jtype(U.subs(sub))}")

# ---------------- (B) exact region areas ----------------
def clip(poly, a, b, c):              # keep {a*h1 + b*h2 <= c}
    out = []
    for i in range(len(poly)):
        P, Q = poly[i], poly[(i+1) % len(poly)]
        fP, fQ = a*P[0] + b*P[1] - c, a*Q[0] + b*Q[1] - c
        if fP <= 0: out.append(P)
        if (fP < 0 < fQ) or (fQ < 0 < fP):
            t = fP / (fP - fQ); out.append((P[0] + t*(Q[0]-P[0]), P[1] + t*(Q[1]-P[1])))
    return out
def area(poly):
    return abs(sum(poly[i][0]*poly[(i+1) % len(poly)][1] - poly[(i+1) % len(poly)][0]*poly[i][1] for i in range(len(poly)))) / 2
def region(T1, T2, halfplanes):
    R = Fr(10**6); poly = [(-R, -R), (R, -R), (R, R), (-R, R)]
    for hp in [(1, 0, T1), (1, 1, T1 + T2)] + halfplanes:     # identity-cell orthant + orbit-specific constraints
        poly = clip(poly, *hp)
    return area(poly) / 2                                      # Spin (Langlands) measure
regions = {'(3,2)':   [(-1, 0, 0), (0, -1, 0)],               # h1>0, h2>0
           '(2,2,1)': [(-1, -1, 0), (0, 1, 0)],               # w>0, h2<0
           '(3,1,1)': [(-1, 0, 0), (-1, -1, 0)]}              # h1>0, w>0
sign = {'(3,2)': 1, '(2,2,1)': 1, '(3,1,1)': -1}
t1, t2 = sp.symbols('T1 T2', positive=True)
q2 = {}
for O, hp in regions.items():                                  # fit a quadratic form from exact areas at 3 points
    pts = [(Fr(5), Fr(2)), (Fr(7), Fr(3)), (Fr(9), Fr(1))]
    a, b, c = sp.symbols('a b c')
    eqs = [a*p**2 + b*p*q + c*q**2 - sp.Rational(region(p, q, hp).numerator, region(p, q, hp).denominator) for p, q in pts]
    sol = sp.solve(eqs, [a, b, c])
    q2[O] = sign[O] * (sol[a]*t1**2 + sol[b]*t1*t2 + sol[c]*t2**2)
    chk = region(Fr(11), Fr(4), hp); assert sp.Rational(chk.numerator, chk.denominator) == sign[O]*q2[O].subs({t1: 11, t2: 4})
    print(f"(B) q2_{O:8s} = F_L * ({sp.expand(q2[O])})")

# ---------------- (C) T-independence constraints ----------------
HO = {'(3,2)': (1, sp.Rational(1, 2)), '(2,2,1)': (sp.Rational(1, 2), sp.Rational(1, 2)), '(3,1,1)': (1, 0)}   # H^O = H_JM/2
s1, s2 = sp.symbols('s1 s2')
def Bform(qq, T, H):
    f = lambda X: qq.subs({t1: X[0], t2: X[1]}, simultaneous=True)
    return sp.expand((f((T[0]+H[0], T[1]+H[1])) - f(T) - f(H)) / 2)
print("(C) sum_O q2_O(T)       =", sp.simplify(sum(q2.values())))
print("    sum_O B_O(T, H^O)   =", sp.simplify(sum(Bform(q2[O], (s1, s2), HO[O]) for O in q2)))
# ---------------- (D) the log^2 coefficient ----------------
tot = sum(q2[O].subs({t1: HO[O][0], t2: HO[O][1]}, simultaneous=True) for O in q2)
print("(D) log^2 coefficient   = F_L *", tot, "  [(3,2) alone:", q2['(3,2)'].subs({t1: 1, t2: sp.Rational(1, 2)}), "]")
# ---------------- (E) discriminating power of (C): the earlier tentative assignments violate it ----------------
print("(E) without (3,1,1) [sessions 9-13]: sum q2 =", sp.expand(q2['(3,2)'] + q2['(2,2,1)']), " (must be 0) -> rejected")
alt221 = sp.Rational(1, 2) * (t1**2/2 + t1*t2 - t2**2/2) / 2      # 'positive-chamber polytope' shape for (2,2,1)
print("    (2,2,1) with the positive-chamber shape:  sum q2 =", sp.expand(q2['(3,2)'] + alt221 + q2['(3,1,1)']), "-> rejected")
# ---------------- (F) three-form identity: (a)+(b) force sum_O q_O(H^O) = B_1(H^1-H^2, H^1-H^3) ----------------
# Generic quadratic forms q1,q2 (q3 := -q1-q2 by (a)), generic points H1,H2,H3; impose (b) and compare.
c = sp.symbols('c0:6'); P = sp.symbols('p0:6')
X1, X2 = sp.symbols('X1 X2')
qa = c[0]*X1**2 + c[1]*X1*X2 + c[2]*X2**2
qb = c[3]*X1**2 + c[4]*X1*X2 + c[5]*X2**2
qc = -qa - qb
def B(q, U, V):
    f = lambda Z: q.subs({X1: Z[0], X2: Z[1]}, simultaneous=True)
    return sp.expand((f((U[0]+V[0], U[1]+V[1])) - f(U) - f(V)) / 2)
Hs = [(P[0], P[1]), (P[2], P[3]), (P[4], P[5])]
cons = sp.expand(B(qa, (X1, X2), Hs[0]) + B(qb, (X1, X2), Hs[1]) + B(qc, (X1, X2), Hs[2]))   # (b), linear in X
eqs = [cons.coeff(X1), cons.coeff(X2)]
sol = sp.solve(eqs, [c[3], c[4]], dict=True)[0]            # solve (b) for two coefficients of q2 (generic H)
tot = sum(q.subs({X1: H[0], X2: H[1]}, simultaneous=True) for q, H in zip((qa, qb, qc), Hs))
rhs = B(qa, (Hs[0][0]-Hs[1][0], Hs[0][1]-Hs[1][1]), (Hs[0][0]-Hs[2][0], Hs[0][1]-Hs[2][1]))
print("(F) generic identity  sum q_O(H^O) - B_1(H1-H2,H1-H3) =", sp.simplify((tot - rhs).subs(sol)))
# Apply with q_1 = q_(3,2), H1=(1,1/2), H2=(1/2,1/2) [(2,2,1)], H3=(1,0) [(3,1,1)]:
val = B(q2['(3,2)'].subs({t1: X1, t2: X2}, simultaneous=True), (sp.Rational(1, 2), 0), (0, sp.Rational(1, 2)))
print("    B_(3,2)(H32-H221, H32-H311) = F_L *", val, " -> only the T1*T2 coefficient of q2_(3,2) enters")
# ---------------- (G) the (2,2,1) linear part and D_1 (Prop. D1red), via Mellin residues ----------------
sg, L, FL, k0, k1, z0, z1, Z311, W, x1 = sp.symbols('sigma L F_L kappa0 kappa1 z0 z1 Z311 W x1')
T1s, T2s = sp.symbols('T1 T2')
def poly_part(M, k, Lv):                       # polynomial part of the iterated integral with Laplace transform M(sigma)/sigma^k
    return sp.expand(sp.residue(M*sp.exp(sg*Lv)/sg**k, sg, 0))
MF  = FL/sg + k0 + k1*sg                       # Mellin of F (split forms): Z(Phi1, sigma+1), pole F_L at 0
Mpsi = -FL/sg + z0/2 + z1*sg/4                 # Mellin of psi(h2)=sum_C Psi(e^{-2h2}C): (1/2) Z(Psi, sigma/2)
S_part = sp.Rational(1, 4)*((2*T1s - x1)*poly_part(MF, 1, 2*W) - poly_part(-sp.diff(MF, sg), 1, 2*W))
N1_part = poly_part(Mpsi, 2, W - x1/2) - sp.Rational(1, 2)*poly_part(Mpsi, 2, 2*W - T1s)
tot = sp.expand(S_part + N1_part)
print("(G) (S)+(N1) polynomial part =", sp.collect(tot, [T1s]), "\n    free of W and x1 in T-dependent terms:",
      all(sp.expand(tot.coeff(T1s, j)).free_symbols.isdisjoint({W, x1}) for j in (1, 2)))
c221 = sp.expand(tot.coeff(T1s, 1)); print("    c221 =", c221, "  (expected kappa0/2 + z0/4)")
q1 = {'(3,2)': -Z311/2*(T1s + T2s) - z0/4*T1s, '(2,2,1)': c221*T1s}
q1['(3,1,1)'] = -(q1['(3,2)'] + q1['(2,2,1)'])                       # forced by constraint (c)
D1 = -sum(q1[O].subs({T1s: HO[O][0], T2s: HO[O][1]}, simultaneous=True) for O in q1)
print("    D1 =", sp.expand(D1), "   [= Z311/4 + c221/2]:", sp.simplify(D1 - (Z311/4 + c221/2)) == 0)
print("    predicted q1_(3,1,1) =", sp.collect(sp.expand(q1['(3,1,1)']), [T1s, T2s]))
# Dirichlet series of R_p(c) = p^{-ceil(v/2)}:  sum_v p^{-ceil(v/2)} X^v  with X = p^{-s}
p, X = sp.symbols('p X', positive=True)
ser = sum(p**(-sp.ceiling(sp.Rational(v, 2)))*X**v for v in range(0, 14))
closed = (1 + X/p)/(1 - X**2/p)
print("    R_p Dirichlet factor (1+p^{-1-s})/(1-p^{-1-2s}) matches to O(X^14):",
      sp.simplify(sp.series(closed, X, 0, 14).removeO() - ser) == 0)
# ---------------- (H) direct (3,1,1) linear part in the Q1-picture (Prop. q1_311) ----------------
# J = J_all - J_iso.  psi2(h1)=sum_{w2!=0} Psi2(e^{-h1}w2), Psi2=Phi32(.,0): Mellin -F_L/s + Z0 + Z1 s  (Z0 = Z311)
# F(w) (split/isotropic line):     Mellin in w:  F_L/s + g0 + g1 s   (g0 = (1/2) sum_chi Z^(1)(Phi1,chi))
Z0s, Z1s, g0, g1, Lm = sp.symbols('Z0 Z1 g0 g1 L_minus')
M2 = -FL/sg + Z0s + Z1s*sg
MFw = FL/sg + g0 + g1*sg
Wt = (T1s + T2s)/2
ii  = sp.Rational(1, 2)*((T1s + T2s - x1)*poly_part(M2, 1, T1s) - poly_part(-sp.diff(M2, sg), 1, T1s))     # (ii') on the Levi cusp
G = lambda v: poly_part(MFw, 1, v); GG = lambda v: poly_part(MFw, 2, v)
iii = (T1s - Lm)*G(Wt) - 2*(GG((T1s + x1)/2) - GG((Lm + x1)/2))                                           # (iii') on the Levi cusp
Jiso = (T1s - Lm)*G(Wt)                                                                                   # exact Levi-Borel unfolding
J311 = sp.expand(ii + iii - Jiso)
Pt = sp.Poly(J311, T1s, T2s)
tdep = {m: sp.factor(cf) for m, cf in zip(Pt.monoms(), Pt.coeffs()) if m != (0, 0)}
print("(H) (3,1,1) T-dependent coefficients:", tdep)
print("    free of L_minus and x1:", all(sp.sympify(c).free_symbols.isdisjoint({Lm, x1}) for c in tdep.values()))
pred = -FL*(T1s**2 + T1s*T2s)/2 + (Z0s/2 - g0)*T1s + Z0s/2*T2s
print("    equals the prediction of (c) [-F_L(T1^2+T1T2)/2 + (Z0/2-g0)T1 + (Z0/2)T2]:",
      sp.expand(J311 - pred).free_symbols.isdisjoint({T1s, T2s}))
# ---------------- (I) per-orbit dilation covariance of the linear parts ----------------
# f -> f(c.): Z^0-type constants at a pole of residue -F_L (Tate at s=0) shift by +F_L*l, Z^(1) (pole +F_L at s=1) by -F_L*l, l=log c.
# Lemma dil requires q1_O(T; f_c) - q1_O(T; f) = -2 B_O(T, H^O) * l  (times c^-2); q2[O] is stored in units of F_L.
l, Zp, Zone = sp.symbols('l Z_Psi Z_one')
q1_lin = {'(3,2)':   -Z311/2*(T1s + T2s) - Zp/4*T1s,
          '(2,2,1)': (Zone/2 + Zp/4)*T1s,
          '(3,1,1)': (Z311/2 - Zone/2)*T1s + Z311/2*T2s}
shift = {Z311: Z311 + FL*l, Zp: Zp + FL*l, Zone: Zone - FL*l}
for O in q1_lin:
    lhs = sp.expand(q1_lin[O].subs(shift, simultaneous=True) - q1_lin[O])
    rhs = sp.expand(-2*FL*B(q2[O].subs({t1: X1, t2: X2}, simultaneous=True), (T1s, T2s), HO[O])*l)   # q2 stored in units of F_L
    print(f"(I) {O:8s} shift of q1 = {lhs}   expected {rhs}   ok: {sp.simplify(lhs - rhs) == 0}")
