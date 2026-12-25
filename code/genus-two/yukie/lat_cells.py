# P5: exact 2-adic data from the 15 lattices k V(Z_2)^dual (lat15.pkl):
#  (1) Bruhat cell of each lattice, (2) all slice factors used in the paper, (3) unit-invariance of the slices.
import pickle, itertools, cypari2, sympy as sp
from fractions import Fraction as Fr
pari = cypari2.Pari(); pari.allocatemem(2*10**8)
keys = pickle.load(open('lat15.pkl', 'rb'))
IDX = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]
pos = {ij: n for n, ij in enumerate(IDX)}
op00, sy01, op11, sy02, sy03 = pos[(4, 4)], pos[(3, 4)], pos[(3, 3)], pos[(2, 4)], pos[(1, 4)]
def v2(q):
    q = Fr(str(q)); n, d, v = q.numerator, q.denominator, 0
    if n == 0: return 10**6
    while n % 2 == 0: n //= 2; v += 1
    while d % 2 == 0: d //= 2; v -= 1
    return v
def basis(key): den, flat = key; return pari.matrix(14, 14, flat)/den
def sub(Bm, keep):
    other = [a for a in range(14) if a not in keep]
    den = int(pari.denominator(Bm)); Bi = Bm*den
    Mo = pari.matrix(len(other), 14, [int(Bi[a, b]) for a in other for b in range(14)])
    Kr = pari.matkerint(Mo); Sub = Bm*Kr; ncol = int(pari.matsize(Sub)[1])
    R = pari.matrix(len(keep), ncol, [Sub[a, b] for a in keep for b in range(ncol)])
    d2 = int(pari.denominator(R)); return pari.mathnf(R*d2)/d2
def proj(H, frm, to):
    idx = [frm.index(a) for a in to]; ncol = int(pari.matsize(H)[1])
    R = pari.matrix(len(to), ncol, [H[i, b] for i in idx for b in range(ncol)])
    d2 = int(pari.denominator(R)); return pari.mathnf(R*d2)/d2
def logvol(H):   # -log2 of the 2-adic volume of the lattice H Z_2^r (vol(Z_2^r) = 1)
    return v2(pari.matdet(H))
s, sg, ta = sp.symbols('s sigma tau')
cells = {}; e_min = 0; e2_32 = 0; prod_ok = True
for key in keys:
    Bm = basis(key)
    k_line = v2(sub(Bm, [op00])[0, 0])                      # Lambda cap op00-line = 2^{k} Z_2,  k = 2a - (0)
    lv221 = logvol(sub(Bm, [op00, sy01, op11]))             # vol(Lambda cap V_{Q2}(2)) = 2^{-lv221}
    cells.setdefault((k_line, lv221), 0); cells[(k_line, lv221)] += 1
    e_min += sp.Integer(2)**(-sp.Rational(3, 2)*k_line)
    # (3,2) slice: Lambda cap (L + <sy02, op11>), projected to (sy02, op11); fibre Lambda cap L
    H4 = sub(Bm, [op00, sy01, sy02, op11]); P = proj(H4, [op00, sy01, sy02, op11], [sy02, op11])
    fib = logvol(sub(Bm, [op00, sy01]))
    diag = (P[0, 1] == 0 and P[1, 0] == 0)
    if not diag: prod_ok = False
    k1, k2 = v2(P[0, 0]), v2(P[1, 1])
    e2_32 += sp.Integer(2)**(-fib)*2**(-k1*sg)*2**(-k2*ta)
print("cell invariants (k_line, -log2 vol(Lambda cap V(2))) -> number of lattices:", cells)
print("all (3,2) slice projections are coordinate (product) lattices:", prod_ok)
e2_32 = sp.simplify(e2_32/15)
vol0 = sp.Integer(2)**(-logvol(sub(basis(keys[0]), [op00, sy01])))
print("e2(sigma,tau) / [(1/15)(2^{sigma+1}+1)(1+4^{-tau})] =", sp.simplify(e2_32/(sp.Rational(1, 15)*(2**(sg + 1) + 1)*(1 + 4**(-ta)))))
print("R_min = (1/15) sum 2^{-3k/2} =", sp.nsimplify(e_min/15), "  (paper: 3/10)")
