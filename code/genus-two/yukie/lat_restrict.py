# Restrictions of the 15 lattices to the Levi slices.  Lattices are Z-lattices (odd places standard except the weight-0 part at 5).
import cypari2, pickle
from fractions import Fraction as Fr
pari = cypari2.Pari(); pari.allocatemem(2*10**8)
keys = pickle.load(open('lat15.pkl', 'rb'))
IDX = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]
pos = {ij: n for n, ij in enumerate(IDX)}
def basis(key):
    den, flat = key
    return pari.matrix(14, 14, flat)/den        # columns = basis
def sub_lattice(Bm, keep):
    """Lambda cap span(e_keep): returns basis (len(keep) x r) in the 'keep' coordinates."""
    other = [a for a in range(14) if a not in keep]
    den = int(pari.denominator(Bm))
    Bi = Bm*den
    Mo = pari.matrix(len(other), 14, [int(Bi[a, b]) for a in other for b in range(14)])
    Kr = pari.matkerint(Mo)                     # integer kernel: n with other-coords zero
    Sub = Bm*Kr
    R = pari.matrix(len(keep), int(pari.matsize(Sub)[1]), [Sub[a, b] for a in keep for b in range(int(pari.matsize(Sub)[1]))])
    d2 = int(pari.denominator(R)); H = pari.mathnf(R*d2)/d2
    return H
def project(H, keepfrom, keepto):
    """project lattice with basis H (coords keepfrom) onto coords keepto (subset)."""
    idx = [keepfrom.index(a) for a in keepto]
    R = pari.matrix(len(keepto), int(pari.matsize(H)[1]), [H[i, b] for i in idx for b in range(int(pari.matsize(H)[1]))])
    d2 = int(pari.denominator(R)); return pari.mathnf(R*d2)/d2
def v2(x):
    x = Fr(str(x)); n, d = x.numerator, x.denominator
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    while d % 2 == 0: d //= 2; v -= 1
    return v
A_, B_, C_ = pos[(4, 4)], pos[(3, 4)], pos[(3, 3)]          # V_{Q2}(2): op00, sy01, op11
w1, w2, w3 = pos[(3, 4)], pos[(2, 4)], pos[(1, 4)]           # W0: sy01, sy02, sy03
res = []
for key in keys:
    Bm = basis(key)
    H221 = sub_lattice(Bm, [A_, B_, C_])
    Hplane = sub_lattice(Bm, [A_, B_])                                   # (op00, sy01) plane
    H4 = sub_lattice(Bm, [A_, w1, w2, w3])                                # W0 + op00-line
    Hline = sub_lattice(Bm, [A_])
    P311 = project(H4, [A_, w1, w2, w3], [w1, w2, w3])
    Pphi1 = project(Hplane, [A_, B_], [B_])
    res.append(dict(H221=H221, P311=P311, line=Hline, Pphi1=Pphi1))
# Check against Prop. D1two: Phi1 2-adic Tate factor (1/15)(2^s+3+2^{1-s}) up to the overall vol normalization
import sympy as sp
s = sp.symbols('s')
e = 0
for r in res:
    m = v2(r['line'][0, 0]); k = v2(r['Pphi1'][0, 0])
    e += sp.Integer(2)**(-m) * 2**(-k*s)
e = sp.simplify(e/15)
print("Phi1 cell factor (unnormalized):", sp.expand(e), "  ratio to (2^s+3+2^(1-s))/15:", sp.simplify(e/((2**s + 3 + 2**(1 - s))/15)))
pickle.dump([{k: [[str(r[k][a, b]) for b in range(int(pari.matsize(r[k])[1]))] for a in range(int(pari.matsize(r[k])[0]))] for k in r} for r in res], open('lat_restrict.pkl', 'wb'))
for r in res[:3]: print({k: str(v) for k, v in r.items()})
