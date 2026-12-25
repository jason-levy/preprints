# P1: identities used in the exact derivation of the constants in Thm thm:subreg.
#  (i)  real roots:   ||u0 ^ u1|| / sqrt(det(M M^T)) = 1/|V|,   ||u0|| / sqrt(det(M4 M4^T)) = 1/|V|,
#       u_k = (t_i^k / f'(t_i))_i, M = (t_i^j)_{j<=2}, M4 = (t_i^j)_{j<=3}, V = prod_{i<j}(t_j - t_i).
#  (ii) complex pairs: same with real coordinates (y_real, Re y, Im y): factor 1/2 per pair.
import mpmath as mp, itertools, random
mp.mp.dps = 40
random.seed(3)
def wedge_norm(vecs):            # norm of u0 ^ u1 ^ ... (Gram determinant)
    G = mp.matrix([[mp.fsum(a*b for a, b in zip(u, v)) for v in vecs] for u in vecs])
    return mp.sqrt(mp.det(G))
def check(roots):
    n = len(roots)
    fp = [mp.fprod([r - s for s in roots if s is not r]) for r in roots]
    V = mp.fprod([roots[j] - roots[i] for i in range(n) for j in range(i + 1, n)])
    # real coordinates: real roots -> y_i ; complex pair (t, conj t) -> (Re y, Im y) with y the coordinate of t
    idx = []; seen = set()
    for i, r in enumerate(roots):
        if abs(mp.im(r)) < 1e-30: idx.append(('r', i))
        elif mp.im(r) > 0: idx.append(('c', i))
    def realvec(Y):              # Y indexed by roots (complex), conj-symmetric -> real coordinates
        out = []
        for kind, i in idx:
            if kind == 'r': out.append(mp.re(Y[i]))
            else: out += [mp.re(Y[i]), mp.im(Y[i])]
        return out
    def realrow(j):              # linear form Q_j = sum_k t_k^j Y_k in real coordinates
        row = []
        for kind, i in idx:
            if kind == 'r': row.append(mp.re(roots[i]**j))
            else:  # t^j y + conj(t^j y) = 2 Re(t^j)Re y - 2 Im(t^j) Im y
                row += [2*mp.re(roots[i]**j), -2*mp.im(roots[i]**j)]
        return row
    u = [realvec([r**k/fp[i] for i, r in enumerate(roots)]) for k in range(2)]
    M = mp.matrix([realrow(j) for j in range(3)]); M4 = mp.matrix([realrow(j) for j in range(4)])
    r1 = wedge_norm(u)/mp.sqrt(mp.det(M*M.T))*abs(V)
    r2 = wedge_norm(u[:1])/mp.sqrt(mp.det(M4*M4.T))*abs(V)
    # Q3 on the plane and Q4 on the line (should be the leading coefficient)
    return r1, r2
for npairs in (0, 1, 2):
    for trial in range(3):
        nr = 5 - 2*npairs
        roots = [mp.mpf(random.uniform(-2, 2)) for _ in range(nr)]
        for _ in range(npairs):
            a, b = random.uniform(-2, 2), random.uniform(0.3, 2)
            roots += [mp.mpc(a, b), mp.mpc(a, -b)]
        s = sum(roots); roots = [r - s/5 for r in roots]       # traceless (irrelevant here)
        r1, r2 = check(roots)
        print(f"complex pairs = {npairs}: |V| ||u0^u1||/sqrt det(MM^T) = {mp.nstr(r1, 25)},  |V| ||u0||/sqrt det(M4M4^T) = {mp.nstr(r2, 25)}")
