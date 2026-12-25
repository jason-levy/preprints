# Analytic constant of hat D_2 (Paper I, Prop. 10.3).
#
# The moment-map step needs: on the solution space of Q_0 = Q_1 = 0 in the real
# coordinates of y (y_i real for real roots, (Re y, Im y) for a complex pair, with
# Q_j = sum_k t_k^j y_k over all five roots), parametrized by p = (p0,p1,p2) via
# y_k = p(t_k)/f'(t_k), one has
#     delta(Q0) delta(Q1) dy  =  2^{-c} |V|^{-1} dp0 dp1 dp2,
# where V is the Vandermonde of the roots and c the number of complex pairs.
# Equivalently  ||u0 ^ u1 ^ u2|| / ||r0 ^ r1|| = 2^{-c} / |V|, with u_j the images of
# the basis vectors of p-space and r_j the gradients of Q_j.  We check this for random
# roots with c = 0, 1, 2, and then assemble the constant chain
#     hat D_2 = (1/16 pi^3) * sqrt2 * 4 sqrt2 * 2 * 2^{-c} * int_P |Res|^{-1/2}
#             = |J[2](R)|/(16 pi^3) * int_P |Res|^{-1/2}      (|J[2](R)| = 2^{4-c}).
import numpy as np
from itertools import combinations

def wedge_norm(vectors):
    M = np.array(vectors, dtype=float)
    return np.sqrt(abs(np.linalg.det(M @ M.T)))

def real_coords(z_list, ncomplex):
    # z_list: values on the 5 roots ordered as real roots then (t, conj t) pairs;
    # real coordinates: real entries, then (Re, Im) of the first member of each pair
    nreal = 5 - 2 * ncomplex
    out = [z_list[i].real for i in range(nreal)]
    for j in range(ncomplex):
        z = z_list[nreal + 2 * j]
        out += [z.real, z.imag]
    return out

def check(ncomplex, rng):
    nreal = 5 - 2 * ncomplex
    t = list(np.sort(rng.normal(size=nreal)).astype(complex))
    for _ in range(ncomplex):
        w = complex(rng.normal(), abs(rng.normal()) + 0.3)
        t += [w, w.conjugate()]
    t = np.array(t)
    fprime = np.array([np.prod([t[k] - t[m] for m in range(5) if m != k]) for k in range(5)])
    # gradient of Q_j in real coordinates: d/dy_k of sum t^j y (real); for a pair the
    # contribution is 2 Re(t^j y) = 2 (Re t^j) u - 2 (Im t^j) v
    def grad(j):
        g = [(t[k] ** j).real for k in range(nreal)]
        for p in range(ncomplex):
            z = t[nreal + 2 * p] ** j
            g += [2 * z.real, -2 * z.imag]
        return g
    r = [grad(0), grad(1)]
    u = [real_coords(t ** j / fprime, ncomplex) for j in range(3)]
    # sanity: u_j solve Q0 = Q1 = 0
    for uj in u:
        assert abs(np.dot(r[0], uj)) < 1e-9 and abs(np.dot(r[1], uj)) < 1e-9
    V = abs(np.prod([t[i] - t[k] for i, k in combinations(range(5), 2)]))
    return wedge_norm(u) / wedge_norm(r) * V

rng = np.random.default_rng(1)
for c in (0, 1, 2):
    vals = [check(c, rng) for _ in range(5)]
    print(f"complex pairs c={c}: |V| ||u0^u1^u2|| / ||r0^r1|| =", np.round(vals, 12), " expected", 2.0 ** -c)

print("constant chain: (1/16pi^3) * sqrt2 [phi-integral] * 4 sqrt2 [dA dtheta -> omega]"
      " * 2 [radial] * 2^-c [this identity]  =  2^-c / pi^3  =  |J[2](R)| / (16 pi^3)")
