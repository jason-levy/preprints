"""Exact algebra and exponent checks for sharp-genus-two.tex.

Run with Python 3 and SymPy. These are checks on finite calculations,
not tests of the uniform analytic estimates or of Paper I.
"""
from fractions import Fraction as F
from itertools import combinations, permutations

import sympy as sp


def check_slice():
    p, q, d, e, j, f, v, C, H, J = sp.symbols("p q d e j f v C H J")
    y = sp.Matrix([
        [d, j, f, H, J],
        [p, e, v, C, H],
        [0, q, -2*(d+e), v, f],
        [0, 0, q, e, j],
        [0, 0, 0, p, d],
    ])
    B = sp.eye(5)[:, ::-1]
    assert y.T * B == B * y and y.trace() == 0
    coeff = sp.Matrix(y.charpoly().all_coeffs()[2:])
    jac = coeff.jacobian([v, C, H, J])
    assert jac.is_lower
    assert not (jac.free_symbols & {v, C, H, J})
    assert list(jac.diagonal()) == [-2*q, -q**2, -2*p*q**2, -p**2*q**2]
    jump = coeff.subs({p: 1, q: 1, e: 0, j: 0, f: 0})
    assert sp.expand(jump[0] + 3*d**2 + 2*v) == 0
    steps = jump[1:, :].jacobian([C, H, J])
    assert steps.is_lower and list(steps.diagonal()) == [-1, -2, -1]
    T, c2, c3, c4, c5 = sp.symbols("T c2 c3 c4 c5")
    disc = sp.discriminant(T**5 + c2*T**3 + c3*T**2 + c4*T + c5, T)
    assert sp.degree(disc, c5) == 4 and disc.coeff(c5, 4) == 5**5
    print("Jump slice verified, steps 1, 2, 1 and at most four singular values")
    rows = []
    for a, b in [(0, 3), (1, 2), (0, 2), (0, 1)]:
        K = sp.zeros(5)
        K[a, 4-b], K[b, 4-a] = 1, -1
        assert K.T * B + B * K == sp.zeros(5)
        dy = K*y - y*K
        assert dy[1, 0] == dy[2, 1] == 0
        rows.append([dy[0, 0], dy[1, 1], dy[0, 1], dy[0, 2]])
    unip = sp.Matrix(rows)
    assert unip == sp.Matrix([[p, -p, e-d, v], [0, q, 0, -j],
                             [0, 0, q, -3*d-2*e], [0, 0, 0, q]])
    assert sp.cancel(unip.det()/jac.det()) == 1/(4*p**2*q**4)
    print("Slice Jacobian =", sp.cancel(unip.det()/jac.det()))


def weights(a, b):
    u, v = a+b, b
    return 2*u, 2*v, u+v, u-v, u, v


def loss(a, b):
    return 3*a+4*b - sum(max(0, w-1) for w in weights(a, b))


def check_examples():
    L, x = sp.symbols("L x")
    # The symmetric persymmetric tridiagonal family of the report.
    mat = sp.diag(L, L, -4*L, L, L)
    for i in range(4):
        mat[i, i+1] = mat[i+1, i] = 1
    B = sp.eye(5)[:, ::-1]
    assert mat.T * B == B * mat
    poly = mat.charpoly(x).as_expr()
    assert poly.coeff(x, 3) == -10*L**2 - 4
    assert sp.expand(poly.subs(x, x+L) - (x**2-1)*((x+5*L)*(x**2-1)-2*x)) == 0
    # Even and odd eigenspaces of B have disjoint simple spectra.
    assert sp.expand(sp.discriminant(poly, x)) == 256*(625*L**4 + 225*L**2 + 27)
    print("Cusp family verified, c2 =", poly.coeff(x, 3))


vertices = range(5)
edges = tuple(combinations(vertices, 2))
X = sp.symbols("x0:4")
roots = X + (-sum(X),)


def elementary(degree, omit=()):
    indices = [i for i in vertices if i not in omit]
    return sp.expand(sum(sp.prod(roots[i] for i in subset)
                         for subset in combinations(indices, degree)))


def graph_representatives(size):
    seen = set()
    for graph in combinations(edges, size):
        if graph in seen:
            continue
        for perm in permutations(vertices):
            seen.add(tuple(sorted(tuple(sorted((perm[i], perm[j])))
                                  for i, j in graph)))
        yield graph
    assert len(seen) == sp.binomial(10, size)


def check_normals():
    for k in range(2, 6):
        coeff = (-1)**k * elementary(k)
        q = {e: elementary(k-2, e) for e in edges}
        for i, j in edges:
            # Coordinate derivatives on trace zero already subtract
            # the unconstrained derivative in the last root.
            grad = [coeff.diff(t) for t in X] + [0]
            assert sp.expand(grad[i] - grad[j] -
                             (-1)**k * (roots[j]-roots[i])*q[i, j]) == 0
        if k not in (3, 4):
            continue
        counts = []
        for size in range(1, 6):
            count = 0
            for graph in graph_representatives(size):
                count += 1
                eqs = [q[e] for e in graph]
                if size <= 3:
                    # A failure of independence forces all top minors to vanish.
                    J = sp.Matrix(eqs).jacobian(X)
                    eqs.extend(J[:, list(cols)].det()
                               for cols in combinations(range(4), size))
                # Homogeneity allows c_k = 1 for complex points with c_k nonzero.
                basis = sp.groebner(eqs + [coeff-1], *X,
                                    order="grevlex", domain=sp.QQ)
                degrees = sorted(sum(i in e for e in graph) for i in vertices)
                exceptional = k == 4 and degrees == [0, 2, 2, 2, 2]
                assert (list(basis) == [1]) == (not exceptional), (k, graph)
            counts.append(count)
        assert counts == [1, 2, 4, 6, 6]
        print("Face", k, "graph types tested by edge count:", counts)
    a = 1 + sp.I*sp.sqrt(7)
    example = dict(zip(X, (a, a, sp.conjugate(a), sp.conjugate(a))))
    assert sp.expand(elementary(4).subs(example)) == -64
    assert {e for e in edges if sp.expand(elementary(2, e).subs(example)) == 0} == {
        (0, 2), (0, 3), (1, 2), (1, 3)}
    print("Exceptional four-cycle at c4 = -64 verified")


def check_parameters():
    T, gap, saving = F(5, 7), F(6, 7), F(12, 7)
    # Linear inequalities hold throughout 0 < eta <= 1/1000
    # by interpolation between the endpoints.
    for eta in (F(0), F(1, 1000)):
        wide, shell, tube, cut = 1-eta, T+eta, F(1, 7)-2*eta, F(1, 7)-3*eta
        assert 1+shell-saving == eta and 1-gap-tube == 2*eta
        assert 1-shell-2*tube == 3*eta and shell+tube <= gap
        assert 1+10*tube-T == saving-20*eta
        assert 2*T/3 + tube <= T
        assert 2-gap/3 == saving == 2*gap and T+wide == saving-eta
        assert 1-F(1, 4)-F(".74") > 0 and 1-2*T/3-F(".51") > 0
        assert wide+F(".74")-15*eta >= saving-20*eta
        assert wide+F(".51")+F(3, 8) >= saving
        assert F(3, 2)+wide/3 > saving
        for lo, radius, bound in [(0, cut, 15*eta), (F(3, 8), F(1, 4), -F(3, 8))]:
            for t in [lo, T]:
                for a, b in [(F(t, 3), 0), (0, F(t, 4))]:
                    assert sum(max(0, w-radius) for w in weights(a, b))-t <= bound
    # Check the changed cell and cusp thresholds on the weight arrangement.
    lines = [(1, 0, 0), (0, 1, 0), (1, 0, 1), (0, 1, 1),
             (3, 4, gap), (1, 1, 1), (1, 2, 3-gap)]
    lines.extend((x, y, 1) for x, y in zip(weights(1, 0), weights(0, 1)))
    for (x, y, z), (u, v, w) in combinations(lines, 2):
        det = x*v - y*u
        if not det:
            continue
        a, b = F(z*v-y*w, det), F(x*w-z*u, det)
        if not (0 <= a <= 1 and 0 <= b <= 1):
            continue
        t = 3*a+4*b
        ell = loss(a, b)
        if t <= gap:
            assert ell == t and 2-4*(a+b)+t >= saving
        if a+b <= 1 and t >= gap:
            assert ell >= gap
        if a+b >= 1:
            assert ell >= 3-a-2*b
        if 3-a-2*b <= gap:
            assert min(a+b, 2*b) >= F(8, 7)
            assert ell == 4-a-3*b and ell + min(a, b) >= 1
    print("Parameter inequalities verified, limiting error exponent", 14-saving)


if __name__ == "__main__":
    check_slice()
    check_examples()
    check_normals()
    check_parameters()
