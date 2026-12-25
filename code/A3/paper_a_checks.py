"""Finite normalization and arithmetic tests for Paper A. Run with Python 3."""
from fractions import Fraction as Q
from math import isqrt

import sympy as sp


def check_orbit_jacobian():
    """Recover all ten complementary minors directly from substitutions."""
    from itertools import combinations
    x, y = sp.symbols("x y")
    a, b, c, d, e = coeffs = sp.symbols("a b c d e")
    basis = [x**(4-i)*y**i for i in range(5)]
    f = sum(v*m for v, m in zip(coeffs, basis))
    fx, fy = sp.diff(f, x), sp.diff(f, y)
    fields = [sp.Poly(g, x, y) for g in (x*fy, x*fx-y*fy, y*fx)]
    T = sp.Matrix([[g.coeff_monomial(m) for g in fields] for m in basis])
    invariants = sp.Matrix([12*a*e-3*b*d+c**2,
                            72*a*c*e+9*b*c*d-27*a*d**2-27*e*b**2-2*c**3])
    A = invariants.jacobian(coeffs)
    assert (A*T).applyfunc(sp.expand) == sp.zeros(2, 3)
    for pair in combinations(range(5), 2):
        V = sp.eye(5)[:, list(pair)]
        assert sp.expand(27*T.row_join(V).det()-2*(A*V).det()) == 0
    t = sp.Symbol("t", positive=True)
    ratio = (72*t-2*t**3)/(12+t**2)**Q(3, 2)
    assert sp.simplify(sp.diff(ratio, t)*(12+t**2)**Q(5, 2)-216*(4-t**2)) == 0


def check_complex_cusp():
    """Gaussian integers, L=1, F=exp(-pi |x|^2). Numerical only.

    With Y=y^2 the subtracted integral is half the integral of
    theta(Y)-1-Y^-2 against dY. Inversion on (0,1) gives the
    theta tail on (1,infinity) minus 1. Integrate each term by erfc.
    """
    import mpmath as mp
    with mp.workdps(35):
        tail = -1
        for a in range(-5, 6):
            for b in range(-5, 6):
                norm = a*a+b*b
                if norm:
                    r = mp.sqrt(norm)
                    tail += mp.erfc(mp.sqrt(mp.pi)*r)/(2*r)
        expected = mp.zeta(mp.mpf("0.5"))*mp.dirichlet(mp.mpf("0.5"), [0,1,0,-1])
        print("  Gaussian cusp", mp.nstr(tail, 16), "formula", mp.nstr(expected, 16))
        assert abs(tail-expected) < mp.mpf("1e-28")


def check_slices():
    # Enumerate the three zero modes in order c,d,e. A coefficient
    # with ideal a^i and y weight j has density l/(q*a^i*Y^j).
    l, q, a, Y = sp.symbols("l q a Y", positive=True)  # l=L^n
    cell = q/a**2
    base = cell/Y
    for j in (0, -1, -2):
        base *= l/(q*a**(2*j)*Y**j)
    first = base*l/(q*a**2*Y)
    assert sp.cancel(first - a**2*l**4*Y/q**3) == 0
    assert sp.cancel(base - a**4*l**3*Y**2/q**2) == 0
    assert sp.cancel(first*l/(q*a**4*Y**2) - cell*l**5/(Y*q**5)) == 0
    assert sp.cancel(-first + base*l/(q*a**2*Y)) == 0
    for m, z, term, target in [(4, Q(1, 2), first, Q(9, 2)), (2, 2, base, 5)]:
        scaled = term*l**z / (Y**(m*z/2)*a**(m*z))
        assert sp.simplify(scaled*q**(m//2+1)/l**target) == 1
    for i in (1, 2):
        assert sum(range(-i, i+1, 2)) == 0
        assert 5-i == (4 if i == 1 else 3)
        assert (i+1)-(5-i) == (-2 if i == 1 else 0)


def check_normalizations():
    # Strip off the common angular pi^(-s). Test signature, root of
    # unity and sign indices before simplification.
    for p in range(7):
        for c in range(5):
            if p+c == 0:
                continue
            s, r = p+c, p+c-1
            for w in ([2] if p else [2, 4, 6, 10]):
                for sign_rank in range(int(p > 0), p+1):
                    S = 2**sign_rank
                    for m in (2, 4):
                        torsion_positive = w//(2 if p else 1)
                        log_index = m**r * (w//torsion_positive)//S
                        factor = (Q(4**c, w)*Q(2, m)**s*log_index
                                  * torsion_positive*Q(S, 2**p)/2**c)
                        assert factor == Q(4**c, m)
            assert Q(2, 2**(r+1)) == Q(1, 2**r)

    D, sig, sig2 = sp.symbols("D sigma sigma2", positive=True)
    for p, c, disc, stabilizer, main, secondary in [
        (1, 0, 1, sig, 2/(27*sig), 1/(54*sig)),
        (0, 1, D, 1, 2/(729*D), 1/(729*D**Q(3, 2))),
        (2, 0, D, sig*sig2, 2/(729*D*sig*sig2),
         1/(1458*D**Q(3, 2)*sig*sig2)),
    ]:
        q = sp.sqrt(disc)/2**c
        jac = (sp.pi/5832)**c*(2*sp.pi/27)**p/stabilizer
        density = 4**c/(2**(p+c-1)*sp.pi**(p+c)*q**2)
        assert sp.simplify(jac*density-main) == 0
        assert sp.simplify(main/(4*q)-secondary) == 0


def check_projection():
    # Model H+ cyclic of order h, with sign image of order k.
    # Compare direct cusp incidence with the character orthogonality sum.
    for h in range(1, 33):
        for k in (1, 2):
            if h % k:
                continue
            for m in (2, 4):
                for j in range(h):
                    for sign in range(0, h, h//k):
                        count = sum((j+m*a-sign) % h == 0 for a in range(h//k))
                        chars = [t for t in range(h) if m*t % h == 0]
                        projected = sum(sp.exp(2*sp.pi*sp.I*t*(j-sign)/h)
                                        for t in chars)
                        assert sp.simplify(projected - k*count) == 0

    # Noncyclic narrow group C8 x C4, with two independent sign
    # generators. Use both axis and diagonal sign subgroups.
    from itertools import product
    group = list(product(range(8), range(4)))
    for kernel in ([(0, 0), (4, 2)], list(product((0, 4), (0, 2)))):
        reps = {min(((a+u) % 8, (b+v) % 4) for u, v in kernel)
                for a, b in group}
        assert len(reps)*len(kernel) == len(group)
        for m in (2, 4):
            chars = [(u, v) for u, v in group if m*u % 8 == m*v % 4 == 0]
            for (a, b), (i, j) in product(group, kernel):
                count = sum((a+m*x-i) % 8 == (b+m*y-j) % 4 == 0
                            for x, y in reps)
                # Characters of order dividing four have exact Gaussian integer values.
                projected = sum((1, 1j, -1, -1j)[(u//2*(a-i)+v*(b-j)) % 4]
                                for u, v in chars)
                assert projected == len(kernel)*count


def certificate(sequence, expected):
    N, scale = 12000, 10**9
    assert N % len(sequence) == 0 and sum(sequence) == 0
    assert max(abs(sum(sequence[1:i+1])) for i in range(len(sequence))) <= 1
    total = sum(sequence[i % len(sequence)]*isqrt(scale**2//i)
                for i in range(1, N+1))
    assert total == expected
    error = Q(N, scale) + Q(1, isqrt(N))
    return Q(total, scale)-error, Q(total, scale)+error


def check_real_quadratics():
    assert (1-5)//4 == -1
    assert all(x*x % 3 != 2 for x in range(3))
    eta = certificate((-1, 1), 600334328)
    minus3 = certificate((0, 1, -1), 477824664)
    minus4 = certificate((0, 1, 0, -1), 663127133)
    twelve = certificate((0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1), 498556233)
    assert eta[0] > Q(59, 100) and Q(142, 100)**2 > 2
    assert Q(59, 42) > Q(14, 10)
    assert twelve[0] > Q(48, 100)
    assert 0 < minus3[0] < minus3[1] < Q(49, 100)
    assert 0 < minus4[0] < minus4[1] < Q(68, 100)
    assert Q(49*68, 10000) < Q(14*48, 1000)


def check_real_cusp():
    """Independent quadrature of D4 on Q(sqrt(3)), L=1, a=O.

    Compare the even Gaussian and its product with x1*x2 against
    the unsigned and signed L-values. Numerical test only.
    """
    import numpy as np
    from numpy.polynomial.legendre import leggauss
    import mpmath as mp

    q = np.sqrt(12)
    h = np.log(2+np.sqrt(3))
    # log y = (u/2+t,u/2-t), u=log Y. The whole strip has t-width
    # 2h. Reindexing by the positive unit gives period h/2 for T4.
    # For Y < 1/16 Poisson leaves -F(0) to numerical accuracy.
    # For Y > 8 only the subtracted volume is retained.
    low, high = 1/16, 8
    nodes, weights = leggauss(64)
    Y = low*(high/low)**((nodes+1)/2)
    dy = weights*Y*(np.log(high/low)/2)
    even = -2*h*(low+1/(q*high))
    odd = 0.
    a, b = np.mgrid[-110:111, -65:66]
    x1, x2 = a+b*np.sqrt(3), a-b*np.sqrt(3)
    for node, weight in zip(nodes, weights):
        t = node*h/4
        length2 = (np.exp(2*t)*x1)**2+(np.exp(-2*t)*x2)**2
        mask = (length2 > 0) & (length2 < 18/low**2)
        norm = (a*a-3*b*b)[mask]
        theta = np.exp(-np.pi*Y[:, None]**2*length2[mask])
        even += h*weight*np.dot(dy, theta.sum(axis=1)-1/(q*Y**2))
        odd += h*weight*np.dot(dy*Y**2, (theta*norm).sum(axis=1))

    with mp.workdps(28):
        z = mp.mpf('0.5')
        ordinary = mp.zeta(z)*mp.dirichlet(z, [0,1,0,0,0,-1,0,-1,0,0,0,1])
        signed = mp.dirichlet(z, [0,1,-1])*mp.dirichlet(z, [0,1,0,-1])
        for value, series, alpha in [(even, ordinary, z/2), (odd, signed, (z+1)/2)]:
            expected = float(series*(mp.gamma(alpha)/mp.pi**alpha)**2/2)
            print(f"  cusp integral {value:.12f}, formula {expected:.12f}")
            assert abs(value-expected) < 2e-10


if __name__ == "__main__":
    for test in (check_orbit_jacobian, check_complex_cusp, check_slices, check_normalizations, check_projection,
                 check_real_quadratics, check_real_cusp):
        test()
        print(test.__name__, "passed")
