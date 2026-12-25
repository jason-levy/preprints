"""Finite checks for the paper on prime-square sieves."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def check_fourier_boxes():
    """Check the short progression argument and both lifted charts."""
    from random import Random
    rng = Random(3501)
    for m in (5, 7, 15, 25, 35, 55):
        q = m*m
        for t in range(q):
            for i in range(1, m//3+1):
                j = (i*t+q//2) % q-q//2
                k = (j*t+q//2) % q-q//2
                if max(abs(j), abs(k)) >= m/3:
                    continue
                assert i*k == j*j
                l = gcd(i, gcd(j, k))
                r = isqrt(i//l)
                assert l*r*r == i and j % (l*r) == 0
                s = j//(l*r)
                assert (t*r-s) % (q//gcd(q, l)) == 0
        # Rank one tangent perturbations lift to scalar pure cubes.
        # A sum of two tangent perturbations tests the Schur complement.
        accepted = 0
        for _ in range(600):
            h = Counter()
            for rank in (1, 2):
                v = [rng.randrange(m) for _ in range(3)]
                w = [rng.randrange(m) for _ in range(3)]
                scalar = rng.choice([r for r in range(1, q) if gcd(r, m) == 1])
                for i,j,k in product(range(3), repeat=3):
                    delta = (w[i]*v[j]*v[k] + v[i]*w[j]*v[k] + v[i]*v[j]*w[k])
                    h[i,j,k] += scalar*(v[i]*v[j]*v[k] + m*delta)
                a,b,c = h[0,0,0], h[0,0,1], h[0,1,1]
                u,vv,z = h[0,0,2], h[0,1,2], h[0,2,2]
                if rank == 1:
                    assert (a*c-b*b) % q == (a*z-u*u) % q == 0
                elif gcd(a*(a*c-b*b), m) == 1:
                    assert ((a*c-b*b)*z-c*u*u+2*b*u*vv-a*vv*vv) % q == 0
                    # Freeze a coprime residue, then work in the resulting
                    # translated box. Check the quadratic coefficient too.
                    step = 2*m+1
                    def translated(entry):
                        return entry//step+(entry % step)*pow(step, -1, q)
                    A, B, C, U, V, Z = map(translated, (a, b, c, u, vv, z))
                    inverse = pow(A*C-B*B, -1, q)
                    assert gcd(A*inverse, m) == 1
                    assert (Z-(C*U*U-2*B*U*V+A*V*V)*inverse) % q == 0
                    accepted += 1
        assert accepted > 0
    eta = Q(1,4000)
    gain = min(2*Q(51,100)-1, Q(1,50), Q(1,10)/6, Q(37,100)/3-Q(1,10))
    assert gain == Q(1,60)
    assert Q(3,5)*Q(11,6) > 1
    assert min(Q(2,5)*gain, gain-11*eta) > Q(1,200)
    print("Short progressions, lifted tensors and Fourier exponents checked")


def check_sharp_levels():
    """Test the smoothing thresholds, shell endpoints and annular cutoff."""
    for gamma in (Q(1, 60), Q(1, 600)):
        eta, delta = gamma/16, gamma/12
        assert eta < min(delta, 2*gamma/5)
        assert gamma-Q(19, 2)*delta-eta*(Q(1, 2)-gamma) > eta
        # x = NT/L, T >= 1. Test both polygons in (log_L N, log_L T).
        def shell(d, t, large):
            x = d+t-1
            if large:
                assert 0 <= x <= delta
                return -(1+gamma)*d+11*x-Q(3, 2)*t
            assert x <= 0
            return -(1+2*gamma/5)*d+Q(11, 10)*x-Q(3, 2)*t
        low = [(0, 0), (0, 1), (1, 0)]
        high = [(0, 1), (1, 0), (1+eta, 0), (0, 1+delta),
                (1+eta, delta-eta)]
        assert max(shell(d, t, False) for d, t in low) == -1-2*gamma/5
        assert max(shell(d, t, True) for d, t in high) < -1-eta
    assert Q(1, 2000)+16*Q(1, 32000) < Q(1, 960)
    assert 2*(Q(1, 10)+Q(1, 32000)) < Q(1, 4)
    assert Q(1, 16) < Q(1, 12) < Q(3, 8)-Q(1, 4)
    assert Q(1, 40000) == Q(4, 5)*Q(1, 32000)
    assert 10*Q(4, 5) < 9
    for j in range(2, 101):
        assert min(a+max(j, 2*j-Q(3, 2)*a) for a in range(j+1)) >= 5*Q(j, 3)
    assert 2*(Q(5, 3)-Q(13, 12)) > 1
    print("Sharp shells, evaluation line and moving height cutoff checked")


def check_local_cubes():
    """Check the high-digit averages and the necessity of compatible lifts."""
    from cmath import exp, pi

    for p in (5, 7, 11):
        phase = [exp(2j*pi*j/p) for j in range(p)]
        simple = sum((1/(1+(i == 0))-1)*phase[i] for i in range(p))/p
        assert abs(simple+1/(2*p)) < 1e-12
        for shift in range(p):
            # Two transverse intersection points, one line test.
            first = both = 0j
            for i, j in product(range(p), repeat=2):
                value = 1/(2+(i == 0)+((j+shift) % p == 0))-1
                first += value*phase[i]
                both += value*phase[(i+j) % p]
            assert abs(first/p**2+1/(6*p)-1/(12*p**2)) < 1e-12
            assert abs(both/p**2-phase[-shift]/(12*p**2)) < 1e-12

        def tensor(u, v, w):
            return (u[0]*v[0]*w[1]+u[0]*v[1]*w[0]
                    +u[1]*v[0]*w[0]+p*u[2]*v[2]*w[2])

        x, y, z = (1, 1, 1), (0, 1, 0), (0, 0, 1)
        a, b, c = tensor(x, x, x), tensor(x, x, y), tensor(x, y, y)
        u, v, t = tensor(x, x, z), tensor(x, y, z), tensor(x, z, z)
        assert a % p and a*c-b*b == -1
        error = (a*c-b*b)*t-c*u*u+2*b*u*v-a*v*v
        assert error % p == 0 and error % (p*p) != 0
        # The image consists of matrices with upper block [[j,i],[i,0]].
        # Exactly p-1 nonzero matrices (one line) have rank one.
        assert sum((i or j) != 0 and i*i % p == 0
                   for i, j in product(range(p), repeat=2)) == p-1
    print("Ternary digit coefficients and incompatible tangent example checked")


def check_exceptional_lines():
    """An off-tangent phase kills at most one line-times-conic space."""
    p = 5
    # Pair with x^3, x^2 y, xy^2, y^3, x^2 z, xyz, y^2 z.
    lines = [(1, a) for a in range(p)] + [(0, 1)]
    counts = Counter()
    for h in product(range(p), repeat=7):
        # Multiply x^2, xy, y^2, xz, yz by u*x+v*y.
        killed = sum(all((u*h[i]+v*h[i+1]) % p == 0
                         for i in (0, 1, 2, 4, 5)) for u, v in lines)
        if any(h):
            assert killed <= 1
        else:
            assert killed == p+1
        counts[killed] += 1
    assert counts[1] == (p+1)*(p**2-1)
    print("Exceptional line spaces checked over F_5")


def check_binary_exponents():
    theta = Q(2, 3)
    cutoff = (1+2*theta)/(1+3*theta)
    assert cutoff == Q(7, 9)
    assert (2*cutoff-1)*theta+(cutoff-1)*(1+theta) == 0
    assert Q(4, 6) == Q(2, 3)
    for m, b, c, z in product((1, 2, 5), repeat=4):
        for x in (Q(1, 25), Q(1, 3), Q(1), Q(2), Q(7)):
            length = x*m*b*c*z
            if length < 1:
                continue
            K = length**2/(m*m*b)
            assert K == x*x*b*c*c*z*z
            # Square of the normalized Cauchy bound before extra lifts.
            factor = Q(1, m**3*b**4*c**5*z**4)
            ratio = factor*(m*b*c*z)**2/x
            total = length*(1+K)
            if length >= z:
                maximum = length/z*(1+K/z)
            else:
                maximum = 1
            assert ratio**2*total*maximum <= (1+x*x)**2
    print("Old balance, centred fibre estimates and quartic height checked")


def check_determinant_fibres():
    """Compare direct triples with recovery from B, j and a residue."""
    for m, b, z, length in [(1, 1, 7, 3), (2, 3, 5, 9), (3, 5, 2, 13),
                            (5, 1, 3, 15), (3, 2, 1, 11)]:
        M = m*m*b
        box = range(-length, length+1)
        direct = {(a, t, c) for a, t, c in product(box, repeat=3)
                  if (a*c-t*t) % M == 0}
        recovered = set()
        limit = 2*length**2//M
        for u, v, w in product(range(z), repeat=3):
            residue = (u*w-v*v)*pow(M, -1, z) % z
            for j in range(-limit, limit+1):
                if j % z != residue:
                    continue
                for t in box:
                    if t % z != v:
                        continue
                    value = t*t+j*M
                    for a in box:
                        if a % z != u:
                            continue
                        if a == 0:
                            if value == 0:
                                recovered.update((a, t, c) for c in box if c % z == w)
                        elif value % a == 0 and value//a in box and value//a % z == w:
                            recovered.add((a, t, value//a))
        assert direct == recovered
    print("Determinant fibres, including zero products, checked")


def check_stopped_events():
    """Check the stopped expansion simultaneously for all Boolean events.

    Use vectors of coefficients on point indicators. Their l1 norm bounds
    the error against every event, including events on the unfinished bits.
    """
    primes = (2, 3, 5, 7, 11)
    bits = list(product((0, 1), repeat=len(primes)))
    for D in (1, 4, 11, 29, 105):
        for sample in bits:
            result = Counter()
            stopped = 0
            for mask in bits:
                selected = 1
                size = 1
                for i, flag in enumerate(mask):
                    if flag:
                        selected *= primes[i]
                        size *= 2
                        if selected > D:
                            break
                if any(mask[j] for j in range(i+1, len(mask))):
                    continue
                if any(a > b for a, b in zip(mask, sample)):
                    continue
                if selected > D:
                    assert selected <= D*max(primes)
                    stopped += size
                    continue
                for at in bits:
                    if all(a <= b for a, b in zip(at, mask)):
                        result[at] += (-1)**(sum(mask)-sum(at))
            result[sample] -= 1
            assert sum(map(abs, result.values())) <= stopped
    print("Stopped expansion for joint divisibility events checked")


def check_cubic_discriminant():
    """Exhaust all binary cubics mod 25, including roots at infinity."""
    from cmath import exp, pi

    p = 5
    q = p*p
    points = [(1, t) for t in range(p)] + [(0, 1)]
    roots = [exp(2j*pi*j/q) for j in range(q)]
    # For h=(1,pu,pv,pw) only the prescribed root (1,0) contributes.
    # The free coefficients c != 0, d give two complete character sums.
    frequencies = [(1, p*u, p*v, p*w) for u, v, w in
                   [(0, 0, 0), (2, 0, 0), (1, 1, 0), (0, 1, 2)]]
    sums = [0j]*len(frequencies)
    cases = Counter()
    for a, b, c, d in product(range(q), repeat=4):
        disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
        if disc % p:
            continue
        for x, y in points:
            if ((3*a*x*x+2*b*x*y+c*y*y) % p or
                    (b*x*x+2*c*x*y+3*d*y*y) % p):
                continue
            # Coefficient of the second power along the other axis.
            deep = (c+3*d*y) % p == 0 if x else b % p == 0
            value = a*x**3+b*x*x*y+c*x*y*y+d*y**3
            assert (disc % q == 0) == (deep or value % q == 0)
            cases[deep, disc % q == 0] += 1
            break
        else:
            raise AssertionError("missing multiple root")
        if disc % q == 0:
            for i, (_, u, v, w) in enumerate(frequencies):
                sums[i] += roots[(a+u*b+v*c+w*d) % q]
    assert len(cases) == 3
    for total, (_, u, v, w) in zip(sums, frequencies):
        expected = 0 if w else (p-1 if not v else -1)/p**4
        assert abs(total/q**4-expected) < 1e-11
    print("Cubic discriminant and lifted Fourier coefficients checked mod 25")


def check_mixed_evaluations():
    """Recover scalars in mixed charts and check the translated progression."""
    from itertools import combinations
    from math import comb
    # Different numbers of directions, with infinity at two primes.
    data = {5: [(0, 1)], 7: [(1, 2), (0, 1)],
            11: [(1, 0), (1, 1), (1, 3)]}
    shift = next(j for j in range(385) if all(
        (x+j*y) % p for p, pts in data.items() for x, y in pts))
    for k in (3, 4, 6, 9):
        def shear(h):
            return [sum(comb(k-i, j-i)*shift**(j-i)*h[j]
                        for j in range(i, k+1)) for i in range(k+1)]
        modulus = 25*7*11
        h = [0]*(k+1)
        for p, pts in data.items():
            q = 25 if p == 5 else p
            factor = modulus//q
            for j, (x, y) in enumerate(pts, 1):
                for i in range(k+1):
                    h[i] += factor*pow(factor, -1, q)*j*x**(k-i)*y**i
            if len(pts) >= 2:
                for (u, v), (r, t) in combinations(pts, 2):
                    x, y = u+shift*v, r+shift*t
                    projections = {((a*x**k+b*y**k) % p,
                                    (a*v*x**(k-1)+b*t*y**(k-1)) % p)
                                   for a, b in product(range(p), repeat=2)}
                    assert len(projections) == p*p
        h = shear([v % modulus for v in h])
        step = 7*11
        z = [v//step+(v % step)*pow(step, -1, 25) for v in h]
        assert z[0] % 5
        assert all((a*z[1]-b*z[0]) % 25 == 0 for a, b in zip(z, z[1:]))
    print("Mixed binary evaluation charts and translated lifts checked")


if __name__ == "__main__":
    check_fourier_boxes()
    check_sharp_levels()
    check_local_cubes()
    check_exceptional_lines()
    check_binary_exponents()
    check_determinant_fibres()
    check_stopped_events()
    check_cubic_discriminant()
    check_mixed_evaluations()
