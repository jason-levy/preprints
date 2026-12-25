"""Finite and algebraic checks for selmer_sieve.tex. Run with Python and NumPy."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

import numpy as np


def evaluation(x, y):
    return tuple(x ** (4-i) * y**i for i in range(5))


def minors(h):
    return tuple(h[i]*h[j+1] - h[j]*h[i+1] for i,j in combinations(range(4), 2))


def disc(a, b, c, d, e):
    i = 12*a*e - 3*b*d + c*c
    j = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return (4*i**3 - j*j)//27


def first_layer():
    """Compute the local weight directly from points modulo 9 and integral neighbors."""
    p = 3
    q = p*p
    shape = (q,)*5
    forms = np.indices(shape, dtype=np.int64).reshape(5, -1).T
    # Direct solubility search on the two projective charts.
    squares = np.unique(np.arange(q)**2 % q)
    directions = [(1,y) for y in range(q)] + [(p*x,1) for x in range(p)]
    sol = np.zeros(len(forms), dtype=bool)
    for v in directions:
        sol |= np.isin((forms @ evaluation(*v)) % q, squares)
    neighbors = np.zeros(len(forms), dtype=int)
    bad_red = np.ones(len(forms), dtype=bool)
    for x, y in [(1,y) for y in range(p)] + [(0,1)]:
        val = forms @ evaluation(x,y)
        deriv = forms @ ((0,1,2*y,3*y*y,4*y**3) if x else (0,0,0,1,0))
        neighbors += (val % q == 0) & (deriv % p == 0)
        bad_red &= (val % p != 1) & ((val % p != 0) | (deriv % p == 0))
    assert np.array_equal(sol, (~bad_red) | (neighbors > 0))
    w = sol/(1+neighbors) - 1
    assert np.all(disc(*forms[w != 0].T) % q == 0)
    assert neighbors.sum()*p**3 == (p+1)*len(forms)
    fft = np.abs(np.fft.fftn(w.reshape(shape), norm="forward")).ravel()
    max_norm = [0.0]*3
    for h, coeff in zip(forms, fft):
        on_cone = all(x % p == 0 for x in minors(h))
        group = 0 if np.all(h%p == 0) else (1 if on_cone else 2)
        max_norm[group] = max(max_norm[group], float(coeff)*p**(2+group))
    assert max_norm[0] < 3 and max_norm[1] < 3 and max_norm[2] < 3
    # A single neighbor indicator is Fourier supported on the evaluation line mod p.
    for v in [(1,y) for y in range(p)] + [(0,1)]:
        line = {tuple(k*h % p for h in evaluation(*v)) for k in range(p)}
        deriv = (0,1,2*v[1],3*v[1]**2,4*v[1]**3) if v[0] else (0,0,0,1,0)
        event = ((forms @ evaluation(*v))%q == 0) & ((forms @ deriv)%p == 0)
        transform = np.fft.fftn(event.reshape(shape), norm="forward")
        support = np.argwhere(abs(transform) > 1e-10)
        assert len(support) == p**3
        assert all(tuple(h%p) in line for h in support)
    print(f"All {len(forms)} forms mod 9, normalized Fourier maxima:", max_norm)


def endpoint_digits():
    """Check that a failure of both smooth-point tests implies the stated conditions."""
    for p in (3, 5, 7, 11):
        squares = {x*x % p for x in range(1,p)}
        def smooth(c, d, e):
            # The finite chart of the residual quadratic.
            for x in range(p):
                value = (c*x*x + d*x + e) % p
                if value in squares or (value == 0 and (2*c*x+d)%p):
                    return True
            return False
        good = {t for t in product(range(p), repeat=3) if smooth(*t)}
        count = 0
        for a1, b1, c, d, e in product(range(p), repeat=5):
            ends = ((d*d-4*c*e)%p == (b1*b1-4*c*a1)%p == 0
                    if c else d == 0)
            if (c,d,e) not in good and (c,b1,a1) not in good:
                assert ends
            if ends:
                count += 1
                for r in (1, 2, 3):
                    for shift in (0, 1):
                        # Independently vary higher digits while keeping the endpoint data.
                        a,b,C,D,E = [x+shift*p*(i+1)
                                     for i,x in enumerate((a1,b1,c,d,e))]
                        assert disc(a*p**(2*r), b*p**r, C,D,E) % p**(2*r+2) == 0
        assert count == p**3+(p-1)*p**2
        print(f"Endpoint digits mod {p}: {count} out of {p**5} in majorant")


def projective_lifts():
    for p, r in ((2,4),(3,3),(5,2),(7,2)):
        q = p**r
        dirs = [(1,t) for t in range(q)] + [(p*t,1) for t in range(q//p)]
        counts = {}
        for v in dirs:
            for scalar in range(q):
                h = tuple(a*scalar%q for a in evaluation(*v))
                assert all(x%q == 0 for x in minors(h))
                counts[h] = counts.get(h,0)+1
        for h,k in counts.items():
            assert k == (gcd(*h,q) if any(h) else len(dirs))
    print("Projective lift multiplicities passed")


def exponents():
    # Exponents in powers of N. All expressions here are affine on the indicated boxes.
    y, u, t0 = F(5,3), F(2,3), F(1,3)
    target = 5*y-1
    assert target/(6*y) == F(11,15)
    assert F(3,4) - target/(6*y) == F(1,60)
    assert 4*y+u == target
    assert F(9,2)*y-u/2 <= target
    assert 4*y+t0 <= target
    assert y+t0 == 2 and u+t0 == 1
    # Upper-bound blocks. After division every exponent is increasing in Z,R,
    # and affine in T, so take the maximum over the endpoints T=1, T=T0.
    z = r = F(1)
    h = z+r-y
    def ratios(t):
        terms = [h+2*t-r, 5*h-2*r, 4*h+2*t-2*r, 3*h+3*t-2*r, 2*h+3*t-2*r]
        return [v-(z+t-1) for v in terms]
    worst = [max(a, b) for a, b in zip(ratios(F(0)), ratios(t0))]
    assert worst == [-t0,-t0,-t0,-t0,-2*t0]
    for z in (u, F(1)):
        assert max(0,2*z-y)-z-t0 <= -1  # deep cusp
        for m,t in product((F(0),z), (F(0),t0)):
            d, B = z-m, z+m/2+t-1
            h = 2*z-y-B
            assert h+2*t-d <= B
            assert 6*(h+t)+t-2*d <= B
    print("Small levels, cusp and both Fourier balances passed")


if __name__ == "__main__":
    first_layer()
    endpoint_digits()
    projective_lifts()
    exponents()
