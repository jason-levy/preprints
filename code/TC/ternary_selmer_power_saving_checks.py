"""Finite checks for ternary_selmer_power_saving.tex. Run with Python 3.

These check local combinatorics, the two flag slice, model rescaling, and
exponent arithmetic. They do not test a global estimate or its novelty.
"""
from itertools import product
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

MON = [(a,b,3-a-b) for a in range(4) for b in range(4-a)]


def depth(r, s):
    return max(r + s, 2*s - r)


def conditions(r, s):
    return [max(0, r+s-r*b-s*c) for a,b,c in MON]


def check_steps():
    for s in range(1, 101):
        for r in range(s+1):
            j, v = depth(r,s), conditions(r,s)
            assert sum(v) == 2*s + j
            assert depth(s-r,s) == j
            u, t = (r,s-1) if s > r else (r-1,s-1)
            assert j-depth(u,t) in (1,2)
            assert all(x >= y for x,y in zip(v,conditions(u,t)))
            # All possible terms of the transformed reduction are read
            # directly from the valuations of the twisted monomials.
            if r > 0:
                lift = [e+b+c-2 for (a,b,c),e in zip(MON,v)]
                assert min(lift) >= 0
                terms = {m for m,e in zip(MON,lift) if not e}
                assert all(a > 0 for a,b,c in terms)
                if j >= 3:
                    if r >= 2:
                        assert all(a == 1 for a,b,c in terms)
                    else:
                        assert all(a and c for a,b,c in terms)
            elif j >= 3:
                lift = [e+c-1 for (a,b,c),e in zip(MON,v)]
                assert min(lift) >= 0
                assert all(c == 1 for (a,b,c),e in zip(MON,lift) if not e)
    print("All 5150 lattice types through s=100 pass the depth and image tests")


def check_inverse_marks():
    for p in (5,7,11,13):
        points = [(1,v,w) for v,w in product(range(p),repeat=2)]
        points += [(0,1,w) for w in range(p)] + [(0,0,1)]
        counts = Counter()
        for a,b,c in product(range(p),repeat=3):
            if (b*b-4*a*c)%p == 0:
                continue
            # Singular points of z(a x^2+bxy+c y^2) over F_p.
            count = sum((z*(2*a*x+b*y))%p == (z*(b*x+2*c*y))%p ==
                        (a*x*x+b*x*y+c*y*y)%p == 0 for x,y,z in points)
            counts[count] += 1
        assert set(counts) == {1,3}
        print(f"p={p}: singular inverse point choices for separable quadratics {dict(counts)}")


def check_two_flags():
    # x^2 y + xy^2 + z^3. Contact at two distinct flags over every p>=5.
    for p in (5,7,11,13,17):
        free = [(a,b,c) for a,b,c in MON
                if not (b == 0 and a) and not (a == 0 and b)]
        assert len(free) == 4 and {(2,1,0),(1,2,0),(0,0,3)} <= set(free)
        # The z derivative forces z=0, so only P^1 remains over the closure.
        # The x,y derivatives have resultant nonzero away from 3.
        assert 3 % p
        assert all((2*x*y+y*y)%p or (x*x+2*x*y)%p
                   for x,y in product(range(p),repeat=2) if x or y)
        adverse = sum(1 for x,y in product(range(p),repeat=2)
                      if x*y*(x+y)%p == 0)
        assert adverse == 3*p-2
    print("The two flag conditions leave dimension four and the example passes")


def mobius(n):
    ans = 1
    for d in range(2,n+1):
        if n % d == 0:
            if n % (d*d) == 0:
                return 0
            n //= d
            ans *= -1
    return ans


def check_sizes():
    # Synthetic masses invariant under (A,B) -> (d^4 A,d^6 B).
    pairs = [(a,b,1+abs(a)+abs(b))
             for a,b in product(range(-3,4),repeat=2) if 4*a**3+27*b**2]
    for X in (5,1729,10**12):
        expected = sum(w for a,b,w in pairs if max(4*abs(a)**3,27*b*b)<X)
        total = 0
        for a,b,w in pairs:
            h = max(4*abs(a)**3,27*b*b)
            for d in range(1, isqrt(isqrt((X-1)//h))+1):
                if h*d**12 >= X:
                    break
                total += w * sum(mobius(k) for k in range(1,d+1) if d%k==0)
        assert total == expected
    # Y^a bounds the radical, Y^b is the prime cap on j>=3.
    a, b = Q(1,3), Q(1,6)
    cutoff = 2*a
    exponents = [10-a, 10-2*b, 9+cutoff, 10+b-Q(1,2),
                 10-Q(1,2), 9+2*a, 10-a]
    assert max(exponents)/12 == Q(29,36)
    assert Q(5,6)-Q(29,36) == Q(1,36)
    print("Model inversion, exponent 29/36 and saving 1/36 checked")


if __name__ == "__main__":
    check_steps()
    check_inverse_marks()
    check_two_flags()
    check_sizes()
