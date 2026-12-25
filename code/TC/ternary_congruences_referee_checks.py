"""Independent checks for the referee report, using only the standard library.

Run with 'python3 ternary_congruences_referee_checks.py'. No inputs are modified.
The computations supplement the proof. They do not bound the orbit remainder.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, log


def check_lifting():
    def F(x,y,z):
        return 25*x**3+x*y*z+y**3+z**3
    p, i = 5, 3
    resultant = 27*25*(27*25+1)**3
    assert resultant % 25 == 0 and resultant % 125 != 0
    assert F(1,5,-5) == 0
    assert F(1,5,20) == 8250 and F(1,5,20) % p**i == 0
    lifts = [F(1,5+p**i*r,20+p**i*s) % p**(i+1)
             for r,s in product(range(p),repeat=2)]
    assert set(lifts) == {125}
    print("All 25 projective lifts modulo 625 give 125, although F(1,5,-5)=0")


def check_harmonic():
    # On [n,n+1/4], the error for h=1 is (1/2-{x})/n + O(1/n^2).
    total, harmonic = 0., 0.
    errors = []
    for n in range(1,10001):
        harmonic += 1/n
        b = n+0.25
        total += 0.25*(harmonic-0.5772156649015329+1)-b*log(b)+n*log(n)
        if n in (10,100,1000,10000):
            errors.append(total)
    assert all(abs(errors[j+1]-errors[j]-3*log(10)/32) < 0.01
               for j in range(3))
    print("Harmonic remainder before multiplying by -2^(-9):",
          [round(x,5) for x in errors])


# Direct linear algebra over the free monomial coefficients on a slice.
# An indicator with a specified value modulo p^2 has one further digit
# of probability 1/p when that value has a free unit coefficient.
EXP = [(i,j,3-i-j) for i in range(4) for j in range(4-i)]
A, C, E, D = [(0,0,3),(1,0,2),(0,1,2),(0,2,1)]


def monomials(v):
    x,y,z = v
    return [x**i*y**j*z**k for i,j,k in EXP]


def deriv(v,t):
    out = []
    for powers in EXP:
        entry = powers[t]
        for k,a in enumerate(powers):
            entry *= v[k]**max(0,a-(t==k))
        out.append(entry)
    return out


def probability(equations, fixed, p):
    free = [j for j,m in enumerate(EXP) if m not in fixed]
    rows = [[v[j]%p for j in free]+
            [sum(v[j]*fixed.get(m,0) for j,m in enumerate(EXP))%p]
            for v in equations]
    rank = 0
    for col in range(len(free)):
        k = next((k for k in range(rank,len(rows)) if rows[k][col]), None)
        if k is None:
            continue
        rows[k],rows[rank] = rows[rank],rows[k]
        factor = pow(rows[rank][col],-1,p)
        row = [(x*factor)%p for x in rows[rank]]
        for k in range(rank+1,len(rows)):
            rows[k] = [(x-rows[k][col]*y)%p for x,y in zip(rows[k],row)]
        rank += 1
    if any(row[-1] for row in rows[rank:]):
        return Q(0)
    return Q(1,p**rank)


def projective(p):
    return [(1,i,j) for i,j in product(range(p),repeat=2)] + [
        (0,1,i) for i in range(p)]+[(0,0,1)]


def slice_means(fixed,p):
    points = Q(0)
    lines = Q(0)
    for v in projective(p):
        test = [monomials(v)]+[deriv(v,t) for t in range(3)]
        prob = probability(test,fixed,p)
        if any(n%p and m not in fixed for m,n in zip(EXP,test[0])):
            points += prob/p
        elif sum(fixed.get(m,0)*n for m,n in zip(EXP,test[0]))%(p*p)==0:
            points += prob
        # A homogeneous binary cubic is zero iff its values at four distinct
        # projective points are zero. This test is used only at p>=3.
        t = v.index(1)
        s,u = [j for j in range(3) if j != t]
        eq = []
        for i,j in [(1,0),(0,1),(1,1),(1,2)]:
            w = [0]*3
            w[s],w[u],w[t]=i,j,(-v[s]*i-v[u]*j)%p
            eq.append(monomials(w))
        lines += probability(eq,fixed,p)
    return points,lines


def check_neighbors():
    for p in (3,5,7,11):
        u = Q(1,p)
        assert slice_means({},p)==((p*p+p+1)*u**4,)*2
        for a in (0,1,p,p*p,2*p):
            assert slice_means({A:a},p)==(
                (a%(p*p)==0)*u**2+(p*p+p)*u**4,
                (a%p==0)*(p+1)*u**3+p*p*u**4)
        for c,d in product((0,1,p,2),repeat=2):
            assert slice_means({A:0,C:c,E:0,D:d},p)==(
                (c%p==0)+u**2*(1+(d%p==0)),
                u*((c%p==0)+(d%p==0))+u**2)
        # Contributions divided by zeta(2)*log(p), before the 1/6.
        lhs = 2*u**2-2*u**2-u**3
        rhs = (p+1)*u**3-2*u**3-u**2
        assert lhs==rhs==-u**3
    print("Point and line slice means agree with direct counts at 3, 5, 7, 11")
def check_binary_fibres():
    # Nonreduced base cubic, singular on a line. The binary high digit
    # restriction is averaged over all p^4 possibilities. By unit scaling
    # the additive character sums to p-1 on a perpendicular ray and -1
    # on every other ray. The Fourier computation is therefore rational.
    for p in (5,7,11):
        rays = [(0,)*i+(1,)+tail for i in range(4)
                for tail in product(range(p),repeat=3-i)]
        normals = {(1,t,t*t%p,t**3%p) for t in range(p)}|{(0,0,0,1)}
        def dot0(a,b):
            return (a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3])%p == 0
        roots = [sum(dot0(v,b) for b in normals) for v in rays]
        assert max(roots) == 3
        # Constants -1 can be dropped for nonzero frequencies.
        values = [[Q(1,3+k) for k in range(4)], [Q(int(k>0),2+k) for k in range(4)]]
        zero_values = [Q(1,p+4),Q(1,p+3)]
        peak = [Q(0),Q(0)]
        for h in set(rays)-normals:
            sums = [-roots.count(k) for k in range(4)]
            for g,k in zip(rays,roots):
                if dot0(h,g):
                    sums[k] += p
            for j,weights in enumerate(values):
                coeff = (zero_values[j]+sum(n*w for n,w in zip(sums,weights)))/p**4
                peak[j] = max(peak[j],abs(coeff))
        assert all(v <= Q(1,p) for v in peak)
        print(f"p={p}, rank-two high-digit maxima for double and triple line: {peak[0]}, {peak[1]}")


def test_slice_orders():
    # For the ideal of coefficients with given lower bounds, compute the
    # exact index of its evaluation image on each truncated valuation triple.
    # The unit condition is imposed by requiring at least one valuation 0.
    for p in (2,5):
        for s in range(1,7):
            for r in range(s+1):
                J = max(r+s,2*s-r)
                bounds = [max(0,r+s-r*j-s*k) for i,j,k in EXP]
                a = max(bounds)
                assert a == r+s
                for vals in product(range(a+1),repeat=3):
                    if min(vals):
                        continue
                    ix = min(t+i*vals[0]+j*vals[1]+k*vals[2]
                             for t,(i,j,k) in zip(bounds,EXP))
                    lim = min(a,3*vals[2],max(0,s-2*r)+3*vals[1])
                    assert ix<=lim
                for t in range(a+1):
                    exponent = t - (t+2)//3 - (max(0,t-max(0,s-2*r))+2)//3
                    assert exponent<=J//3
            for j in (2*s+1,2*s+2):
                # Witness coefficient bounds for both parities of j.
                m = j//2
                bounds = [(0,1,m,j-1)[i] for i,_,_ in EXP]
                assert sum(bounds)-2*m == j+2
    print("Evaluation index and valuation bounds checked through s=6")


if __name__ == "__main__":
    check_lifting()
    check_harmonic()
    check_neighbors()
    check_binary_fibres()
    test_slice_orders()
