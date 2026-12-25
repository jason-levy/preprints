"""Small exact tests for nakagawa_check.tex. Standard library only."""
from itertools import product


# Multiplication on a complement of Z*1, projected modulo Z*1.
def mul(kind, v, w):
    a,b,c = v
    d,e,f = w
    if kind == "1111":  # first three coordinate idempotents in Z_2^4
        return a*d,b*e,c*f
    if kind == "1^4":  # t,t^2,t^3, t^4=2
        return 2*(b*f+c*e),a*d+2*c*f,a*e+b*d
    if kind == "1^2 1^2":  # (1,0),(t,0),(0,t) in two copies with t^2=2
        return a*d+2*(b*e-c*f),a*e+b*d,0
    if kind == "2^2":  # u,t,ut where u^2=-1-u and t^2=2
        return -a*d+2*(b*f+c*e-c*f),-a*f-c*d,a*e+b*d-a*f-c*d
    raise ValueError(kind)


def suborders(kind, exponent):
    # Upper triangular column Hermite normal form in A/Z*1.
    total = orders = 0
    for i in range(exponent+1):
        for j in range(exponent-i+1):
            a,b,c = 2**i,2**j,2**(exponent-i-j)
            for r,s,t in product(range(a),range(a),range(b)):
                total += 1
                cols = [(a,0,0),(r,b,0),(s,t,c)]
                for k,l in [(2,2),(1,2),(1,1),(0,2),(0,1),(0,0)]:
                    x,y,z = mul(kind,cols[k],cols[l])
                    m,rem = divmod(z,c)
                    if rem:
                        break
                    n,rem = divmod(y-m*t,b)
                    if rem or (x-m*s-n*r)%a:
                        break
                else:
                    orders += 1
    assert total == (2**(exponent+2)-1)*(2**(exponent+1)-1)//3
    return orders


def split_coefficient(e):
    # Nakagawa p. 2, H_1111 at t=2, cancelling (1-X)^4
    # against the six trivial unshifted zeta factors.
    poly = [1,4,2,5,9,-6,4,-8,-16,-4]
    return sum(val * (e-r-4*i-6*j+1) * 4**i * 8**j
               for r,val in enumerate(poly)
               for i in range((e-r)//4+1)
               for j in range((e-r-4*i)//6+1))


def binary_tests():
    # Test all symmetric binary pairings modulo 2^d and 3^d for small d.
    # If det=0 modulo p^d, take s=d (the strongest bound then required).
    for p,d in [(2,4),(3,2)]:
        q=p**d
        vectors=[(x,y) for x,y in product(range(q),repeat=2) if x%p or y%p]
        for a,b,c in product(range(q),repeat=3):
            det=a*c-b*b
            s=next((i for i in range(d) if det%p**(i+1)), d)
            count=sum((a*x*x+2*b*x*y+c*y*y)%q==0 for x,y in vectors)
            assert count*q <= 4*p**(s//2)*len(vectors)


def determinant_tests():
    """Compare the trace-dual index to the determinant on the kernel plane.

    In the bases used in mul(), a primitive row (a,b,c) records a
    functional killing 1. The formulas below use a generator of each
    codifferent to express its representing element. All valuations
    are truncated at the precision tested.
    """
    for kind in ["1111","1^4","1^2 1^2","2^2"]:
        p, k = 2, 5
        q = p**k

        def val(n):
            return min(k, (n & -n).bit_length()-1) if n else k

        counts = [0]*(k+1)
        for row in product(range(q),repeat=3):
            a,b,c = row
            if (a|b|c)%2 == 0:
                continue
            # Project the other two unit vectors along a unit pivot.
            i = next(i for i in range(3) if row[i]%p)
            inv = pow(row[i], -1, q)
            v,w = [tuple(-inv*row[j]%q if h==i else int(h==j)
                         for h in range(3)) for j in range(3) if j!=i]

            def pairing(u,t):
                x,y,z = mul(kind,u,t)
                return a*x+b*y+c*z

            actual = val(pairing(v,v)*pairing(w,w)-pairing(v,w)**2)
            if kind == "1111":
                expected = sum(map(val,(a,b,c,-a-b-c)))
            elif kind == "1^4":
                # t^4=2. Multiplying the trace representative by
                # 4t^3 gives c + bt + at^2.
                expected = min(4*val(c),4*val(b)+1,4*val(a)+2)
            elif kind == "1^2 1^2":
                # Multiply by 2t in each factor to get b+at, c-at.
                expected = sum(min(2*val(r),2*val(a)+1) for r in (b,c))
            else:
                # Over the unramified quadratic base, multiply by 2t.
                # Constant and linear coefficients have trace coordinates
                # (b,c) and (0,a) in the unramified trace-dual basis.
                expected = 2*min(2*min(val(b),val(c)),2*val(a)+1)
            assert actual == min(k,expected), (kind,row,actual,expected)
            counts[actual] += 1
        assert sum(counts) == q**3-(q//p)**3
        print(kind, "kernel determinant valuations (last bin >=5):",counts)


def main():
    for kind in ["1111","1^4","1^2 1^2","2^2"]:
        counts=[suborders(kind,e) for e in range(8)]
        print(kind,counts)
        if kind=="1111":
            assert counts == [split_coefficient(e) for e in range(8)]
        else:
            assert counts[1] == (3 if kind=="1^2 1^2" else 1)
    for a,x,y in product(range(40),repeat=3):
        d,h=max(0,x+y-a),max(0,y-a)
        assert d>=h and 2*x+2*y-d-(h+1)//2 <= (3*a+2*x+y)//2
    determinant_tests()
    binary_tests()
    print("Split coefficient, binary congruence and rounding tests passed.")


if __name__ == "__main__":
    main()

