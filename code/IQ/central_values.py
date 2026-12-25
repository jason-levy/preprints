"""Integer certificates for positivity of L(1/2, chi_D) in the nine fields."""
from math import isqrt

def character(q, n):
    if q == 4:
        return (0, 1, 0, -1)[n % 4]
    if q == 8:
        return (0, 1, 0, 1, 0, -1, 0, -1)[n % 8]
    u = pow(n, (q - 1) // 2, q)
    return -1 if u == q - 1 else u

def certificate(q):
    scale = 10**9
    values = [character(q, n) for n in range(q)]
    partial = bound = 0
    for n in range(1, q + 1):
        partial += values[n % q]
        bound = max(bound, abs(partial))
    assert partial == 0
    cutoff = 100*q*q
    total = sum(values[n % q] * isqrt(scale**2 // n)
                for n in range(1, cutoff + 1))
    lower = total - cutoff - bound * scale // isqrt(cutoff) - 1
    assert lower > 0
    print(-q, bound, cutoff, lower, '/', scale)

if __name__ == "__main__":
    for modulus in (3, 4, 7, 8, 11, 19, 43, 67, 163):
        certificate(modulus)
