"""Numerical B and C for the usual ternary cubic height, by discriminant sign.

Run with Python 3, NumPy, SciPy and mpmath. These are convergence checks,
not interval bounds. The sign proof in the paper is independent of quadrature.
"""
from math import pi

import mpmath as mp
import numpy as np
from scipy.special import roots_legendre


ZETA2 = pi**2 / 6
with mp.workdps(40):
    KAPPA = float((mp.euler - mp.log(2 * mp.pi)) / 6
                  + mp.diff(mp.zeta, 2) / (3 * mp.zeta(2)))


def rule(n):
    """Gauss-Legendre on (0,1)."""
    x, w = roots_legendre(n)
    return (1 + x) / 2, w / 2


def moments(a, b, inner):
    """I,J averaged over b and -b, using reflection of the real line."""
    t, w = inner
    p = np.roots([1, 0, a, b])
    r = np.roots([3, 0, 6*a, 12*b, -a*a])
    # Split at every real root and the projections of nearby complex roots.
    points = np.unique(np.r_[-2, p.real, r.real, 2])
    assert points[0] == -2 and points[-1] == 2
    # Approach each endpoint from its interval midpoint with a fourth power.
    endpoints = np.r_[points[:-1], points[1:]]
    half = np.diff(points) / 2
    steps = np.r_[half, -half]
    offset = steps[:, None] * t**4

    def product(roots):
        # Subtract roots before adding the small offset to avoid cancellation.
        distances = (endpoints[:, None] - roots)[:, None, :] + offset[:, :, None]
        return np.abs(np.prod(distances, axis=-1))

    P = product(p)
    R = 3 * product(r)
    mass = 4 * np.abs(steps[:, None]) * t**3 * w / np.sqrt(P)
    I = mass.sum()
    J = (mass * np.log(R / (4 * P))).sum()
    for sign in (1, -1):
        x = sign * 2 / t**4
        P = np.abs(x**3 + a*x + b)
        R = np.abs(3*x**4 + 6*a*x**2 + 12*b*x - a*a)
        mass = 8 * w / t**5 / np.sqrt(P)
        I += mass.sum()
        J += (mass * np.log(R / (4 * P))).sum()
    return I / 2, J / 2


def coefficients(sign, n):
    """Integrate the faces after analytic radial integration."""
    inner = rule(n)
    I = J = 0.0
    for t, weight in zip(*rule(n)):
        # Pair opposite b values. Cluster at the discriminant corners.
        if sign == 1:
            faces = [(-1/3, (1-t*t)*2/27, 16/81 * 2*t)]
        else:
            faces = [(1/3, t*2/27, 16/81),
                     ((2*t*t-1)/3, 2/27, 24/81 * 4*t)]
        for a, b, density in faces:
            i, j = moments(a, b, inner)
            I += i * weight * density
            J += j * weight * density
    return 2*ZETA2*I/9, 4*ZETA2*((2*KAPPA-pi/6-2/27)*I+J/3)


if __name__ == "__main__":
    print("nodes   sign     X^(3/4) log X        X^(3/4)")
    for n in (32, 64, 128, 256):
        for sign in (1, -1):
            B, C = coefficients(sign, n)
            print(f"{n:5d}   {sign:+4d}   {B:15.10f}   {C:15.10f}")
