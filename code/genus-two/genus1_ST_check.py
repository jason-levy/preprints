"""Check Paper I §11.1 against the type-dependent periods in A1 §7.

Compare with the coefficient in Shankar–Taniguchi, arXiv v1, Theorem 2.
The ratio is two for forms with real roots and one for definite forms.
"""
import numpy as np
from scipy.integrate import quad
def real_period_integral(poly):            # int over R of |poly(x)|^{-1/2}, splitting at real roots
    r = sorted(z.real for z in np.roots(poly) if abs(z.imag) < 1e-12)
    pts = [-np.inf] + r + [np.inf]; tot = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        f = lambda x: abs(np.polyval(poly, x))**-0.5
        tot += quad(f, a, b, limit=400)[0]
    return tot
def Omega(I, J):                           # E^{I,J}: y^2 = x^3 - (I/3)x - J/27 ; int over {cubic>0} dx/y
    c = [1, 0, -I/3, -J/27]
    r = sorted(z.real for z in np.roots(c) if abs(z.imag) < 1e-12)
    pts = r + [np.inf]; tot = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        if np.polyval(c, (a + (b if np.isfinite(b) else a + 2)) / 2) > 0:
            tot += quad(lambda x: np.polyval(c, x)**-0.5, a, b, limit=400)[0]
    return tot
def IJ(a, b, c, d, e): return 12*a*e - 3*b*d + c*c, 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*e*b*b - 2*c**3
tests = {'4 real roots': [1, -2, -7, 8, 12], '2 real roots': [1, 0, 1, 0, -3],
         'pos. definite': [1, 0, 1, 1, 3], 'neg. definite': [-1, 0, -1, -1, -3], '4 real roots (b)': [2, 1, -9, -1, 4]}
for name, q in tests.items():
    I, J = IJ(*q)
    roots = [z.real for z in np.roots(q) if abs(z.imag) < 1e-12]
    if roots:
        period = Omega(I, J) + Omega(I, -J)
        v1_period = period / 2
    else:
        period = Omega(I, J if q[0] > 0 else -J)
        v1_period = period

    # Split at each projective root to integrate the square-root singularities.
    def integrand(theta):
        c, s = np.cos(theta), np.sin(theta)
        return abs(sum(x*c**(4-i)*s**i for i, x in enumerate(q)))**-0.5

    angles = sorted(np.arctan2(1, x) for x in roots)
    average = quad(integrand, 0, np.pi, points=angles, limit=400)[0] / np.pi
    lhs = real_period_integral(q)
    np.testing.assert_allclose([lhs, np.pi*average], period, rtol=1e-8)
    np.testing.assert_allclose(lhs/v1_period, 2 if roots else 1, rtol=1e-8)
    print(f"{name:18s} period = {period:.10f}   K-average = {average:.10f}   ratio to v1 = {lhs/v1_period:.8f}")
