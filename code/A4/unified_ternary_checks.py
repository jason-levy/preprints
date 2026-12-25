"""Algebra and arithmetic checks for the unified ternary cubic paper.

Run with Python 3, SymPy and mpmath. These checks do not prove the reduction
theorem, the analytic estimates, or their uniformity. The final numerical test
uses a Gaussian to check the sign of the small-end correction independently.
"""
from collections import Counter
from itertools import combinations
from math import gcd

import mpmath as mp
import sympy as sp


def check_geometry():
    x, y, z = xyz = sp.symbols("x y z")
    a, b, c, d, e, f, g, A, B = sp.symbols("a b c d e f g A B")
    mons = [x**3, x*x*y, x*x*z, x*y*y, x*y*z, y**3, x*z*z, y*y*z, y*z*z, z**3]

    def coeffs(form, basis=mons):
        poly = sp.Poly(form, *xyz)
        return sp.Matrix([poly.coeff_monomial(t) for t in basis])

    def tangent(form):
        return ([-xyz[j]*form.diff(xyz[i]) for i in range(3) for j in range(3) if i != j]
                + [xyz[i+1]*form.diff(xyz[i+1])-xyz[i]*form.diff(xyz[i]) for i in range(2)])

    W = y*y*z - x**3 - a*x*z*z - b*z**3
    columns = tangent(W) + [W.diff(a), W.diff(b)]
    assert abs(sp.Matrix.hstack(*map(coeffs, columns)).det()) == 108
    q = sp.Symbol("q", nonzero=True)
    scaled = W.subs({a: q**12*a, b: q**18*b, x: q*x, y: q**4*y, z: q**-5*z})
    assert sp.expand(scaled - q**3*W) == 0
    for v in tangent(x**3 + y**3 + z**3 + a*x*y*z):
        h = coeffs(v)
        assert h[0] + h[5] + h[9] == h[4] == 0

    F = c*x*z*z + b*y**3 + e*x*y*y + f*x*y*z + g*x*x*z + A*x*x*y + B*x**3
    rot = [xyz[i]*F.diff(xyz[j]) - xyz[j]*F.diff(xyz[i]) for i, j in combinations(range(3), 2)]
    jac = sp.Matrix.hstack(*(coeffs(v, [z**3, y*z*z, y*y*z]) for v in rot)).det()
    assert sp.expand(jac**2 - 9*b**2*c**4) == 0

    l, m, n = sp.symbols("l m n")

    def shear(v):
        return v.subs({y: y+l*x, z: z+m*y+n*x}, simultaneous=True)

    assert coeffs(shear(F), [x*y*y, x*y*z, x*x*z, y**3, x*z*z]) == sp.Matrix(
        [e + 3*b*l + f*m + c*m*m, f + 2*c*m, g + f*l + 2*c*n, b, c])
    assert coeffs(shear(F+d*y*y*z), [y**3, x*z*z, y*y*z]) == sp.Matrix([b+d*m, c, d])

    # g = radical(lambda) diag(M,1) a_p. Here H = exp(s/2), R = exp(p/3).
    H, R = sp.symbols("H R", positive=True)
    j = sp.Symbol("j")
    M = sp.Matrix([[1/H, 0], [l/H, H]])
    lam = sp.Matrix([n, m])
    xy = M*sp.Matrix([x, y])/R
    zz = z*R**2 + lam.dot(xy)
    source = F + d*y*y*z + j*y*z*z + a*z**3
    image = source.subs({x: xy[0], y: xy[1], z: zz}, simultaneous=True)
    low = coeffs(image, [x*z*z, y*z*z, z**3])
    shifted = R**3*M.T*(sp.Matrix([c, j]) + 3*a*lam)
    assert (low - shifted.col_join(sp.Matrix([R**6*a]))).applyfunc(sp.expand).is_zero_matrix
    assert M.det() == 1
    assert sp.Matrix([n+l*m, m]).jacobian([n, m]).det() == 1
    print("Weierstrass scaling, Jacobians, Hesse conormals, shears and Levi action verified")

    # Homogenizing the cubic after completing the square gives a repeated
    # factor modulo c. Depressing it leaves the coefficients A' and B'.
    r = sp.Symbol("r")
    C, D, E, J = 4*b*c, 4*c*e-f**2, 4*c*A-2*f*g, 4*c*B-g**2
    poly = C*r**3 + D*r**2 + E*r + J
    assert sp.expand(poly.subs(c, 0) + (f*r+g)**2) == 0
    disc = sp.discriminant(poly, r)
    Ap = (E-D**2/(3*C))/(4*c)
    Bp = (J-D*E/(3*C)+2*D**3/(27*C**2))/(4*c)
    assert sp.cancel(poly.subs(r, r-D/(3*C)) - 4*c*(b*r**3+Ap*r+Bp)) == 0
    S, T = b*c**2*Ap, -b**2*c**3*Bp
    assert sp.cancel(256*(4*S**3+27*T**2) + b**2*c**2*disc) == 0
    assert disc.subs(c, 0).expand() == 0
    assert sp.cancel(D**2 - 3*C*E + 48*S) == 0
    assert sp.cancel(1728*T + 27*C**2*J - 9*C*D*E + 2*D**3) == 0
    model = W.subs({a:S, b:T, x:y, y:c*z, z:-x/(b*c)}, simultaneous=True)
    assert sp.cancel(-b*model - (c*x*z*z+b*y**3+Ap*x*x*y+Bp*x**3)) == 0
    assert 2304 % (48**2) == (2304*12) % 1728 == 0
    assert sp.cancel(S.diff(A) - b*c**2) == 0 and S.diff(B) == 0
    assert sp.cancel(T.diff(B) + b**2*c**3) == 0
    assert sp.expand(4*c*F-x*(2*c*z+f*y+g*x)**2
                     - (C*y**3+D*y*y*x+E*y*x*x+J*x**3)) == 0
    # Recover the binary cubic after an arbitrary shear by taking x=1.
    sheared = shear(F).subs({x: 1, y: r}).expand()
    recovered = 4*c*sheared.subs(z, 0)-sheared.coeff(z, 1)**2
    assert (recovered-poly.subs(r, r+l)).expand() == 0
    assert sp.hessian(F+d*y*y*z, xyz).subs({x: 0, y: 0, z: 1}).det() == -8*c*c*d
    cubic = x**3+a*x+b
    flex = 12*x*cubic-cubic.diff(x)**2
    whess = sp.hessian(W, xyz).det().subs(z, 1).expand().subs(y**2, cubic)
    assert (whess-8*flex).expand() == 0
    assert (flex.diff(x)-12*cubic).expand() == 0
    print("Flex equations, translation, invariant steps and discriminant divisibility verified")


def check_signs():
    x, a, b = sp.symbols("x a b")
    p = x**3+a*x+b
    R = 12*x*p-p.diff(x)**2
    f = p.diff(x)**2/(4*p)-2*x
    assert sp.cancel(x-f-R/(4*p)) == 0
    assert sp.cancel(p.subs(x, f)-p*f.diff(x)**2/4) == 0
    assert p.subs({x:-x, b:-b}, simultaneous=True) == -p
    assert R.subs({x:-x, b:-b}, simultaneous=True).expand() == R.expand()

    # Reassemble Q from the affine constant and the logarithmic Hessian.
    U, V, Lp, LR, Lz = sp.symbols("U V Lp LR Lz")
    finite_part = 4*(Lp+sp.log(4)*U)+2*sp.pi*V+6*Lz
    hessian = 2*LR+3*Lz
    Q = -finite_part/12+hessian/6
    assert sp.expand(Q-((LR-Lp-sp.log(4)*U)/3-sp.pi*V/6)) == 0

    # Integrate in radius, with the invariant-plane Jacobian and X = Y^12.
    k, J = sp.symbols("k J")
    r = sp.Symbol("r", positive=True)
    assert 36*sp.integrate(2*U*r**8/36, (r, 0, 1)) == 2*U/9
    C = 36*sp.integrate(r**8*((2*k-sp.pi/6)*U+(J+2*U*sp.log(r))/3), (r, 0, 1))
    assert sp.expand(C-4*((2*k-sp.pi/6-sp.Rational(2, 27))*U+J/3)) == 0

    # Numerical checks of the beta constants by subtracting the poles.
    with mp.workdps(70):
        s = mp.mpf("1e-25")
        for q in (mp.mpf("0.5"), mp.mpf("0.5")-s):
            assert abs(mp.beta(q, s)-1/s-2*mp.log(2)) < mp.mpf("1e-23")
        assert abs(mp.beta(mp.mpf("0.5"), mp.mpf("0.5")-s)-mp.pi) < mp.mpf("1e-23")
    print("Doubling, affine finite part, beta constants and radial coefficients verified")


def check_stabilizers():
    x, y, z, d, P = sp.symbols("x y z d P")
    basis = sp.Matrix([x, y, z])
    split = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, -1]])
    glued = sp.Matrix([[1, 0, 0], [1, 0, -1], [0, 1, -1]])
    restriction = sp.Matrix([[3, 0, 0], [2, 1, 0], [1, 0, 1]])
    assert restriction.det() == 3 and glued*restriction == restriction*split
    monomials = [x**i*y**j*z**(3-i-j) for i in range(4) for j in range(4-i)]
    for matrix in (split, glued):
        assert matrix**3 == sp.eye(3) and matrix.det() == 1
        action = dict(zip(basis, matrix*basis))
        differences = [sp.Poly(m.subs(action, simultaneous=True)-m, x, y, z)
                       for m in monomials]
        assert sp.Matrix([[f.coeff_monomial(m) for m in monomials]
                          for f in differences]).rank() == 6
    omega = (-1+sp.I*sp.sqrt(3))/2
    z1, z2 = y+omega*z, y+omega**2*z
    coords = sp.Matrix([x, z1, z2]).jacobian(basis)
    assert (coords*split-sp.diag(1, omega, omega**2)*coords).applyfunc(sp.expand).is_zero_matrix
    assert sp.expand(coords.det()**2) == -3

    # Compute the flex-slice coefficients from the Hesse pencil.
    X = sp.Matrix([z, x-z+d*y/3, y])
    assert X.jacobian(basis).det() == 1
    form = sp.Poly(sum(t**3 for t in X)+d*sp.prod(X), x, y, z)
    b, c, e, f, g, A, B = [form.coeff_monomial(t) for t in
                           (y**3, x*z**2, x*y**2, x*y*z, x**2*z, x**2*y, x**3)]
    assert (b, c, e, f, g, A, B) == (1+d**3/27, 3, d**2/3, -d, -3, d, 1)
    assert len(form.terms()) == 7
    a0, a1, a2, a3 = 4*b*c, 4*c*e-f*f, 4*c*A-2*f*g, 4*c*B-g*g
    S = -d**4/48+9*d*P/2
    T = d**6/864+5*d**3*P/8-27*P**2/4
    assert sp.expand(48*S.subs(P, 1)-3*a0*a2+a1**2) == 0
    assert sp.expand(1728*T.subs(P, 1)+27*a0**2*a3-9*a0*a1*a2+2*a1**3) == 0
    assert sp.expand(4*S**3+27*T**2-P*(d**3+27*P)**3/16) == 0
    assert sp.expand(S.subs(P, -d**3/27)) == -3*d**4/16
    print("Integral actions, fixed spaces, Hesse invariants and discriminant verified")


def check_lifts():
    # Exhaust all right-hand sides having solutions, including zero.
    # For the exact congruence, reduction modulo c has fibres of size <=4.
    for prime, max_power in [(2, 8), (3, 5), (5, 3), (7, 2)]:
        for k in range(1, max_power+1):
            modulus = prime**k
            def products(f, g, m):
                return (f*f % m, 2*f*g % m, g*g % m)
            weak = Counter(products(f, g, modulus)
                           for f in range(modulus) for g in range(modulus))
            for rhs, count in weak.items():
                common = gcd(modulus, *rhs)
                if common == modulus:
                    assert count == prime**(2*(k//2))
                else:
                    assert common in [prime**i for i in range(0, k, 2)]
                    assert count <= 16*common
            exact = Counter(products(f, g, 4*modulus)
                            for f in range(2*modulus) for g in range(2*modulus))
            for rhs, count in exact.items():
                assert count <= 4*weak[tuple(t % modulus for t in rhs)]
    threshold = sp.Rational(36, 5)
    D = 12-sp.Rational(2, 3)*threshold
    assert D == threshold
    small = max(threshold, 4+threshold/2, 6, 10-threshold/2)
    large = max(D, 4+D/2)
    assert small == large == sp.Rational(38, 5) < 8
    assert large/12 == sp.Rational(19, 30)
    # Three residue intervals, four signs of b,c and the flag quotient.
    assert sp.Rational(2*3*2*4, 4*36) == sp.Rational(1, 3)
    assert sp.Rational(4, 3)-sp.Rational(1, 3) == 1
    print("Lift multiplicities, including powers of two, and large-range exponents verified")


def check_weights():
    s, t = sp.symbols("s t")
    h1, h2, h3 = -(2*s+t)/3, (s-t)/3, (s+2*t)/3
    # In the integral diagonal basis H_1, H_2 the coordinates are h1, -h3.
    assert sp.Matrix([h1, -h3]).jacobian([s, t]).det() == sp.Rational(1, 3)
    assert (h2-h1) + (h3-h1) + (h3-h2) == 2*(s+t)
    powers = [(3,0,0), (2,1,0), (2,0,1), (1,2,0), (1,1,1),
              (0,3,0), (1,0,2), (0,2,1), (0,1,2), (0,0,3)]
    weights = [-(i*h1 + j*h2 + k*h3) for i, j, k in powers]
    assert weights == [2*s+t, s+t, s, t, 0, t-s, -t, -s, -s-t, -s-2*t]
    assert sum(weights) == 0
    assert sum(weights[:6]) + weights[7] == 4*(t+s/2)
    assert sum(weights[:5]) == 4*s + 3*t

    # Here s,t denote the normalized variables s/log Y,t/log Y.
    half = sp.Rational(1, 2)
    cells = {
        "I": ([(0, 0), (0, half), (1, 0)], 10-2*s-2*t),
        "A": ([(0, half), (0, 1), (1, 0)], 9-s),
        "B": ([(0, 1), (1, 0), (1, 1)], 8+t),
        "F": ([(1, 0), (1, 1), (2, 1)], 7+s+t),
    }
    for name, (vertices, exponent) in cells.items():
        points = [{s: i, t: j} for i, j in vertices]
        for w in weights:
            values = [(1+w).subs(pt) for pt in points]
            assert min(values) >= 0 or max(values) <= 0
        for pt in points:
            density = sum(max(0, (1+w).subs(pt)) for w in weights) - 2*pt[s] - 2*pt[t]
            assert density == exponent.subs(pt)
            assert (t+s/2).subs(pt) <= 2
            if name in ("I", "A"):
                assert pt[s]+pt[t] <= 1
            else:
                assert pt[s]+pt[t] >= 1
    assert sp.expand(cells["I"][1]-1+s) == 9-2*(t+s/2)
    assert cells["A"][1]-1+s == 8
    assert cells["F"][1]-(1+s+t) == 6
    # One choice of parameters for the sharp, small-parameter estimate.
    alpha = sp.Rational(1, 200)
    norm_loss, cutoff, extra_smoothing = 4*alpha, 8*alpha, 2*alpha
    decay = sp.Rational(3, 2)
    frequency_bound = 10 - decay*(1-norm_loss) + (10-decay)*cutoff
    assert frequency_bound == sp.Rational(887, 100)
    assert cutoff - norm_loss - extra_smoothing > 0
    assert 9 - extra_smoothing == 9 - 2*alpha == sp.Rational(899, 100)
    print("Haar factor, monomial weights, cell extrema and Fourier exponent verified")


def check_endpoints():
    Y, u, w, E, D, et = sp.symbols("Y u w E D et", positive=True)
    # E = exp(C), u = exp(t)/Y, w = exp(s)/Y, r = exp(s-t)/Y.
    r = w/(Y*u)
    es = Y*w
    weighted_five = Y**5*es**4*(Y*u)**3/(es*Y*u)**2
    assert sp.cancel(weighted_five - Y**10*r**2*u**3) == 0
    assert sp.cancel(weighted_five/r - Y**9*w*u**2) == 0
    assert sp.cancel(Y*es*(Y*u) - Y**4*r*u**2) == 0
    assert sp.cancel(Y*es**2*(Y*u) - Y**6*r**2*u**3) == 0
    # On the shallow side D = Y exp(-s-t), et = exp(t).
    assert sp.cancel(Y**8*(D**2 + D*et)/(D*et) - Y**8*(D/et+1)) == 0
    w0 = E/(Y*u)
    r0 = w0/(Y*u)
    assert sp.cancel((Y*w0)*(Y*u) - Y*E) == 0
    # The smooth +w0 term cancels the omitted b-sum integral exactly.
    assert sp.cancel(Y**9*u**2*w0 - Y**10*u**3*r0) == 0
    assert sp.integrate(Y**9*u*w0**2/u, (u, 1/Y, sp.oo)) == E**2*Y**8
    assert sp.integrate(Y**10*u**2*r0**2/u, (u, 1/Y, sp.oo)) == E**2*Y**8/2

    L, y, C, logu = sp.symbols("L y C logu")
    t = y + logu
    length = sp.expand(2*(L-t) - (y+C-t))
    assert length == 2*L-2*y-C-logu
    minus_log_w0 = y+logu-C

    # The value and first derivative of the c Tate integral at 2, after
    # compact averaging. Zp denotes zeta'(2), with its actual sign.
    Z, Zp = sp.pi**2/6, sp.Symbol("Zp")
    P, FP, Pg, Pk = sp.symbols("P FP Pg Pk")
    gamma, log2pi = sp.symbols("gamma log2pi")

    def unfold_c(linear):
        return linear.subs(logu, 0)*Z*2*P + linear.diff(logu)*(Zp*2*P + Z*2*Pg)

    borel = sp.Rational(1, 3)/4
    levi = borel*sp.pi/3
    assert borel*12/3 == sp.Rational(1, 3)
    I = levi/2 * (2*sp.pi*P*(2*L-y-log2pi) - sp.pi*FP)
    J1 = borel*unfold_c(length)
    Jd = borel*(unfold_c(gamma+minus_log_w0) + 2*Z*Pk)
    Q = -FP/12 + Pg/3 + Pk/6
    kappa = (gamma-log2pi)/6 + Zp/(3*Z)
    assert sp.expand(I-J1+Jd - Z*(P*(y/3+kappa)+Q)) == 0
    # Homogeneity and invariance of the regularized period combination.
    h, m = sp.symbols("h m")
    assert sp.expand(Q.subs({FP: FP+2*h*P, Pg: Pg+h*P, Pk: Pk+h*P}) - Q - h*P/3) == 0
    assert sp.expand(Q.subs({FP: FP-6*h, Pg: Pg-2*h+m, Pk: Pk+h-2*m}) - Q) == 0
    print("Strip length, endpoint cancellation, zeta derivative and period factors verified")


def check_gaussian():
    # For H(x)=exp(-pi*x^2), the d-sum integrated from w0 is a sum of
    # erfc integrals. The cutoff n*w0=8 puts the discarded tail below 1e-85.
    with mp.workdps(50):
        log_moment = (mp.digamma(mp.mpf("0.5")) - mp.log(mp.pi))/2
        for inverse in (8, 16):
            w0 = mp.mpf(1)/inverse
            integral = mp.fsum(mp.erfc(mp.sqrt(mp.pi)*n*w0)/n for n in range(1, 8*inverse+1))
            correction = integral - (mp.euler - mp.log(w0) + log_moment)
            assert abs(correction/w0-1) < mp.mpf("1e-45")
    print("Gaussian check of the +w0 term passed at w0 = 1/8 and 1/16")


if __name__ == "__main__":
    check_geometry()
    check_stabilizers()
    check_signs()
    check_lifts()
    check_weights()
    check_endpoints()
    check_gaussian()
