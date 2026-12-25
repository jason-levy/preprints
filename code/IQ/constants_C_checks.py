r"""Checks for the constants of imag_quadratic_secondary.tex, section 2.4.

 (1) SU(2)-average for the stratum S(0)_2 (complex analogue of P1 Lemma 5.2(2)):
       lim_{eps->0} (1/(pi eps^2)) int_{SU(2)} |b(k^{-1}f)|^2 1_{|a(k^{-1}f)|<eps} dk = 4/pi
     for f with Delta(f) != 0, where a, b are the x^4 and x^3y coefficients of
     (k^{-1}f)(x,y) = f(k (x,y)^T).  Monte Carlo over Haar measure on SU(2) = S^3.
 (2) SU(2)-average for the stratum S(0)_1: int |a(k^{-1}f)|^{-1} dk = Pi_C(f)/pi.
 (3) Stab_{SL2(C)}(L(I,J)) has order 4 when Delta(I,J) = 0 != (I,J).
 (4) Arithmetic of the constants: 48/5832 = 2/243, 8/5832 = 1/729,
     Lebesgue volume of {H<1} = {|I|<1,|J|<2} in C^2 is 4 pi^2.
 (5) Haar measure of section 2.1 vs hyperbolic volume: dg = 4 pi dvol_H3 dk, hence
     vol(SL2(O)\SL2(C)) = 2 pi vol(PSL2(O)\H^3) = |D|^{3/2} zeta_k(2)/(2 pi)
     (Humbert).  Checked here only through the Jacobian 8 pi r^{-5} d^2x dr = 4 pi * 2 r^{-5} d^2x dr.
"""
import numpy as np
from fractions import Fraction
import math

ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)

rng = np.random.default_rng(7)

def f_eval(cf, v1, v2):
    a, b, c, d, e = cf
    return a*v1**4 + b*v1**3*v2 + c*v1**2*v2**2 + d*v1*v2**3 + e*v2**4
def grad(cf, v1, v2):
    a, b, c, d, e = cf
    f1 = 4*a*v1**3 + 3*b*v1**2*v2 + 2*c*v1*v2**2 + d*v2**3
    f2 = b*v1**3 + 2*c*v1**2*v2 + 3*d*v1*v2**2 + 4*e*v2**3
    return f1, f2

# (1)
N = 4_000_000
res = []
for trial in range(3):
    cf = rng.normal(size=5) + 1j*rng.normal(size=5)
    acc = []
    for eps in (0.06, 0.03):
        tot = 0.0
        for rep in range(5):
            z = rng.normal(size=(N, 4))
            z /= np.linalg.norm(z, axis=1, keepdims=True)
            v1 = z[:, 0] + 1j*z[:, 1]; v2 = z[:, 2] + 1j*z[:, 3]
            aval = f_eval(cf, v1, v2)
            g1, g2 = grad(cf, v1, v2)
            bval = g1*(-np.conj(v2)) + g2*np.conj(v1)
            m = np.abs(aval) < eps
            tot += np.sum(np.abs(bval[m])**2) / N
        acc.append(tot/5/(np.pi*eps**2))
    res.append(acc)
    print("   S(0)_2 average, eps=.06,.03:", [round(x, 4) for x in acc], " target 4/pi =", round(4/np.pi, 4))
check("(1) S(0)_2 SU(2)-average -> 4/pi (Monte Carlo, 3%)",
      all(abs(r[-1] - 4/np.pi) < 0.03*4/np.pi for r in res))

# (2)
from scipy.special import roots_legendre

def PiC(cf, order):
    """Plane integral for a quartic with four distinct finite roots."""
    # Partition by normalized inverse twelfth powers of distances to roots.
    # In the chart around root i, the polar Jacobian cancels its simple pole.
    # Other poles acquire eleven powers of vanishing. With r=t/(1-t),
    # three remaining distance factors cancel the radial Jacobian up to 1-t.
    roots = np.roots(cf)
    x, w = roots_legendre(order)
    t = (x[:, None] + 1) / 2
    circle = np.exp(2j*np.pi*np.arange(2*order)/(2*order))
    total = 0.
    for i, root in enumerate(roots):
        diff = root - np.delete(roots, i)
        d = np.abs((1-t)[..., None]*diff + (t*circle)[..., None])
        weight = 1 / (1 + np.sum((t[..., None]/d)**12, axis=-1))
        radial = (1-t)*weight / np.prod(d, axis=-1)
        total += np.pi * np.dot(w, radial.mean(axis=1))
    return total / abs(cf[0])

cf = np.array([1.0, 0.3+0.2j, -0.7j, 0.4, 1.1-0.5j])
z = rng.normal(size=(4_000_000, 4)); z /= np.linalg.norm(z, axis=1, keepdims=True)
v1 = z[:, 0] + 1j*z[:, 1]; v2 = z[:, 2] + 1j*z[:, 3]
mc = np.mean(1/np.abs(f_eval(cf, v1, v2)))
coarse, direct = PiC(cf, 192), PiC(cf, 384)
check("(2a) full-plane quadrature agrees under grid doubling", abs(coarse-direct) < 1e-7)
print("   E|a|^-1 =", mc, " Pi_C/pi =", direct/np.pi)
check("(2) SU(2)-average of |a|^{-1} equals Pi_C/pi (2%)", abs(mc - direct/np.pi) < 0.02*mc)

# (3) stabilizer of L(I,J) at Delta=0: I = 3 s^2, J = -54 s^3 ... choose p_c with double root
def act_num(cf, g):
    p = np.array([g[0, 0], g[1, 0]]); q = np.array([g[0, 1], g[1, 1]])
    out = np.zeros(5, complex)
    for i in range(5):
        term = np.array([cf[i]], complex)
        for _ in range(4 - i): term = np.polymul(term, p)
        for _ in range(i): term = np.polymul(term, q)
        out += np.r_[np.zeros(5 - len(term)), term]
    return out
# L = y (x - al y)^2 (x - al' y), with al' = -2 al (so p_c is a depressed cubic)
al = 0.7 + 0.4j; alp = -2*al
Lc = np.array([0, 1, -(2*al + alp), al**2 + 2*al*alp, -al**2*alp], complex)
I = 12*Lc[0]*Lc[4] - 3*Lc[1]*Lc[3] + Lc[2]**2
J = 72*Lc[0]*Lc[2]*Lc[4] + 9*Lc[1]*Lc[2]*Lc[3] - 27*Lc[0]*Lc[3]**2 - 27*Lc[4]*Lc[1]**2 - 2*Lc[2]**3
print("   Delta(L) =", (4*I**3 - J**2)/27)
# candidate: Mobius M fixing al, swapping inf <-> alp: z -> (al*z + c)/(z - al) form; solve generally
# roots in P^1 as points (x:y); the action (g.f)(x,y) = f((x,y)g) maps roots by r -> r g^{-1}
def mob(src, dst):
    def to_std(zs):
        # matrix sending zs -> (0, inf, 1) acting on column (z,1): z -> (Az+B)/(Cz+D)
        z1, z2, z3 = zs
        def col(z):
            return np.array([z, 1.0]) if z is not None else np.array([1.0, 0.0])
        # build via cross ratio with homogeneous coords
        P = [col(z) for z in zs]
        M = np.array([[P[1][1], -P[1][0]], [P[0][1], -P[0][0]]], complex)  # sends P0->(0:1)? adjust below
        # generic: map z -> (z - z1)(z3 - z2)/((z - z2)(z3 - z1)) homogeneously
        def lin(Pa):  # linear form vanishing at Pa: (x,y) -> Pa[1] x - Pa[0] y
            return np.array([Pa[1], -Pa[0]], complex)
        l1, l2 = lin(P[0]), lin(P[1])
        s = (l2 @ P[2]) / (l1 @ P[2])
        return np.vstack([l1*s, l2])
    return np.linalg.inv(to_std(dst)) @ to_std(src)
found = []
roots = [al, None, alp]   # None = infinity (root of y)
for perm in ([al, None, alp], [al, alp, None]):
    Mt = mob(roots, perm)
    for cand in (Mt, np.linalg.inv(Mt), Mt.T, np.linalg.inv(Mt).T):
        g = cand/np.sqrt(np.linalg.det(cand))
        for sg in (1, -1):
            gg = sg*g
            if np.allclose(act_num(Lc, gg), Lc, atol=1e-9):
                if not any(np.allclose(gg, h) for h in found):
                    found.append(gg)
print("   |Stab(L)| at Delta=0 found:", len(found))
check("(3) Stab_{SL2(C)}(L(I,J)) has order 4 on Delta=0", len(found) == 4)

# (4)
check("(4a) 48/5832 = 2/243", Fraction(48, 5832) == Fraction(2, 243))
check("(4b) 8/5832 = 1/729", Fraction(8, 5832) == Fraction(1, 729))
check("(4c) vol{|I|<1,|J|<2} = pi * 4 pi = 4 pi^2", abs(math.pi*1**2*math.pi*2**2 - 4*math.pi**2) < 1e-12)
# (5) dg = 8 pi r^-5 d^2x dr dk (section 2.1) ; hyperbolic d^2x dh/h^3 with h = r^2: 2 r^-5 d^2x dr
check("(5) dg / dvol_H3 = 4 pi", abs(8*math.pi/2 - 4*math.pi) < 1e-12)

print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
