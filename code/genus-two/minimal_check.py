# Check the signature-phase formula for hat(mu_min) in the genus-1 case (n=3), where hat(mu_min) has the
# independent expression  int_R dx / sqrt|q_T(x)|,  q_T(x) = B(w(x), T w(x)),  w(x) = (1, x, -x^2/2) isotropic.
import numpy as np, math
from scipy.integrate import quad
S = np.fliplr(np.eye(3))                     # B(u,v) = 2u1v3 + u2v2 (antidiagonal), signature (2,1)
r2 = np.sqrt(.5)
pvec = [r2*np.array([1,0,1.]), np.array([0,1,0.])]; nvec = [r2*np.array([1,0,-1.])]
def make_T(t, eps, seed, blk=None):
    pos = list(pvec); neg = list(nvec); T = np.zeros((3,3))
    for ti, ei in zip(t, eps):
        b = pos.pop() if ei > 0 else neg.pop(); T += ti*ei*np.outer(b, b) @ S
    if blk is not None:   # complex pair on span(p,n): matrix [[a,b],[-b,d]]
        a, bb, d = blk; p, n = pos.pop(), neg.pop()
        T += (a*np.outer(p,p) - bb*np.outer(n,p))@S - (bb*np.outer(p,n) + d*np.outer(n,n))@S
    T -= np.trace(T)/3*np.eye(3)
    rs = np.random.default_rng(seed); Y = rs.normal(size=(3,3)); X = Y - S@Y.T@S
    from scipy.linalg import expm; g = expm(0.4*X); assert np.allclose(g.T@S@g, S)
    return g@T@np.linalg.inv(g)
def quartic_period(T):
    w = lambda x: np.array([1.0, x, -x*x/2])
    q = lambda x: w(x)@S@T@w(x)
    c = np.polyfit(np.linspace(-3,3,9), [q(x) for x in np.linspace(-3,3,9)], 4)
    roots = np.sort(np.roots(c)[abs(np.roots(c).imag) < 1e-9].real)
    pts = [-np.inf] + list(roots) + [np.inf]; tot = 0
    for a, b in zip(pts[:-1], pts[1:]):
        if np.isinf(a) and np.isinf(b): tot += quad(lambda x: 1/np.sqrt(abs(q(x))), -np.inf, np.inf, limit=400)[0]
        elif np.isinf(a): tot += quad(lambda u: 2*u/np.sqrt(abs(q(b-u*u))), 0, np.inf, limit=400)[0]
        elif np.isinf(b): tot += quad(lambda u: 2*u/np.sqrt(abs(q(a+u*u))), 0, np.inf, limit=400)[0]
        else: tot += quad(lambda th: 2*(b-a)*np.sin(th)*np.cos(th)/np.sqrt(abs(q(a+(b-a)*np.sin(th)**2))), 0, np.pi/2, limit=400)[0]
    return tot, len(roots)
def phase_formula(T, eps_sorted):
    c = np.poly(T); f = lambda x: np.polyval(c, x)
    ev = np.linalg.eigvals(T); tr = np.sort(ev[abs(ev.imag) < 1e-9].real)
    pts = [-np.inf] + list(tr) + [np.inf]; tot = 0
    for j, (a, b) in enumerate(zip(pts[:-1], pts[1:])):
        x0 = (a+b)/2 if np.isfinite(a) and np.isfinite(b) else (b-1 if np.isfinite(b) else a+1)
        sig = sum(e*np.sign(t-x0) for t, e in zip(tr, eps_sorted))
        coef = math.cos(math.pi*sig/4)
        if np.isinf(a): A = quad(lambda u: 2*u/np.sqrt(abs(f(b-u*u))), 0, np.inf, limit=400)[0]
        elif np.isinf(b): A = quad(lambda u: 2*u/np.sqrt(abs(f(a+u*u))), 0, np.inf, limit=400)[0]
        else: A = quad(lambda th: 2*(b-a)*np.sin(th)*np.cos(th)/np.sqrt(abs(f(a+(b-a)*np.sin(th)**2))), 0, np.pi/2, limit=400)[0]
        tot += coef*A
    return tot
for eps in ([-1,1,1], [1,-1,1], [1,1,-1]):
    for t in ([-1.1, 0.2, 0.9], [-0.5, -0.3, 0.8], [-1.6, 0.7, 0.9]):
        for seed in (0, 3):
            T = make_T(t, eps, seed); qp, nr = quartic_period(T); pf = phase_formula(T, eps)
            print(f"eps={eps} t={t} seed={seed}: quartic period={qp:.6f} (#real roots of quartic={nr}), phase formula={pf:.6f}, ratio={qp/pf:.6f}")
for blk in ((0.2, 0.9, -0.1), (-0.3, 1.2, 0.4)):
    for seed in (0, 3):
        T = make_T([0.5], [1], seed, blk); qp, nr = quartic_period(T); pf = phase_formula(T, [1])
        print(f"complex pair {blk} seed={seed}: quartic period={qp:.6f} (#real roots={nr}), phase formula={pf:.6f}, ratio={qp/pf:.6f}")
