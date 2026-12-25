"""
Numerical test: Fourier transform of the subregular (4,1) nilpotent orbital measure for SO(3,2) on V14,
  hat mu_sub(T) = 8 pi^3 * int_{K_c} delta(xi6) delta(xi4) delta(xi3) |xi2| |xi2'|^{1/2} dk,
compared with real half-periods A_j(T) = int_{I_j} dx / sqrt|f_T(x)|.
"""
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
rng = np.random.default_rng(1)

S = np.fliplr(np.eye(5))                          # antidiagonal Gram matrix of B, signature (3,2)
B = lambda u, v: u @ S @ v
r2 = np.sqrt(0.5)
P = np.zeros((5,5))                               # Euclidean-orthonormal basis diagonalising S
P[:,0] = r2*(np.eye(5)[0]+np.eye(5)[4]); P[:,1] = r2*(np.eye(5)[1]+np.eye(5)[3]); P[:,2] = np.eye(5)[2]
P[:,3] = r2*(np.eye(5)[0]-np.eye(5)[4]); P[:,4] = r2*(np.eye(5)[1]-np.eye(5)[3])
D = np.diag([1,1,1,-1,-1.]); assert np.allclose(S @ P, P @ D)
# Lie algebra of K_c = SO(3) x SO(2), orthonormal basis
gens = []
for (i,j) in [(0,1),(0,2),(1,2),(3,4)]:
    A = np.zeros((5,5)); A[i,j] = 1; A[j,i] = -1; gens.append(P @ A @ P.T)
E = np.eye(5); e3, e1, w0, em1 = E[0], E[1], E[2], E[3]   # H-weight basis for the subregular orbit

def F(k, T):
    a3 = k @ e3; Ta3 = T @ a3
    return np.array([B(a3, Ta3), 2*B(k@e1, Ta3), 2*B(k@w0, Ta3)])
def Jac(k, T):
    a3 = k @ e3; Ta3 = T @ a3
    J = np.zeros((3,4))
    for a, X in enumerate(gens):
        kX = k @ X
        J[0,a] = 2*B(kX@e3, Ta3)
        J[1,a] = 2*(B(kX@e1, Ta3) + B(k@e1, T@(kX@e3)))
        J[2,a] = 2*(B(kX@w0, Ta3) + B(k@w0, T@(kX@e3)))
    return J
def weight(k, T):
    a3 = k @ e3
    return abs(2*B(k@em1, T@a3)) * abs(B(k@e1, T@(k@e1)))**0.5
def step(k, c): return k @ expm(sum(ci*X for ci, X in zip(c, gens)))
def newton(k, T, it=60):
    for _ in range(it):
        f = F(k, T)
        if np.linalg.norm(f) < 1e-13: return k, True
        J = Jac(k, T); k = step(k, -np.linalg.pinv(J) @ f)
    return k, np.linalg.norm(F(k,T)) < 1e-10
def random_k():
    from scipy.stats import special_ortho_group
    R3 = special_ortho_group.rvs(3, random_state=rng); th = rng.uniform(0, 2*np.pi)
    M = np.zeros((5,5)); M[:3,:3] = R3; M[3:,3:] = [[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]
    return P @ M @ P.T
def tangent(J, prev=None):
    _, _, Vt = np.linalg.svd(J); v = Vt[-1]
    if prev is not None and v @ prev < 0: v = -v
    return v
def trace(k0, T, h=2e-3):
    """trace the closed solution curve through k0; return integral of weight/sqrt(det JJ^T) ds and visited points"""
    k = k0; v = tangent(Jac(k,T)); total = 0.0; pts = [k0]; s = 0.0
    g = lambda kk: weight(kk,T)/np.sqrt(np.linalg.det(Jac(kk,T) @ Jac(kk,T).T))
    gprev = g(k)
    for n in range(200000):
        kn, ok = newton(step(k, h*v), T)
        if not ok: raise RuntimeError("lost curve")
        vn = tangent(Jac(kn,T), v)
        ds = h   # arclength step (predictor length; corrector is O(h^2))
        gn = g(kn); total += 0.5*(gprev+gn)*ds; gprev = gn
        k, v = kn, vn; pts.append(k); s += ds
        if s > 0.1 and np.linalg.norm(k - k0) < 1.5*h:
            return total, pts, s
    raise RuntimeError("did not close")

def make_T(t, eps, seed=0):
    """regular split T with eigenvalues t (sorted) and eigenvector norms eps, conjugated by a random element of SO(3,2)"""
    pos = [P[:,0], P[:,1], P[:,2]]; neg = [P[:,3], P[:,4]]
    b = [pos.pop() if e > 0 else neg.pop() for e in eps]
    T = sum(ti*ei*np.outer(bi, bi) @ S for ti, ei, bi in zip(t, eps, b))
    # random noncompact conjugation g in SO(B): exp of random X with X^T S + S X = 0
    rs = np.random.default_rng(seed); Y = rs.normal(size=(5,5)); X = Y - S @ Y.T @ S
    g = expm(0.3*X); assert np.allclose(g.T @ S @ g, S)
    return g @ T @ np.linalg.inv(g)

def periods(t):
    f = lambda x: np.prod([x-ti for ti in t])
    A = []
    for j in range(6):
        if j == 0:
            val = quad(lambda w: 2*w/np.sqrt(abs(f(t[0]-w*w))), 0, np.inf, limit=400)[0]
        elif j == 5:
            val = quad(lambda w: 2*w/np.sqrt(abs(f(t[-1]+w*w))), 0, np.inf, limit=400)[0]
        else:
            a, b_ = t[j-1], t[j]
            val = quad(lambda th: 2*(b_-a)*np.sin(th)*np.cos(th)/np.sqrt(abs(f(a+(b_-a)*np.sin(th)**2))), 0, np.pi/2, limit=400)[0]
        A.append(val)
    return np.array(A)

def hat_mu_sub(T, nstarts=60):
    comps = []; total = 0.0
    for _ in range(nstarts):
        k, ok = newton(random_k(), T)
        if not ok: continue
        if any(min(np.linalg.norm(k-p) for p in c[1][::5]) < 5e-2 for c in comps): continue
        val, pts, length = trace(k, T)
        comps.append((val, pts)); total += val
    # The raw coarea integral uses angular volume. Probability Haar measure
    # divides by 16 pi^3 and the two Fourier factors multiply by 8 pi^3.
    return total / 2, len(comps)

def period_prediction(eps, A):
    """Paper I, Theorem 7.3, for r = 1, 3 or 5 ordered real roots."""
    r = len(eps)
    assert len(A) == r + 1
    allowed = []
    for j in range(r + 1):
        signs = {e * (-1)**(r-1-i) * (-1 if i < j else 1)
                 for i, e in enumerate(eps)}
        if len(signs) == 1:
            allowed.append(j)
    return 2**((r+3)//2 - 1) * sum(A[j] for j in allowed)

if __name__ == "__main__":
    import sys
    eps = [int(c+'1') for c in sys.argv[1]]
    for trial, t in enumerate([[-2.1,-0.9,0.3,1.0,1.7], [-1.5,-1.2,0.2,0.9,1.6], [-2.4,-0.3,0.4,0.8,1.5]]):
        t = np.array(t); t = t - t.mean()
        for seed in (0, 1):
            T = make_T(t, eps, seed)
            val, nc = hat_mu_sub(T)
            A = periods(t)
            print(f"t={np.round(t,3)} seed={seed} components={nc} coarea={2*val:.6f} hat_mu_sub={val:.6f} predicted={period_prediction(eps, A):.6f} A={np.round(A,5)}", flush=True)
