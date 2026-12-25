import sys, numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
import subreg as sr
P, S = sr.P, sr.S
def block(a, b, d, p, n):
    # B-self-adjoint operator on span(p,n) (B(p,p)=1, B(n,n)=-1) with matrix [[a,b],[-b,d]] in basis (p,n)
    return (a*np.outer(p, p) - b*np.outer(n, p))@S*1 + (b*np.outer(p, n) + d*np.outer(n, n))@S*(-1)
def make_T(real_t, eps, blocks, seed):
    pos = [P[:,0], P[:,1], P[:,2]]; neg = [P[:,3], P[:,4]]
    T = np.zeros((5,5))
    for ti, ei in zip(real_t, eps):
        bi = pos.pop() if ei > 0 else neg.pop(); T += ti*ei*np.outer(bi, bi) @ S
    for (a, b, d) in blocks:
        T += block(a, b, d, pos.pop(), neg.pop())
    T -= np.trace(T)/5*np.eye(5)
    rs = np.random.default_rng(seed); Y = rs.normal(size=(5,5)); X = Y - S @ Y.T @ S
    g = expm(0.3*X); return g @ T @ np.linalg.inv(g)
def real_periods(T):
    c = np.poly(T); f = lambda x: np.polyval(c, x)
    ev = np.linalg.eigvals(T); tr = np.sort(ev[abs(ev.imag) < 1e-9].real)
    A = []
    for j in range(len(tr)+1):
        if j == 0: v = quad(lambda w: 2*w/np.sqrt(abs(f(tr[0]-w*w))), 0, np.inf, limit=400)[0]
        elif j == len(tr): v = quad(lambda w: 2*w/np.sqrt(abs(f(tr[-1]+w*w))), 0, np.inf, limit=400)[0]
        else:
            a, b = tr[j-1], tr[j]
            v = quad(lambda th: 2*(b-a)*np.sin(th)*np.cos(th)/np.sqrt(abs(f(a+(b-a)*np.sin(th)**2))), 0, np.pi/2, limit=400)[0]
        A.append(v)
    return tr, np.array(A)
# B-self-adjointness check of block
p, n = P[:,0], P[:,3]; M = block(1.0, 0.7, 0.2, p, n); assert np.allclose(S@M, (S@M).T)
if __name__ == '__main__':
    pat = sys.argv[1]
    if pat == 'r1':
        cases = [([0.4], [1], [(0.1, 0.9, -0.3), (-0.6, 1.3, 0.0)]), ([1.1], [1], [(0.3, 0.6, 0.0), (-0.4, 1.0, -0.9)])]
    else:
        eps = [int(ch+'1') for ch in pat]
        cases = [([-1.3, 0.2, 1.4], eps, [(0.1, 0.8, -0.2)]), ([-0.7, 0.1, 1.9], eps, [(-0.5, 1.1, 0.1)])]
    for (rt, eps, blocks) in cases:
        for seed in (0, 1):
            T = make_T(rt, eps, blocks, seed)
            val, nc = sr.hat_mu_sub(T)
            tr, A = real_periods(T)
            print(f"{pat} real roots={np.round(tr,3)} seed={seed} comps={nc} coarea={2*val:.5f} hat_mu_sub={val:.5f} predicted={sr.period_prediction(eps, A):.5f} A={np.round(A,5)}", flush=True)
