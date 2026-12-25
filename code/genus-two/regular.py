# Fourier transform of the regular nilpotent (5) orbital measure on the regular set (degree 0):
#   hat mu_reg(T) ~ sum over k in K_c with xi8=xi6=xi4a=xi4b=0 of |xi2a| |xi2b|^3 / |det J(k)|
import sys, numpy as np
import subreg as sr
from subreg_complex import make_T as make_Tc
P, S, B, gens = sr.P, sr.S, sr.B, sr.gens
E = np.eye(5); e4, e2, w0, em2, em4 = E
def F(k, T):
    a4, a2, aw = k@e4, k@e2, k@w0
    return np.array([B(a4,T@a4), 2*B(a2,T@a4), 2*B(aw,T@a4), B(a2,T@a2)])
def Jac(k, T, h=1e-6):
    J = np.zeros((4,4))
    for a, X in enumerate(gens):
        J[:,a] = (F(sr.step(k, h*np.eye(4)[a]), T) - F(sr.step(k, -h*np.eye(4)[a]), T))/(2*h)
    return J
def weight(k, T):
    a4, a2, aw = k@e4, k@e2, k@w0
    return abs(2*B(k@em2, T@a4)) * abs(2*B(aw, T@a2))**3
def newton(k, T):
    for _ in range(80):
        f = F(k, T)
        if np.linalg.norm(f) < 1e-12: return k, True
        k = sr.step(k, -np.linalg.solve(Jac(k,T), f))
    return k, False
def solve_all(T, starts=400):
    sols = []
    for _ in range(starts):
        k, ok = newton(sr.random_k(), T)
        if ok and not any(np.linalg.norm(k-s) < 1e-6 for s in sols): sols.append(k)
    return sols
def hat_mu_reg(T):
    sols = solve_all(T)
    vals = [weight(k,T)/abs(np.linalg.det(Jac(k,T))) for k in sols]
    return len(sols), sum(vals), sorted(np.round(vals, 5))
if __name__ == "__main__":
    types = {'+-+-+':[1,-1,1,-1,1], '--+++':[-1,-1,1,1,1], '-++-+':[-1,1,1,-1,1], '+--++':[1,-1,-1,1,1], '-+-++':[-1,1,-1,1,1]}
    for name, eps in types.items():
        for t, seed in (([-2.1,-0.9,0.3,1.0,1.7],0), ([-1.5,-1.2,0.2,0.9,1.6],1)):
            t = np.array(t)-np.mean(t); T = sr.make_T(t, eps, seed)
            n, tot, vals = hat_mu_reg(T)
            print(f"{name} t={np.round(t,2)} seed={seed}: #solutions={n} sum={tot:.5f} values={vals[:4]}...", flush=True)
    for name, (rt, eps, blocks) in {'r3:-++':([-1.3,0.2,1.4],[-1,1,1],[(0.1,0.8,-0.2)]), 'r3:+-+':([-1.3,0.2,1.4],[1,-1,1],[(0.1,0.8,-0.2)]),
                                    'r1':([0.4],[1],[(0.1,0.9,-0.3),(-0.6,1.3,0.0)])}.items():
        for seed in (0,1):
            T = make_Tc(rt, eps, blocks, seed); n, tot, vals = hat_mu_reg(T)
            print(f"{name} seed={seed}: #solutions={n} sum={tot:.5f} values={vals[:4]}...", flush=True)
