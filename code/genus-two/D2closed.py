import numpy as np, D2hat as d, subreg as sr
from subreg_complex import make_T as make_Tc
from numpy.polynomial.legendre import leggauss
d.PH = d.fib_sphere(80000); d.NT = 1024; d.TH = np.linspace(0, 2*np.pi, d.NT, endpoint=False)
gx, gw = leggauss(300); PHI = (gx+1)*np.pi/4; WPHI = gw*np.pi/4
def nodes(lam, t, j):                       # nodes/weights for int_{I_j} h(s)|f(s)|^{-1/2} ds
    r = len(t)
    def g(s, excl): return np.prod([np.abs(s-l) for k,l in enumerate(lam) if k not in excl], axis=0)
    idx = {x: int(np.argmin(np.abs(lam - x))) for x in t}
    if j == 0:   s = t[0] - np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {idx[t[0]]}))
    elif j == r: s = t[-1] + np.tan(PHI)**2; w = WPHI*2/np.cos(PHI)**2/np.sqrt(g(s, {idx[t[-1]]}))
    else:
        a, b = t[j-1], t[j]; s = a + (b-a)*np.sin(PHI)**2; w = WPHI*2/np.sqrt(g(s, {idx[a], idx[b]}))
    return s, w
def Rpair(lam, t, a, b):
    sa, wa = nodes(lam, t, a); sb, wb = nodes(lam, t, b)
    return float(np.sum(wa[:,None]*wb[None,:]*np.abs(sa[:,None]-sb[None,:])))
def Cpart(lam):
    x, wx = leggauss(400); th1 = x*np.pi/2*0.999; w1 = wx*np.pi/2*0.999
    th2 = (x+1)*np.pi/4*0.999; w2 = wx*np.pi/4*0.999
    X = np.tan(th1)[:,None]; Yv = np.tan(th2)[None,:]
    J = (1/np.cos(th1)**2)[:,None]*(1/np.cos(th2)**2)[None,:]
    F = np.prod([np.abs(X + 1j*Yv - l) for l in lam], axis=0)
    return float(np.sum(w1[:,None]*w2[None,:]*J*2*Yv/F))
def allowed(eps, r):
    sg = [(-1)**(r-1-i) for i in range(r)]; out = []
    for a in range(r+1):
        for b in range(a, r+1):
            # s1 in I_a, s2 in I_b: root t_i (index i, 0-based) lies strictly between iff a <= i < b
            if all(eps[i]*sg[i]*(-1 if a <= i < b else 1) > 0 for i in range(r)): out.append((a, b))
    return out
t5 = np.array([-2.1,-0.9,0.3,1.0,1.7]); t5 -= t5.mean()
cases = [("r5 ++-+-", sr.make_T(t5,[1,1,-1,1,-1],0), [1,1,-1,1,-1]),
         ("r5 +-++-", sr.make_T(t5,[1,-1,1,1,-1],0), [1,-1,1,1,-1]),
         ("r5 +-+-+ alt", sr.make_T(t5,[1,-1,1,-1,1],0), [1,-1,1,-1,1]),
         ("r3 -++", make_Tc([-1.3,0.2,1.4],[-1,1,1],[(0.1,1.2,-0.2)],0), [-1,1,1]),
         ("r3 +-+ alt", make_Tc([-1.3,0.2,1.4],[1,-1,1],[(0.1,1.2,-0.2)],0), [1,-1,1]),
         ("r1 + alt", make_Tc([0.4],[1],[(0.1,1.1,-0.3),(-0.6,1.3,0.0)],0), [1])]
for name, T, eps in cases:
    lam = np.linalg.eigvals(T); t = np.sort(lam[np.abs(lam.imag) < 1e-9].real); r = len(t)
    Dh = d.D2hat(T); pairs = allowed(eps, r)
    R = sum(Rpair(lam, t, a, b) * (1 if a == b else 2) for a, b in pairs)   # ordered pairs
    alt = all(e*(-1)**(r-1-i) > 0 for i, e in enumerate(eps)); C = Cpart(lam) if alt else 0.0
    print(f"{name:13s} D2hat={Dh:.5f}  pairs={pairs}  R(ordered)={R:.5f}  C={C:.5f}  D2hat/R={Dh/R if R else float('nan'):.5f}  |J2|={2**((r+3)//2)}", flush=True)
