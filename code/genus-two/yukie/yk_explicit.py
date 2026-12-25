# Breakdown of the explicit (unstable) terms of Thm 4.2 at s for Phi_c (c at infinity), (3,1,1) and (2,2,1).
import sys, pickle, numpy as np, mpmath as mp, sympy as sp
mp.mp.dps = 20
E0 = pickle.load(open('yk_elem.pkl', 'rb'))
V2 = mp.pi/6
def setc(c):
    E = {k: dict(v) for k, v in E0.items()}
    for name in E:
        b = name.replace('hat', ''); Cb, kb = float(E0[b]['C']), float(E0[b]['k'])*c*c
        C, k = ((Cb*np.sqrt(2)*kb**-1.5, 1/kb) if name.startswith('hat') else (Cb, kb))
        E[name]['C'], E[name]['k'] = mp.mpf(C), mp.mpf(k)
    return E
def Sigma(E, name, s):
    C, k = E[name]['C'], E[name]['k']; x = sp.symbols('s'); E2 = sp.lambdify(x, E0[name]['E2'], 'mpmath')
    return C*k**(-s/2)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)*E2(s)
def lau(f, s0):
    r = mp.mpf('1e-8'); return (f(s0 + r) - f(s0 - r))*r/2, (f(s0 + r) + f(s0 - r))/2
def explicit(c, s, base):
    E = setc(c); hat = 'hat' + base
    P0 = E[base]['C']*mp.mpf(str(E0[base]['phi0'])); Ph0 = E[hat]['C']*mp.mpf(str(E0[hat]['phi0']))
    m1h, c0h = lau(lambda z: Sigma(E, hat, z), 1); m1, c0 = lau(lambda z: Sigma(E, base, z), 1)
    G3 = V2*(Ph0/(s - 3) - P0/s)
    G4 = (-m1h/(s - 2)**2 + c0h/(s - 2))/2
    G5 = -(m1/(s - 1)**2 + c0/(s - 1))/2
    return G3, G4, G5, (P0, Ph0, m1, c0, m1h, c0h)
for base in ('Phi311',):
    for s in (1.5,):
        for c in (1, 2):
            G3, G4, G5, d = explicit(c, s, base)
            print(f"{base} s={s} c={c}: G3={mp.nstr(G3,10)} G4={mp.nstr(G4,10)} G5={mp.nstr(G5,10)} sum={mp.nstr(G3+G4+G5,10)}  c^s*sum={mp.nstr((G3+G4+G5)*mp.mpf(c)**s,10)}")
            print("      data (Phi0, hatPhi0, Sm1, S0, Sm1hat, S0hat) =", [mp.nstr(x, 10) for x in d])
