# Check Z_ad(Phi_c, s) = c^{-s} Z_ad(Phi, s) at a regular point s, using Yukie's Thm 4.2 formula.
import sys, pickle, numpy as np, mpmath as mp, sympy as sp
import yk_Zplus as ZP, yk_Tplus as TP
mp.mp.dps = 20
c = float(sys.argv[1]); s0 = float(sys.argv[2]); base = sys.argv[3]
E = pickle.load(open('yk_elem.pkl', 'rb'))
import copy
E_orig = copy.deepcopy(E)
V2 = mp.pi/6
for name in list(E):
    b = name.replace('hat', ''); Cb, kb = float(E_orig[b]['C']), float(E_orig[b]['k'])*c*c
    C, k = ((Cb*np.sqrt(2)*kb**-1.5, 1/kb) if name.startswith('hat') else (Cb, kb))
    E[name]['C'], E[name]['k'] = sp.Float(C, 30), sp.Float(k, 30)
ZP.E = E; TP.E = E
def Sig(name):
    C, k = mp.mpf(str(E[name]['C'])), mp.mpf(str(E[name]['k'])); s = sp.symbols('s'); E2 = sp.lambdify(s, E[name]['E2'], 'mpmath')
    f = lambda ss: C*k**(-ss/2)*mp.pi**(-ss/2)*mp.gamma(ss/2)*mp.zeta(ss)*E2(ss)
    with mp.workdps(50):
        r = mp.mpf('1e-15'); res = (f(1 + r) - f(1 - r))*r/2; ct = (f(1 + r) + f(1 - r))/2
    return +res, +ct
def Phi0(name): return mp.mpf(str(E[name]['C']))*mp.mpf(str(sp.Rational(E[name]['phi0'])))
hat = 'hat' + base; s = s0
zp = ZP.Zplus(base, s, 16, 12); zph = ZP.Zplus(hat, 3 - s, 16, 12)
tp = TP.Tplus(base, s)[0]; tph = TP.Tplus(hat, 3 - s)[0]
sm1h, s0h = Sig(hat); sm1, s0_ = Sig(base)
val = (zp + zph - (tp + tph)/2 + V2*(Phi0(hat)/(s - 3) - Phi0(base)/s)
       + (-sm1h/(s - 2)**2 + s0h/(s - 2))/2 - (sm1/(s - 1)**2 + s0_/(s - 1))/2)
print(f"c={c} s={s} {base}: Z_ad = {mp.nstr(val, 14)}   c^s Z_ad = {mp.nstr(val*mp.mpf(c)**s, 14)}  [Z+={zp:.10f} Z+hat={zph:.10f} T+={mp.nstr(tp,10)} T+hat={mp.nstr(tph,10)}]", flush=True)
