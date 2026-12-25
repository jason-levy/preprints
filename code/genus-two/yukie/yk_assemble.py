# Assemble Yukie's constant terms (Thm 4.2, trivial characters) for the two Levi test functions, with an optional
# archimedean dilation Phi -> Phi(c x) (c at infinity only), used as a check:  Z_ad(Phi_c, s) = c^{-s} Z_ad(Phi, s).
import sys, pickle, numpy as np, mpmath as mp, sympy as sp
import yk_Zplus as ZP, yk_Tplus as TP
mp.mp.dps = 20
c = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
E = pickle.load(open('yk_elem.pkl', 'rb'))
import copy
E_orig = copy.deepcopy(E)
V2 = mp.pi/6
def scaled(name):
    C, k = float(E[name]['C']), float(E[name]['k'])
    base = name.replace('hat', '')
    Cb, kb = float(E_orig[base]['C']), float(E_orig[base]['k'])*c*c      # Phi_c(x) = Phi(c x): kappa -> kappa c^2
    if name.startswith('hat'): return Cb*np.sqrt(2)*kb**-1.5, 1/kb
    return Cb, kb
def set_arch(name):
    C, k = scaled(name)
    E[name]['C'], E[name]['k'] = sp.nsimplify(C, rational=False) if False else sp.Float(C, 30), sp.Float(k, 30)
for n in E: set_arch(n)
ZP.E = E; TP.E = E
def Sig(name):   # Sigma_{1,(-1)}, Sigma_{1,(0)} of R1 Phi at s = 1, from C, kappa and the 2-adic factor E2
    C, k = mp.mpf(str(E[name]['C'])), mp.mpf(str(E[name]['k'])); s = sp.symbols('s'); E2 = sp.lambdify(s, E[name]['E2'], 'mpmath')
    f = lambda ss: C*k**(-ss/2)*mp.pi**(-ss/2)*mp.gamma(ss/2)*mp.zeta(ss)*E2(ss)
    with mp.workdps(50):
        r = mp.mpf('1e-15'); res = (f(1 + r) - f(1 - r))*r/2; ct = (f(1 + r) + f(1 - r))/2
    return +res, +ct
def Phi0(name): return mp.mpf(str(E[name]['C']))*mp.mpf(str(sp.Rational(E[name]['phi0'])))
out = {}
ONLY = sys.argv[2] if len(sys.argv) > 2 else None
for base, s0 in (('Phi311', 1), ('Phi221', 2)):
    if ONLY and base != ONLY: continue
    hat = 'hat' + base
    zp = ZP.Zplus(base, s0, 16, 12); zph = ZP.Zplus(hat, 3 - s0, 16, 12)
    tp = TP.Tplus(base, s0)[0]; tph = TP.Tplus(hat, 3 - s0)[0]
    if s0 == 1:
        sm1, s0c = Sig(hat)
        ct = zp + zph - (tp + tph)/2 - V2*(Phi0(base) + Phi0(hat)/2) - (sm1 + s0c)/2
        P2, P1 = -Sig(base)[0]/2, -Sig(base)[1]/2
    else:
        sm1, s0c = Sig(base)
        ct = zp + zph - (tp + tph)/2 - V2*(Phi0(hat) + Phi0(base)/2) - (sm1 + s0c)/2
        P2, P1 = -Sig(hat)[0]/2, Sig(hat)[1]/2
    out[base] = dict(CT=ct, P2=P2, P1=P1, parts=dict(Zp=zp, Zph=zph, Tp=tp, Tph=tph))
    print(f"c={c}: CT_(s={s0}) Z_ad({base}) = {mp.nstr(ct, 14)}   [Z+={zp:.12f}, Z+hat={zph:.12f}, T+={mp.nstr(tp,12)}, T+hat={mp.nstr(tph,12)}]  P2={mp.nstr(P2,12)} P1={mp.nstr(P1,12)}", flush=True)
pickle.dump({k: {kk: (str(vv) if not isinstance(vv, dict) else {a: str(b) for a, b in vv.items()}) for kk, vv in v.items()} for k, v in out.items()}, open(f'yk_assemble_c{c}.pkl', 'wb'))
