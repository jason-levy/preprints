# Universal Shintani constants xi^(j)_± at s=1 for the two Levi finite data, from Yukie's Thm 4.2 + the factorization
#   Z(F,s) = xi_+ Z_inf^+ + xi_- Z_inf^-,  Z_ad = Z - T/2.
import sys, pickle, mpmath as mp
import yk_shape as YS
from yk_Tfull import make_T, laurent
mp.mp.dps = 25
def Zinf(C, a, b, sign):
    C, a, b = mp.mpf(C), mp.mpf(a), mp.mpf(b)
    if sign > 0:
        return lambda s: mp.pi**1.5*C/2*mp.pi**(-s/2)*(b/2)**(-s/2)*mp.sqrt(b/(2*a + b))*mp.gamma((s - 1)/2)
    al = a + b/2
    return lambda s: mp.pi*C*mp.gamma(s/2)*mp.pi**(-s/2)*al**(-s/2)*mp.hyp2f1(s/2, (s - 1)/2, (s + 1)/2, b/(2*a + b))/(s - 1)
def local_data(fin, C, a, b):
    Lp = laurent(Zinf(C, a, b, +1), 1, -1, 1, r=mp.mpf('0.2'), n=64)
    Lm = laurent(Zinf(C, a, b, -1), 1, -1, 1, r=mp.mpf('0.2'), n=64)
    p, q = b/2, a + b/2
    Tfun, Tder = make_T(fin, C, p, q)
    TL = laurent(Tder, 1, -2, 0, r=mp.mpf('0.1'), n=40)
    m1, c0 = YS.Sig(fin, C, q)
    return dict(Lp={k: v.real for k, v in Lp.items()}, Lm={k: v.real for k, v in Lm.items()},
                T={k: v.real for k, v in TL.items()}, Sm1=m1, S0=c0)
if __name__ == "__main__":
    fin = sys.argv[1]; C = float(sys.argv[2]); shapes = [tuple(map(float, x.split(','))) for x in sys.argv[3:]]
    out = {}
    for (a, b) in shapes:
        d = local_data(fin, C, a, b); out[(a, b)] = d
        R = d['Lp'][-1]
        print(f"{fin} a={a} b={b}: R={mp.nstr(R,15)} (Rm={mp.nstr(d['Lm'][-1],15)}), L0+={mp.nstr(d['Lp'][0],15)}, L0-={mp.nstr(d['Lm'][0],15)}, "
              f"L1+={mp.nstr(d['Lp'][1],15)}, L1-={mp.nstr(d['Lm'][1],15)}, T(-2)={mp.nstr(d['T'][-2],3)}, T(-1)={mp.nstr(d['T'][-1],15)}, "
              f"T(0)={mp.nstr(d['T'][0],15)}, Sig-1={mp.nstr(d['Sm1'],15)}, Sig0={mp.nstr(d['S0'],15)}, sigma=-Sig-1/(2R)={mp.nstr(-d['Sm1']/(2*R),15)}", flush=True)
    pickle.dump({k: {kk: (dict((i, str(x)) for i, x in vv.items()) if isinstance(vv, dict) else str(vv)) for kk, vv in v.items()} for k, v in out.items()},
                open(f'xi_local_{fin}.pkl', 'wb'))
