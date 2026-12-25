import sys, pickle, copy, numpy as np, mpmath as mp, sympy as sp
import yk_Zplus as ZP, yk_Tplus as TP
c = float(sys.argv[1]); s = float(sys.argv[2]); name = sys.argv[3]; what = sys.argv[4]
E = pickle.load(open('yk_elem.pkl', 'rb')); E0 = copy.deepcopy(E)
for n in E:
    b = n.replace('hat', ''); Cb, kb = float(E0[b]['C']), float(E0[b]['k'])*c*c
    C, k = ((Cb*np.sqrt(2)*kb**-1.5, 1/kb) if n.startswith('hat') else (Cb, kb))
    E[n]['C'], E[n]['k'] = sp.Float(C, 30), sp.Float(k, 30)
ZP.E = E; TP.E = E
if what == 'Z':
    for (nx, ny, Y, EXP) in [(16, 12, 12.0, 45.0), (24, 18, 16.0, 60.0)]:
        old = ZP.F_of
        ZP.F_of = lambda nm, ss, xs, ys, EXP=EXP, old=old: old(nm, ss, xs, ys, EXP)
        print(name, s, c, (nx, ny, Y, EXP), ZP.Zplus(name, s, nx, ny, Y), flush=True)
        ZP.F_of = old
else:
    mp.mp.dps = 20
    print(name, s, c, 'T+ default', TP.Tplus(name, s)[0], flush=True)
    rm = mp.sqrt(2*80/(mp.pi*mp.mpf(str(E[name]['k']))))
    mp.mp.dps = 30
    print(name, s, c, 'T+ rmax big, dps30', TP.Tplus(name, s, rmax=rm)[0], flush=True)
