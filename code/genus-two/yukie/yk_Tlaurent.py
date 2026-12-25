import sys, mpmath as mp
from yk_Tfull import make_T, laurent
mp.mp.dps = 20
fin, C, a, b = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
p, q = b/2, a + b/2
Tfun, Tder = make_T(fin, C, p, q)
L = laurent(Tder, 1, -3, 1, r=mp.mpf('0.1'), n=40)
print(fin, C, a, b, "T Laurent at s=1:", {k: mp.nstr(v.real, 14) for k, v in L.items()}, " |imag| max:", mp.nstr(max(abs(v.imag) for v in L.values()), 3), flush=True)
