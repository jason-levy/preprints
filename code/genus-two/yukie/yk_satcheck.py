# Check saturation of the kernel-lattice computations in yk_elem.sub2 against PARI's matkerint.
import pickle, sympy as sp, cypari2
from yk2adic import Phi221, Phi311, FT, v2
from yk_elem import sub2
pari = cypari2.Pari()
def sub2_pari(B, keep):
    other = [i for i in range(3) if i not in keep]
    den = sp.ilcm(*[sp.Rational(t).q for t in B]); A = (B*den).applyfunc(int)
    Mo = pari.matrix(len(other), 3, [int(A[i, j]) for i in other for j in range(3)])
    K = pari.matkerint(Mo)
    Kp = sp.Matrix(3, int(pari.matsize(K)[1]), lambda i, j: int(K[i, j]))
    return (B*Kp).extract(keep, list(range(Kp.shape[1])))
def same_lattice(B1, B2):
    # same Z_2-lattice iff B1^{-1}B2 and B2^{-1}B1 are 2-integral
    return all(v2(t) >= 0 for t in B1.inv()*B2) and all(v2(t) >= 0 for t in B2.inv()*B1)
funs = {'Phi221': Phi221, 'Phi311': Phi311, 'hatPhi221': FT(Phi221), 'hatPhi311': FT(Phi311)}
for name, fun in funs.items():
    bad0 = bad1 = 0
    for c, B in fun:
        a, b = sub2(B, [1, 2]), sub2_pari(B, [1, 2])
        if not same_lattice(a, b): bad0 += 1
        a, b = sub2(B, [2]), sub2_pari(B, [2])
        if min(v2(t) for t in a if t != 0) != min(v2(t) for t in b if t != 0): bad1 += 1
    print(name, "Y0 mismatches:", bad0, " Y1 mismatches:", bad1)
