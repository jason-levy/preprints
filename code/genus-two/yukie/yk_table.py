# Lookup tables of the 2-adic weights Phi_2(m / 2^K) on m mod 2^D.
import pickle, numpy as np, sympy as sp
from yk2adic import Phi221, Phi311, FT, v2
funs = {'Phi221': Phi221, 'Phi311': Phi311, 'hatPhi221': FT(Phi221), 'hatPhi311': FT(Phi311)}
tables = {}
for name, fun in funs.items():
    K = max(max(0, -min(v2(t) for t in B if t != 0)) for c, B in fun)       # support in 2^{-K} Z_2^3 (crude)
    # conductor: entries of B^{-1} 2^{-K}
    D = K + max(max(0, -min(v2(t) for t in (B.inv()) if t != 0)) for c, B in fun) + 1
    D = max(D, 3)
    n = 2**D
    m = np.arange(n)
    grid = np.stack(np.meshgrid(m, m, m, indexing='ij'), -1).reshape(-1, 3)
    W = np.zeros(len(grid))
    for c, B in fun:
        Bi = B.inv()/sp.Integer(2)**K
        # membership: Bi * m in Z_2^3 ; Bi has rational entries p/q with q = 2^e; m integer.
        ok = np.ones(len(grid), bool)
        for i in range(3):
            num = np.zeros(len(grid), dtype=object)
            den = sp.ilcm(*[sp.Rational(Bi[i, j]).q for j in range(3)])
            coef = [int(sp.Rational(Bi[i, j])*den) for j in range(3)]
            tot = (coef[0]*grid[:, 0] + coef[1]*grid[:, 1] + coef[2]*grid[:, 2]).astype(np.int64)
            ok &= (tot % den) == 0 if den > 1 else True
        W += float(c)*ok
    W /= 15
    # check the table is well defined mod 2^D: compare with shifted grid by 2^D for a few random points
    tables[name] = dict(K=K, D=D, W=W.reshape(n, n, n))
    print(name, "K =", K, "D =", D, "weight at 0 =", W.reshape(n, n, n)[0, 0, 0], " mean weight =", W.mean(), " -> density check:", W.mean()*(2**K)**3)
pickle.dump(tables, open('yk_tables.pkl', 'wb'))
