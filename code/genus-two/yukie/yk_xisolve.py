import re, sys, mpmath as mp
mp.mp.dps = 25
def parse(fn):
    rows = {}
    for line in open(fn):
        m = re.match(r"(\w+) a=([\d.]+) b=([\d.]+): R=([-\d.e]+) .*?L0\+=([-\d.e]+), L0-=([-\d.e]+), L1\+=([-\d.e]+), L1-=([-\d.e]+), T\(-2\)=[-\d.e]+, T\(-1\)=([-\d.e]+), T\(0\)=([-\d.e]+), Sig-1=([-\d.e]+), Sig0=([-\d.e]+), sigma=.*?=([-\d.e]+)", line)
        if m:
            g = m.groups(); rows[(float(g[1]), float(g[2]))] = dict(zip(['R','L0p','L0m','L1p','L1m','Tm1','T0','Sm1','S0','sigma'], map(mp.mpf, g[3:])))
    return rows
def solve(fin, CT):
    rows = parse(f'xi_{fin}.txt'); sig = list(rows.values())[0]['sigma']
    # (A): (d1/2)(L0p - L0m) + S0 R = -S0c/2 + Tm1/2 - (sig/2)(L0p + L0m)
    A = mp.matrix([[ (r['L0p'] - r['L0m'])/2, r['R'] ] for r in rows.values()])
    y = mp.matrix([ -r['S0']/2 + r['Tm1']/2 - sig/2*(r['L0p'] + r['L0m']) for r in rows.values()])
    sol = mp.lu_solve(A.T*A, A.T*y); d1, S0 = sol[0], sol[1]
    res = A*sol - y
    print(f"{fin}: sigma = xi^(-1)_+ + xi^(-1)_- = {mp.nstr(sig,15)};  d1 = {mp.nstr(d1,15)}, S0 = {mp.nstr(S0,15)}   pole-eq residuals: {[mp.nstr(x,3) for x in res]}")
    xm1p, xm1m = (sig + d1)/2, (sig - d1)/2
    missing = CT.keys() - rows.keys()
    if missing or len(CT) < 2:
        raise ValueError(f"{fin}: insufficient fit data or missing shapes {missing}")
    shp = list(CT)
    B = mp.matrix([[ (rows[k]['L0p'] - rows[k]['L0m'])/2, rows[k]['R'] ] for k in shp])
    z = mp.matrix([ mp.mpf(CT[k]) + rows[k]['T0']/2 - (xm1p*rows[k]['L1p'] + xm1m*rows[k]['L1m']) - S0/2*(rows[k]['L0p'] + rows[k]['L0m']) for k in shp])
    sol2 = mp.lu_solve(B.T*B, B.T*z); d0, S1 = sol2[0], sol2[1]
    print(f"   d0 = {mp.nstr(d0,15)}, S1 = {mp.nstr(S1,15)}   CT-eq residuals: {[mp.nstr(x,3) for x in (B*sol2 - z)]}  (shapes {shp})")
    x0p, x0m = (S0 + d0)/2, (S0 - d0)/2
    print(f"   xi^(-1)_+ = {mp.nstr(xm1p,15)}, xi^(-1)_- = {mp.nstr(xm1m,15)}, xi^(0)_+ = {mp.nstr(x0p,15)}, xi^(0)_- = {mp.nstr(x0m,15)}, xi^(1)_+ + xi^(1)_- = {mp.nstr(S1,15)}")
    return dict(xm1p=xm1p, xm1m=xm1m, x0p=x0p, x0m=x0m, S1=S1)

CT311 = {(0.25, 0.5): '-0.787017304073826', (0.5, 0.4): '-0.769683133160222', (0.15, 0.8): '-0.685369861262256'}
# Reproduce with yk_shape.py hatPhi221 11.313708498984761 a b CT1.
# Keep (4,2) out of the fit for the check in Paper II.
CT221 = {(2.0, 4.0): '-0.98172644001008',
         (2.0, 1.0): '-1.21672107450792',
         (1.0, 6.0): '-0.906022149764429',
         (0.5, 4.0): '-0.979669319820831'}
if __name__ == "__main__": solve("Phi311", CT311)
if __name__ == "__main__": solve("hatPhi221", CT221)
