# Predict CT_{s=1} Z_ad(F) for a shape from the universal constants and local data only (no lattice sums).
import sys
import mpmath as mp
mp.mp.dps = 25
U = {'Phi311': dict(rho=-1/(5*mp.pi), kp=mp.mpf('-0.16009270330355'), km=mp.mpf('0.0577988553480155'), mu=mp.mpf('-0.210363462258083')),
     'hatPhi221': dict(rho=-1/(10*mp.pi), kp=mp.mpf('-0.0719015388231497'), km=mp.mpf('0.0170773548428381'), mu=mp.mpf('-0.103589643648114'))}
def predict(fin, row):
    u = U[fin]
    return u['rho']*row['L1p'] + u['kp']*row['L0p'] + u['km']*row['L0m'] + u['mu']*row['R'] - row['T0']/2
if __name__ == "__main__":
    from yk_xisolve import parse
    if len(sys.argv) == 1:
        shapes = [("Phi311", 0.4, 0.2), ("hatPhi221", 4.0, 2.0)]
    elif len(sys.argv) == 4:
        shapes = [(sys.argv[1], float(sys.argv[2]), float(sys.argv[3]))]
    else:
        raise SystemExit("Usage: yk_predict.py [Phi311|hatPhi221 a b]")
    for fin, a, b in shapes:
        row = parse(f'xi_{fin}.txt')[(a, b)]
        print(f"{fin} a={a} b={b}: predicted CT_(s=1) Z_ad = {mp.nstr(predict(fin, row), 15)}")
