# Monte Carlo: I2(Lambda) = E_{v uniform in Lambda}[ 1_dist(v) * |J_v[2](Q_2)| ],  Lambda in {M, L, Mdual}.
# Coordinates Y = S*T (symmetric), Y22 = -2(Y04+Y13).  Each Y_ab ranges over c_ab * Z_2.
# T is scaled by 2 before testing (distinguishedness and J[2](Q_2) are invariant under T -> 2T).
import cypari2, random, sys
from fractions import Fraction as Fr
pari = cypari2.Pari(); pari.allocatemem(10**8)
pari('S = matrix(5,5,i,j, i+j==6)'); pari('w0 = [1,2,3,5,7]~')
pari('''alphaT(T) = my(f=charpoly(T,x), A=matadjoint(x*matid(5)-T), u=A*w0); Mod(deriv(f,x)*(u~*S*u), f)''')
pari('''test(T) = my(f=charpoly(T,x), nf, P, a, ok=1);
  if(!polisirreducible(f), return([-1,0])); nf = nfinit([f,[2]]); if(nf.pol!=f, return([-2,0]));
  P = idealprimedec(nf,2); a = lift(alphaT(T));
  for(i=1,#P, if(!nfislocalpower(nf,P[i],a,2), ok=0; break)); [ok, #P]''')
H = Fr(1, 2)
COEF = {'M':     {},
        'L':     {(0,0):H,(0,1):H,(1,1):H,(2,3):2,(2,4):2,(3,3):2,(3,4):2,(4,4):2},
        'Mdual': {k:H for k in [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(3,4),(0,4),(1,3)]}}
def sample(lat, k=16):
    c = COEF[lat]; Y = [[Fr(0)]*5 for _ in range(5)]
    for i in range(5):
        for j in range(i, 5):
            if (i, j) == (2, 2): continue
            Y[i][j] = Y[j][i] = c.get((i, j), 1) * random.randrange(-2**k, 2**k)
    Y[2][2] = -2*(Y[0][4] + Y[1][3])
    return [[2*Y[4-i][j] for j in range(5)] for i in range(5)]     # 2*T, integral
def run(lat, n, seed, out):
    random.seed(seed); tot = 0; tot2 = 0; cnt = 0
    for it in range(1, n+1):
        T = sample(lat)
        assert all(x.denominator == 1 for r in T for x in r)
        r = pari('test(%s)' % ('[' + ';'.join(','.join(str(int(x)) for x in row) for row in T) + ']'))
        ok, npr = int(r[0]), int(r[1])
        if ok < 0: continue
        cnt += 1
        if ok: w = 2**(npr-1); tot += w; tot2 += w*w
        if it % 1000 == 0:
            out.write(f"{lat} seed={seed} n={cnt} sum={tot} sum2={tot2} est={tot/cnt:.5f}\n"); out.flush()
if __name__ == "__main__":
    lat, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with open(f"mc_{lat}_{seed}.txt", "w") as out: run(lat, n, seed, out)
