# Elementary pieces of Yukie's constant terms: Phi(0), hatPhi(0), Sigma_{1,(-1)}, Sigma_{1,(0)} of R1, and the 2-adic data
# for T_+ (lattices L_j cap Y0).  vol factored out.  Archimedean: Phi_inf = C exp(-pi kappa |S_x|^2), |S|^2 = x0^2 + x1^2/2 + x2^2.
import pickle, sympy as sp, mpmath as mp
from yk2adic import Phi221, Phi311, FT, v2
mp.mp.dps = 25
def arch(name):
    C, k = {'Phi221': (1, sp.Rational(1, 4)), 'Phi311': (2, sp.Rational(1, 2))}[name[-6:]]
    if name.startswith('hat'): C, k = C*sp.sqrt(2)*k**sp.Rational(-3, 2), 1/k
    return sp.nsimplify(C), sp.nsimplify(k)
def sub2(B, keep):
    """lattice B Z_2^3 cap span(e_keep): saturated integer kernel via PARI matkerint; basis in keep-coordinates"""
    import cypari2
    pari = cypari2.Pari()
    other = [i for i in range(3) if i not in keep]
    den = sp.ilcm(*[sp.Rational(t).q for t in B]); A = (B*den).applyfunc(int)
    Mo = pari.matrix(len(other), 3, [int(A[i, j]) for i in other for j in range(3)])
    K = pari.matkerint(Mo)
    Kp = sp.Matrix(3, int(pari.matsize(K)[1]), lambda i, j: int(K[i, j]))
    return (B*Kp).extract(keep, list(range(Kp.shape[1])))
def line_val(B, i):
    S = sub2(B, [i]); vals = [v2(t) for t in S if t != 0]
    return min(vals)
if __name__ != '__main__':
    pass
funs = {'Phi221': Phi221, 'Phi311': Phi311, 'hatPhi221': FT(Phi221), 'hatPhi311': FT(Phi311)}
def member(B, x):
    y = B.inv()*sp.Matrix(x); return all(v2(t) >= 0 for t in y)
out = {}
for name, fun in funs.items():
    C, k = arch(name)
    phi0 = sum(c for c, B in fun if member(B, [0, 0, 0]))/15
    # R1: line Y1 = (0,0,x2): E2(s) = sum_j c_j/15 2^{-k_j s}
    s = sp.symbols('s')
    E2 = sum(c*sp.Integer(2)**(-line_val(B, 2)*s) for c, B in fun)/15
    Sig = lambda ss: C*k**(-ss/2)*sp.pi**(-ss/2)*sp.gamma(ss/2)*sp.zeta(ss)*E2.subs(s, ss)
    u = sp.symbols('u')
    ser = sp.series(C*k**(-(1 + u)/2)*sp.pi**(-(1 + u)/2)*sp.gamma((1 + u)/2)*(1/u + sp.EulerGamma)*E2.subs(s, 1 + u), u, 0, 1).removeO()
    Sm1 = sp.nsimplify(ser.coeff(u, -1)); S0 = ser.coeff(u, 0)
    out[name] = dict(C=C, k=k, phi0=phi0, Phi0=C*phi0, E2=E2, Sm1=sp.simplify(Sm1), S0=sp.N(S0, 20),
                     Y0=[(c, sub2(B, [1, 2])) for c, B in fun])
    print(f"{name}: C={C}, kappa={k}, Phi_2(0)={phi0}, Phi(0)={C*phi0}, E2(s)={sp.simplify(E2)}, Sigma(-1)={sp.simplify(Sm1)}, Sigma(0)={sp.N(S0, 15)}")
# consistency: hatPhi(0) = int Phi
for o in ('Phi221', 'Phi311'):
    print(o, " int Phi = hatPhi(0) =", out['hat' + o]['Phi0'], "  Sigma(-1)(R1 hatPhi) = int_{Y0} Phi")
pickle.dump(out, open('yk_elem.pkl', 'wb'))
