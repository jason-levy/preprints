# E_0 and D_1 in the K_ch normalization for f' = f o t0^{-1} (K_ch-invariant Gaussian), with the TRUE 2-adic cell factors.
# Overall factor vol = vol(V(Z_2)) * vol(V(Z_5)) (self-dual) is factored out.
import mpmath as mp
mp.mp.dps = 30
zinf = lambda s, a=1: a**(-s/2)*mp.pi**(-s/2)*mp.gamma(s/2)        # int |x|^s e^{-pi a x^2} d^x x
e2_32 = lambda sg, ta: (2**(sg + 1) + 1)*(1 + 4**(-ta))/15
e2_311 = lambda s: mp.mpf(2)/15*(2**(s + 1) + 1)
e2_Psi = lambda s: (1 + 4**(-s))/5
e2_Phi1 = lambda s: (2**s + 3 + 2**(1 - s))/15
def make(twisted, chev):
    if chev:   # f' slices: Phi32' = 2sqrt2 exp(-pi(l^2 + C^2/4)), Phi1' = 2 exp(-pi b^2/2)
        cL, aL, aC, c1, a1 = 2*mp.sqrt(2), 1, mp.mpf(1)/4, 2, mp.mpf(1)/2
    else:      # f slices (K_c): Phi32 = 2^-1/2 exp(-pi(2 l^2 + C^2)), Phi1 = exp(-2 pi b^2)
        cL, aL, aC, c1, a1 = 1/mp.sqrt(2), 2, 1, 1, 2
    E = (lambda f: f) if twisted else (lambda f: (lambda *a: mp.mpf(2)/5))
    ZPsi2 = lambda s: cL*zinf(s, aL)*mp.zeta(s)*E(e2_311)(s)
    ZPsi = lambda s: cL*zinf(s, aC)*mp.zeta(s)*E(e2_Psi)(s)
    ZPhi1 = lambda s: c1*zinf(s, a1)*mp.zeta(s)*E(e2_Phi1)(s)
    Z32 = lambda sg, ta: cL*zinf(sg, aL)*zinf(ta, aC)*mp.zeta(sg)*mp.zeta(ta)*E(e2_32)(sg, ta)
    return ZPsi2, ZPsi, ZPhi1, Z32, cL*mp.mpf(2)/5
def laurent(f, s0, k, r=mp.mpf('1e-3'), n=64):
    # coefficient of (s-s0)^k by contour integral
    return mp.fsum(f(s0 + r*mp.expjpi(2*mp.mpf(j)/n))*(r*mp.expjpi(2*mp.mpf(j)/n))**(-k) for j in range(n))/n
def data(twisted, chev):
    ZPsi2, ZPsi, ZPhi1, Z32, FL = make(twisted, chev)
    a0 = laurent(ZPsi2, 0, 0).real; z0 = laurent(ZPsi, 0, 0).real; k0 = laurent(ZPhi1, 1, 0).real
    a1 = laurent(ZPsi2, 0, 1).real; z1 = laurent(ZPsi, 0, 1).real; k1 = laurent(ZPhi1, 1, 1).real
    res_check = (laurent(ZPsi, 0, -1).real + FL, laurent(ZPhi1, 1, -1).real - FL)
    # h00: CT of Z32 - polar parts, polar parts per Thm log0
    def reg(sg, ta):
        return Z32(sg, ta) - FL/(sg*ta) + (ZPsi(ta) + FL/ta)/sg + (ZPsi2(sg) + FL/sg)/ta
    r = mp.mpf('1e-2'); n = 24
    h00 = mp.fsum(reg(r*mp.expjpi(2*mp.mpf(i)/n), r*mp.expjpi(2*mp.mpf(j)/n + mp.mpf(1)/n)) for i in range(n) for j in range(n)).real/n**2
    D1 = a0/4 + k0/4 + z0/8; E0 = h00/4 + k1/4 - z1/8
    return dict(FL=FL, D1=D1, E0=E0, a1=a1, res_check=res_check)
for tw in (False, True):
    for ch in (False, True):
        d = data(tw, ch)
        print(f"twisted={tw!s:5} K_ch={ch!s:5}:  F_L={mp.nstr(d['FL'],12)}  D1={mp.nstr(d['D1'],15)}  E0={mp.nstr(d['E0'],15)}  rescheck={mp.nstr(d['res_check'][0],3)},{mp.nstr(d['res_check'][1],3)}")
print("Thm log1 Gaussian D1^c = (5 sqrt2/32)(gamma - log 4pi) e0 with e0 = 2/5:", mp.nstr(5*mp.sqrt(2)/32*(mp.euler - mp.log(4*mp.pi))*mp.mpf(2)/5, 15))
