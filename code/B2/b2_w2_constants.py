# Constants A_{2+}(W_2), B_{2+}(W_2) for Quartic I's weight W_2 (support avoids Delta=0),
# same formulas as b2_script22b_constants.py, integrated in (I,u) with J = 2 u I^{3/2}.
import mpmath as mp
mp.mp.dps=20
bump=lambda s: mp.e**(-1/(1-s*s)) if abs(s)<1 else mp.mpf(0)
bI=lambda I: bump((I-mp.mpf('0.625'))/mp.mpf('0.325'))
W2=lambda I,u: bI(I)*bump(2*u*I**1.5/mp.mpf('0.3'))
def Om1(u):   # Omega(1, 2u)
    e1,e2,e3=sorted([x.real for x in mp.polyroots([1,0,-mp.mpf(1)/3,-2*mp.mpf(u)/27],extraprec=60)])
    return 2*mp.pi/mp.agm(mp.sqrt(e3-e1),mp.sqrt(e3-e2))
def ulim(I): return min(mp.mpf(1),mp.mpf('0.3')/(2*I**1.5))
A=mp.zeta(2)/54*mp.quad(lambda I: 2*I**1.5*mp.quad(lambda u: W2(I,u),[-ulim(I),0,ulim(I)]),[0.3,0.625,0.95])
B=mp.zeta(0.5)/216*mp.quad(lambda I: 2*I**1.25*mp.quad(lambda u: W2(I,u)*Om1(u),[-ulim(I),0,ulim(I)]),[0.3,0.625,0.95])
print("A",A); print("B",B)
