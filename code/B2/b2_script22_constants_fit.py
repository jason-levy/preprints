import mpmath as mp, numpy as np, math
mp.mp.dps=20
bump=lambda s: mp.e**(-1/(1-s*s)) if abs(s)<1 else mp.mpf(0)
bI=lambda I: bump((I-mp.mpf('0.625'))/mp.mpf('0.325')); bu=lambda u: bump((u-1)/mp.mpf('0.6'))
def Om(I,J):
    e1,e2,e3=sorted([x.real for x in mp.polyroots([1,0,-mp.mpf(I)/3,-mp.mpf(J)/27],extraprec=60)])
    return 2*mp.pi/mp.agm(mp.sqrt(e3-e1),mp.sqrt(e3-e2))
q=lambda f: mp.quad(f,[0.3,0.625,0.95])                      # dI dJ = 2 I^(3/2) dI du
A=mp.zeta(2)/54*q(lambda I:2*I**1.5*bI(I))*mp.quad(bu,[0.4,0.7,1])
B=mp.zeta(0.5)/216*q(lambda I:2*I**1.25*bI(I))*mp.quad(lambda u:bu(u)*Om(1,2*u),[0.4,0.7,0.95,0.99,1])
C=mp.pi*mp.zeta(1.5)/(48*mp.zeta(3))*bu(1)*q(lambda I:bI(I)*I**-0.25)
Cp=bu(1)/(16*mp.pi**2)*q(lambda I:bI(I)*I**-0.5)
rows=[l.split() for f in ('def_run9.txt','def_run10.txt','def_run11.txt') for l in open(f) if l.strip()]
X=np.array([float(r[0]) for r in rows]); S=np.array([float(r[3])+float(r[4]) for r in rows])
res=S-float(A)*X**(5/6)-float(B)*X**0.75
for lo in (1e8,1e9):
    m=X>=lo; M=np.stack([X**.25,X**(1/6)],1)
    print(lo,np.linalg.lstsq(M[m],(res-float(Cp)*X**(1/6)*np.log(X))[m],rcond=None)[0],-float(C))
