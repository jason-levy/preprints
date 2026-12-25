"""
Checks for the exact two-step formula for regular orbital transforms over C (paper, Prop. 8.1).
Model B = I: G = SO(3,C), p = traceless complex symmetric. t = diag(t1,t2,t3), eta = diag(e1,e2,e3).
 1. Frame decomposition of the phase: for g in SO(3,C) with columns w, w2, w3 and w2 = s f+ + s^{-1} f-
    (f+- null in w^perp, f+^T f- = 1/2):
       <g t g^T, eta> = (3/2) t1 (w^T eta w) + b (s^2 P+ + s^{-2} P-),   b = t2-t3,  P+- = f+-^T eta f+-.
 2. P+ P- = Inv(eta, u(w)) / 4.
 3. In the chart X = w_2^2, Y = w_3^2:  w^T eta w = e1 + U,  Inv/4 = W = (U^2 - 2RV + R^2)/16,
    U = aX + bY, V = aX - bY (a = e2-e1, b = e3-e1), R = e2 - e3.
 4. Jacobian: X Y (1-X-Y) * det(d(U,W)/d(X,Y))^2 = +-4 prod_i (W - (U-U_i)^2/16), with
    U_1 = -R, U_2 = R, U_3 = -3 e1; so  d mu = (1/32) prod_i |W - (U-U_i)^2/16|^{-1} d^2U d^2W.
 5. |U_i - U_j| = 2 |root of eta|.
 6. Partial fractions: prod_k |s - p_k|^{-1} <= sum_k D_k^{-1} |s - p_k|^{-1}, D_k = prod_{l!=k}|p_k - p_l|.
"""
import numpy as np, sympy as sp
from scipy.linalg import expm
rng=np.random.default_rng(11)
ok=True
def check(n,c):
    global ok; ok&=bool(c); print(("PASS " if c else "FAIL ")+n)
def rand_orth():
    Z=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); Z=Z-Z.T
    return expm(0.6*Z)
def null_pair(w):
    # f+, f- null, orthogonal to w, f+^T f- = 1/2
    M=w.reshape(1,3); _,_,Vh=np.linalg.svd(M); e1,e2=Vh[1].conj(),Vh[2].conj()
    # orthonormalise (bilinear) basis of w^perp
    a=e1/np.sqrt(e1@e1); e2=e2-(a@e2)*a; c=e2/np.sqrt(e2@e2)
    return (a+1j*c)/2, (a-1j*c)   # (a+ic)/2 . (a-ic) = (1+1)/2 /... check below
def Inv(x,u):
    return np.trace(u@x)**2/36-np.trace(u@x@x)/3+np.trace(x@x)/6
g1=g2=g3=True
for _ in range(200):
    g=rand_orth(); assert np.allclose(g@g.T,np.eye(3),atol=1e-8)
    t=rng.normal(size=3)+1j*rng.normal(size=3); t-=t.mean()
    e=rng.normal(size=3)+1j*rng.normal(size=3); e-=e.mean()
    T,E=np.diag(t),np.diag(e)
    w,w2=g[:,0],g[:,1]
    fp,fm=null_pair(w)
    assert abs(fp@fp)<1e-9 and abs(fm@fm)<1e-9 and abs(fp@w)<1e-9 and abs(fm@w)<1e-9
    sc=fp@fm; fm=fm/(2*sc)        # enforce f+^T f- = 1/2
    # solve w2 = s f+ + s^{-1} f-
    s=(w2@fm)*2                    # w2^T f- = s f+^T f- = s/2
    g1&=np.allclose(w2,s*fp+fm/s,atol=1e-7)
    Pp,Pm=fp@E@fp,fm@E@fm
    lhs=np.trace(g@T@g.T@E)
    rhs=1.5*t[0]*(w@E@w)+(t[1]-t[2])*(s**2*Pp+s**-2*Pm)
    g2&=abs(lhs-rhs)<1e-8*(1+abs(lhs))
    u=3*np.outer(w,w)-np.eye(3)
    g3&=abs(Pp*Pm-Inv(E,u)/4)<1e-8*(1+abs(Pp*Pm))
check("w2 = s f+ + s^{-1} f- for the second column",g1)
check("<g t g^T, eta> = (3/2) t1 w^T eta w + b (s^2 P+ + s^-2 P-)",g2)
check("P+ P- = Inv(eta,u(w))/4",g3)
# 3,4,5 symbolic
X,Y,e1,e2,U,W=sp.symbols('X Y e1 e2 U W')
e3=-e1-e2
w1,w2s,w3=sp.symbols('w1 w2 w3')
wv=sp.Matrix([w1,w2s,w3]); Es=sp.diag(e1,e2,e3)
sub=lambda ex: sp.expand(sp.expand(ex).subs(w1,sp.sqrt(1-w2s**2-w3**2))).subs({w2s:sp.sqrt(X),w3:sp.sqrt(Y)})
a,b=e2-e1,e3-e1; R=e2-e3
Uf=a*X+b*Y; Vf=a*X-b*Y
check("w^T eta w = e1 + U", sp.simplify(sp.expand(sub((wv.T*Es*wv)[0]))-(e1+Uf))==0)
us=3*wv*wv.T-sp.eye(3); ip=lambda A,C:(A*C).trace()
Invs=sp.Rational(1,36)*ip(us,Es)**2-sp.Rational(1,3)*ip(us,Es*Es)+sp.Rational(1,6)*(Es*Es).trace()
Wf=sp.expand(sub(Invs))/4
check("Inv/4 = (U^2 - 2RV + R^2)/16", sp.simplify(Wf-(Uf**2-2*R*Vf+R**2)/16)==0)
J=sp.Matrix([[sp.diff(Uf,X),sp.diff(Uf,Y)],[sp.diff(Wf,X),sp.diff(Wf,Y)]]).det()
Ui=[-R,R,-3*e1]
prodW=sp.prod([Wf-(Uf-Ui_)**2/16 for Ui_ in Ui])
ratio=sp.simplify(sp.factor(X*Y*(1-X-Y)*J**2/prodW))
print("   X Y (1-X-Y) det^2 / prod(W - W_i) =",ratio)
check("X Y (1-X-Y) det^2 = c * prod_i (W - (U-U_i)^2/16) with |c| = 4", ratio.free_symbols==set() and abs(complex(ratio))==4)
roots=[e1-e2,e1-e3,e2-e3]
diffs=[Ui[0]-Ui[1],Ui[0]-Ui[2],Ui[1]-Ui[2]]
check("|U_i - U_j| = 2|root of eta|", all(any(sp.simplify(d-2*r)==0 or sp.simplify(d+2*r)==0 for r in roots) for d in diffs))
# 6 partial fractions inequality (numeric)
good=True
for _ in range(2000):
    n=rng.integers(3,8); p=rng.normal(size=n)+1j*rng.normal(size=n); s0=complex(rng.normal(),rng.normal())*2
    Dk=np.array([np.prod([abs(p[k]-p[l]) for l in range(n) if l!=k]) for k in range(n)])
    good&= np.prod(1/abs(s0-p)) <= np.sum(1/(Dk*abs(s0-p)))*(1+1e-12)
check("prod_k|s-p_k|^-1 <= sum_k D_k^-1 |s-p_k|^-1 (2000 random cases)",good)
t1s,t2s=sp.symbols('t1 t2'); t3s=-t1s-t2s; bs=t2s-t3s
check("6 t1 + 2b = 4(t1-t3), 6 t1 - 2b = 4(t1-t2)", sp.expand(6*t1s+2*bs-4*(t1s-t3s))==0 and sp.expand(6*t1s-2*bs-4*(t1s-t2s))==0)
A, B = sp.symbols("A B")
for sign in (1, -1):
    phase = 3*t1s*(A+B)/4 + sign*bs*(A-B)/4
    gaps = [t1s-t3s, t1s-t2s][::sign]
    check(f"separated frequencies, sign {sign}",
          sp.expand(phase-(gaps[0]*A+gaps[1]*B)/2) == 0)
from fractions import Fraction as Fr
eta = Fr(1, 54)
target = Fr(79, 108)
check("sharp exponent and all retained dual terms",
      Fr(3, 4)-eta == Fr(7, 12)+8*eta == target
      and max(Fr(7, 12)+7*eta, Fr(2, 3)+eta, Fr(2, 3)+2*eta) < target)
if not ok:
    raise SystemExit("SOME CHECKS FAILED")
print("ALL CHECKS PASSED")
