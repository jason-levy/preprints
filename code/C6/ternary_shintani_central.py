"""Central values for the SL2 binary cubic Shintani series.
Run using Python in a SageMath environment, or sage ternary_shintani_central.py.
"""
from itertools import product
from math import isqrt

from sage.all import RealBallField, ComplexBallField

R = RealBallField(256)
C = ComplexBallField(256)
sqrt3 = R(3).sqrt()
pi = R.pi()
Q = 12*sqrt3/pi**2
half = R(1)/2
Nstep = 16
T = 64

def disc(a,b,c,d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chi5(n):
    return (0,1,-1,-1,1)[n % 5]

def check_fourier():
    """Verify the transform in Z[zeta_5] with exact integer arithmetic."""
    vectors=list(product(range(5),repeat=4))
    values=[chi5(disc(*x)) for x in vectors]
    for A,B,C0,D in vectors:
        v=[0]*5
        for (a,b,c,d),w in zip(vectors,values):
            v[(a*A+b*B+c*C0+d*D)%5]+=w
        assert v[1:]==[v[1]]*4
        assert v[0]-v[1]==-25*chi5(disc(A,3*B,3*C0,D))

def coeffs(q):
    # N = 1200 q^2, sqrt(4N/3) = 40 q
    N=1200*q*q
    U=40*q
    # Choose the sign by making the first nonzero coefficient positive.
    plus = [0]*(N+1)
    minus = [0]*(N+1)
    for a in range(isqrt(U)+1):
        for b in (range(1,isqrt(U)+1) if not a else range(-2*isqrt(U),2*isqrt(U)+1)):
            if a:
                # Negative discriminant gives |c| <= U^(2/3)+sqrt U.
                # Positive discriminant gives |c| <= max(b^2,sqrt N)/(3a).
                C0=max((19 if q==1 else 49),max(b*b,isqrt(N))//(3*a))
            else:
                C0=b
            for c in range(-C0,C0+1):
                if a:
                    # Positive discriminant gives |bc-9ad| <= sqrt N.
                    D=max(U//a,(abs(b*c)+isqrt(N))//(9*a))
                else:
                    D=N
                for d in range(-D,D+1):
                    Delta = disc(a,b,c,d)
                    if not (0 < abs(Delta) <= N):
                        continue
                    if Delta > 0:
                        h0, h1, h2 = b*b-3*a*c, b*c-9*a*d, c*c-3*b*d
                        line, arc = h0-abs(h1), h2-h0
                        target = plus
                    else:
                        target = minus
                        if a == 0:
                            line, arc = b-abs(c), d-b
                        else:
                            # sign of f(x/a,1) = sign(x-ar)
                            def f(x):
                                return ((x+b)*x + a*c)*x + a*a*d
                            line = min(-f(-a-b), f(a-b))
                            arc = -d*f(-d) if d else c-a
                    if min(line,arc) >= 0:
                        target[abs(Delta)] += (6 if min(line,arc)>0 else
                                              3 if max(line,arc)>0 else 1)
    assert plus[1]==2 and minus[3]==6 and plus[4]==minus[4]==6
    if q==1:
        assert (sum(plus),sum(minus))==(5620,7884)
    else:
        assert (sum(plus),sum(minus))==(164110,238368)
    return plus,minus

def shifts(e):
    return [R(i)/12 for i in ([0,6,1,-1] if e==1 else [0,6,5,7])]

def K(s,e,q):
    z = (s*(q*q*Q).log()).exp()
    for u in shifts(e):
        z *= (s/2+u).gamma()
    return z

def bounds(e,q,N):
    # Re s = 40, rotate only Gamma(s/2).
    # Coefficient bound of the paper: (1+sqrt3)*3*9*17^2*n^2 for D=sqrt3*xi_+ + e*xi_-.
    coeff = (1+sqrt3)*3*9*17**2
    tail = (8/pi**2)*2**10*K(R(40),e,q)*coeff/R(N)**37/37/(40-half)
    h = R(1)/Nstep
    def bound(s):
        sigma=R(s)
        return (K(sigma,e,q)*2**(sigma+sum(shifts(e))/2)*coeff*N**max(3-s,0)*(1+R(N).log())
                /(sigma-half))
    alias = (2/pi**2)*(bound(1)+bound(3))/((2*pi/h).exp()-1)
    cutoff = h/pi*bound(2)*(-pi*T/2).exp()/((pi*h/2).exp()-1)
    assert tail < R('1e-21')
    assert alias < R('1e-21')
    assert cutoff < R('1e-21')
    return tail+alias+cutoff

def central(q):
    assert q in (1,5)
    plus,minus = coeffs(q)
    N=len(plus)-1
    print("q =",q,"N =",N,"masses times 6",sum(plus),sum(minus))
    h=R(1)/Nstep
    z=C(0,-h)
    # Keep separate positive- and negative-discriminant arrays.
    combos = {}
    for sign,coeff in ((1,plus),(-1,minus)):
        ns=[n for n in range(1,N+1) if coeff[n] and (q==1 or n%5)]
        phase=[(z*R(n).log()).exp() for n in ns]
        terms=[C(R(coeff[n]*(1 if q==1 else chi5(sign*n)))/(6*n*n)) for n in ns]
        initial=terms
        sums=[]
        for j in range(Nstep*T+1):
            sums.append(sum(terms))
            if j%128==127 and j<Nstep*T:
                terms=[x*(y**(j+1)) for x,y in zip(initial,phase)]
            else:
                terms=[x*y for x,y in zip(terms,phase)]
        combos[sign]=sums
    vals={}
    for e in [1,-1]:
        err = bounds(e,q,N)
        print("Certification radius for contour integral",err)
        integral=R(0)
        second=R(0)
        u=(R(4)/3).log()
        for j in range(Nstep*T+1):
            s=C(2,h*j)
            v=K(s,e,q)*(sqrt3*combos[1][j]+e*combos[-1][j])/(s-half)
            if not j:
                v/=2
            integral+=v.real()
            second+=(v*((s-half)*u).cosh()).real()
        integral=(integral*h/pi).add_error(err)
        second=(second*h/pi).add_error(err*100000)
        resid1=resid56=0
        if q==1:
            resid1=K(R(1),e,q)*pi**2*(sqrt3/9+R(e)/6)
            if e==1:
                t=R(1)/3
                resid56=K(R(5)/6,e,q)*t.zeta()*t.gamma()**3/(2*pi)
        vals[e]=2*(integral-2*resid1-3*resid56)/K(half,e,q)
        check=2*(second-2*resid1*(u/2).cosh()-3*resid56*(u/3).cosh())/K(half,e,q)
        assert (check-vals[e]).contains_zero()
        print("sqrt(3) xi+ {} xi-".format("+" if e==1 else "-"),vals[e])
    xp=(vals[1]+vals[-1])/(2*sqrt3)
    xm=(vals[1]-vals[-1])/2
    print("xi+",xp)
    print("xi-",xm)
    if q==1:
        xp0,xm0="0.460380102213657075","1.110279568328190740"
    else:
        xp0,xm0="0.509186120713735694","-0.644673542453474409"
    assert abs(xp-R(xp0)) < R("1e-18")
    assert abs(xm-R(xm0)) < R("1e-18")
    return xp,xm

if __name__ in ("__main__","sage.all"):
    check_fourier()
    central(1)
    central(5)
