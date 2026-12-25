"""Smooth definite orbit masses from the sharp enumeration. Requires mpmath."""
import csv
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 35
# Weight w(u) on u=I/T. Normalize the moment of order 3/2 to one.
def bump(u, exp):
    if not .5 < u < 1:
        return 0
    return exp(1-1/(1-(4*u-3)**2))

def moment(s, derivative=False):
    def f(u):
        v = bump(u, mp.exp)*u**(s-1)
        return v*(1+s*mp.log(u)) if derivative else v*s
    return mp.quad(f, [.5, .75, 1])

norm = moment(1.5)
shift = 3*moment(1.5, True)/norm
A = 4*mp.zeta(2)/135*moment(2.5)/norm
B = 8*mp.zeta(.5)/135*moment(2.25)/norm
c = mp.pi**2/(324*mp.zeta(3))
p = lambda u: min(u*u, (4-u*u)/3)
M = mp.mpf(8)/9
Mp = mp.quad(lambda u: p(u)*(mp.log(p(u))-1), [0, 1, 2])
z = mp.zeta(3)
gamma_H = mp.mpf('-.53054')  # Paper III's numerical approximation
cp = mp.pi**2*Mp/(96*z)+mp.pi*gamma_H*M/(4*z)-mp.pi**2*mp.diff(mp.zeta,3)*M/(48*z*z)
print('norm, shift, A, B, c, sharp constant, smooth constant')
print(*(float(x) for x in (norm, shift, A, B, c, cp, cp+c*shift)))
with Path(__file__).with_name('sharp_definite.csv').open() as f:
    rows = [tuple(map(int,row.values())) for row in csv.DictReader(f)]
print('T  R_all  R_irr  corrected R_irr  slope magnitude  scaled error')
last = None
previous_slope = None
for T in (375,750,1500,3000,6000,12000):
    assert rows[T-1][0] == T
    def scaled(j):
        return math.fsum(row[j]*bump(row[0]/T,math.exp)
                         for row in rows[T//2:T])/(12*norm*T**1.5)
    r = scaled(1)-A*T-B*T**.75
    irr = r-scaled(2)
    corrected = irr+c*(3*mp.log(T)+shift)
    slope = (last-irr)/(3*mp.log(2)) if last is not None else mp.nan
    print(T,*(f'{float(x):.7f}' for x in
              (r,irr,corrected,slope,(corrected+cp)*T**.25)))
    if previous_slope is not None:
        # Exploratory only. Eliminate a possible T^(-1/4) correction.
        ratio = mp.power(2,-mp.mpf(1)/4)
        extrapolated = (slope-ratio*previous_slope)/(1-ratio)
        print("   extrapolated slope",float(extrapolated))
    if last is not None:
        previous_slope = slope
    last = irr
