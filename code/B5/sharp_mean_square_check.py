"""Integrate the sharp total discrepancy over [Y,2Y], Y=T^3.

At almost every I in (n,n+1), the cumulative mass is the sum through n.
Use the variable s=I^(1/4). Then X=s^12 and the integrand including
the Jacobian is polynomial of degree 31. The 16-node Gauss rule is exact
in exact arithmetic. Compare a higher-order rule to check floating point.
"""
import csv
from itertools import accumulate
from math import pi, fsum
from pathlib import Path
from numpy.polynomial.legendre import leggauss

A, B = 4*pi**2/810, -1.4603545088095868*8/135
with Path(__file__).with_name("sharp_definite.csv").open() as stream:
    mass = list(accumulate((int(r["total12"]) for r in csv.DictReader(stream)),
                           initial=0))

def normalized(T, order):
    end = T*2**(1/3)
    assert end <= len(mass)
    nodes, weights = (x.tolist() for x in leggauss(order))
    def cell(n):
        a, b = n**.25, min(n+1,end)**.25
        c, d = (a+b)/2, (b-a)/2
        def term(s):
            error = mass[n]/12 - (A*s+B)*s**9
            return 12*s**11*error**2
        return d*fsum(w*term(c+d*x) for x,w in zip(nodes,weights))
    return fsum(cell(n) for n in range(T,int(end)+1))/T**6

print('T, integral / Y^2')
for T in (250,500,1000,2000,4000,8000):
    value = normalized(T,16)
    assert abs(value-normalized(T,24)) < 1e-11
    print(T, format(value,'.9f'))
