import sympy as sp, math
from itertools import combinations
A = sp.symbols('A0:6')
# relations for 5 real roots (deg 5, odd): A2 = A0 + A4, A3 = A1 + A5   (from closing int dx/sqrt(f(x+i0)) in upper half plane)
rel = {A[2]: A[0]+A[4], A[3]: A[1]+A[5]}
# sanity: genus-1 analogue gives A1=A3, A0=A2; check the contour phases generally
def contour_relation(n):
    ph = [sp.exp(-sp.I*sp.pi*(n-j)/2) for j in range(n+1)]
    return sp.expand(sum(p*a for p,a in zip(ph, sp.symbols(f'B0:{n+1}'))))
print("contour relation n=3:", contour_relation(3))
print("contour relation n=5:", contour_relation(5))
for neg in combinations(range(5), 2):
    eps = [(-1 if i in neg else 1) for i in range(5)]
    sig = [sum(eps[j:]) - sum(eps[:j]) for j in range(6)]
    coef = [round(math.sqrt(2)*math.cos(math.pi*s/4)) for s in sig]
    expr = sp.expand(sum(c*a for c,a in zip(coef, A)).subs(rel))
    print(''.join('+' if e>0 else '-' for e in eps), " density ~", expr)
