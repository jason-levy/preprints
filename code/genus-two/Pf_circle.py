# Check of the finite-part circle integral used in Paper I, Prop. 11.4:
#   Pf int_0^{2pi} |C + R cos t|^{-1} dt = (4/D) log(2 D^2 / R),  D = sqrt(R^2 - C^2), for |C| < R,
# where Pf|y|^{-1} is the finite part at s = 1 of |y|^{-s} (cut-off |y| = 1):
#   <Pf|y|^{-1}, m> = int_{|y|<1} (m(y) - m(0))/|y| dy + int_{|y|>1} m(y)/|y| dy,
# applied to the push-forward m of dt under t -> C + R cos t, m(y) = 2/sqrt(R^2 - (y - C)^2).
import mpmath as mp
mp.mp.dps = 30
def pf(C, R):
    m = lambda y: 2/mp.sqrt(R**2 - (y - C)**2) if abs(y - C) < R else mp.mpf(0)
    m0 = m(0); a, b = C - R, C + R
    # int_{|y|<1} (m - m0)/|y| over [-1,1], split at the singular endpoints of m
    pts = sorted(set([mp.mpf(-1), mp.mpf(0), mp.mpf(1)] + [p for p in (a, b) if -1 < p < 1]))
    inner = mp.quad(lambda y: (m(y) - m0)/abs(y), pts)
    outer = mp.mpf(0)
    for lo, hi in ((a, -1), (1, b)):
        if lo < hi: outer += mp.quad(lambda y: m(y)/abs(y), [lo, hi])
    return inner + outer
ok = True
for C, R in [(0.3, 1.0), (-0.7, 2.0), (1.5, 2.5), (0.05, 0.4), (3.0, 3.2), (-2.0, 7.0)]:
    C, R = mp.mpf(C), mp.mpf(R); D = mp.sqrt(R**2 - C**2)
    lhs, rhs = pf(C, R), 4/D*mp.log(2*D**2/R)
    print(f"C={C} R={R}: Pf = {mp.nstr(lhs, 15)}, formula = {mp.nstr(rhs, 15)}")
    ok &= abs(lhs - rhs) < 1e-15
for C, R in [(2.0, 1.0), (-3.0, 0.5)]:
    C, R = mp.mpf(C), mp.mpf(R)
    lhs, rhs = mp.quad(lambda t: 1/abs(C + R*mp.cos(t)), [0, 2*mp.pi]), 2*mp.pi/mp.sqrt(C**2 - R**2)
    print(f"C={C} R={R}: integral = {mp.nstr(lhs, 15)}, 2pi/sqrt(C^2-R^2) = {mp.nstr(rhs, 15)}"); ok &= abs(lhs - rhs) < 1e-15
print("all agree:", ok)
