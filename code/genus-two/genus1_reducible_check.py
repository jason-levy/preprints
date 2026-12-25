"""Direct count of GL2(Z)-classes of integral binary quartics with a rational linear factor (genus one),
compared with the distinguished term of the dual side.  Classes <-> forms (0,b,c,d,e), b != 0 up to sign,
c mod 3|b| (unipotent x -> x+ny), (d,e) free.  For fixed (b,c), (d,e) -> (I,J) is affine with Jacobian 81 b^3."""
import sympy as sp
a,b,c,d,e,n = sp.symbols('a b c d e n')
I = 12*a*e - 3*b*d + c**2
J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*e*b**2 - 2*c**3
Ia, Ja = I.subs(a,0), J.subs(a,0)
jac = sp.Matrix([[sp.diff(Ia,d), sp.diff(Ia,e)],[sp.diff(Ja,d), sp.diff(Ja,e)]]).det()
print("Jacobian d(I,J)/d(d,e) at a=0:", sp.factor(jac))                    # 81*b**3
x,y = sp.symbols('x y'); f = b*x**3*y + c*x**2*y**2 + d*x*y**3 + e*y**4
print("x -> x+ny shifts c by:", sp.expand(sp.Poly(f.subs(x,x+n*y),x,y).coeff_monomial(x**2*y**2) - c))  # 3*b*n
# count = sum_{b!=0} (1/2)*(3|b|) * Area/(81|b|^3) = (1/54)*2 zeta(2)*Area = zeta(2)*Area/27
z2 = sp.zeta(2)
red = {'Delta>0 (type 0)': z2*sp.Rational(8,5)/27, 'Delta<0 (type 1)': z2*sp.Rational(32,5)/27}
irr = {'Delta>0 (type 0)': 4*z2/135, 'Delta<0 (type 1)': 32*z2/135}            # Bhargava-Shankar Thm 1.6
for k in red:
    print(k, " reducible:", sp.nsimplify(red[k]/z2), "*zeta(2)   irreducible (BS):", sp.nsimplify(irr[k]/z2),
          "*zeta(2)   ratio:", sp.nsimplify(red[k]/irr[k]))
print("prediction from dual side: ratio = n_R/2 = 2 (four real roots), 1 (two real roots)")
