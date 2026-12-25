import sympy as sp
from itertools import combinations
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S*v).T
sy = lambda u,v: op(u,v)+op(v,u) if u!=v else op(u,u)
# weights: E0:e1, E1:e2, E2:0, E3:-e2, E4:-e1.  V_+ for a_{Q2}=R(1,1): 2e1,2e2,e1+e2,e1,e2 ; V_0: e1-e2, e2-e1, 0, 0
z = sp.symbols('z_2e1 z_2e2 z_e1pe2 z_e1 z_e2')
basisVp = [sy(E[0],E[0]), sy(E[1],E[1]), sy(E[0],E[1]), sy(E[0],E[2]), sy(E[1],E[2])]
wt11 = [2,2,2,1,1]                                  # weights on (1,1)
gplus = sum((zi*B for zi,B in zip(z,basisVp)), sp.zeros(5,5))
b = sp.symbols('b')
q0 = b*sy(E[0],E[3])                                 # Levi nilpotent: weight e1-e2 direction (E0 (x) E3^flat + E3 (x) E0^flat)
for name, q in [('q0=0', sp.zeros(5,5)), ('q0=Levi nilpotent', q0)]:
    g = q + gplus
    g3 = sp.expand(g**3); g4 = sp.expand(g**4)
    print(name, " g^4:", sorted({sp.factor(e) for e in g4 if e!=0}, key=str), "  g^3:", sorted({sp.factor(e) for e in g3 if e!=0}, key=str))
