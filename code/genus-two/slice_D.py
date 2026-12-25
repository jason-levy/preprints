import sympy as sp
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S*v).T
K = lambda i,j: op(E[i],E[j]) - op(E[j],E[i])
Ysym = {}
for i in range(5):
    for j in range(i,5):
        Ysym[(i,j)] = sp.Symbol(f'y{i}{j}')
Y = sp.Matrix(5,5, lambda i,j: Ysym[(min(i,j),max(i,j))])
Y = Y.subs(Ysym[(2,2)], -2*(Ysym[(0,4)]+Ysym[(1,3)]))
T = S*Y                                       # general element of V(Z) in Y-coordinates
quot = [(0,0),(0,1),(1,1)]                    # V/S = degree -2 part: Y00, Y01, Y11
s = T.subs({Ysym[q]:0 for q in quot})         # slice element
nminus = [K(4,2), K(3,2), K(3,4)]             # roots -e1, -e2, -(e1+e2)
cols = []
for X in nminus:
    C = S*(X*s - s*X)                          # Y-coordinates of [X,s]
    cols.append([sp.expand(C[i,j]) for (i,j) in quot])
D = sp.factor(sp.Matrix(cols).T.det())
print("D(s) =", D)
print("variables:", sorted(D.free_symbols, key=str))
