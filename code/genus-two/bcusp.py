import sympy as sp
S = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S*v).T
sy = lambda u,v: op(u,v)+op(v,u) if u!=v else op(u,u)
names = ['2e1','2e2','e1+e2','e1-e2','e1','e2']
B6 = [sy(E[0],E[0]), sy(E[1],E[1]), sy(E[0],E[1]), sy(E[0],E[3]), sy(E[0],E[2]), sy(E[1],E[2])]
z = sp.symbols(['z_'+n.replace('+','p').replace('-','m') for n in names])
g = sum((zi*Bm for zi,Bm in zip(z,B6)), sp.zeros(5,5))
print("g^4:", sorted({sp.factor(e) for e in sp.expand(g**4) if e!=0}, key=str))
print("g^3:", sorted({sp.factor(e) for e in sp.expand(g**3) if e!=0}, key=str))
