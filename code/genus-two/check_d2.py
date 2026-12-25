# NOTE: this checks O(Q) cap V(>=0) for the A_P-grading. It shows (3,1,1) and (2,2,1) points can lie in the Levi part V(0)
# (Levi-regular nilpotents). This does NOT break condition (a): after unfolding over the JM parabolic (Q1 resp. Q2)
# the sum runs over U_O subset V(1)+V(2) (resp. V(2)) with the V(1)- (resp. V(2)-) component forced nonzero (q(z)!=0, disc!=0).

# Condition (a) for the d=2 orbits (3,1,1) [unfold over Q1] and (2,2,1) [unfold over Q2]:
# which orbit points lie in V(0)+V(1)+V(2) for the A_P-grading, and is a positive-weight component forced nonzero?
import sympy as sp, random
from itertools import combinations
random.seed(5)
S5 = sp.Matrix(5,5, lambda i,j: 1 if i+j==4 else 0)
E = [sp.Matrix([1 if k==i else 0 for k in range(5)]) for i in range(5)]
op = lambda u,v: u*(S5*v).T
sy = lambda u,v: op(u,v)+op(v,u) if u!=v else op(u,u)
def jtype(M):
    r=[5]+[(M**k).rank() for k in range(1,6)]; cnt=[r[k-1]-r[k] for k in range(1,6)]; parts=[]
    for k in range(5,0,-1): parts += [k]*(cnt[k-1]-(cnt[k] if k<5 else 0))
    return tuple(parts) if parts else (1,1,1,1,1)
W = {'2e1':sy(E[0],E[0]),'2e2':sy(E[1],E[1]),'e1+e2':sy(E[0],E[1]),'e1-e2':sy(E[0],E[3]),'e1':sy(E[0],E[2]),'e2':sy(E[1],E[2]),
     '-(e1-e2)':sy(E[1],E[4]),'-e2':sy(E[3],E[2]),'-2e2':sy(E[3],E[3])}
wt = {'2e1':(2,0),'2e2':(0,2),'e1+e2':(1,1),'e1-e2':(1,-1),'e1':(1,0),'e2':(0,1),'-(e1-e2)':(-1,1),'-e2':(0,-1),'-2e2':(0,-2)}
H0 = sp.diag(1,0,0,0,-1); H1 = sp.diag(0,1,0,-1,0)   # zero-weight (Cartan) directions of the Levi part
for name, target, aP in [('(3,1,1) over Q1',(3,1,1),(1,0)), ('(2,2,1) over Q2',(2,2,1),(1,1))]:
    deg = lambda w: w[0]*aP[0]+w[1]*aP[1]
    coords = {k:v for k,v in W.items() if deg(wt[k])>=0}
    pos = {k for k in coords if deg(wt[k])>0}
    found=[]
    for k in range(1,len(coords)+1):
        for S in combinations(coords,k):
            if max(jtype(sum((random.choice([1,2,3,-1,5,7])*coords[s] for s in S), sp.zeros(5,5))) for _ in range(2))==target:
                found.append(S)
    minimal=[S for S in found if not any(set(T)<set(S) for T in found)]
    print(name, " minimal supports:", minimal)
    print("   every support meets the positive-weight part V(>0)?", all(any(s in pos for s in S) for S in found),
          "  positive-weight A_P-degrees:", sorted({deg(wt[s]) for s in pos}))
