import numpy as np, math
from fractions import Fraction as Fr
def H_list(N):
    H=[Fr(0)]*(N+1); a=1
    while 3*a*a<=N:
        for b in range(-a+1,a+1):
            c=a
            while 4*a*c-b*b<=N:
                if not (c==a and b<0):
                    H[4*a*c-b*b]+=Fr(1,2) if (a==c and b==0) else (Fr(1,3) if a==b==c else 1)
                c+=1
        a+=1
    return H
def sum_H(N, even_b=False):
    tot=0.0; a=1
    while 3*a*a<=N:
        bs=np.arange(-a+1,a+1)
        if even_b: bs=bs[bs%2==0]
        cmax=np.floor((N+bs.astype(float)**2)/(4*a)); cnt=np.maximum(cmax-a+1,0)-np.where(bs<0,1,0)*(cmax>=a)
        tot+=cnt.sum()
        if 4*a*a<=N: tot-=0.5                          # x^2+y^2 multiples
        if 3*a*a<=N and (not even_b or a%2==0): tot-=2/3  # x^2+xy+y^2 multiples
        a+=1
    return tot
H=H_list(1200); sqf=lambda d: all(d%(p*p) for p in range(2,int(d**.5)+1))
print("failures:",sum(sum(1-2*(Fr(b*b,4*a)-(b*b)//(4*a)) for b in range(2*a) if (b*b)%(4*a))
                       !=sum(H[4*a//d] for d in range(1,a+1) if a%d==0 and sqf(d)) for a in range(1,301)))
for Y in (10**5,10**6,3*10**6): print(Y,(sum_H(4*Y,True)-2*math.pi/9*Y**1.5)/Y)
for N in (10**6,10**7,12*10**6): print(N,(sum_H(N)-math.pi/18*N**1.5)/N)
