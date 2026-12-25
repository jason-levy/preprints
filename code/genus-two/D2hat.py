# Archimedean density of the log^2 term: D2hat(T) = int_{K_c} delta(B(kE0,TkE0)) delta(2B(kE1,TkE0)) dk  (prob. Haar on SO(3)xSO(2)).
# Reduction (exact): integrate the a1-circle  =>  D2hat = (2/pi) E_{pinS^2,ninS?}[ delta(Q1(a)) Q2(a)^{-1/2} 1_{Q2>0} ],  a=(p,n) in P-coords,
# Q1(a)=B(a,Ta)=a'Ma (M=D T_P symmetric), Q2(a)=B(Ta,Ta)=a' M D M a.  Gaussian identity: E_Gauss[D2hat] = 2^{-1/2} exactly.
import numpy as np, sys
S = np.fliplr(np.eye(5)); r2 = np.sqrt(.5); E = np.eye(5)
P = np.column_stack([r2*(E[0]+E[4]), r2*(E[1]+E[3]), E[2], r2*(E[0]-E[4]), r2*(E[1]-E[3])]); Dg = np.diag([1,1,1,-1,-1.])
def fib_sphere(n):
    i = np.arange(n) + 0.5; z = 1 - 2*i/n; ph = np.pi*(1+5**0.5)*i
    return np.column_stack([np.sqrt(1-z*z)*np.cos(ph), np.sqrt(1-z*z)*np.sin(ph), z])
PH = fib_sphere(20000); NT = 256; TH = np.linspace(0, 2*np.pi, NT, endpoint=False)
def D2hat(T):
    TP = P.T @ T @ P; M = Dg @ TP; M = (M + M.T)/2; N2 = M @ Dg @ M
    def forms(Mx):
        A0 = np.einsum('ni,ij,nj->n', PH, Mx[:3,:3], PH); Bv = 2*PH @ Mx[:3,3:]; C = Mx[3:,3:]
        return A0, Bv, C
    A1, B1, C1 = forms(M); A2, B2, C2 = forms(N2)
    def ev(A, Bv, C, th):
        c, s = np.cos(th), np.sin(th)
        return A + Bv[...,0]*c + Bv[...,1]*s + C[0,0]*c*c + 2*C[0,1]*c*s + C[1,1]*s*s
    def dev(Bv, C, th):
        c, s = np.cos(th), np.sin(th)
        return -Bv[...,0]*s + Bv[...,1]*c + 2*(C[1,1]-C[0,0])*c*s + 2*C[0,1]*(c*c - s*s)
    q = ev(A1[:,None], B1[:,None,:], C1, TH[None,:])
    sc = np.sign(q) != np.sign(np.roll(q, -1, axis=1))
    ii, jj = np.nonzero(sc)
    th0 = TH[jj]; th1 = th0 + 2*np.pi/NT; q0 = q[ii, jj]; q1 = q[ii, (jj+1) % NT]
    th = th0 - q0*(th1-th0)/(q1-q0)
    for _ in range(4):                                    # Newton refinement
        th = th - ev(A1[ii], B1[ii], C1, th)/dev(B1[ii], C1, th)
    q2 = ev(A2[ii], B2[ii], C2, th); d1 = np.abs(dev(B1[ii], C1, th))
    w = np.where(q2 > 0, 1/np.sqrt(np.abs(q2))/d1, 0.0)
    return (2/np.pi) * w.sum()/(2*np.pi)/len(PH)
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); vals = []
    for it in range(int(sys.argv[2])):
        A = rng.normal(scale=np.sqrt(1/(2*np.pi)), size=(5,5)); Y = (A+A.T)/2; Y -= np.trace(S@Y)/5*S
        vals.append(D2hat(S@Y))
    v = np.array(vals); print(f"E_Gauss[D2hat] = {v.mean():.4f} +- {v.std()/np.sqrt(len(v)):.4f}   (exact 2^-1/2 = {2**-0.5:.4f})")
