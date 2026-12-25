# NOTE: density-level test; the sphere quadrature converges slowly (fold singularities), see the convergence study in the
# writeup (Remark rem:D1local). The decisive check is D1_gauss_invariance.py. pf_circle() is verified there against quadrature.
# Archimedean densities entering the Y^12 log Y coefficient D_1 (Remark rem:D1local), K_c = SO(3)xSO(2) (probability Haar):
#   D2 = int d(Q0) d(Q1),  Il = int d(Q0) d(Q1) log|Ql|,  IC = int d(Q0) d(Q1) log|QC|,  S = int d(Q0) d(Q1) sgn(QC),
#   P  = int d(Q0) Pf|Q1|^{-1}   (Pf with cutoff 1),
# Q0 = B(kE0,TkE0), Q1 = 2B(kE1,TkE0), Ql = 2B(kE2,TkE0), QC = B(kE1,TkE1).  In P-coordinates kE0=(p,n)/sqrt2,
# kE1=(p',Jn)/sqrt2, kE2=(p x p',0) with p in S^2, p' on the circle orthogonal to p, n in S^1.  Q1 is affine in (cos,sin)
# of the p'-angle: Q1 = A cos + B sin + C, so the p'-circle is done exactly:
#   delta(Q1): two roots, weight 1/sqrt(R^2-C^2);  Pf int_0^{2pi} dth/|Q1| = 4/sqrt(R^2-C^2) * log(2(R^2-C^2)/R)  (|C|<R),
#   and 2pi/sqrt(C^2-R^2) if |C|>R.   The n-circle (delta(Q0)) is done by root finding, the sphere by a Fibonacci grid.
# Test: D_1 is G(R)-invariant, so 2*Il + IC - P (+ s*S for odd characters) must be invariant under T -> gTg^{-1}.
import numpy as np, sys
from scipy.linalg import expm
S5 = np.fliplr(np.eye(5)); r2 = np.sqrt(.5); E = np.eye(5)
Pm = np.column_stack([r2*(E[0]+E[4]), r2*(E[1]+E[3]), E[2], r2*(E[0]-E[4]), r2*(E[1]-E[3])]); Dg = np.diag([1, 1, 1, -1, -1.])
def fib_sphere(n):
    i = np.arange(n) + 0.5; z = 1 - 2*i/n; ph = np.pi*(1 + 5**0.5)*i
    return np.column_stack([np.sqrt(1 - z*z)*np.cos(ph), np.sqrt(1 - z*z)*np.sin(ph), z])
def pf_circle(C, R):                      # Pf int_0^{2pi} dth / |C + R cos th|, cutoff 1 in the value of Q1
    out = np.empty_like(C); h = np.abs(C) < R
    out[h] = 4/np.sqrt(R[h]**2 - C[h]**2)*np.log(2*(R[h]**2 - C[h]**2)/R[h])
    out[~h] = 2*np.pi/np.sqrt(C[~h]**2 - R[~h]**2)
    return out
def _dens_chunk(T, PH, NT):
    M = Dg @ (Pm.T @ T @ Pm); M = (M + M.T)/2
    Mpp, Mpn, Mnp, Mnn = M[:3, :3], M[:3, 3:], M[3:, :3], M[3:, 3:]
    NP = len(PH); TH = np.linspace(0, 2*np.pi, NT, endpoint=False)
    A0 = 0.5*np.einsum('ni,ij,nj->n', PH, Mpp, PH); Bv = PH @ Mpn
    def q(i, th):
        c, s = np.cos(th), np.sin(th)
        return A0[i] + Bv[i, 0]*c + Bv[i, 1]*s + 0.5*(Mnn[0, 0]*c*c + 2*Mnn[0, 1]*c*s + Mnn[1, 1]*s*s)
    def dq(i, th):
        c, s = np.cos(th), np.sin(th)
        return -Bv[i, 0]*s + Bv[i, 1]*c + (Mnn[1, 1] - Mnn[0, 0])*c*s + Mnn[0, 1]*(c*c - s*s)
    I = np.arange(NP)[:, None]; Q = q(I, TH[None, :])
    ii, jj = np.nonzero(np.sign(Q) != np.sign(np.roll(Q, -1, axis=1)))
    th0 = TH[jj]; h = 2*np.pi/NT; q0, q1 = Q[ii, jj], Q[ii, (jj + 1) % NT]
    th = th0 - q0*h/(q1 - q0)
    for _ in range(5): th = th - q(ii, th)/dq(ii, th)
    w0 = 1/np.abs(dq(ii, th))                                # delta(Q0) on the n-circle
    p = PH[ii]; n = np.column_stack([np.cos(th), np.sin(th)]); Jn = np.column_stack([-n[:, 1], n[:, 0]])
    mp = p @ Mpp.T + n @ Mpn.T; mn = p @ Mnp.T + n @ Mnn.T
    e = np.where(np.abs(p[:, :1]) < 0.9, np.array([[1., 0, 0]]), np.array([[0., 1, 0]]))
    u = np.cross(p, e); u /= np.linalg.norm(u, axis=1)[:, None]; v = np.cross(p, u)
    A = np.einsum('ij,ij->i', u, mp); B = np.einsum('ij,ij->i', v, mp); C = np.einsum('ij,ij->i', Jn, mn); R = np.hypot(A, B)
    out = dict(D2=0., Il=0., IC=0., S=0., P=0., Pneg=0.)
    out['P'] = np.sum(w0*pf_circle(C, R)/(2*np.pi))
    nh = np.abs(C) >= R; out['Pneg'] = np.sum(w0[nh]/np.sqrt(C[nh]**2 - R[nh]**2))   # x with Q2<0: P-part only
    hs = np.abs(C) < R; w1 = 1/(2*np.pi)/np.sqrt(R[hs]**2 - C[hs]**2); phA = np.arctan2(B[hs], A[hs]); d = np.arccos(-C[hs]/R[hs])
    for sgn in (1, -1):
        tp = phA + sgn*d
        pp = np.cos(tp)[:, None]*u[hs] + np.sin(tp)[:, None]*v[hs]
        QC = 0.5*(np.einsum('ij,jk,ik->i', pp, Mpp, pp) + 2*np.einsum('ij,jk,ik->i', pp, Mpn, Jn[hs]) + np.einsum('ij,jk,ik->i', Jn[hs], Mnn, Jn[hs]))
        Ql = np.sqrt(2)*np.einsum('ij,ij->i', np.cross(p[hs], pp), mp[hs])
        out['D2'] += np.sum(w0[hs]*w1); out['Il'] += np.sum(w0[hs]*w1*np.log(np.abs(Ql)))
        out['IC'] += np.sum(w0[hs]*w1*np.log(np.abs(QC))); out['S'] += np.sum(w0[hs]*w1*np.sign(QC))
    return {k: val/(2*np.pi) for k, val in out.items()}            # sum over this chunk (divide by NP later)
def densities(T, NP=60000, NT=768, chunk=30000):
    PH = fib_sphere(NP); tot = dict(D2=0., Il=0., IC=0., S=0., P=0., Pneg=0.)
    for a in range(0, NP, chunk):
        r = _dens_chunk(T, PH[a:a+chunk], NT)
        for k in tot: tot[k] += r[k]
    return {k: v/NP for k, v in tot.items()}
op = lambda u, v: np.outer(u, S5 @ v)
def Kmat(i, j): return op(E[i], E[j]) - op(E[j], E[i])
if __name__ == "__main__":
    sys.path.insert(0, '.')
    import subreg as sr
    from subreg_complex import make_T as make_Tc
    t5 = np.array([-2.1, -0.9, 0.3, 1.0, 1.7]); t5 -= t5.mean()
    Ts = {"r5 +-+-+": sr.make_T(t5, [1, -1, 1, -1, 1], 0), "r5 ++-+-": sr.make_T(t5, [1, 1, -1, 1, -1], 0),
          "r3 +-+": make_Tc([-1.3, 0.2, 1.4], [1, -1, 1], [(0.1, 1.2, -0.2)], 0)}
    gs = {"torus(1.6,0.7)": np.diag([1.6, 0.7, 1, 1/0.7, 1/1.6]), "unip K01": expm(0.8*Kmat(0, 1)),
          "unip K02+K13": expm(0.6*Kmat(0, 2) - 0.5*Kmat(1, 3))}
    for name, T in Ts.items():
        base = densities(T); print(f"{name}: " + "  ".join(f"{k}={v:.5f}" for k, v in base.items()), flush=True)
        for gn, g in gs.items():
            d = densities(g @ T @ np.linalg.inv(g)); dl = {k: d[k] - base[k] for k in d}
            E_ = 2*dl['Il'] + dl['IC'] - dl['P']
            print(f"   g={gn:14s} dD2={dl['D2']:+.5f} dIl={dl['Il']:+.5f} dIC={dl['IC']:+.5f} dP={dl['P']:+.5f} dS={dl['S']:+.5f}"
                  f"   d(2Il+IC-P)={E_:+.5f}", flush=True)
