# G(R)-invariance of D_1 tested with Gaussian test functions (smooth K-integrals, spectral quadrature on SO(3)xSO(2)).
# For f_g(X) = exp(-pi |g X g^-1|_F^2) and k in K_c, let G_L(k) be the Gram matrix of {op(kE0,kE0), sy(kE0,kE1)} (= kL) and
#   sig_l = Schur complement of e_l = sy(kE0,kE2) over kL,  sig_C = same for e_C = op(kE1,kE1),  tau = det G_L / (G_L)_aa.
# Then (Remark rem:D1local, Gaussian form):  F_L,inf = E_K[det^-1/2],  and the non-invariant archimedean parts of
#   Z311, Z^0(Psi), Z^(1)(Phi1) are  -L_l, -L_C, -(1/2) L_t   with  L_x = E_K[det^-1/2 log sig_x],  L_t = E_K[det^-1/2 log tau].
# D_1 contains them as (F_fin/16) * (2 L_l + L_C - 2 L_t).  Prediction (Prop. D1inv): F and 2L_l + L_C - 2L_t are invariant,
# the individual L's are not, and the invariant combinations of (L_l, L_C, L_t) are exactly the multiples of (2, 1, -2).
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
S5 = np.fliplr(np.eye(5)); r2 = np.sqrt(.5); E = np.eye(5)
Pm = np.column_stack([r2*(E[0]+E[4]), r2*(E[1]+E[3]), E[2], r2*(E[0]-E[4]), r2*(E[1]-E[3])])
def opb(u, v):  return np.einsum('ni,nj->nij', u, v @ S5.T)          # batched op(u,v) = u (S5 v)^T
def syb(u, v):  return opb(u, v) + opb(v, u)
def Kmat(i, j): return np.outer(E[i], S5 @ E[j]) - np.outer(E[j], S5 @ E[i])
def so3_grid(na, nb):
    a = 2*np.pi*np.arange(na)/na; u, wu = np.polynomial.legendre.leggauss(nb)
    A, U, C = np.meshgrid(a, u, a, indexing='ij'); W = np.broadcast_to(wu[None, :, None], A.shape)/(2*na*na)
    A, U, C, W = A.ravel(), U.ravel(), C.ravel(), W.ravel(); sb = np.sqrt(1 - U*U)
    def rz(t):
        z = np.zeros((len(t), 3, 3)); z[:, 0, 0] = z[:, 1, 1] = np.cos(t); z[:, 0, 1] = -np.sin(t); z[:, 1, 0] = np.sin(t); z[:, 2, 2] = 1; return z
    ry = np.zeros((len(U), 3, 3)); ry[:, 0, 0] = ry[:, 2, 2] = U; ry[:, 0, 2] = sb; ry[:, 2, 0] = -sb; ry[:, 1, 1] = 1
    return rz(A) @ ry @ rz(C), W                                           # weights sum to 1 (probability Haar)
def stats(g, na=20, nb=14, nphi=20):
    R, WR = so3_grid(na, nb); gi = np.linalg.inv(g); acc = np.zeros(4)
    for phi in 2*np.pi*np.arange(nphi)/nphi:
        Sm = np.array([[np.cos(phi), -np.sin(phi)], [np.sin(phi), np.cos(phi)]])
        kP = np.zeros((len(R), 5, 5)); kP[:, :3, :3] = R; kP[:, 3:, 3:] = Sm
        kE = Pm @ kP @ Pm.T                                                # k in E-coordinates
        e0, e1, e2 = kE[:, :, 0], kE[:, :, 1], kE[:, :, 2]
        X = [opb(e0, e0), syb(e0, e1), syb(e0, e2), opb(e1, e1)]           # Xa, Xb, e_l, e_C
        CX = [g @ x @ gi for x in X]
        ip = lambda i, j: np.einsum('nij,nij->n', CX[i], CX[j])
        Gaa, Gab, Gbb = ip(0, 0), ip(0, 1), ip(1, 1); det = Gaa*Gbb - Gab**2; w = 1/np.sqrt(det)
        def schur(i):
            va, vb = ip(i, 0), ip(i, 1)
            return ip(i, i) - (Gbb*va*va - 2*Gab*va*vb + Gaa*vb*vb)/det
        acc += np.array([np.sum(WR*w), np.sum(WR*w*np.log(schur(2))), np.sum(WR*w*np.log(schur(3))),
                         np.sum(WR*w*np.log(det/Gaa))])/nphi
    return dict(zip(['F', 'Ll', 'LC', 'Lt'], acc))
if __name__ == "__main__":
    # (0) Pf closed form used in D1_invariance.py: Pf_1 int rho(x)/|x| dx, rho(x)=2/sqrt(R^2-(x-C)^2), vs careful quadrature
    import D1_invariance as D1
    for C, R in [(0.3, 1.1), (-0.7, 0.9), (0.05, 2.5), (1.5, 3.0)]:
        rho = lambda x: 2/np.sqrt(R*R - (x - C)**2) if abs(x - C) < R else 0.; r0 = rho(0.)
        inner = sum(quad(lambda x: (rho(x) - r0)/abs(x), lo, hi, limit=400, points=[c for c in (C-R, C+R) if lo < c < hi])[0]
                    for lo, hi in [(-1, 0), (0, 1)])
        outer = sum(quad(lambda x: rho(x)/abs(x), lo, hi, limit=400)[0] for lo, hi in [(max(1, C-R), C+R), (C-R, min(-1, C+R))] if hi > lo)
        print(f"Pf check C={C:+.2f} R={R:.2f}: closed {D1.pf_circle(np.array([C]), np.array([R]))[0]:+.6f}   quadrature {inner + outer:+.6f}")
    gs = {"torus(1.6,0.7)": np.diag([1.6, 0.7, 1, 1/0.7, 1/1.6]), "unip K01": expm(0.8*Kmat(0, 1)),
          "unip K02-K13": expm(0.6*Kmat(0, 2) - 0.5*Kmat(1, 3)), "mixed": expm(0.5*Kmat(0, 3) + 0.4*Kmat(1, 2)) @ np.diag([1.3, 1.1, 1, 1/1.1, 1/1.3])}
    for res in [(16, 12, 16), (24, 18, 24)]:
        base = stats(np.eye(5), *res); print(f"grid {res}: base " + "  ".join(f"{k}={v:.8f}" for k, v in base.items()))
        rows = []
        for name, g in gs.items():
            s = stats(g, *res); d = {k: s[k] - base[k] for k in s}; rows.append([d['Ll'], d['LC'], d['Lt']])
            print(f"   {name:15s} dF={d['F']:+.2e}  dLl={d['Ll']:+.6f}  dLC={d['LC']:+.6f}  dLt={d['Lt']:+.6f}"
                  f"   d(2Ll+LC-2Lt)={2*d['Ll'] + d['LC'] - 2*d['Lt']:+.2e}")
        U, sv, Vt = np.linalg.svd(np.array(rows)); v = Vt[-1]/Vt[-1][0]*2
        print(f"   singular values {sv}; null vector (normalized to 2 in L_l): {v}")
