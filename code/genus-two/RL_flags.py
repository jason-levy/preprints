# 2-adic K-average for the log^2 functional (Lebesgue on kL, L=<op(E0,E0), sy(E0,E1)>) over isotropic flags (a0,a1) of L_ch.
# vol(kL cap V(Z_2)^dual) = 2^{v}, v = min val of 2x2 minors of {(a0'Y a0, 2 a1'Y a0) : Y in Z-basis of V(Z_2)} (dual lattice volume).
# Prediction from (B, delta_B^{-1})-equivariance: E[vol]/vol(L cap V^dual) = 1/5, with vol(L cap V^dual) = 2.
import numpy as np, itertools
rng = np.random.default_rng(1); M = 16
def iso(y): return (y[:,0]*y[:,4] + y[:,1]*y[:,3] + y[:,2]**2) % M == 0
def bq(y, z): return (y[:,0]*z[:,4] + y[:,4]*z[:,0] + y[:,1]*z[:,3] + y[:,3]*z[:,1] + 2*y[:,2]*z[:,2]) % M == 0
def v2(x):
    x = np.abs(x).astype(np.int64); out = np.full(x.shape, 99)
    nz = x != 0; xx = x[nz]; out[nz] = np.log2(xx & -xx).astype(int); return out
def images(A0, A1):            # scaled by 4: rows (u_j, w_j) for the 14 basis elements Y'
    U, W = [], []
    for i in (0,1,3,4): U.append(A0[:,i]*A0[:,i]); W.append(2*A1[:,i]*A0[:,i])
    for i, j in itertools.combinations(range(5), 2):
        if (i, j) in ((0,4),(1,3)): continue
        U.append(2*A0[:,i]*A0[:,j]); W.append(2*(A1[:,i]*A0[:,j] + A1[:,j]*A0[:,i]))
    for i, j in ((0,4),(1,3)):
        U.append(2*A0[:,i]*A0[:,j] - 2*A0[:,2]**2); W.append(2*(A1[:,i]*A0[:,j] + A1[:,j]*A0[:,i]) - 4*A1[:,2]*A0[:,2])
    return np.stack(U, 1), np.stack(W, 1)
tot, cnt = 0.0, 0; hist = {}
for batch in range(12):
    y0 = rng.integers(0, M, (3_000_000, 5)); y1 = rng.integers(0, M, (3_000_000, 5))
    ok = iso(y0) & iso(y1) & bq(y0, y1)
    y0, y1 = y0[ok], y1[ok]
    m2 = np.stack([y0 % 2, y1 % 2], 1)                      # rank 2 mod 2 (saturated plane, primitive vectors)
    r2 = np.array([np.linalg.matrix_rank(x) for x in m2]) == 2
    y0, y1 = y0[r2], y1[r2]
    A0 = np.column_stack([2*y0[:,0], 2*y0[:,1], 2*y0[:,2], y0[:,3], y0[:,4]]); A1 = np.column_stack([2*y1[:,0], 2*y1[:,1], 2*y1[:,2], y1[:,3], y1[:,4]])
    U, W = images(A0, A1)
    vmin = np.full(len(U), 99)
    for i, j in itertools.combinations(range(14), 2): vmin = np.minimum(vmin, v2(U[:,i]*W[:,j] - U[:,j]*W[:,i]))
    v = vmin - 4
    for k in np.unique(v): hist[int(k)] = hist.get(int(k), 0) + int((v == k).sum())
    tot += float(np.sum(2.0**v)); cnt += len(v)
print("flags sampled:", cnt, " histogram of v:", dict(sorted(hist.items())))
print(f"R_L = E[2^v]/2 = {tot/cnt/2:.4f}   (prediction 1/5 = 0.2; identity flag gives v=1)")
