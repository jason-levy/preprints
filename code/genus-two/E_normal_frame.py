# Per-p test of the intrinsic weight in the Euclidean-NORMAL frame for T with complex eigenvalues (Prop. Eintr, complex types).
# Basis: + block = (real eigvecs with eps=+, e_j), - block = (real eps=-, f_j); on each complex plane T = aI + beta J, B = diag(1,-1).
# Moment map: x_i^2 = kappa |p(t_i)/f'(t_i)| (real roots), 2 z_j^2 = kappa p(l_j)/f'(l_j) (l_j = a_j + i beta_j), x = .. + 2Re z e_j - 2Im z f_j,
# kappa = 1/sum_{all roots} |p/f'|.  Compare <Lam_K/2>_lines with log|s1-s2| - 2 log 2.
import numpy as np, itertools
def frame_weight(treal, eps, pairs, s1, s2):
    lam = list(treal) + [a + 1j*b for a, b in pairs] + [a - 1j*b for a, b in pairs]
    pt = lambda z: (z - s1)*(z - s2)
    fp = lambda z: np.prod([z - l for l in lam if abs(l - z) > 1e-12])
    kap = 1/sum(abs(pt(l)/fp(l)) for l in lam)
    Pr = [i for i, e in enumerate(eps) if e > 0]; Nr = [i for i, e in enumerate(eps) if e < 0]
    nP = len(Pr) + len(pairs); assert nP == 3 and len(Nr) + len(pairs) == 2
    # M = B * T in the basis (+ block, - block)
    M = np.zeros((5, 5)); diagP = [treal[i] for i in Pr] + [a for a, b in pairs]; diagN = [-treal[i] for i in Nr] + [-a for a, b in pairs]
    for k, v in enumerate(diagP): M[k, k] = v
    for k, v in enumerate(diagN): M[3 + k, 3 + k] = v
    for j, (a, b) in enumerate(pairs):
        e, f = len(Pr) + j, 3 + len(Nr) + j; M[e, f] = M[f, e] = b
    Mpp, Mpn, Mnp, Mnn = M[:3, :3], M[:3, 3:], M[3:, :3], M[3:, 3:]
    vals = []
    for sg in itertools.product((1, -1), repeat=len(treal) + len(pairs)):
        if sg[0] < 0: continue
        xr = [sg[i]*np.sqrt(kap*abs(pt(treal[i])/fp(treal[i]))) for i in range(len(treal))]
        zs = [sg[len(treal) + j]*np.sqrt(kap*pt(a + 1j*b)/(2*fp(a + 1j*b)) + 0j) for j, (a, b) in enumerate(pairs)]
        xp = np.array([xr[i] for i in Pr] + [2*z.real for z in zs]); xn = np.array([xr[i] for i in Nr] + [-2*z.imag for z in zs])
        p, n = np.sqrt(2)*xp, np.sqrt(2)*xn
        Q0 = 0.5*(p @ Mpp @ p + 2*p @ Mpn @ n + n @ Mnn @ n)
        mp = Mpp @ p + Mpn @ n; mn = Mnp @ p + Mnn @ n; Jn = np.array([-n[1], n[0]])
        e0 = np.array([1., 0, 0]) if abs(p[0]) < 0.9 else np.array([0., 1, 0])
        u = np.cross(p, e0); u /= np.linalg.norm(u); v = np.cross(p, u)
        A, B, C = u @ mp, v @ mp, Jn @ mn; R = np.hypot(A, B)
        if R <= abs(C): return None
        d = np.arccos(-C/R); ph = np.arctan2(B, A); QC = []
        for s in (1, -1):
            th = ph + s*d; pp = np.cos(th)*u + np.sin(th)*v
            QC.append(0.5*(pp @ Mpp @ pp + 2*pp @ Mpn @ Jn + Jn @ Mnn @ Jn))
        Q2 = (R**2 - C**2)/2
        vals.append((-2*np.log(2) - np.log(Q2) + 0.5*np.log(abs(QC[0]*QC[1])) + 2*np.log(R), Q0, Q2/kap - 1, abs(p @ p - 1) + abs(n @ n - 1)))
    v = np.array(vals)
    return v[:, 0].mean(), v[:, 0].std(), np.abs(v[:, 1]).max(), np.abs(v[:, 2]).max(), v[:, 3].max(), np.log(abs(s1 - s2)) - 2*np.log(2)
tr = [-1.3, 0.2, 1.4]
for eps, pairs, nodes in (([-1, 1, 1], [(0.1, 1.2)], [(-1.0, -0.4), (0.5, 3.0), (-2.5, 0.9)]),
                         ([1, -1, 1], [(0.1, 1.2)], [(0.6, 1.0), (-0.5 + 0.7j, -0.5 - 0.7j), (2.0 + 0.4j, 2.0 - 0.4j)]),
                         ([1], [(0.1, 1.1), (-0.6, 1.3)], [(0.9 + 0.5j, 0.9 - 0.5j), (-1.5, -0.2), (0.0 + 2.0j, 0.0 - 2.0j)])):
    trr = tr if len(eps) == 3 else [0.4]
    for s1, s2 in nodes:
        out = frame_weight(trr, eps, pairs, s1, s2)
        if out is None: print(f"eps={eps} s=({s1},{s2}): not in P(T) / no roots"); continue
        m, sd, q0, k2, nrm, intr = out
        print(f"eps={eps} pairs={len(pairs)} s=({s1},{s2}): <Lam_K/2> = {m:+.10f} (spread over lines {sd:.1e})   "
              f"log|s1-s2|-2log2 = {intr:+.10f}   [Q0 {q0:.0e}, Q2/kappa-1 {k2:.0e}, norms {nrm:.0e}]")
