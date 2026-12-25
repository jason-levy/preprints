# Non-identity Bruhat cells of F^G = Lambda^T 1 on B(Q)\G(A): for P in {B,Q1,Q2} and w not in W_P,
# check that some coordinate REQUIRED NONZERO in U_O has w-weight -> -infinity uniformly on the
# region {tau-hat_P(H_P - T) = 1, H^P arbitrary}  (so the cell is O(e^{-c||T||}) with no Levi truncation).
import itertools, numpy as np
W = []   # signed permutations of (e1,e2) acting on weights written in (e1,e2)-coordinates
for perm in [(0,1),(1,0)]:
    for s in itertools.product([1,-1],[1,-1]):
        M = np.zeros((2,2));  M[perm[0],0]=s[0]; M[perm[1],1]=s[1]; W.append(M)
P = {'B':  dict(aP=[np.array([1.,0]),np.array([1.,1])], aLevi=[], WP=[np.eye(2)]),
     'Q1': dict(aP=[np.array([1.,0])], aLevi=[np.array([0.,1])], WP=[np.eye(2), np.diag([1.,-1])]),
     'Q2': dict(aP=[np.array([1.,1])], aLevi=[np.array([1.,-1])], WP=[np.eye(2), np.array([[0.,1],[1,0]])])}
req = {'subregular': [np.array([1.,-1]), np.array([0.,2])], 'regular': [np.array([1.,-1]), np.array([0.,1])]}
def in_coset(w, WP): return any(np.allclose(w, u) for u in WP)  # identity coset W_P*1
for O, C in req.items():
    print("ORBIT", O)
    for pname, d in P.items():
        bad = []
        for w in W:
            if in_coset(w, d['WP']): continue
            lam = [w @ c for c in C]                        # w-weights of required coordinates (as vectors in (e1,e2) coords)
            # region: H = sum_i t_i aP_i (t_i >= large) + sum_j y_j aLevi_j (y_j in R).  Uniform decay <=> exists convex combo?
            # Simple sufficient test: for every y on a grid, min_c lam_c(H) <= -kappa*min(t) for t large.
            ok = True
            for y in np.linspace(-50,50,201):
                for t in [10.,100.]:
                    H = sum(t*a for a in d['aP']) + sum(y*l for l in d['aLevi'])
                    if min(l @ H for l in lam) > -0.05*t: ok = False
            if not ok: bad.append(np.round(w).astype(int).tolist())
        print(f"   P={pname}: non-identity cells WITHOUT uniform decay: {bad if bad else 'none'}")
