# Exponents of the boundary terms in the noninvariance formula (Paper I, Thm 3.8).
# For a standard parabolic P = MN of SO(2g+1) and a representation with weights Wts, the
# boundary term along P grows like exp((lambda_P - 2 rho_P)(T)), where lambda_P is the sum of
# the weights of V_P(>0) and 2 rho_P the sum of the roots in N_P (both restricted to a_P).
# Invariance of the constant terms holds when this exponent is nonzero for every proper P.
# Checks: genus g = 1, 2, 3 for V = traceless self-adjoint operators (Bhargava-Gross), and,
# as a control, the adjoint representation, where lambda_P = 2 rho_P (Arthur's noninvariance).
from fractions import Fraction as Fr
from itertools import combinations

def roots(g):
    R = []
    for i in range(g):
        for j in range(i + 1, g):
            for s in (1, -1):
                for t in (1, -1):
                    v = [0] * g; v[i] = s; v[j] = t; R.append(tuple(v))
        for s in (1, -1):
            v = [0] * g; v[i] = s; R.append(tuple(v))
    return R

def weights_V(g):
    # W has weights +-e_i and 0; V = Sym^2 W minus one trivial summand.
    W = [tuple(s if k == i else 0 for k in range(g)) for i in range(g) for s in (1, -1)] + [tuple([0] * g)]
    S = [tuple(a + b for a, b in zip(W[i], W[j])) for i in range(len(W)) for j in range(i, len(W))]
    S.remove(tuple([0] * g))
    return S

def simple(g):
    A = []
    for i in range(g - 1):
        v = [0] * g; v[i] = 1; v[i + 1] = -1; A.append(tuple(v))
    v = [0] * g; v[g - 1] = 1; A.append(tuple(v))
    return A

def fund_coweights(g):
    # H_k with alpha_i(H_k) = delta_ik: H_k = e_1 + ... + e_k (in coordinates h_1..h_g).
    return [tuple(1 if j <= k else 0 for j in range(g)) for k in range(g)]

def ev(mu, H):
    return sum(Fr(a) * Fr(b) for a, b in zip(mu, H))

def check(g, Wts, label):
    A = simple(g); Hs = fund_coweights(g); R = roots(g)
    allok = True
    for r in range(g):                       # S = simple roots NOT in the Levi (nonempty: P proper)
        for S in combinations(range(g), r + 1):
            basis = [Hs[k] for k in S]           # a_P is spanned by the H_k, k in S
            Hgen = [sum(Fr(c) * Fr(b[i]) for c, b in zip([1, 3, 7, 17, 41][:len(basis)], basis)) for i in range(g)]
            lam = [sum(Fr(mu[i]) for mu in Wts if ev(mu, Hgen) > 0) for i in range(g)]
            two_rho = [sum(Fr(be[i]) for be in R if ev(be, Hgen) > 0) for i in range(g)]
            exps = [ev([l - t for l, t in zip(lam, two_rho)], H) for H in basis]
            nz = any(e != 0 for e in exps)
            allok &= nz if label == 'V' else (not nz)
            print(f"  g={g} {label}: parabolic with a_P spanned by H_{[k+1 for k in S]}: (lambda_P - 2rho_P)(H_k) = {[str(e) for e in exps]}")
    return allok

ok = True
for g in (1, 2, 3):
    ok &= check(g, weights_V(g), 'V')
    ok &= check(g, roots(g) + [tuple([0] * g)] * g, 'adjoint')
print("all V-exponents nonzero and all adjoint exponents zero:", ok)
