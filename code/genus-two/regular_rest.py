import numpy as np, subreg as sr, regular as rg
for name in ['-+++-', '++--+', '++-+-', '+++--', '+-++-']:
    eps = [int(c+'1') for c in name]
    t = np.array([-2.1,-0.9,0.3,1.0,1.7]); t -= t.mean()
    T = sr.make_T(t, eps, 0)
    n, tot, vals = rg.hat_mu_reg(T)
    print(name, "#solutions", n, "sum", round(tot,5), flush=True)
