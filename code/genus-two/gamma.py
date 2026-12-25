# Real points of Gamma_T = {x : B(x,x)=B(x,Tx)=B(x,T^2x)=0} for split regular T with eigen-norm pattern eps.
# x_i^2 = c * eps_i (t_i - s)/f'(t_i),  s in P^1;  sgn f'(t_i) = (-1)^(5-i) (i=1..5, sorted roots).
from itertools import combinations
for neg in combinations(range(5), 2):
    eps = [(-1 if i in neg else 1) for i in range(5)]
    real_over = []
    for j in range(6):   # s in I_j : t_j < s < t_{j+1}
        signs = [eps[i]*(1 if i >= j else -1)*(-1)**(4-i) for i in range(5)]   # i is 0-based, so 5-i -> 4-i
        if len(set(signs)) == 1: real_over.append(j)
    print(''.join('+' if e>0 else '-' for e in eps), " Gamma_T(R) lies over intervals I_j, j in", real_over)
