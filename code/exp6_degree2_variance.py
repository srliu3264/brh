"""Experiment 6: variance of prime sums of a degree-two L-function in short intervals.

For E = 11a1, 37a1 let Lambda_E(p^k) = (alpha_p^k + beta_p^k) log p (normalized Satake
parameters).  V(h) = sum_{0<=y<=X-h} |S(y+h)-S(y)|^2 with S the partial sums.
Strong AHH + non-abelian invisibility (Prop. 3.12) predict the purely diagonal value
V(h)/(hX) - log X -> -1 for h <= X^{1/2-eps}; Bui-Keating-Smith predict a transition at
h = X^{1-1/d} = X^{1/2}, after which the variance drops below the diagonal.
"""
import sys, math
import numpy as np
import cypari2
from common import sieve
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
isp = sieve(X)
lines = [f"X={X}, sqrt(X)={math.isqrt(X)}"]
for label, coeffs, N in [("11a1", "[0,-1,1,-10,-20]", 11), ("37a1", "[0,0,1,-1,0]", 37)]:
    E = pari(f"ellinit({coeffs})")
    an = np.array([int(v) for v in pari.ellan(E, X)], dtype=np.float64)  # an[k] = a_{k+1}
    a = np.zeros(X + 1); a[1:] = an
    L = np.zeros(X + 1)
    P = np.nonzero(isp)[0]
    lam = a[P] / np.sqrt(P)
    L[P] = lam * np.log(P)
    Q = P[P * P <= X]
    good = Q[Q != N]
    L[good * good] = (a[good] ** 2 / good - 2) * np.log(good)
    S = np.concatenate([[0.0], np.cumsum(L[1:])])
    diag = np.sum(L ** 2)
    row = [f"{label}: diag/(X log X)={diag/(X*math.log(X)):.4f}, diag/X - log X = {diag/X - math.log(X):+.3f}"]
    for h in [10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000]:
        d = S[h:] - S[:-h]
        V = float(np.dot(d, d))
        row.append(f"   h={h:6d}  V/(hX) - log X = {V/(h*X) - math.log(X):+.3f}")
    lines += row
print("\n".join(lines))
open(f"../data/exp6_degree2_variance_X{X}.txt", "w").write("\n".join(lines) + "\n")
