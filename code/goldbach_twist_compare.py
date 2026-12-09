"""Compare Goldbach predictions for E[L(1,chi_p*)L(1,chi_q*)], p+q=N, with the
'untwisted' prediction obtained by (wrongly) treating q as p+N (no complex conjugation)."""
import numpy as np, sympy
from common import sieve, legendre_table

L = 1000
ells = [l for l in range(3, L + 1) if sympy.isprime(l)]
def kron2(d):
    return 1 if d % 8 in (1, 7) else -1
def local_factor(l, rule, e1, e2):
    sg = 1 if l % 4 == 1 else -1
    t = legendre_table(l)
    vals = []
    for r in range(l):
        r2 = rule(r) % l
        if r == 0 or r2 == 0:
            continue
        c1 = t[r] * (1 if e1 == 1 else sg); c2 = t[r2] * (1 if e2 == 1 else sg)
        vals.append(1 / (1 - c1 / l) / (1 - c2 / l))
    return np.mean(vals)
def predict(rule):
    tot = []
    for r8 in (1, 3, 5, 7):
        q8 = rule(r8) % 8
        e1 = 1 if r8 % 4 == 1 else -1; e2 = 1 if q8 % 4 == 1 else -1
        val = 1 / (1 - kron2(e1 * r8) / 2) / (1 - kron2(e2 * q8) / 2)
        for l in ells:
            val *= local_factor(l, rule, e1, e2)
        tot.append(val)
    return np.mean(tot)
lines = []
for N in (9999998, 9999996, 9999990, 9699690, 9999926):
    g = predict(lambda r, N=N: N - r)
    h = predict(lambda r, N=N: r + N)
    lines.append(f"N={N} = {sympy.factorint(N)}: Goldbach(twisted)={g:.4f}  untwisted(p,p+N)={h:.4f}")
print("\n".join(lines))
open("../data/goldbach_twist_compare.txt", "w").write("\n".join(lines) + "\n")
