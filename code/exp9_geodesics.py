"""Experiment 9: closed geodesics of the modular surface along prime patterns of discriminants.

For a prime d = p = 1 mod 4, the primitive closed geodesics of the modular surface attached to
indefinite forms of discriminant p have total length proportional to sqrt(p) L(1, chi_p)
(class number formula; Sarnak 1982). For pairs (p, p+h) with h = 0 mod 4 and p = 1 mod 4, both
discriminants are real, and the conjecture (pattern moments at s = 1, with the Hardy-Littlewood
measure restricted to p = 1 mod 4) predicts the coupling
    E[L(1,chi_p) L(1,chi_{p+h})] / (E[L(1,chi_p)] E[L(1,chi_{p+h})]).
As in exp3, L(1, .) is replaced by the Euler product truncated at ell <= L, whose law along the
pattern is exactly computable from the Hardy-Littlewood measure.
Usage: python3 exp9_geodesics.py [X] [L]
"""
import sys, time
import numpy as np
from common import sieve, legendre_table

X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
L = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
t0 = time.time()
isp = sieve(X + 64)
ells = [l for l in range(3, L + 1) if isp[l]]
P = np.nonzero(isp[:X + 1])[0].astype(np.int64)
P = P[(P > L) & (P % 4 == 1)]
logL = -np.log(1 - np.where(P % 8 == 1, 1.0, -1.0) / 2.0)        # (p/2) Kronecker for p = 1 mod 4
for l in ells:
    t = legendre_table(l)
    logL += -np.log(1 - t[P % l] / l)                             # chi_p(l) = (l/p) = (p/l), p = 1 mod 4
Lval = np.exp(logL)
del logL

def kron2(r8):
    return 1 if r8 % 8 in (1, 7) else -1

def predict(h, order):
    vals = []
    for r8 in (1, 5):                                           # p = 1 mod 4
        q8 = (r8 + h) % 8
        a1, a2 = 1 / (1 - kron2(r8) / 2), 1 / (1 - kron2(q8) / 2)
        v = a1 * a2 if order == 2 else (a1 if order == 1 else a2)
        for l in ells:
            t = legendre_table(l)
            acc = []
            for r in range(1, l):
                r2 = (r + h) % l
                if r2 == 0:
                    continue
                f1, f2 = 1 / (1 - t[r] / l), 1 / (1 - t[r2] / l)
                acc.append(f1 * f2 if order == 2 else (f1 if order == 1 else f2))
            v *= np.mean(acc)
        vals.append(v)
    return np.mean(vals)

lines = [f"# exp9_geodesics X={X} L={L}: primes p = 1 mod 4 in (L, X]"]
for h in (4, 8, 12, 24):
    sel = P[(P + h <= X)]
    sel = sel[isp[sel + h]]
    ia = np.searchsorted(P, sel)
    ib = np.searchsorted(P, sel + h)
    a, b = Lval[ia], Lval[ib]
    emp = np.mean(a * b) / (a.mean() * b.mean())
    pr = predict(h, 2) / (predict(h, 1) * predict(h, 3))
    # standard error of the ratio by the delta method on (a*b, a, b)
    n = len(sel); m2, m1, m3 = np.mean(a * b), a.mean(), b.mean()
    g = np.vstack([a * b / m2, -a / m1, -b / m3]); se = emp * np.sqrt(np.var(g.sum(0)) / n)
    # block jackknife over 200 consecutive blocks of pairs (accounts for local dependence)
    nb = 200; edges = np.linspace(0, n, nb + 1).astype(int)
    sab = np.add.reduceat(a * b, edges[:-1]); sa = np.add.reduceat(a, edges[:-1]); sb = np.add.reduceat(b, edges[:-1])
    cnt = np.diff(edges)
    Tab, Ta, Tb, N = sab.sum(), sa.sum(), sb.sum(), cnt.sum()
    jk = ((Tab - sab) / (N - cnt)) / (((Ta - sa) / (N - cnt)) * ((Tb - sb) / (N - cnt)))
    sej = np.sqrt((nb - 1) / nb * np.sum((jk - jk.mean()) ** 2))
    lines.append(f"(p, p+{h:2d}), p = 1 mod 4: pairs {n:7d}  coupling emp {emp:.4f} +- {se:.4f} (jackknife {sej:.4f})  pred {pr:.4f}  "
                 f"(z = {(emp - pr) / se:+.2f}, jackknife z = {(emp - pr) / sej:+.2f}; independence = 1)")
lines.append(f"# {time.time() - t0:.1f}s")
print("\n".join(lines))
open(f"../data/exp9_geodesics_X{X}_L{L}.txt", "w").write("\n".join(lines) + "\n")
