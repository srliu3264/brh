"""Experiment 1 for large X: parities of a_p(11a1) along (p, p+h) and Sato-Tate cross-moments
along twin primes, from cache/ap11a1_<X>.npy (a_p for all primes <= X, written by ap_curve.py).
Same statistics and predictions as exp1_parity_patterns.py, with standard errors; the Goldbach
part is replaced by Experiment 7 (exp7_goldbach.c), which tests the same law near N = 8*10^9."""
import time
import numpy as np
from fractions import Fraction as F
from common import sieve, leg

P_EVEN = {1: F(1, 3), -1: F(1)}


def pred_pair(h):
    vals = []
    for r in range(11):
        r2 = (r + h) % 11
        if r == 0 or r2 == 0:
            continue
        vals.append(P_EVEN[leg(r, 11)] * P_EVEN[leg(r2, 11)])
    return sum(vals) / len(vals)


def run(X):
    t0 = time.time()
    A = np.load(f"../cache/ap11a1_{X:.0e}.npy".replace("+", "")).astype(np.int64)
    isp = sieve(X + 64)
    P = np.nonzero(isp[:X + 1])[0].astype(np.int64)
    assert len(P) == len(A), (len(P), len(A))
    keep = P > 11
    P, A = P[keep], A[keep]
    even = (A % 2 == 0)
    lines = [f"# exp1 (large X) X={X}: {len(P)} primes 11 < p <= X, a_p from cache, setup {time.time() - t0:.1f}s"]
    n1 = len(P); m1 = even.mean()
    lines.append(f"{'all p>11: P(a_p even)':40s} empirical={m1:.5f} predicted={2/3:.5f} (2/3) SE={np.sqrt(m1*(1-m1)/n1):.5f} "
                 f"z={(m1 - 2/3)/np.sqrt((2/9)/n1):+.2f} n={n1}")
    for h in [2, 4, 6, 22, 44]:
        sel = (P + h <= X)
        q = P[sel] + h
        ok = isp[q]
        i = np.nonzero(sel)[0][ok]
        j = np.searchsorted(P, q[ok])
        both = np.mean(even[i] & even[j])
        pr = pred_pair(h)
        se = np.sqrt(float(pr) * (1 - float(pr)) / len(i))
        lines.append(f"{f'pairs (p,p+{h}): P(both even)':40s} empirical={both:.5f} predicted={float(pr):.5f} ({pr}) "
                     f"SE={se:.5f} z={(both - float(pr)) / se:+.2f} independence=0.44444 n={len(i)}")
    # Sato-Tate cross-moments along twin primes
    sel = (P + 2 <= X)
    q = P[sel] + 2
    ok = isp[q]
    i = np.nonzero(sel)[0][ok]
    j = np.searchsorted(P, q[ok])
    x1 = A[i] / (2 * np.sqrt(P[i])); x2 = A[j] / (2 * np.sqrt(P[j]))
    U1a, U1b = 2 * x1, 2 * x2
    U2a, U2b = 4 * x1 ** 2 - 1, 4 * x2 ** 2 - 1
    n = len(i)
    for name, v in (("U1U1", U1a * U1b), ("U2", U2a), ("U2U2", U2a * U2b),
                    ("U1U1_given_bothodd", (U1a * U1b)[(A[i] % 2 == 1) & (A[j] % 2 == 1)])):
        lines.append(f"Sato-Tate along twins: E[{name}] = {v.mean():+.5f}  SE {v.std() / np.sqrt(len(v)):.5f}  "
                     f"z {v.mean() / (v.std() / np.sqrt(len(v))):+.2f}  n={len(v)}")
    lines.append(f"# total {time.time() - t0:.1f}s")
    print("\n".join(lines))
    open(f"../data/exp1_parity_X{X}.txt", "w").write("\n".join(lines) + "\n")
