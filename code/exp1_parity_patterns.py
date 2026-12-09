"""Experiment 1: entangled Frobenius statistics of E = 11a1 along prime patterns.

E: y^2 + y = x^3 - x^2 - 10x - 20 (Cremona 11a1).  Q(E[2]) is an S_3-field whose
quadratic subfield is Q(sqrt(-11)).  a_p is even iff Frob_p has a fixed point on
E[2] minus 0, i.e. iff Frob_p is the identity or a transposition.  The sign of Frob_p
(in S_3) is the Legendre symbol (p/11).  The Adelic Haar Hypothesis (AHH) predicts:
  P(a_p even | (p/11)=+1) = 1/3,  P(a_p even | (p/11)=-1) = 1,
with the law of (p mod 11) along a pattern given by the Hardy-Littlewood measure.
"""
import sys, time
import numpy as np
from fractions import Fraction as F
from common import sieve, leg, fft_conv
if not (len(sys.argv) > 1 and int(float(sys.argv[1])) > 2 * 10**7):
    import cypari2

X = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7
t0 = time.time()
if X > 2 * 10**7:
    # large X: a_p for primes only, from cache/ap11a1_<X>.npy (written by ap_curve.py); no Goldbach part
    import large_x_exp1
    large_x_exp1.run(X)
    sys.exit(0)
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
isp = sieve(X + 30)
E = pari('ellinit([0,-1,1,-10,-20])')
an = np.array([int(v) for v in pari.ellan(E, X + 30)], dtype=np.int64)  # an[k] = a_{k+1}
ap = np.zeros(X + 31, dtype=np.int64)
ap[1:] = an
good = isp.copy(); good[:13] = False          # primes p > 11 (excludes 2 and 11)
even = good & (ap % 2 == 0)
print(f"# X={X}, setup {time.time()-t0:.1f}s, #primes>11 = {good.sum()}")

P_EVEN = {1: F(1, 3), -1: F(1)}   # AHH fibre probabilities

def pred_pair(rule):
    """Average of P(even|s1)P(even|s2) over r mod 11 allowed by the pattern."""
    vals = []
    for r in range(11):
        r2 = rule(r) % 11
        if r == 0 or r2 == 0:
            continue
        vals.append(P_EVEN[leg(r, 11)] * P_EVEN[leg(r2, 11)])
    return sum(vals) / len(vals)

out = []
# single primes
p_all = good.sum(); p_ev = even.sum()
out.append(("all p>11: P(a_p even)", p_ev / p_all, F(2, 3)))
# HL pairs (p, p+h)
for h in [2, 4, 6, 22, 44]:
    idx = np.nonzero(good[: X + 1 - h] & good[h: X + 1])[0]
    both = np.sum(even[idx] & even[idx + h])
    out.append((f"pairs (p,p+{h}): P(both even)", both / len(idx),
                pred_pair(lambda r, h=h: r + h)))
# Sato-Tate cross moment along twins
idx = np.nonzero(good[: X - 1] & good[2: X + 1])[0]
x1 = ap[idx] / (2 * np.sqrt(idx)); x2 = ap[idx + 2] / (2 * np.sqrt(idx + 2))
U1a, U1b = 2 * x1, 2 * x2
U2a, U2b = 4 * x1**2 - 1, 4 * x2**2 - 1
st = dict(n=len(idx), U1U1=np.mean(U1a * U1b), U2=np.mean(U2a), U2U2=np.mean(U2a * U2b),
          U1U1_given_bothodd=np.mean((U1a * U1b)[(ap[idx] % 2 == 1) & (ap[idx + 2] % 2 == 1)]))
# Goldbach: N even in (X/2, X], counts via FFT
g = good[: X + 1].astype(np.int8); e = even[: X + 1].astype(np.int8)
tot = fft_conv(g, g, X); bev = fft_conv(e, e, X)
Ns = np.arange(X // 2 + 2, X + 1, 2)
gold = []
for a in range(11):
    sel = Ns[Ns % 11 == a]
    emp = bev[sel].sum() / tot[sel].sum()
    gold.append((a, len(sel), emp, pred_pair(lambda r, a=a: a - r)))
with open(f"../data/exp1_parity_X{X}.txt", "w") as f:
    for name, emp, pr in out:
        line = f"{name:40s} empirical={emp:.5f} predicted={float(pr):.5f} ({pr})"
        print(line); f.write(line + "\n")
    line = "Sato-Tate moments along twins: " + ", ".join(f"{k}={v:.5f}" if isinstance(v, float) else f"{k}={v}" for k, v in st.items())
    print(line); f.write(line + "\n")
    for a, n, emp, pr in gold:
        line = f"Goldbach N=={a:2d} mod 11 (#N={n}): P(both even) empirical={emp:.5f} predicted={float(pr):.5f} ({pr})"
        print(line); f.write(line + "\n")
print(f"# total {time.time()-t0:.1f}s")
