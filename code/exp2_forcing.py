"""Experiment 2: Frobenius forcing along quadratic patterns p = n^2 + c.

For p = n^2 + c = N(n + sqrt(-c)), the ideal (n + sqrt(-c)) is principal in the
order Z[sqrt(-c)], so Frob_p in every ring class field of Q(sqrt(-c)) is *forced*
(determined by n modulo the conductor), and the Hecke angle of n + sqrt(-c) tends
to 0, which forces a_p of CM curves.  Away from the pattern field, AHH predicts
Haar behaviour on the fibre, with the abelian part distributed by the HL measure.
"""
import sys, time
import numpy as np
from fractions import Fraction as F
from collections import Counter
import cypari2
from common import leg

pari = cypari2.Pari()
NMAX = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**5
NPROC = int(sys.argv[2]) if len(sys.argv) > 2 else 1


def _ellap_chunk(args):
    coeffs, chunk = args
    import cypari2
    pp = cypari2.Pari()
    E = pp(f"ellinit({coeffs})")
    return [int(pp.ellap(E, int(p))) for p in chunk]


def ellap_many(coeffs, ps):
    """a_p for the primes ps (in order), in NPROC processes."""
    if NPROC <= 1 or len(ps) < 10**4:
        E = pari(f"ellinit({coeffs})")
        return [int(pari.ellap(E, int(p))) for p in ps]
    from multiprocessing import Pool
    k = (len(ps) + 4 * NPROC - 1) // (4 * NPROC)
    chunks = [(coeffs, [int(p) for p in ps[i:i + k]]) for i in range(0, len(ps), k)]
    with Pool(NPROC) as pool:
        return [a for part in pool.map(_ellap_chunk, chunks) for a in part]

E11 = pari('ellinit([0,-1,1,-10,-20])')   # 11a1, non-CM
E32 = pari('ellinit([0,0,0,-1,0])')       # y^2=x^3-x, CM by Z[i]
E27 = pari('ellinit([0,0,1,0,-7])')       # 27a1, CM by Z[(1+sqrt-3)/2]
P_EVEN = {1: F(1, 3), -1: F(1)}

def hl_residue_law(c, m):
    """Law of f(n)=n^2+c mod m for n uniform mod m conditioned on gcd(f(n),m)=1."""
    from math import gcd
    vals = [(n * n + c) % m for n in range(m) if gcd((n * n + c) % m, m) == 1]
    return Counter(vals), len(vals)

def predict_parity(c):
    law, tot = hl_residue_law(c, 11)
    return sum(F(k) * P_EVEN[leg(r, 11)] for r, k in law.items()) / tot

def predict_cube2(c):
    law, tot = hl_residue_law(c, 3)
    # p = 2 mod 3: every element is a cube.  p = 1 mod 3: Haar on A_3 => 1/3,
    # unless forced by the ring class field of conductor 6 of Q(sqrt-3).
    return law, tot

lines = []
def rep(s):
    print(s); lines.append(s)

t0 = time.time()
for c in [1, 3, 27]:
    ps, ns = [], []
    for n in range(1, NMAX + 1):
        p = n * n + c
        if p > 40 and pari.isprime(p):
            ps.append(p); ns.append(n)
    ps = np.array(ps, dtype=object)
    rep(f"=== pattern n^2+{c}, n<={NMAX}: {len(ps)} primes")
    # (a) 2 a cubic residue mod p
    cube = [(p % 3 == 2) or pow(2, (p - 1) // 3, p) == 1 for p in ps]
    rep(f"  P(2 is a cube mod p) = {np.mean(cube):.5f}  (SE {np.sqrt(np.mean(cube) * (1 - np.mean(cube)) / len(ps)):.5f})")
    # (b) parity of a_p(11a1) and Sato-Tate moments of 11a1
    a11 = np.array(ellap_many("[0,-1,1,-10,-20]", ps), dtype=float)
    x = a11 / (2 * np.sqrt(ps.astype(float)))
    pr = predict_parity(c)
    rep(f"  11a1: P(a_p even) = {np.mean(a11 % 2 == 0):.5f}  AHH prediction {pr} = {float(pr):.5f}  "
        f"(z = {(np.mean(a11 % 2 == 0) - float(pr)) / np.sqrt(float(pr) * (1 - float(pr)) / len(ps)):+.2f})")
    U = [2 * x, 4 * x**2 - 1, 8 * x**3 - 4 * x, 16 * x**4 - 12 * x**2 + 1]
    rep("  11a1 Sato-Tate moments E[U_k(x_p)], k=1..4: " + ", ".join(f"{np.mean(u):+.4f}" for u in U)
        + f"   (1/sqrt(#)={1/np.sqrt(len(ps)):.4f})")
    # (c) CM curves
    for name, E, co in [("32a (CM Z[i])", E32, "[0,0,0,-1,0]"), ("27a1 (CM Z[w])", E27, "[0,0,1,0,-7]")]:
        a = np.array(ellap_many(co, ps), dtype=float)
        xx = a / (2 * np.sqrt(ps.astype(float)))
        nn = np.array(ns)
        # report forced values: a_p itself if small, otherwise rounded x_p
        small = Counter(int(v) for v in a if abs(v) <= 6)
        bins = Counter(round(float(v), 2) for v in xx)
        top = sorted(bins.items(), key=lambda kv: -kv[1])[:6]
        rep(f"  {name}: #a_p in [-6,6] = {sum(small.values())}/{len(a)} {dict(small)}; x_p (2dp) top: {top}")
        if (c == 1 and name.startswith("32a")) or (c in (3, 27) and name.startswith("27a1")):
            m = 4 if c == 1 else 12
            for r in range(m):
                sel = nn % m == r
                if sel.any():
                    vals = Counter(int(v) for v in a[sel]) if c == 1 else Counter(round(float(v), 1) for v in xx[sel])
                    rep(f"     n={r} mod {m}: {'a_p' if c == 1 else 'x_p (1dp)'} values {dict(vals)}")
rep(f"# total {time.time()-t0:.1f}s")
open(f"../data/exp2_forcing_N{NMAX}.txt", "w").write("\n".join(lines) + "\n")
