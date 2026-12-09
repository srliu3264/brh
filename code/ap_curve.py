"""a_p of an elliptic curve (11a1 or 37a1) for every prime p <= X, computed with PARI in parallel.

Writes cache/ap<label>_<X>.npy: int32 array, a_p for the primes 2, 3, 5, ... <= X in increasing
order (including the bad prime). The cache directory is not part of the repository; the
experiments that need a_p for large X (exp1, exp6) read this file.
Usage: python3 ap_curve.py label X [processes]
"""
import sys, time, os
import numpy as np
from multiprocessing import Pool

CURVES = {"11a1": "[0,-1,1,-10,-20]", "37a1": "[0,0,1,-1,0]"}
LABEL = sys.argv[1]
COEF = CURVES[LABEL]
X = int(float(sys.argv[2]))
NPROC = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
CH = 10**7


def work(a):
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10**9, silent=True)
    b = min(a + CH - 1, X)
    v = pari(f"my(E=ellinit({COEF}),P=primes([{a},{b}])); [Vecsmall(P), Vecsmall(vector(#P,i,ellap(E,P[i])))]")
    return a, np.array(list(v[0]), dtype=np.int64), np.array(list(v[1]), dtype=np.int32)


if __name__ == "__main__":
    t0 = time.time()
    starts = list(range(1, X + 1, CH))
    with Pool(NPROC) as pool:
        res = sorted(pool.map(work, starts, chunksize=1))
    P = np.concatenate([r[1] for r in res])
    A = np.concatenate([r[2] for r in res])
    assert np.all(np.diff(P) > 0) and P[0] == 2
    # Hasse bound, and the first values against ellan
    assert np.all(A.astype(np.float64) ** 2 <= 4 * P), "Hasse bound violated"
    import cypari2
    pari = cypari2.Pari()
    an = pari(f"ellan(ellinit({COEF}), 1000)")
    assert all(int(an[int(p) - 1]) == int(a) for p, a in zip(P[:168], A[:168])), "mismatch with ellan"
    os.makedirs("../cache", exist_ok=True)
    np.save(f"../cache/ap{LABEL}_{X:.0e}.npy".replace("+", ""), A)
    print(f"# {len(P)} primes <= {X}, {time.time() - t0:.0f}s")
