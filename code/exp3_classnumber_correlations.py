"""Experiment 3: correlations of L(1, chi_{p*}) (class numbers) along prime patterns.

p* = (-1)^((p-1)/2) p, chi_{p*} = Kronecker symbol (p*/.), so L(1,chi_{p*}) is
pi*h(-p)/sqrt(p) (p = 3 mod 4) or 2 h(p) log(eps_p)/sqrt(p) (p = 1 mod 4).
We use the Euler product truncated at ell <= L; under AHH the truncated product is a
function of p mod 8*prod(ell) whose law along a pattern is the HL measure, giving an
exact prediction for the pattern average.  The decorations chi_{p*}(ell) = (ell/p) are
even characters of p (real fields Q(sqrt ell), Q(sqrt 2)), so the Goldbach reciprocity
law predicts no conjugation twist: Goldbach at N agrees with the pattern (p, p+N)
(see goldbach_twist_compare.py).
Usage: python3 exp3_classnumber_correlations.py X L [scaling]
"""
import sys, time
import numpy as np
from common import sieve, legendre_table

X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
L = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
t0 = time.time()
isp = sieve(X + 64)
ells = [l for l in range(3, L + 1) if isp[l]]
P = np.nonzero(isp[:X + 1])[0].astype(np.int64); P = P[P > L]
eps = np.where(P % 4 == 1, 1, -1)                     # p* = eps * p
d8 = (eps * P) % 8
chi2 = np.where((d8 == 1) | (d8 == 7), 1, -1)        # Kronecker (p*/2)
logL = -np.log(1 - chi2 / 2.0)
for l in ells:
    t = legendre_table(l)
    sgn = 1 if l % 4 == 1 else -1                    # (-1/l)
    chi = t[P % l] * np.where(eps == 1, 1, sgn)
    logL += -np.log(1 - chi / l)
Lval = np.exp(logL)                                   # Lval[i] = L_L(1, chi_{P[i]*})
del logL
print(f"# X={X}, L={L}, {len(P)} primes, {time.time()-t0:.1f}s")


def Lof(q):
    """L_L(1, chi_{q*}) for primes q > L (q an array of primes in P)."""
    return Lval[np.searchsorted(P, q)]


def jackknife_mean(v, nb=200):
    """Block-jackknife standard error of the mean of v (consecutive blocks)."""
    n = len(v); edges = np.linspace(0, n, nb + 1).astype(int)
    s = np.add.reduceat(v, edges[:-1]); c = np.diff(edges)
    jk = (s.sum() - s) / (n - c)
    return np.sqrt((nb - 1) / nb * np.sum((jk - jk.mean()) ** 2))


def jackknife_ratio(a, b, nb=200):
    """Block-jackknife standard error of E[ab]/(E[a]E[b])."""
    n = len(a); edges = np.linspace(0, n, nb + 1).astype(int)
    sab = np.add.reduceat(a * b, edges[:-1]); sa = np.add.reduceat(a, edges[:-1]); sb = np.add.reduceat(b, edges[:-1])
    c = np.diff(edges); m = n - c
    jk = ((sab.sum() - sab) / m) / (((sa.sum() - sa) / m) * ((sb.sum() - sb) / m))
    return np.sqrt((nb - 1) / nb * np.sum((jk - jk.mean()) ** 2))

def kron2(d):
    d %= 8
    return 1 if d in (1, 7) else -1

def local_factor(l, rule, e1, e2, order):
    """E over admissible r mod l of the product of truncated local Euler factors."""
    sg = 1 if l % 4 == 1 else -1
    t = legendre_table(l)
    vals = []
    for r in range(l):
        r2 = rule(r) % l
        if r == 0 or r2 == 0:
            continue
        c1 = t[r] * (1 if e1 == 1 else sg); c2 = t[r2] * (1 if e2 == 1 else sg)
        f1 = 1 / (1 - c1 / l); f2 = 1 / (1 - c2 / l)
        vals.append(f1 * f2 if order == 2 else (f1 if order == 1 else f2))
    return np.mean(vals)

def predict(rule2, rule_l, order):
    """Prediction for pairs (p, q) with q = rule(p); order 1/2/3 = first/both/second."""
    tot = []
    for r8 in (1, 3, 5, 7):
        q8 = rule2(r8) % 8
        if q8 % 2 == 0:
            continue
        e1 = 1 if r8 % 4 == 1 else -1; e2 = 1 if q8 % 4 == 1 else -1
        a1 = 1 / (1 - kron2(e1 * r8) / 2); a2 = 1 / (1 - kron2(e2 * q8) / 2)
        val = a1 * a2 if order == 2 else (a1 if order == 1 else a2)
        for l in ells:
            val *= local_factor(l, rule_l, e1, e2, order)
        tot.append(val)
    return np.mean(tot)



def kappa_goldbach(N):
    """Goldbach coupling kappa_N = E[L(p)L(N-p)] / E[L(p)]^2, its prediction and jackknife error."""
    p = P[(P < N - L)]; p = p[isp[N - p]]
    a, b = Lof(p), Lof(N - p)
    emp = np.mean(a * b)
    pr = predict(lambda r, N=N: N - r, lambda r, N=N: N - r, 2)
    pr1 = predict(lambda r, N=N: N - r, lambda r, N=N: N - r, 1)
    u = p[p <= N - p]; ku, kv = Lof(u), Lof(N - u)
    kap = emp / (a.mean() * b.mean()); kpr = pr / pr1 ** 2
    nb = 200; edges = np.linspace(0, len(u), nb + 1).astype(int)
    sab = np.add.reduceat(ku * kv, edges[:-1]); ss = np.add.reduceat((ku + kv) / 2, edges[:-1]); c = np.diff(edges)
    m = len(u) - c
    jk = ((sab.sum() - sab) / m) / (((ss.sum() - ss) / m) ** 2)
    sk = np.sqrt((nb - 1) / nb * np.sum((jk - jk.mean()) ** 2))
    return len(p), kap, kpr, sk


if len(sys.argv) > 3 and sys.argv[3] == "scaling":
    # Scaling of the deviation of kappa_N for N divisible by 8 and by all primes <= 19 (and <= 23):
    # if it is a secondary term of order N^(-1/2), (kappa_N/pred - 1) * sqrt(N) is constant.
    out = [f"# exp3 scaling: X={X}, L={L}; N = m * 9699690 (divisible by all primes <= 19) for every m with N <= X,"
           " and N = m * 223092870 (all primes <= 23)"]
    fam = []
    for base, ms in ((9699690, range(1, X // 9699690 + 1)), (223092870, range(1, X // 223092870 + 1))):
        for m_ in ms:
            N = m_ * base
            n, kap, kpr, sk = kappa_goldbach(N)
            c, e = (kap / kpr - 1) * N ** 0.5, sk / kpr * N ** 0.5
            out.append(f"N = {m_:3d} * {base} = {N:10d} (N mod 8 = {N % 8}) pairs {n}: kappa emp {kap:.5f} pred {kpr:.5f} "
                       f"(SE {sk:.6f}, z {(kap - kpr) / sk:+.2f}); rel dev {kap / kpr - 1:+.3e}; rel dev * sqrt(N) = {c:+.2f} +- {e:.2f}")
            if base == 9699690 and N % 8 == 0 and N % 23 != 0:
                fam.append((c, e))
    cs = np.array([c for c, e in fam]); es = np.array([e for c, e in fam])
    chi = float(np.sum(((cs - cs.mean()) / es) ** 2))
    out.append(f"# family N = m * 9699690, N = 0 mod 8, 23 does not divide N: {len(cs)} values; sqrt(N) * rel dev: "
               f"mean {cs.mean():+.2f}, SD {cs.std(ddof=1):.2f}, min {cs.min():+.2f}, max {cs.max():+.2f}, negative {int((cs < 0).sum())}; "
               f"chi2 about the mean with jackknife errors {chi:.1f} on {len(cs) - 1} df")
    print("\n".join(out))
    open(f"../data/exp3_kappa_scaling_X{X}_L{L}.txt", "w").write("\n".join(out) + "\n")
    sys.exit(0)

lines = []
def rep(s):
    print(s); lines.append(s)
rep(f"all primes in (L,X]: mean L_L(1,chi_p*) = {Lval.mean():.5f}")
for h in (2, 4, 6, 30):
    idx = P[(P + h <= X)]; idx = idx[isp[idx + h]]
    a, b = Lof(idx), Lof(idx + h)
    emp2 = np.mean(a * b); e1 = a.mean(); e2 = b.mean()
    pr2 = predict(lambda r, h=h: r + h, lambda r, h=h: r + h, 2)
    pr1 = predict(lambda r, h=h: r + h, lambda r, h=h: r + h, 1)
    pr3 = predict(lambda r, h=h: r + h, lambda r, h=h: r + h, 3)
    s2, sk = jackknife_mean(a * b), jackknife_ratio(a, b)
    rep(f"HL pairs (p,p+{h:2d}) n={len(idx):6d}: E[L1 L2] emp={emp2:.4f} pred={pr2:.4f} (SE {s2:.4f}, z {(emp2 - pr2) / s2:+.2f}) | "
        f"E[L1] {e1:.4f}/{pr1:.4f}  E[L2] {e2:.4f}/{pr3:.4f} | corr. ratio emp={emp2/(e1*e2):.4f} pred={pr2/(pr1*pr3):.4f} "
        f"(SE {sk:.4f}, z {(emp2 / (e1 * e2) - pr2 / (pr1 * pr3)) / sk:+.2f})")


def largest_prime_below(n):
    while n > 2 and not isp[n]:
        n -= 1
    return n


prim, k = 1, 2
while prim * k <= X:                                  # the largest primorial <= X
    if isp[k]:
        prim *= k
    k += 1
Nprim = (X // prim) * prim                            # its largest multiple <= X
Ntwice = 2 * largest_prime_below((X - 74) // 2)       # twice a prime
for N in (X - 2, X - 4, X - 10, Nprim, Ntwice):
    p = P[(P < N - L)]; p = p[isp[N - p]]             # ordered pairs (p, N - p)
    a, b = Lof(p), Lof(N - p)
    emp = np.mean(a * b)
    u = p[p <= N - p]                                 # unordered pairs, for the standard errors:
    s2 = jackknife_mean(Lof(u) * Lof(N - u))          # (p, N-p) and (N-p, p) are not independent
    ku = Lof(u); kv = Lof(N - u)
    # coupling kappa_N = E[L(p)L(N-p)] / E[L(p)]^2 (ordered pairs, so E[L(p)] = E[L(N-p)]), and its
    # jackknife error over unordered pairs (blocks of p), with the symmetrized means
    kap = emp / (a.mean() * b.mean())
    nb = 200; edges = np.linspace(0, len(u), nb + 1).astype(int)
    sab = np.add.reduceat(ku * kv, edges[:-1]); ss = np.add.reduceat((ku + kv) / 2, edges[:-1]); c = np.diff(edges)
    m = len(u) - c
    jk = ((sab.sum() - sab) / m) / (((ss.sum() - ss) / m) ** 2)
    sk = np.sqrt((nb - 1) / nb * np.sum((jk - jk.mean()) ** 2))
    pr = predict(lambda r, N=N: N - r, lambda r, N=N: N - r, 2)
    pr1 = predict(lambda r, N=N: N - r, lambda r, N=N: N - r, 1)
    kpr = pr / pr1 ** 2
    rep(f"Goldbach N={N} n={len(p)}: E[L(p)L(N-p)] emp={emp:.4f} pred={pr:.4f} (SE {s2:.4f}, z {(emp - pr) / s2:+.2f}); "
        f"E[L(p)] emp={a.mean():.4f} pred={pr1:.4f} | corr. ratio emp={kap:.4f} pred={kpr:.4f} (SE {sk:.4f}, z {(kap - kpr) / sk:+.2f})")
rep(f"# total {time.time()-t0:.1f}s")
open(f"../data/exp3_classnumber_X{X}_L{L}.txt", "w").write("\n".join(lines) + "\n")
