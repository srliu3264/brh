"""Experiment 5: decorated singular series reproduce the GUE term for L(s,chi).

For chi a non-trivial character mod a prime q, AHH gives the main term of
sum_n Lambda(n)chi(n) Lambda(n+h) conj(chi(n+h)) as C_q(h) x with
C_q(h) = S(h) * rho_q(h),  rho_q(h) = 1 if q | h, -1/(q-2) otherwise
(a Jacobi-sum average under the Hardy-Littlewood measure at q).  GUE for the zeros of
L(s,chi) (via the Goldston-Montgomery/Montgomery-Soundararajan argument, with no
mean-density subtraction since L(s,chi) has no pole) requires
    sum_{h<=H} (H-h) C_q(h) = -(1/2) H log H + c_q H + o(H),
i.e. no H^2 term and the same -(1/2) H log H as for zeta.
"""
import numpy as np, math
from common import sieve
C2 = 0.66016181584686957393
HMAX = 10**6
isp = sieve(HMAX)
spf = np.zeros(HMAX + 1, dtype=np.int64)
for p in np.nonzero(isp)[0][::-1]:
    spf[p::p] = p
S = np.zeros(HMAX + 1)
for h in range(2, HMAX + 1, 2):
    m, val = h, 2 * C2
    while m > 1:
        p = spf[m]
        if p > 2:
            val *= (p - 1) / (p - 2)
        while m % p == 0:
            m //= p
    S[h] = val
hs = np.arange(HMAX + 1)
lines = []
for q in (3, 5, 7, 11, 13):
    rho = np.where(hs % q == 0, 1.0, -1.0 / (q - 2))
    C = S * rho
    cs, csh = np.cumsum(C), np.cumsum(C * hs)
    row = []
    for H in (10**3, 10**4, 10**5, 10**6):
        tot = H * cs[H] - csh[H]
        row.append(f"H=1e{int(math.log10(H))}: {(tot + 0.5 * H * math.log(H)) / H:+.5f}")
    lines.append(f"q={q:2d}: [sum (H-h)C_q(h) + (1/2) H log H]/H -> " + ", ".join(row))
print("\n".join(lines))
open("../data/exp5_decorated_BK.txt", "w").write("\n".join(lines) + "\n")
