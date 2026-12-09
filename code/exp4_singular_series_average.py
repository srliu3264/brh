"""Experiment 4: the HL singular series 'knows' the GUE pair correlation of zeros.

Montgomery-Soundararajan: sum_{h<=H} (H-h) S(h) = H^2/2 - (1/2) H log H + c0 H + O(H^{1/2+eps})
with c0 = (1 - gamma - log 2pi)/2; the -(1/2)H log H term is the Fourier shadow of the
GUE term 1-(sin pi u/pi u)^2 (Goldston-Montgomery, Bogomolny-Keating).
"""
import numpy as np, math
from common import sieve
C2 = 0.66016181584686957393                     # twin prime constant
HMAX = 10**6
spf = np.zeros(HMAX + 1, dtype=np.int64)
isp = sieve(HMAX)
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
c0 = (1 - 0.5772156649015329 - math.log(2 * math.pi)) / 2
lines = [f"c0 = (1-gamma-log 2pi)/2 = {c0:.5f}"]
cs = np.cumsum(S); hs = np.arange(HMAX + 1); csh = np.cumsum(S * hs)
for H in [10**2, 10**3, 10**4, 10**5, 10**6]:
    tot = H * cs[H] - csh[H]                    # sum_{h<=H} (H-h) S(h)
    r = (tot - H * H / 2 + 0.5 * H * math.log(H)) / H
    lines.append(f"H={H:>8d}: [sum (H-h)S(h) - H^2/2 + (H/2)log H]/H = {r:+.5f};  sum_(h<=H) S(h) - H + (1/2)log H = {cs[H]-H+0.5*math.log(H):+.4f}")
print("\n".join(lines))
open("../data/exp4_singular_series.txt", "w").write("\n".join(lines) + "\n")
