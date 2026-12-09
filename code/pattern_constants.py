"""Predicted pattern-moment coupling constants kappa_h(sigma) for the pattern (p, p+h).

kappa_h(sigma) = E[L(s,chi_{p*}) L(s,chi_{(p+h)*})] / (E[L(s,chi_{p*})] E[L(s,chi_{(p+h)*})])
at s = sigma, computed from the Hardy-Littlewood measure via closed-form character sums
(Euler products regularized by (1-1/ell)^j, which cancels in the ratio).
For sigma = 1 this is the expectation of the (convergent) Euler product; for sigma = 1/2 it
is the ratio of leading coefficients A(0,0)/(A_1(0)A_2(0)) in the CFKRS-type recipe.
"""
import sys
import numpy as np
from common import sieve

def leg(a, l):
    a %= l
    return 0 if a == 0 else (1 if pow(a, (l - 1) // 2, l) == 1 else -1)

def kron2(d):
    return 1 if d % 8 in (1, 7) else -1

def local(l, h, e1, e2, sig):
    """(pair, single1, single2) expectations of local factors at odd ell for pattern (p,p+h)."""
    g = lambda s: 1.0 / (1 - s * l ** (-sig))
    c1, c2 = leg(e1, l), leg(e2, l)
    if h % l:
        n = l - 2
        S1, S2, S12 = -leg(-h, l), -leg(h, l), -1
    else:
        n = l - 1
        S1, S2, S12 = 0, 0, l - 1
    pair = s1m = s2m = 0.0
    for s1 in (1, -1):
        for s2 in (1, -1):
            N = (n + s1 * c1 * S1 + s2 * c2 * S2 + s1 * s2 * c1 * c2 * S12) / 4
            pair += N / n * g(s1) * g(s2)
        s1m += (n + s1 * c1 * S1) / 2 / n * g(s1)
        s2m += (n + s1 * c2 * S2) / 2 / n * g(s1)
    reg = 1 - 1 / l
    return pair * reg**2, s1m * reg, s2m * reg

def kappa(h, sig, LMAX):
    isp = sieve(LMAX)
    ells = [int(l) for l in np.nonzero(isp)[0] if l > 2]
    P = S1 = S2 = 0.0
    for r8 in (1, 3, 5, 7):
        q8 = (r8 + h) % 8
        e1 = 1 if r8 % 4 == 1 else -1
        e2 = 1 if q8 % 4 == 1 else -1
        g = lambda s: 1.0 / (1 - s * 2 ** (-sig))
        a1, a2 = g(kron2(e1 * r8)), g(kron2(e2 * q8))
        lp, l1, l2 = np.log(a1 * a2 * 0.25), np.log(a1 * 0.5), np.log(a2 * 0.5)
        for l in ells:
            x, y, z = local(l, h, e1, e2, sig)
            lp += np.log(x); l1 += np.log(y); l2 += np.log(z)
        P += np.exp(lp) / 4; S1 += np.exp(l1) / 4; S2 += np.exp(l2) / 4
    return P / (S1 * S2), P, S1, S2

if __name__ == "__main__":
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
    lines = []
    for h in (2, 4, 6, 30):
        for sig in (1.0, 0.5):
            k, P, S1, S2 = kappa(h, sig, LMAX)
            lines.append(f"h={h:2d} sigma={sig}: kappa={k:.5f}  (A_pair={P:.5f}, A_1={S1:.5f}, A_2={S2:.5f}; ell<={LMAX})")
    print("\n".join(lines))
    open("../data/pattern_constants.txt", "w").write("\n".join(lines) + "\n")
