"""Shared helpers for the BRH numerical experiments (numpy + cypari2)."""
import numpy as np
from fractions import Fraction

def sieve(n):
    """Boolean array is_prime[0..n]."""
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return s

def legendre_table(ell):
    """Array chi[r] = (r/ell) for r in 0..ell-1 (ell odd prime)."""
    t = np.zeros(ell, dtype=np.int64)
    for r in range(1, ell):
        t[(r * r) % ell] = 1
    t[t == 0] = -1
    t[0] = 0
    return t

def leg(r, ell):
    r %= ell
    if r == 0:
        return 0
    return 1 if pow(r, (ell - 1) // 2, ell) == 1 else -1

def fft_conv(a, b, nmax):
    """Linear convolution of real arrays a,b, returned on [0, nmax], rounded."""
    n = 1
    while n < len(a) + len(b):
        n *= 2
    fa = np.fft.rfft(a.astype(np.float64), n)
    fb = np.fft.rfft(b.astype(np.float64), n)
    c = np.fft.irfft(fa * fb, n)[: nmax + 1]
    return np.rint(c).astype(np.int64)
