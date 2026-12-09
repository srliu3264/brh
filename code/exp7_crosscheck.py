"""Independent cross-check of exp7_frobenius.c: classes from sympy factorizations of f mod p.

Usage (from code/):  gcc -O3 -fopenmp exp7_frobenius.c -o exp7 -lm && ./exp7 30000 10000 > small.txt
                     python3 exp7_crosscheck.py small.txt
Compares every class count at x = 30000 (all patterns, all five fields).
"""
import sys
import numpy as np
from sympy import Poly, symbols, primerange, isprime
x = symbols('x')
POLYS = [x**3 - x**2 + x + 1, x**3 - x - 1, x**3 - 2, x**3 + x + 1, x**4 - x - 1]
BAD = [{2, 11}, {23}, {2, 3}, {31}, {283}]

def cls(p, F):
    if p < 5 or p in BAD[F]:
        return -1
    degs = sorted((Poly(POLYS[F], x, modulus=p).degree() and [Poly(f, x, modulus=p).degree() for f, e in Poly(POLYS[F], x, modulus=p).factor_list()[1] for _ in range(e)]), reverse=True)
    if F < 4:
        return {(1, 1, 1): 0, (2, 1): 1, (3,): 2}[tuple(degs)]
    return {(1, 1, 1, 1): 0, (2, 1, 1): 1, (2, 2): 2, (3, 1): 3, (4,): 4}[tuple(degs)]

X = 30000
cache = {}
def c(p, F):
    if (p, F) not in cache:
        cache[(p, F)] = cls(p, F)
    return cache[(p, F)]

cnt = {}
tot = [0] * 5
for p in primerange(5, X):
    tw, co, se, sg = isprime(p + 2), isprime(p + 4), isprime(p + 6), isprime(2 * p + 1)
    tr = tw and se
    for P, flag, partners in [(0, tw, [p + 2]), (1, co, [p + 4]), (2, se, [p + 6]), (3, sg, [2 * p + 1]), (4, tr, [p + 2, p + 6])]:
        if not flag:
            continue
        tot[P] += 1
        for F in range(5):
            cs = [c(p, F)] + [c(q, F) for q in partners]
            if min(cs) < 0:
                continue
            idx = cs[0] * 5 + cs[1] if P < 4 else cs[0] * 25 + cs[1] * 5 + cs[2]
            cnt[(P, F, idx)] = cnt.get((P, F, idx), 0) + 1

ok = True
for line in open(sys.argv[1]):
    if line.startswith('T') and line.split()[1] == str(X):
        _, xx, P, t = line.split()
        if int(t) != tot[int(P)]:
            ok = False; print('tot mismatch', P, t, tot[int(P)])
    if line.startswith('C') and line.split()[1] == str(X):
        parts = line.split()
        P, F = int(parts[2]), int(parts[3])
        vals = list(map(int, parts[4:]))
        for i, v in enumerate(vals):
            if v != cnt.get((P, F, i), 0):
                ok = False; print('mismatch', P, F, i, v, cnt.get((P, F, i), 0))
print('cross-check at x = 30000:', 'all counts agree' if ok else 'MISMATCH', '; totals', tot)
