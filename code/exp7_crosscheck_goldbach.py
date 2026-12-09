"""Independent cross-check of exp7_goldbach.c: brute-force Goldbach pairs and sympy factorizations.

Usage (from code/):  gcc -O3 -fopenmp exp7_goldbach.c -o exp7g -lm && ./exp7g 2000 100 102 1000 2010 > gb.txt
                     python3 exp7_crosscheck_goldbach.py gb.txt
"""
import sys
from sympy import Poly, symbols, isprime
x = symbols('x')
POLYS = [x**3 - x**2 + x + 1, x**3 - x - 1, x**3 - 2]
BAD = [{2, 11}, {23}, {2, 3}]
def cls(p, F):
    if p < 5 or p in BAD[F]:
        return -1
    degs = tuple(sorted([Poly(f, x, modulus=p).degree() for f, e in Poly(POLYS[F], x, modulus=p).factor_list()[1] for _ in range(e)], reverse=True))
    return {(1, 1, 1): 0, (2, 1): 1, (3,): 2}[degs]
ok = True
for line in open(sys.argv[1]):
    t = line.split()
    if t[0] == 'R':
        N = int(t[1]); R = sum(1 for p in range(5, N - 4) if isprime(p) and isprime(N - p))
        ok &= (R == int(t[2]))
    if t[0] == 'G':
        N, F = int(t[1]), int(t[2]); c = [0] * 9
        for p in range(5, N - 4):
            if isprime(p) and isprime(N - p):
                a, b = cls(p, F), cls(N - p, F)
                if a >= 0 and b >= 0: c[a * 3 + b] += 1
        ok &= (c == list(map(int, t[3:])))
print('Goldbach cross-check:', 'all counts agree' if ok else 'MISMATCH')
