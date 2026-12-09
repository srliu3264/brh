"""Experiment 7, part 1: exact BRH predictions for Frobenius classes in S3-fields along prime patterns.

For an S3-field (splitting field of an irreducible cubic f with non-square discriminant), the
Frobenius class of p is determined by the number of roots of f mod p: 3 roots = identity,
1 root = transposition, 0 roots = 3-cycle. The abelian shadow is the sign, and
sign(Frob_p) = (D/p), where Q(sqrt D) is the quadratic subfield (Stickelberger).

BRH (AHH for the S3-datum) predicts that along a prime pattern the classes are independent and
Haar-distributed in the coset fixed by their shadows, the shadows being distributed by the
Hardy-Littlewood law of the pattern modulo the conductor m of Q(sqrt D). Within the even coset
A3 = {id, two 3-cycles}: identity 1/3, 3-cycle 2/3. Within the odd coset: transposition 1.

The naive alternative treats the classes at different primes of the pattern as independent with
their Chebotarev frequencies (id 1/6, transposition 1/2, 3-cycle 1/3).
"""
from fractions import Fraction as F
from itertools import product

CLASSES = ("id", "tr", "c3")
COND = {+1: {"id": F(1, 3), "tr": F(0), "c3": F(2, 3)},
        -1: {"id": F(0), "tr": F(1), "c3": F(0)}}
CHEB = {"id": F(1, 6), "tr": F(1, 2), "c3": F(1, 3)}


def kronecker_sign(D, m):
    """kappa(n) = (D/n) for n prime to m, as a function of n mod m (D = -3, -11, -23, ...)."""
    ell = m  # here m = |D| is an odd prime and D = -m with m = 3 mod 4, so (D/n) = (n/m)
    squares = {(r * r) % ell for r in range(1, ell)}
    return lambda n: 0 if n % ell == 0 else (1 if n % ell in squares else -1)


FIELDS = {
    # name: (polynomial description, D, conductor m)
    "E11": ("x^3 - x^2 + x + 1  (2-division field of 11a1; root <=> a_p(11a1) even)", -11, 11),
    "T23": ("x^3 - x - 1  (tau(p) mod 23: id <=> 2, 3-cycle <=> -1, transposition <=> 0)", -23, 23),
    "C2": ("x^3 - 2  (root <=> 2 is a cube mod p)", -3, 3),
}

PATTERNS = {
    # name: list of (a, b) for the forms a*n + b
    "twin (n, n+2)": [(1, 0), (1, 2)],
    "cousin (n, n+4)": [(1, 0), (1, 4)],
    "sexy (n, n+6)": [(1, 0), (1, 6)],
    "Sophie Germain (n, 2n+1)": [(1, 0), (2, 1)],
    "triplet (n, n+2, n+6)": [(1, 0), (1, 2), (1, 6)],
}


def shadow_law(forms, m, kappa):
    """Hardy-Littlewood law of the shadows (kappa(psi_i(n)))_i: uniform over admissible n mod m."""
    adm = [n for n in range(m) if all((a * n + b) % m != 0 for a, b in forms)]
    law = {}
    for n in adm:
        s = tuple(kappa(a * n + b) for a, b in forms)
        law[s] = law.get(s, 0) + F(1, len(adm))
    return law


def joint_brh(forms, m, kappa):
    """BRH joint law of the classes along the pattern."""
    law = shadow_law(forms, m, kappa)
    out = {}
    for cls in product(CLASSES, repeat=len(forms)):
        out[cls] = sum(w * eval_prod(cls, s) for s, w in law.items())
    return out


def eval_prod(cls, s):
    r = F(1)
    for c, si in zip(cls, s):
        r *= COND[si][c]
    return r


def joint_naive(k):
    out = {}
    for cls in product(CLASSES, repeat=k):
        r = F(1)
        for c in cls:
            r *= CHEB[c]
        out[cls] = r
    return out


def event_prob(joint, event):
    return sum(w for cls, w in joint.items() if event(cls))


def goldbach_law(N, m, kappa):
    """Shadow law for the Goldbach pattern (n, N - n) modulo m."""
    return shadow_law([(1, 0), (-1, N % m)], m, kappa)


EVENTS2 = {
    "both have a root (11a1: a_p, a_q both even)": lambda c: c[0] != "c3" and c[1] != "c3",
    "both split completely (tau = 2 at both)": lambda c: c[0] == "id" and c[1] == "id",
    "both 3-cycles (tau = -1 at both)": lambda c: c[0] == "c3" and c[1] == "c3",
}


def main():
    lines = []
    for fname, (desc, D, m) in FIELDS.items():
        kappa = kronecker_sign(D, m)
        lines.append(f"## {fname}: {desc}; shadow (D/p) = (p/{m})")
        for pname, forms in PATTERNS.items():
            j = joint_brh(forms, m, kappa)
            nv = joint_naive(len(forms))
            lines.append(f"  {pname}: shadow law {dict(sorted(shadow_law(forms, m, kappa).items()))}")
            for c, w in sorted(j.items()):
                lines.append(f"    BRH P{c} = {w}  ({float(w):.6f});  naive {nv[c]} ({float(nv[c]):.6f})")
        for Nm in range(m):
            if Nm % 1 == 0:
                law = goldbach_law(Nm, m, kappa)
                j = {}
                for cls in product(CLASSES, repeat=2):
                    j[cls] = sum(w * eval_prod(cls, s) for s, w in law.items())
                pr = event_prob(j, EVENTS2["both have a root (11a1: a_p, a_q both even)"])
                lines.append(f"  Goldbach N = {Nm} mod {m}: P(both have a root) = {pr} ({float(pr):.6f})")
    out = "\n".join(lines)
    print(out)
    open("../data/exp7_predictions.txt", "w").write(out + "\n")


if __name__ == "__main__":
    main()
