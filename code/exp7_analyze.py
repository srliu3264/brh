"""Experiment 7, analysis: BRH predictions for Frobenius classes along prime patterns, vs data.

Reads data/exp7_frobenius_<X>.txt (from exp7_frobenius.c) and data/exp7_goldbach_1e9.txt (from
exp7_goldbach.c) and writes data/exp7_report.txt. All predictions are exact rationals computed from
the BRH entangled measure: shadows (Legendre symbols mod q) follow the Hardy-Littlewood law of the
pattern modulo q, and given the shadows the classes are independent and Haar-distributed on the
cosets of the alternating group. The 'naive' model treats the classes at the members of a tuple as
independent with Chebotarev frequencies.
"""
import sys
from fractions import Fraction as Fr
from itertools import product
from math import sqrt
from scipy.stats import chi2

FIELDS = [
    dict(name="F0", poly="x^3-x^2+x+1", q=11, deg=3, meaning="11a1 mod 2: root <=> a_p even"),
    dict(name="F1", poly="x^3-x-1", q=23, deg=3, meaning="tau mod 23: e <=> tau=2 (p=x^2+23y^2), tr <=> 0, c3 <=> -1"),
    dict(name="F2", poly="x^3-2", q=3, deg=3, meaning="root <=> 2 is a cube; e <=> p=x^2+27y^2"),
    dict(name="F3", poly="x^3+x+1", q=31, deg=3, meaning="e <=> p=x^2+31y^2"),
    dict(name="F4", poly="x^4-x-1", q=283, deg=4, meaning="S4 field, disc -283"),
]
CUBIC = dict(classes=["e", "(12)", "(123)"], sign=[1, -1, 1], roots=[3, 1, 0],
             cond={1: [Fr(1, 3), Fr(0), Fr(2, 3)], -1: [Fr(0), Fr(1), Fr(0)]},
             naive=[Fr(1, 6), Fr(1, 2), Fr(1, 3)])
QUARTIC = dict(classes=["e", "(12)", "(12)(34)", "(123)", "(1234)"], sign=[1, -1, 1, 1, -1],
               roots=[4, 2, 0, 1, 0],
               cond={1: [Fr(1, 12), Fr(0), Fr(3, 12), Fr(8, 12), Fr(0)], -1: [Fr(0), Fr(1, 2), Fr(0), Fr(0), Fr(1, 2)]},
               naive=[Fr(1, 24), Fr(6, 24), Fr(3, 24), Fr(8, 24), Fr(6, 24)])
PATTERNS = [("twin (p, p+2)", [(1, 0), (1, 2)]), ("cousin (p, p+4)", [(1, 0), (1, 4)]),
            ("sexy (p, p+6)", [(1, 0), (1, 6)]), ("Sophie Germain (p, 2p+1)", [(1, 0), (2, 1)]),
            ("triplet (p, p+2, p+6)", [(1, 0), (1, 2), (1, 6)])]


def grp(F):
    return CUBIC if F["deg"] == 3 else QUARTIC


def leg(n, q):
    n %= q
    if n == 0:
        return 0
    return 1 if pow(n, (q - 1) // 2, q) == 1 else -1


def shadow_law(forms, q):
    adm = [n for n in range(q) if all((a * n + b) % q for a, b in forms)]
    law = {}
    for n in adm:
        s = tuple(leg(a * n + b, q) for a, b in forms)
        law[s] = law.get(s, 0) + Fr(1, len(adm))
    return law


def brh_joint(forms, F):
    G = grp(F)
    nc = len(G["classes"])
    law = shadow_law(forms, F["q"])
    J = {}
    for cls in product(range(nc), repeat=len(forms)):
        v = Fr(0)
        for s, w in law.items():
            t = w
            for c, si in zip(cls, s):
                t *= G["cond"][si][c]
            v += t
        J[cls] = v
    return J


def naive_joint(k, F):
    G = grp(F)
    nc = len(G["classes"])
    J = {}
    for cls in product(range(nc), repeat=k):
        v = Fr(1)
        for c in cls:
            v *= G["naive"][c]
        J[cls] = v
    return J


def parse_frob(path):
    data = {}
    head = open(path).readline().strip()
    for line in open(path):
        t = line.split()
        if t[0] == "C":
            x, P, F = int(t[1]), int(t[2]), int(t[3])
            data[(x, P, F)] = list(map(int, t[4:]))
        if t[0] == "T":
            data[(int(t[1]), int(t[2]), "tot")] = int(t[3])
    return head, data


def observed(vals, k, nc):
    O = {}
    for cls in product(range(nc), repeat=k):
        idx = cls[0] * 5 + cls[1] if k == 2 else cls[0] * 25 + cls[1] * 5 + cls[2]
        O[cls] = vals[idx]
    return O


def chisq(O, E, N):
    s, df, zero_ok = 0.0, -1, True
    for c, e in E.items():
        if e == 0:
            if O[c] != 0:
                zero_ok = False
            continue
        ee = float(e) * N
        s += (O[c] - ee) ** 2 / ee
        df += 1
    return s, df, chi2.sf(s, df), zero_ok


def event_line(label, O, E, Nv, N, ev):
    p = float(sum(v for c, v in E.items() if ev(c)))
    pn = float(sum(v for c, v in Nv.items() if ev(c)))
    o = sum(v for c, v in O.items() if ev(c)) / N
    se = sqrt(p * (1 - p) / N) if 0 < p < 1 else 0.0
    pe = Fr(sum(v for c, v in E.items() if ev(c))).limit_denominator(10 ** 6)
    zb = (o - p) / se if se else float("nan")
    zn = (o - pn) / se if se else float("nan")
    return f"    {label:<46} BRH {str(pe):>8} = {p:.6f}  obs {o:.6f}  (z = {zb:+.2f});  naive {pn:.6f} (z = {zn:+.1f})"


def main():
    X = sys.argv[1] if len(sys.argv) > 1 else "1e10"
    head, D = parse_frob(f"../data/exp7_frobenius_{X}.txt")
    xs = sorted({k[0] for k in D})
    xmax = xs[-1]
    out = [f"Experiment 7: Frobenius classes along prime patterns, x <= {xmax:.0e}", head, ""]
    for P, (pname, forms) in enumerate(PATTERNS):
        k = len(forms)
        out.append(f"== {pname}: {D[(xmax, P, 'tot')]} tuples with p >= 5")
        for Fi, F in enumerate(FIELDS):
            G = grp(F)
            nc = len(G["classes"])
            O = observed(D[(xmax, P, Fi)], k, nc)
            N = sum(O.values())
            E = brh_joint(forms, F)
            Nv = naive_joint(k, F)
            cs, df, pv, zok = chisq(O, E, N)
            csn, dfn, pvn, _ = chisq(O, Nv, N)
            out.append(f"  {F['name']} {F['poly']} ({F['meaning']}); N = {N}")
            out.append(f"    full joint law: chi2 vs BRH = {cs:.1f} (df {df}, p = {pv:.3f}); forced zeros respected: {zok};"
                       f" chi2 vs naive = {csn:.3g} (df {dfn})")
            # conditional independence given shadows
            law = shadow_law(forms, F["q"])
            cst, dft = 0.0, 0
            for s, w in law.items():
                cells = [c for c in O if all(G["sign"][ci] == si for ci, si in zip(c, s))]
                Ns = sum(O[c] for c in cells)
                for c in cells:
                    e = 1
                    for ci, si in zip(c, s):
                        e *= G["cond"][si][ci]
                    if e > 0:
                        cst += (O[c] - float(e) * Ns) ** 2 / (float(e) * Ns)
                        dft += 1
                dft -= 1
            out.append(f"    Haar given the shadows: chi2 = {cst:.1f} (df {dft}, p = {chi2.sf(cst, dft):.3f})")
            has_root = lambda c: all(G["roots"][ci] > 0 for ci in c)
            split = lambda c: all(ci == 0 for ci in c)
            out.append(event_line("all members have a root", O, E, Nv, N, has_root))
            out.append(event_line("all members split completely", O, E, Nv, N, split))
            chi = [r - 1 for r in G["roots"]]
            T = sum(O[c] * eval_prod(chi, c) for c in O)
            V = sum(O[c] * eval_prod(chi, c) ** 2 for c in O)
            zs = f"{T / sqrt(V):+.2f}" if V else "n/a (identically 0)"
            out.append(f"    invisible character (roots-1)^(x{k}): sum = {T}, sum/sqrt(var) = {zs}")
        out.append("")
    # convergence and square-root scaling for the headline statistics
    out.append("== Convergence (twin primes): proportion with roots at p and p+2 for 11a1 (BRH 35/81 = 0.432099)")
    for x in xs:
        O = observed(D[(x, 0, 0)], 2, 3)
        N = sum(O.values())
        o = sum(v for c, v in O.items() if c[0] != 2 and c[1] != 2) / N
        chi = [2, 0, -1]
        T = sum(O[c] * chi[c[0]] * chi[c[1]] for c in O)
        out.append(f"  x = {x:.0e}: N = {N:>10}  obs = {o:.6f}  dev = {o - 35 / 81:+.6f}  "
                   f"(SE {sqrt(35 / 81 * 46 / 81 / N):.6f});  sum chi2(p)chi2(p+2) = {T:+d}, /sqrt(N) = {T / sqrt(N):+.2f}")
    out.append("")
    out += goldbach_report()
    txt = "\n".join(out)
    print(txt)
    open(f"../data/exp7_report_{X}.txt", "w").write(txt + "\n")


def eval_prod(chi, c):
    r = 1
    for ci in c:
        r *= chi[ci]
    return r


GB_PATHS = ("../data/exp7_goldbach_1e9.txt", "../data/exp7_goldbach_8e9.txt")


def goldbach_windows(paths=GB_PATHS):
    """Goldbach statistics by window of consecutive even N, law and Legendre class of N.

    For each window (a maximal run of the N list with step 2), each law ("root": x^3-x^2+x+1 has a
    root modulo p and q, i.e. a_p, a_q(11a1) even; "split": x^3-x-1 splits modulo p and q, i.e.
    p, q = x^2+23y^2) and each class g of N ((N/q) = 0, +1, -1), returns the number of N, the number
    n of unordered pairs, the observed proportion, the BRH prediction, the "no twist" prediction
    (that of the pattern (p, p+N)), the null-model expectation given the signs, and the null-model
    standard error. In the null model the classes of distinct primes are independent given their
    signs, with fibre probability 1/3; the variance includes the covariances from primes shared by
    different N (the V lines of exp7_goldbach.c), which binomial errors ignore."""
    import os
    rows, V = {}, {}
    for path in paths:
        if not os.path.exists(path) or os.path.getsize(path) == 0:
            continue
        for line in open(path):
            t = line.split()
            if t[0] == "G":
                rows[(int(t[1]), int(t[2]))] = list(map(int, t[3:]))
            elif t[0] == "V":
                V[(int(t[1]), int(t[2]), int(t[3]))] = (int(t[4]), int(t[5]))
    Ns = sorted({k[0] for k in rows})
    wins = []
    for N in Ns:
        if wins and N == wins[-1][-1] + 2:
            wins[-1].append(N)
        else:
            wins.append([N])
    res = []
    for w in wins:
        for Fi, law in ((0, "root"), (1, "split")):
            F = FIELDS[Fi]
            q = F["q"]
            ev = (lambda c: c[0] != 2 and c[1] != 2) if law == "root" else (lambda c: c[0] == 0 and c[1] == 0)
            for g, cl in ((0, 0), (1, 1), (2, -1)):
                sel = [N for N in w if leg(N, q) == cl]
                if not sel:
                    continue
                preds, nts = set(), set()
                obs = n = QQ = QN = NN = 0
                for N in sel:
                    E = brh_joint([(1, 0), (-1, N)], F)
                    E2 = brh_joint([(1, 0), (1, N)], F)
                    preds.add(sum(v for c, v in E.items() if ev(c)))
                    nts.add(sum(v for c, v in E2.items() if ev(c)))
                    O = {(a, b): rows[(N, Fi)][a * 3 + b] for a in range(3) for b in range(3)}
                    obs += sum(v for c, v in O.items() if ev(c)) / 2
                    n += sum(O.values()) / 2
                    QQ += (O[(0, 0)] + O[(0, 2)] + O[(2, 0)] + O[(2, 2)]) / 2
                    QN += (O[(0, 1)] + O[(2, 1)] + O[(1, 0)] + O[(1, 2)]) / 2
                    NN += O[(1, 1)] / 2
                (pr,) = preds
                (pnt,) = nts
                A1, B = V[(w[0], Fi, g)]
                if law == "split":
                    Emod, Vp, Vc = QQ / 9, QQ * 8 / 81, 2 * A1 / 81
                else:
                    Emod, Vp, Vc = QQ / 9 + QN / 3 + NN, QQ * 8 / 81 + QN * 2 / 9, 2 * B / 729
                se = sqrt(Vp + Vc) / n
                sebin = sqrt(float(pr) * (1 - float(pr)) / n)
                res.append(dict(start=w[0], width=len(w), law=law, field=Fi, q=q, cls=cl, nN=len(sel), n=n,
                                obs=obs / n, pred=pr, notwist=pnt, emod=Emod / n, se=se, sebin=sebin,
                                z=(obs / n - float(pr)) / se if se > 0 else None,
                                zfib=(obs - Emod) / sqrt(Vp + Vc) if se > 0 else None,
                                infl=se / sebin if sebin > 0 else None))
    return res


def goldbach_report():
    out = ["== Goldbach pairs N = p + q (p, q >= 5), Frobenius classes of (p, q)",
           "   z: deviation from BRH in null-model standard errors (shared primes included); "
           "zfib: the same for the fibres given the signs; infl: null-model SE / binomial SE"]
    for r in goldbach_windows():
        lab = {0: f"{r['q']} | N", 1: f"(N/{r['q']}) = +1", -1: f"(N/{r['q']}) = -1"}[r["cls"]]
        name = "a_p, a_q(11a1) even" if r["law"] == "root" else "p, q = x^2 + 23y^2"
        if r["z"] is None:
            out.append(f"  N in [{r['start']:.2e}, +{2 * r['width'] - 2}] {name:20s} {lab:14s} ({r['nN']:3d} N): "
                       f"BRH {str(r['pred']):>6} observed {r['obs']:.6f} (exact)")
            continue
        out.append(f"  N in [{r['start']:.2e}, +{2 * r['width'] - 2}] {name:20s} {lab:14s} ({r['nN']:3d} N): "
                   f"BRH {str(r['pred']):>6} = {float(r['pred']):.6f}  no twist {float(r['notwist']):.6f}  "
                   f"obs {r['obs']:.6f}  z = {r['z']:+.2f}  zfib = {r['zfib']:+.2f}  infl = {r['infl']:.2f}")
    return out


if __name__ == "__main__":
    main()
