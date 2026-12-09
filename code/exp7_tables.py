"""Experiment 7: LaTeX tables for the paper from data/exp7_frobenius_<X>.txt and data/exp7_goldbach_*.txt.

Writes conjecture/tab_exp7_events.tex, tab_exp7_fit.tex, tab_exp7_goldbach.tex, tab_exp7_invisible.tex.
"""
import sys
from fractions import Fraction as Fr
from math import sqrt
from scipy.stats import chi2
import exp7_analyze as A

X = sys.argv[1] if len(sys.argv) > 1 else "1e10"
head, D = A.parse_frob(f"../data/exp7_frobenius_{X}.txt")
xs = sorted({k[0] for k in D})
xmax = xs[-1]
F0, F1, F2, F3, F4 = A.FIELDS


def table_obs(P, Fi):
    F = A.FIELDS[Fi]
    G = A.grp(F)
    k = len(A.PATTERNS[P][1])
    O = A.observed(D[(xmax, P, Fi)], k, len(G["classes"]))
    return O, sum(O.values()), A.brh_joint(A.PATTERNS[P][1], F), A.naive_joint(k, F)


def ev_row(label, P, Fi, ev):
    O, N, E, Nv = table_obs(P, Fi)
    p = sum(v for c, v in E.items() if ev(c))
    pn = sum(v for c, v in Nv.items() if ev(c))
    o = sum(v for c, v in O.items() if ev(c)) / N
    se = sqrt(float(p) * (1 - float(p)) / N)
    return (f"{label} & ${N}$ & ${p}={float(p):.5f}$ & ${o:.5f}$ & ${(o - float(p)) / se:+.1f}$ & "
            f"${float(pn):.5f}$ & ${(o - float(pn)) / se:+.0f}$\\\\")


root = lambda F: (lambda c: all(A.grp(F)["roots"][ci] > 0 for ci in c))
split = lambda c: all(ci == 0 for ci in c)
cls = lambda *t: (lambda c: tuple(c) == t)
rows = [
    ev_row(r"11a1: $a_p,a_{p+2}$ even", 0, 0, root(F0)),
    ev_row(r"11a1: $a_p,a_{p+4}$ even", 1, 0, root(F0)),
    ev_row(r"11a1: $a_p,a_{2p+1}$ even", 3, 0, root(F0)),
    ev_row(r"11a1: $a_p,a_{p+2},a_{p+6}$ even", 4, 0, root(F0)),
    ev_row(r"$\tau(p)\equiv\tau(p+2)\equiv2$", 0, 1, split),
    ev_row(r"$\tau(p)\equiv\tau(p+2)\equiv0$", 0, 1, cls(1, 1)),
    ev_row(r"$\tau(p)\equiv\tau(p+2)\equiv-1$", 0, 1, cls(2, 2)),
    ev_row(r"$\tau(p)\equiv2,\ \tau(p+2)\equiv-1$", 0, 1, cls(0, 2)),
    ev_row(r"$p,p+2=x^2+31y^2$", 0, 3, split),
    ev_row(r"$2$ a cube mod $p$ and $p+2$", 0, 2, root(F2)),
    ev_row(r"$2$ a cube mod $p$ and $p+6$", 2, 2, root(F2)),
    ev_row(r"$x^4-x-1$: both of type $(2,2)$", 0, 4, cls(2, 2)),
]
open("../conjecture/tab_exp7_events.tex", "w").write("\n".join(rows) + "\n")

# goodness of fit: Haar given the shadows, all fields x patterns
fit_rows = []
for P, (pname, forms) in enumerate(A.PATTERNS):
    cells = []
    for Fi, F in enumerate(A.FIELDS):
        G = A.grp(F)
        O, N, E, Nv = table_obs(P, Fi)
        law = A.shadow_law(forms, F["q"])
        cst, dft = 0.0, 0
        for s, w in law.items():
            cc = [c for c in O if all(G["sign"][ci] == si for ci, si in zip(c, s))]
            Ns = sum(O[c] for c in cc)
            m = 0
            for c in cc:
                e = Fr(1)
                for ci, si in zip(c, s):
                    e *= G["cond"][si][ci]
                if e > 0:
                    cst += (O[c] - float(e) * Ns) ** 2 / (float(e) * Ns)
                    m += 1
            dft += m - 1
        cells.append(f"${chi2.sf(cst, dft):.2f}$ ({dft})" if dft > 0 else "forced")
    short = pname.split(" (")[0]
    fit_rows.append(f"{short} & " + " & ".join(cells) + "\\\\")
open("../conjecture/tab_exp7_fit.tex", "w").write("\n".join(fit_rows) + "\n")

# Goldbach: the largest window of N (near 8*10^9), with null-model standard errors (shared primes
# included, see exp7_analyze.goldbach_windows); macros summarize all windows
GBW = A.goldbach_windows()
top = max(r["start"] for r in GBW)
gl = []
for r in GBW:
    if r["start"] != top:
        continue
    lab = {0: "$0$", 1: "$+1$", -1: "$-1$"}[r["cls"]]
    what = r"11a1: $a_p,a_q$ even" if r["law"] == "root" else r"$p,q=x^2+23y^2$"
    pr, pnt = r["pred"], r["notwist"]
    zs = f"${r['z']:+.1f}$" if r["z"] is not None else ("exact" if r["obs"] == float(pr) else "VIOLATED")
    gl.append(f"{what} & $(N/{r['q']})={lab[1:-1]}$ & ${r['nN']}$ & ${int(r['n'])}$ & ${pr}={float(pr):.5f}$ & "
              f"${float(pnt):.5f}$ & ${r['obs']:.5f}$ & {zs}\\\\")
open("../conjecture/tab_exp7_goldbach.tex", "w").write("\n".join(gl) + "\n")
GBZ = [abs(r["z"]) for r in GBW if r["z"] is not None]
GBINF = [r["infl"] for r in GBW if r["z"] is not None and r["width"] >= 100]
GBNW = len({r["start"] for r in GBW})
GBNN = sum(r["nN"] for r in GBW if r["law"] == "root")

# invisible character along twin primes, by checkpoint
il = []
for x in xs:
    if x < 10 ** 7:
        continue
    m = x
    while m % 10 == 0:
        m //= 10
    if m != 1:
        continue
    vals = []
    for Fi in (0, 1, 3):
        O = A.observed(D[(x, 0, Fi)], 2, 3)
        N = sum(O.values())
        chi = [2, 0, -1]
        T = sum(O[c] * chi[c[0]] * chi[c[1]] for c in O)
        Vv = sum(O[c] * (chi[c[0]] * chi[c[1]]) ** 2 for c in O)
        vals.append(f"${T:+d}$ & ${T / sqrt(Vv):+.2f}$")
    il.append(f"$10^{{{len(str(x)) - 1}}}$ & ${sum(D[(x, 0, 0)])}$ & " + " & ".join(vals) + "\\\\")
open("../conjecture/tab_exp7_invisible.tex", "w").write("\n".join(il) + "\n")
# macros used in the text
zs, zn_big = [], []
for r in rows:
    c = [x.strip().strip("$").replace("\\\\", "").strip().strip("$") for x in r.split("&")]
    zs.append(abs(float(c[4])))
    pred = float(c[2].split("=")[1])
    if abs(pred - float(c[5])) > 1e-3:
        zn_big.append(abs(float(c[6])))
s4 = [x.strip().strip("$").replace("\\\\", "").strip().strip("$") for x in rows[-1].split("&")]
pmin = min(float(c.split("(")[0].strip().strip("$")) for r in fit_rows for c in r.rstrip("\\\\").split("&")[1:] if "forced" not in c)
k = len(str(xmax)) - 1
open("../conjecture/exp7_macros.tex", "w").write(
    f"\\newcommand{{\\XSEVEN}}{{10^{{{k}}}}}\n\\newcommand{{\\MAXZ}}{{{max(zs):.1f}}}\n\\newcommand{{\\MINP}}{{{pmin:.2f}}}\n"
    f"\\newcommand{{\\NAIVEMIN}}{{{min(zn_big):.0f}}}\n\\newcommand{{\\NAIVEMAX}}{{{max(zn_big):.0f}}}\n"
    f"\\newcommand{{\\SFOURZ}}{{{s4[4]}}}\n\\newcommand{{\\SFOURZN}}{{{s4[6]}}}\n"
    f"\\newcommand{{\\GBMAXZ}}{{{max(GBZ):.1f}}}\n\\newcommand{{\\GBINFMIN}}{{{min(GBINF):.2f}}}\n"
    f"\\newcommand{{\\GBINFMAX}}{{{max(GBINF):.2f}}}\n\\newcommand{{\\GBNWIN}}{{{GBNW}}}\n\\newcommand{{\\GBNN}}{{{GBNN}}}\n")
print(f"tables written from x <= {xmax:.0e}; {head}")
