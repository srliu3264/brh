"""LaTeX tables for Experiments 1, 2, 3 and 6 at large scale, generated from the data files.

Writes conjecture/tab_exp1_pairs.tex, tab_exp2_forcing.tex, tab_exp3_classno.tex and
tab_exp6_variance.tex (table bodies, input inside the tabular environments of appendix.tex),
and conjecture/large_macros.tex (numbers quoted in the text).
Usage: python3 tables_large.py
"""
import re
from math import sqrt

OUT = "../conjecture/"
macros = []


def mac(name, val):
    macros.append(f"\\newcommand{{\\{name}}}{{{val}}}")


def fz(z):
    """A z-value with one decimal, without a negative zero."""
    v = f"{float(z):+.1f}"
    return "0.0" if v in ("+0.0", "-0.0") else v


def tex_int(n):
    s = f"{n:,}".replace(",", "\\,")
    return s


# ---------- Experiment 6: degree-two variance ----------
X6 = 10**9
rows6 = {}
cur = None
diag6 = {}
for line in open(f"../data/exp6_degree2_variance_X{X6}.txt"):
    m = re.match(r"(\w+): diag/X - log X = ([-+0-9.]+)", line)
    if m:
        cur = m.group(1); rows6[cur] = {}; diag6[cur] = float(m.group(2)); continue
    m = re.match(r"\s+h=\s*(\d+)\s+V/\(hX\) - log X = ([-+0-9.]+)", line)
    if m:
        rows6[cur][int(m.group(1))] = float(m.group(2))
hs6 = [10, 100, 1000, 3000, 10000, 30000, 100000, 1000000, 10000000]
hlab = {10: "$10$", 100: "$10^2$", 1000: "$10^3$", 3000: "$3\\cdot10^3$", 10000: "$10^4$", 30000: "$3\\cdot10^4$",
        100000: "$10^5$", 1000000: "$10^6$", 10000000: "$10^7$"}
t = ["$h$ & " + " & ".join(hlab[h] for h in hs6) + "\\\\", "\\midrule"]
for lab in ("11a1", "37a1"):
    t.append(f"${lab}$ & " + " & ".join(f"${rows6[lab][h]:.2f}$" for h in hs6) + "\\\\")
open(OUT + "tab_exp6_variance.tex", "w").write("\n".join(t) + "\n")
mac("DiagElevenA", f"{diag6['11a1']:.4f}")
mac("DiagThirtySevenA", f"{diag6['37a1']:.4f}")
small = [rows6[l][h] for l in ("11a1", "37a1") for h in (10, 30, 100, 300, 1000)]
mac("DegTwoMin", f"{min(small):.3f}"); mac("DegTwoMax", f"{max(small):.3f}")
import math
for lab, nm in (("11a1", "Eleven"), ("37a1", "ThirtySeven")):
    sl = (rows6[lab][10000000] - rows6[lab][100000]) / math.log(100)
    mac(f"DegTwoSlope{nm}", f"{sl:.2f}")

# ---------- Experiment 1: parities along (p, p+h) and Sato-Tate moments ----------
X1 = 10**9
pairs1, st1 = [], {}
for line in open(f"../data/exp1_parity_X{X1}.txt"):
    m = re.match(r"pairs \(p,p\+(\d+)\): P\(both even\)\s+empirical=([0-9.]+) predicted=([0-9.]+) \((\S+)\) SE=([0-9.]+) z=([-+0-9.]+) independence=([0-9.]+) n=(\d+)", line)
    if m:
        pairs1.append((int(m.group(1)), float(m.group(2)), float(m.group(3)), m.group(4), float(m.group(5)),
                       float(m.group(6)), float(m.group(7)), int(m.group(8))))
    m = re.match(r"Sato-Tate along twins: E\[(\w+)\] = ([-+0-9.]+)\s+SE ([0-9.]+)\s+z ([-+0-9.]+)\s+n=(\d+)", line)
    if m:
        st1[m.group(1)] = (float(m.group(2)), float(m.group(3)), float(m.group(4)), int(m.group(5)))
t = []
for h, o, p, frac, se, z, ind, n in pairs1:
    a, b = frac.split("/")
    t.append(f"$(p,p+{h})$ & ${tex_int(n)}$ & ${o:.5f}$ & ${a}/{b}={p:.5f}$ & ${fz(z)}$ & ${ind:.5f}$\\\\")
t.append("\\midrule")
u = st1
t.append("\\multicolumn{6}{l}{twins: $\\ \\mathbb E[U_1(x_p)U_1(x_{p+2})]=" + f"{u['U1U1'][0]:+.4f}" + "$, $\\mathbb E[U_2(x_p)]="
         + f"{u['U2'][0]:+.4f}" + "$, $\\mathbb E[U_2(x_p)U_2(x_{p+2})]=" + f"{u['U2U2'][0]:+.4f}" + "$}\\\\")
t.append("\\multicolumn{6}{l}{\\phantom{twins: }\\ (standard errors " + f"${u['U1U1'][1]:.4f}$, ${u['U2'][1]:.4f}$, ${u['U2U2'][1]:.4f}$; "
         + f"$z={u['U1U1'][2]:+.1f},\\ {u['U2'][2]:+.1f},\\ {u['U2U2'][2]:+.1f}$)" + "}\\\\")
open(OUT + "tab_exp1_pairs.tex", "w").write("\n".join(t) + "\n")
mac("ExpOneMaxZ", f"{max(abs(r[5]) for r in pairs1):.1f}")
mac("ExpOneTwins", tex_int(pairs1[0][7]))

# ---------- Experiment 3: class numbers ----------
X3 = 10**9
hl3, gb3 = [], []
for line in open(f"../data/exp3_classnumber_X{X3}_L1000.txt"):
    m = re.match(r"HL pairs \(p,p\+\s*(\d+)\) n=\s*(\d+): E\[L1 L2\] emp=([0-9.]+) pred=([0-9.]+) \(SE ([0-9.]+), z ([-+0-9.]+)\).*corr\. ratio emp=([0-9.]+) pred=([0-9.]+) \(SE ([0-9.]+), z ([-+0-9.]+)\)", line)
    if m:
        hl3.append(tuple(m.groups()))
    m = re.match(r"Goldbach N=(\d+) n=(\d+): E\[L\(p\)L\(N-p\)\] emp=([0-9.]+) pred=([0-9.]+) \(SE ([0-9.]+), z ([-+0-9.]+)\).*corr\. ratio emp=([0-9.]+) pred=([0-9.]+) \(SE ([0-9.]+), z ([-+0-9.]+)\)", line)
    if m:
        gb3.append(tuple(m.groups()))
    m = re.match(r"all primes in \(L,X\]: mean L_L\(1,chi_p\*\) = ([0-9.]+)", line)
    if m:
        mac("ClassMeanAll", m.group(1))


def factor_tex(N):
    from sympy import factorint
    f = factorint(N)
    return "\\cdot".join(f"{p}^{{{e}}}" if e > 1 else f"{p}" for p, e in sorted(f.items()))


t = []
for h, n, e, p, se, z, ke, kp, kse, kz in hl3:
    t.append(f"$(p,p+{h})$ & ${tex_int(int(n))}$ & ${e}$ & ${p}$ & ${fz(z)}$ & ${ke}$ & ${kp}$ & ${fz(kz)}$\\\\")
t.append("\\midrule")
for N, n, e, p, se, z, ke, kp, kse, kz in gb3:
    t.append(f"$N={factor_tex(int(N))}$ & ${tex_int(int(n))}$ & ${e}$ & ${p}$ & ${fz(z)}$ & ${ke}$ & ${kp}$ & ${fz(kz)}$\\\\")
open(OUT + "tab_exp3_classno.tex", "w").write("\n".join(t) + "\n")
allz3 = [float(r[5]) for r in hl3] + [float(r[9]) for r in hl3] + [float(r[5]) for r in gb3] + [float(r[9]) for r in gb3]
mac("ClassMaxZ", f"{max(abs(z) for z in allz3):.1f}")
mac("ClassHLMaxZ", f"{max(abs(float(r[9])) for r in hl3):.1f}")
# the N^(-1/2) secondary term of kappa_N (scaling mode of exp3): N = m * 9699690
import statistics
sc = []
for line in open("../data/exp3_kappa_scaling_X1000000000_L100.txt"):
    m = re.match(r"N =\s*(\d+) \* (\d+) = \s*(\d+) \(N mod 8 = (\d)\).*rel dev \* sqrt\(N\) = ([-+0-9.]+) \+- ([0-9.]+)", line)
    if m:
        sc.append(dict(m=int(m.group(1)), base=int(m.group(2)), N=int(m.group(3)), r8=int(m.group(4)),
                       c=float(m.group(5)), e=float(m.group(6))))
fam = [r for r in sc if r["base"] == 9699690 and r["r8"] == 0 and r["N"] % 23]
cs = [r["c"] for r in fam]
mac("KapFamCount", f"{len(fam)}")
mac("KapFamMean", f"{statistics.mean(cs):.1f}"); mac("KapFamSD", f"{statistics.stdev(cs):.1f}")
mac("KapFamMin", f"{min(cs):.1f}"); mac("KapFamMax", f"{max(cs):.1f}")
assert all(c < 0 for c in cs)
mac("KapFamNmin", f"{min(r['N'] for r in fam):.1e}".replace("e+0", "\\cdot10^{") + "}")
mac("KapFamNmax", f"{max(r['N'] for r in fam):.1e}".replace("e+0", "\\cdot10^{") + "}")
mac("KapFamSE", f"{statistics.mean(r['e'] for r in fam):.0f}")
mac("KapFamChi", f"{sum(((c - statistics.mean(cs)) / r['e']) ** 2 for c, r in zip(cs, fam)):.1f}")
for r8, nm in ((2, "Two"), (4, "Four"), (6, "Six")):
    v = [r["c"] for r in sc if r["base"] == 9699690 and r["r8"] == r8 and r["N"] % 23]
    mac(f"KapMean{nm}", f"{statistics.mean(v):+.1f}")
    mac(f"KapNeg{nm}", f"{sum(x < 0 for x in v)}"); mac(f"KapCount{nm}", f"{len(v)}")
# power-law fit rel dev = A N^(-beta) over the family, with the jackknife errors (weighted least squares)
fr = []
for line in open("../data/exp3_kappa_scaling_X1000000000_L100.txt"):
    m = re.match(r"N =\s*(\d+) \* (\d+) = \s*(\d+) \(N mod 8 = (\d)\).*kappa emp ([\d.]+) pred ([\d.]+) \(SE ([\d.]+),", line)
    if m and int(m.group(2)) == 9699690 and int(m.group(4)) == 0 and int(m.group(3)) % 23:
        Nn, ke, kp, se = int(m.group(3)), float(m.group(5)), float(m.group(6)), float(m.group(7))
        fr.append((Nn, ke / kp - 1, se / kp))
def chi2_beta(b):
    a = [Nn ** (-b) for Nn, r, e in fr]
    A = sum(r * ai / e ** 2 for (Nn, r, e), ai in zip(fr, a)) / sum(ai ** 2 / e ** 2 for (Nn, r, e), ai in zip(fr, a))
    return sum(((r - A * ai) / e) ** 2 for (Nn, r, e), ai in zip(fr, a))
grid = [i / 1000 for i in range(-500, 1501)]
chis = [chi2_beta(b) for b in grid]
cmin = min(chis); bhat = grid[chis.index(cmin)]
inside = [b for b, c in zip(grid, chis) if c <= cmin + 1]
mac("KapBeta", f"{bhat:.2f}"); mac("KapBetaLo", f"{min(inside):.2f}"); mac("KapBetaHi", f"{max(inside):.2f}")
mac("KapBetaDchi", f"{chi2_beta(0.0) - cmin:.0f}")
mac("KapFamRange", f"{max(Nn for Nn, r, e in fr) / min(Nn for Nn, r, e in fr):.0f}")
pm = [r for r in sc if r["base"] == 223092870 and r["N"] % 8 == 0]
mac("KapPrimorialC", f"{pm[0]['c']:.1f}")

# ---------- Experiment 2: forcing along n^2 + c ----------
N2 = 10**7
blocks, cur = {}, None
for line in open(f"../data/exp2_forcing_N{N2}.txt"):
    m = re.match(r"=== pattern n\^2\+(\d+), n<=\d+: (\d+) primes", line)
    if m:
        cur = int(m.group(1)); blocks[cur] = {"n": int(m.group(2))}; continue
    m = re.match(r"\s+P\(2 is a cube mod p\) = ([0-9.]+)\s+\(SE ([0-9.]+)\)", line)
    if m:
        blocks[cur]["cube"] = float(m.group(1)); blocks[cur]["cubese"] = float(m.group(2))
    m = re.match(r"\s+11a1: P\(a_p even\) = ([0-9.]+)\s+AHH prediction (\S+) = ([0-9.]+)\s+\(z = ([-+0-9.]+)\)", line)
    if m:
        blocks[cur]["even"] = float(m.group(1)); blocks[cur]["evpred"] = m.group(2); blocks[cur]["evz"] = float(m.group(4))
    m = re.match(r"\s+11a1 Sato-Tate moments E\[U_k\(x_p\)\], k=1..4: (.*?)\s+\(1/sqrt\(#\)=([0-9.]+)\)", line)
    if m:
        vals = [float(v) for v in m.group(1).split(",")]
        blocks[cur]["stmax"] = max(abs(v) for v in vals); blocks[cur]["stse"] = float(m.group(2))
    m = re.match(r"\s+32a \(CM Z\[i\]\): #a_p in \[-6,6\] = (\d+)/(\d+) (\{.*?\});", line)
    if m:
        blocks[cur]["a32"] = eval(m.group(3)); blocks[cur]["a32n"] = int(m.group(2))
cs = (1, 3, 27)
assert set(blocks[1]["a32"]) == {2, -2} and sum(blocks[1]["a32"].values()) == blocks[1]["n"]
assert blocks[3]["a32"] == {0: blocks[3]["n"]} and blocks[27]["a32"] == {0: blocks[27]["n"]}
assert blocks[3]["cube"] == 0 and blocks[27]["cube"] == 1
t = ["number of primes & " + " & ".join(f"${tex_int(blocks[c]['n'])}$" for c in cs) + "\\\\",
     f"$2$ a cube mod $p$: observed & ${blocks[1]['cube']:.5f}$ & $0$ & $1$\\\\",
     "\\phantom{$2$ a cube mod $p$:} predicted & $7/9=0.77778$ & $0$ (forced) & $1$ (forced)\\\\",
     "$a_p(11a1)$ even: observed & " + " & ".join(f"${blocks[c]['even']:.5f}$" for c in cs) + "\\\\",
     "\\phantom{$a_p(11a1)$ even:} predicted & $23/33=0.69697$ & $23/33$ & $23/33$\\\\",
     "\\phantom{$a_p(11a1)$ even:} $z$ & " + " & ".join(f"${fz(blocks[c]['evz'])}$" for c in cs) + "\\\\",
     "$\\max_{k\\le4}|\\mathbb E\\,U_k(x_p(11a1))|$ & " + " & ".join(f"${blocks[c]['stmax']:.4f}$" for c in cs) + "\\\\",
     "$a_p(32a)$ & $\\pm2$ (forced)$^{(a)}$ & $0$ (forced) & $0$ (forced)\\\\",
     "$\\lim x_p(27a1)$ & not forced$^{(b)}$ & $\\pm\\frac12$ (forced)$^{(c)}$ & $\\mp1$ (forced)$^{(c)}$\\\\"]
for c in cs:
    assert blocks[c]["evpred"] == "23/33"
open(OUT + "tab_exp2_forcing.tex", "w").write("\n".join(t) + "\n")
mac("ForceNone", tex_int(blocks[1]["n"]))
mac("ForceSTmaxZ", f"{max(blocks[c]['stmax'] / blocks[c]['stse'] for c in cs):.1f}")
mac("ForceSTse", f"{max(blocks[c]['stse'] for c in cs):.4f}")
mac("ForceCubeZ", fz((blocks[1]["cube"] - 7 / 9) / sqrt((7 / 9) * (2 / 9) / blocks[1]["n"])))

open(OUT + "large_macros.tex", "w").write("\n".join(macros) + "\n")
print("\n".join(macros))
