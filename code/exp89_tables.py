"""LaTeX tables for experiments 8 and 9 (Tables 14 and 15 of the conjecture paper), from data/."""
import re


def load8(path):
    d = {}
    for line in open(path):
        if line.startswith('#'):
            continue
        h, v = line.split()
        d[int(h)] = float(v)
    return d


runs = [(8, load8('../data/exp8_artin_variance_1e8.txt')), (9, load8('../data/exp8_artin_variance_1e9.txt')),
        (10, load8('../data/exp8_artin_variance_1e10.txt'))]
hs = [2 ** j for j in (0, 4, 8, 10, 12, 14, 16, 18, 20, 22, 24)]
head = "$h$ & " + " & ".join(f"$2^{{{h.bit_length() - 1}}}$" for h in hs) + "\\\\"
rows = [f"$X=10^{{{k}}}$ & " + " & ".join(f"${d[h]:.3f}$" if h in d else "---" for h in hs) + "\\\\" for k, d in runs]
open('../conjecture/tab_exp8_variance.tex', 'w').write(head + "\n\\midrule\n" + "\n".join(rows) + "\n")
# least-squares slope of V(h)/(hX) - log X against log h beyond X^{1/2}, at X = 10^10
import math
d10 = runs[-1][1]
r10 = math.sqrt(1e10)
pts = sorted((h, v) for h, v in d10.items() if 1.3 * r10 <= h)
xs = [math.log(h) for h, v in pts]; ys = [v for h, v in pts]
mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
open('../conjecture/exp8_macros.tex', 'w').write(
    f"\\newcommand{{\\WtOneSlope}}{{{slope:.2f}}}\n\\newcommand{{\\WtOneSlopeN}}{{{len(pts)}}}\n"
    f"\\newcommand{{\\WtOneSlopeHmin}}{{{pts[0][0] / r10:.1f}}}\n\\newcommand{{\\WtOneSlopeHmax}}{{{pts[-1][0] / r10:.0f}}}\n")
print("least-squares slope", round(slope, 3), "over", len(pts), "points", pts[0][0] / r10, pts[-1][0] / r10)

X9 = 1000000000
rows9 = []
for line in open(f'../data/exp9_geodesics_X{X9}_L1000.txt'):
    if line.startswith('('):
        h = int(re.search(r"p\+\s*(\d+)\)", line).group(1))
        n = int(re.search(r"pairs\s+(\d+)", line).group(1))
        emp = float(re.search(r"coupling emp ([\d.]+)", line).group(1))
        sej = float(re.search(r"jackknife ([\d.]+)\)", line).group(1))
        pr = float(re.search(r"pred ([\d.]+)", line).group(1))
        zj = float(re.search(r"jackknife z = ([+\-\d.]+)", line).group(1))
        rows9.append(f"${h}$ & ${n}$ & ${pr:.4f}$ & ${emp:.4f}\\pm{sej:.4f}$ & ${zj:+.1f}$\\\\")
open('../conjecture/tab_exp9_geodesics.tex', 'w').write("\n".join(rows9) + "\n")
print(head); print("\n".join(rows)); print("\n".join(rows9))
