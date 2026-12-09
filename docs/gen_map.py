"""Generate docs/brh-map.html: theorems of the BRH paper, what BRH implies, and dependency DAGs."""
import html
import pathlib

E = html.escape
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "brh-map.html"

# status: ok = formalized in Lean, part = partly formalized, no = not formalized,
# blk = not formalized and blocked by missing Mathlib theory
CHIP = {"ok": "Lean-checked", "part": "partly in Lean", "no": "not formalized", "blk": "blocked in Mathlib"}

FONT = 12.5
CW = 6.9  # average character width at FONT


def node_box(n):
    lines = n["t"].split("\n")
    w = max(len(s) for s in lines) * CW + 22
    h = 24 + 15 * (len(lines) - 1)
    return lines, max(w, n.get("minw", 0)), h


def svg_dag(nodes, edges, W, H, label, notes=()):
    """nodes: dict id -> {x, y (centre), t, s}; edges: (a, b, kind, status, label)."""
    geo = {}
    for k, n in nodes.items():
        lines, w, h = node_box(n)
        x = n["x"]
        geo[k] = (x, n["y"] - h / 2, w, h, lines)
    parts = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="{E(label)}">',
             '<defs>'
             '<marker id="ag" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="var(--okline)"/></marker>'
             '<marker id="an" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="var(--noline)"/></marker>'
             '</defs>']
    for (a, b, kind, st, lab) in edges:
        xa, ya, wa, ha, _ = geo[a]
        xb, yb, wb, hb, _ = geo[b]
        if kind.startswith("v"):  # vertical edge between nodes sharing a left edge
            xv = min(xa, xb) + 30
            if ya < yb:
                y1, y2 = ya + ha, yb
            else:
                y1, y2 = ya, yb + hb
            x1 = x2 = xv
            d = f"M{xv:.1f},{y1:.1f} L{xv:.1f},{y2 + (-2 if y2 > y1 else 2):.1f}"
            mx, my = xv + 8, (y1 + y2) / 2 + 4
        elif kind.startswith("arc"):  # from the top of a to the left side of b, above a row
            x1, y1 = xa + wa / 2, ya
            x2, y2 = xb, yb + hb / 2
            d = f"M{x1:.1f},{y1:.1f} C{x1:.1f},{y2:.1f} {x1 + 60:.1f},{y2:.1f} {x1 + 120:.1f},{y2:.1f} L{x2 - 2:.1f},{y2:.1f}"
            mx, my = (x1 + x2) / 2, y2 - 8
        else:
            x1, y1 = xa + wa, ya + ha / 2
            x2, y2 = xb, yb + hb / 2
            c = max(30, (x2 - x1) * 0.5)
            d = f"M{x1:.1f},{y1:.1f} C{x1 + c:.1f},{y1:.1f} {x2 - c:.1f},{y2:.1f} {x2 - 2:.1f},{y2:.1f}"
            mx, my = (x1 + x2) / 2, (y1 + y2) / 2 - 5
        col = "var(--okline)" if st == "ok" else "var(--noline)"
        mk = "ag" if st == "ok" else "an"
        dash = ' stroke-dasharray="2 4" stroke-linecap="round"' if "inst" in kind else (' stroke-dasharray="6 4"' if ("copy" in kind or "arc" in kind) else "")
        both = f' marker-start="url(#{mk})"' if "both" in kind else ""
        parts.append(f'<path d="{d}" fill="none" stroke="{col}" stroke-width="1.6"{dash} marker-end="url(#{mk})"{both}/>')
        if lab:
            lx, ly = lab[1] if isinstance(lab, tuple) else (mx, my)
            txt = lab[0] if isinstance(lab, tuple) else lab
            anc = lab[2] if isinstance(lab, tuple) and len(lab) > 2 else ("start" if kind.startswith("v") else "middle")
            parts.append(f'<text x="{lx:.1f}" y="{ly:.1f}" class="el" text-anchor="{anc}">{E(txt)}</text>')
    for k, (x, y, w, h, lines) in geo.items():
        s = nodes[k]["s"]
        extra = ' stroke-dasharray="5 3"' if s == "blk" else ""
        parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="6" class="n-{s}"{extra}/>')
        for i, ln in enumerate(lines):
            parts.append(f'<text x="{x + w / 2:.1f}" y="{y + 16 + 15 * i:.1f}" text-anchor="middle" class="nt">{E(ln)}</text>')
    for (x, y, txt, cls) in notes:
        parts.append(f'<text x="{x}" y="{y}" class="{cls}">{E(txt)}</text>')
    parts.append("</svg>")
    return "".join(parts)


# ---------------------------------------------------------------- Figure 1: implications
X0, X1, X2 = 16, 350, 650
f1n = {
    "a1": dict(x=X0, y=58, t="Prime side, trivial datum", s="ok"),
    "a2": dict(x=X0, y=118, t="Square-root form, trivial datum", s="ok"),
    "a3": dict(x=X0, y=188, t="Prime side, cyclotomic data", s="ok"),
    "a4": dict(x=X0, y=248, t="Square-root form, cyclotomic data", s="ok"),
    "a5": dict(x=X0, y=318, t="Square-root form,\nGalois/automorphic data", s="part"),
    "a6": dict(x=X0, y=404, t="Polynomial patterns", s="ok"),
    "a7": dict(x=X0, y=464, t="FD2 (Chebotarev–Sato–Tate)", s="ok"),
    "a8": dict(x=X0, y=530, t="Zero side (II)", s="part"),
    "b1": dict(x=X1, y=58, t="Hardy–Littlewood", s="ok"),
    "b3": dict(x=X1, y=118, t="θ(x) = x + O(x^½+ε)", s="ok"),
    "b2": dict(x=X1, y=188, t="Hardy–Littlewood\nin progressions", s="ok"),
    "b4": dict(x=X1, y=248, t="θ(x, χ) = O(x^½+ε)", s="ok"),
    "b5": dict(x=X1, y=318, t="Square-root Chebotarev", s="no"),
    "t1": dict(x=X2, y=18, t="Twin primes", s="ok"),
    "t2": dict(x=X2, y=50, t="de Polignac (consecutive)", s="ok"),
    "t3": dict(x=X2, y=82, t="Prime k-tuples, Dickson", s="ok"),
    "t4": dict(x=X2, y=114, t="Goldbach, large even N", s="ok"),
    "t5": dict(x=X2, y=168, t="Riemann Hypothesis", s="ok"),
    "t6": dict(x=X2, y=248, t="GRH, Dirichlet L-functions", s="ok"),
    "t7": dict(x=X2, y=318, t="GRH, Artin & automorphic", s="no"),
    "t8": dict(x=X2, y=384, t="Bateman–Horn", s="ok"),
    "t9": dict(x=X2, y=424, t="Schinzel's Hypothesis H", s="part"),
    "t10": dict(x=X2, y=464, t="Chebotarev, Sato–Tate in APs", s="ok"),
    "t11": dict(x=X2, y=510, t="Montgomery pair correlation", s="ok"),
    "t12": dict(x=X2, y=550, t="Katz–Sarnak, moments", s="ok"),
}
f1e = [
    ("a1", "b1", "p", "ok", ("measure is a probability", (X0 + 268, 44))),
    ("a2", "b3", "p", "ok", ("pattern ψ(n) = n", (X0 + 286, 108))),
    ("a3", "b2", "p", "ok", ("point masses", (X0 + 280, 176))),
    ("a4", "b4", "p", "ok", ("test χ", (X0 + 286, 238))),
    ("a5", "b5", "p", "no", ""),
    ("b1", "t1", "p", "ok", ""), ("b1", "t2", "p", "ok", ""), ("b1", "t3", "p", "ok", ""),
    ("b1", "t4", "p", "ok", ""),
    ("b3", "t5", "p", "ok", ("no zeros, Re s > ½", (X1 + 222, 190))),
    ("b4", "t6", "p", "ok", ("functional equation", (X1 + 232, 238))),
    ("t5", "t6", "v", "ok", ("trivial character", (X2 + 40, 212), "start")),
    ("b5", "t7", "p", "no", ("Prop. 3.1", (X1 + 236, 308))),
    ("a6", "t8", "inst", "ok", ("instance", (X0 + 420, 384))),
    ("t8", "t9", "v", "part", ("if its constants are > 0", (X2 + 40, 408), "start")),
    ("a7", "t10", "inst", "ok", ("built in", (X0 + 420, 454))),
    ("a8", "t11", "inst", "ok", ("instances", (X0 + 420, 503))),
    ("a8", "t12", "inst", "ok", ""),
]
fig1 = svg_dag(f1n, f1e, 1000, 580,
               "Dependency graph from the parts of the BRH Conjecture to the famous conjectures; green parts are checked in Lean.",
               notes=[(X0, 14, "BRH Conjecture: parts used", "hd"), (X1, 14, "Proved in Lean from BRH", "hd"),
                      (X2 + 206, 70, "via singular series > 0", "el")])

# ---------------------------------------------------------------- Figure 2: paper results
C0, C1, C2, C3 = 16, 262, 560, 840
f2n = {
    "d1": dict(x=C0, y=88, t="Patterns, HL measure (2.1–2.2)", s="ok"),
    "d3": dict(x=C0, y=188, t="Entangled measure (2.6)", s="ok"),
    "d2": dict(x=C0, y=268, t="Frobenius data, shadow (2.3)", s="ok"),
    "d5": dict(x=C0, y=358, t="Polynomial patterns (§2.5)", s="part"),
    "d6": dict(x=C0, y=426, t="Pattern families (2.9)", s="part"),
    "d7": dict(x=C0, y=488, t="Pattern Goursat (4.1)", s="blk"),
    "d8": dict(x=C0, y=548, t="Cohomological AHH (4.3)", s="blk"),
    "r81": dict(x=C1, y=46, t="Pair correlation, α < 2 (3.10)\nassuming RH and HL", s="no"),
    "r82": dict(x=C1, y=98, t="Decorated M–S 3.11", s="no"),
    "r218": dict(x=C1, y=140, t="Goldbach reciprocity 2.18", s="part"),
    "r27": dict(x=C1, y=188, t="Structure lemma 2.7", s="part"),
    "r220": dict(x=C1, y=232, t="Functoriality 2.20", s="no"),
    "r52": dict(x=C1, y=276, t="Twins not Frobenian 3.3", s="blk"),
    "r28": dict(x=C1, y=328, t="Forcing theorem 2.8", s="blk"),
    "r61": dict(x=C1, y=370, t="BH via class numbers 3.6", s="no"),
    "r210": dict(x=C1, y=426, t="Local measures 2.10\nassuming HL in APs", s="no"),
    "r102": dict(x=C1, y=488, t="Goursat ⇒ AHH 4.2", s="blk"),
    "r103": dict(x=C1, y=548, t="4.3 ⇒ AHH over F_q[T]\n(the deduction)", s="ok"),
    "r219": dict(x=C2, y=140, t="Goldbach vs HL signs 2.19\nassuming AHH", s="ok"),
    "r216": dict(x=C2, y=196, t="Non-abelian invisibility 2.16\nassuming AHH", s="part"),
    "r41": dict(x=C2, y=252, t="One-point AHH ⇒ GRH 3.1", s="part"),
    "r63": dict(x=C2, y=328, t="Archimedean forcing 3.8", s="blk"),
    "r62": dict(x=C2, y=370, t="Unforced statistics 3.7", s="no"),
    "r53": dict(x=C3, y=140, t="11a1 predictions (3.2), (3.3)", s="ok"),
    "r217": dict(x=C3, y=196, t="Sato–Tate independence\n2.17", s="no"),
    "r83": dict(x=C3, y=256, t="Degree-two diagonal\nregime 3.12", s="no"),
}
f2e = [
    ("d1", "r81", "p", "no", ""), ("d1", "r82", "p", "no", ""), ("d1", "r218", "p", "ok", ""),
    ("d3", "r218", "p", "no", ""), ("d3", "r27", "p", "ok", ""), ("d3", "r220", "p", "no", ""),
    ("d2", "r220", "p", "no", ""), ("d2", "r52", "p", "no", ""),
    ("d5", "r28", "p", "no", ""), ("d5", "r61", "p", "no", ""), ("d6", "r210", "p", "no", ""),
    ("d7", "r102", "p", "no", ""), ("d8", "r103", "p", "ok", ""),
    ("r218", "r219", "p", "no", ""), ("d3", "r219", "p", "ok", ""), ("r27", "r216", "p", "ok", ""), ("r27", "r41", "p", "no", ""),
    ("r27", "r53", "p", "ok", ""),
    ("r28", "r63", "p", "no", ""), ("r28", "r62", "p", "no", ""),
    ("r219", "r53", "p", "no", ""), ("r216", "r217", "p", "no", ""), ("r216", "r83", "p", "no", ""),
]
fig2 = svg_dag(f2n, f2e, 1080, 578,
               "Dependency graph of the results proved in the paper; green and yellow parts are in Lean.",
               notes=[(C0, 14, "Definitions", "hd"), (C1, 14, "Results", "hd"),
                      (C2, 14, "Results using results", "hd"), (C3, 14, "Corollaries and examples", "hd")])

# ---------------------------------------------------------------- Figure 3: Lean modules
L = [16, 136, 250, 360, 470, 580, 700, 830, 950, 1080]
f3n = {
    "st": dict(x=L[0], y=70, t="Statement", s="ok"),
    "tr": dict(x=L[1], y=70, t="Trivial", s="ok"),
    "sg": dict(x=L[2], y=70, t="Singular", s="ok"),
    "ad": dict(x=L[3], y=70, t="Additive", s="ok"),
    "dk": dict(x=L[4], y=70, t="Dickson", s="ok"),
    "pg": dict(x=L[5], y=70, t="Polignac", s="ok"),
    "me": dict(x=L[2], y=160, t="Mellin", s="ok"),
    "rh": dict(x=L[4], y=160, t="RH", s="ok"),
    "br": dict(x=L[5], y=160, t="Bridge", s="ok"),
    "cy": dict(x=L[6], y=160, t="Cyclotomic", s="ok"),
    "gr": dict(x=L[7], y=160, t="GRH", s="ok"),
    "so": dict(x=L[8], y=70, t="Solution", s="ok"),
    "mn": dict(x=L[8], y=160, t="Main", s="ok"),
    "vf": dict(x=L[9], y=115, t="Verify", s="ok"),
    "ch": dict(x=L[8], y=-2 + 18, t="Challenge", s="part"),
    "fd": dict(x=L[6], y=250, t="FiniteData", s="ok"),
    "s3": dict(x=L[7], y=250, t="S3Datum", s="ok"),
    "la": dict(x=L[8], y=250, t="Laws", s="ok"),
    "co": dict(x=L[9], y=250, t="Constants", s="ok"),
    "su": dict(x=L[9], y=318, t="Structure", s="ok"),
    "gc": dict(x=L[9], y=386, t="GoldbachCharacters", s="ok"),
    "lf": dict(x=L[9], y=446, t="Lefschetz", s="ok"),
}
f3e = [
    ("st", "tr", "p", "ok", ""), ("tr", "sg", "p", "ok", ""), ("sg", "ad", "p", "ok", ""),
    ("ad", "dk", "p", "ok", ""), ("dk", "pg", "p", "ok", ""), ("ad", "rh", "p", "ok", ""),
    ("me", "rh", "p", "ok", ""), ("rh", "br", "p", "ok", ""), ("br", "cy", "p", "ok", ""),
    ("cy", "gr", "p", "ok", ""), ("pg", "so", "p", "ok", ""), ("gr", "so", "p", "ok", ""),
    ("gr", "mn", "p", "ok", ""), ("dk", "mn", "p", "ok", ""), ("so", "vf", "p", "ok", ""),
    ("mn", "vf", "p", "ok", ""),
    ("cy", "fd", "v", "ok", ""), ("fd", "s3", "p", "ok", ""), ("s3", "la", "p", "ok", ""),
    ("la", "co", "p", "ok", ""), ("co", "su", "v", "ok", ""), ("su", "gc", "v", "ok", ""),
    ("st", "ch", "arc", "no", ("verbatim copy of the definitions", (470, 13))),
    ("ch", "so", "v-copy-both", "no", ("Comparator", (L[8] + 92, 46))),
]
f3n["ch"]["y"] = 22
fig3 = svg_dag(f3n, f3e, 1250, 476,
               "Import graph of the Lean modules; Challenge.lean is compared with Solution.lean by lake comparator.",
               notes=[(L[6] + 42, 214, "Predictions (BRH ⇒ new predictions, structural theorems)", "hd")])

# ---------------------------------------------------------------- tables
implications = [
    ("Riemann Hypothesis", "Square-root form of (I) for the trivial datum gives θ(x) = x + O(x^{1/2+ε}); Mellin continuation of −ζ′/ζ − ζ and the functional equation.", "ok", "BRH_implies_RiemannHypothesis"),
    ("GRH for Dirichlet L-functions", "Square-root form for the cyclotomic data, tested on χ; reduction to primitive characters and their functional equation.", "ok", "BRH_implies_GRH"),
    ("GRH for Artin and automorphic L-functions", "Same argument (Prop. 3.1), given meromorphic continuation. Mathlib has no Artin or automorphic L-functions.", "blk", "—"),
    ("Hardy–Littlewood (linear patterns)", "Instance of (I) for the trivial datum: its entangled measure is a probability measure.", "ok", "BRH_implies_HardyLittlewood"),
    ("Hardy–Littlewood in arithmetic progressions", "Instance of (I) for the cyclotomic data: coset Haar measures are point masses.", "ok", "BRH_implies_HardyLittlewoodAP"),
    ("Twin primes", "From Hardy–Littlewood: the singular series of (n, n+2) is at least 1.", "ok", "BRH_implies_TwinPrime"),
    ("de Polignac (consecutive primes)", "Pair sums ≥ x/2 against O(x) triple sums. The paper lists Polignac as an instance; the consecutive-prime proof was added in Lean.", "ok", "BRH_implies_Polignac"),
    ("Prime k-tuples, Dickson", "Singular series of admissible linear forms converges to a positive limit.", "ok", "BRH_implies_PrimeTuples, BRH_implies_Dickson"),
    ("Goldbach, all large even N", "Singular series of (n, N−n) is at least 1, uniformly in N.", "ok", "BRH_implies_GoldbachForLargeEven"),
    ("Chebotarev, Sato–Tate, Dirichlet in progressions", "Built into the definition of a Frobenius datum (FD2).", "ok", "BRH_implies_ChebotarevSatoTate (instance)"),
    ("Bateman–Horn", "Instance of (I), trivial datum.", "ok", "BRH_implies_BatemanHorn (instance)"),
    ("Schinzel's Hypothesis H, primes n²+1", "From Bateman–Horn once its constants are positive; that needs the prime ideal theorem, not in Mathlib.", "part", "BRH_implies_SchinzelH_of_positive_constants"),
    ("Montgomery pair correlation, GUE", "Axiom of (II). From (I) under RH, rigorous only for α < 2 (Prop. 3.10, classical).", "part", "BRH_implies_MontgomeryPairCorrelation (instance)"),
    ("Katz–Sarnak, CFKRS moments", "Axioms of (II), at leading order; the CFZ ratios conjecture is not stated in Lean.", "part", "BRH_implies_KatzSarnak (instance)"),
    ("Degree-one variance with conductor", "Rigorous from (I) (Thm. 3.11, decorated Montgomery–Soundararajan).", "no", "—"),
    ("Degree-two diagonal regime", "Rigorous for H ≤ x^{1/2−2ε} (Prop. 3.12).", "no", "—"),
    ("Lang–Trotter, Koblitz", "Heuristic only: point masses are outside (I) (Rem. 3.9).", "no", "not an implication"),
]
paper = [
    ("Lemma 2.7", "Structure of the entangled measure: invariance, image = Hardy–Littlewood law, integral formula, one-point case is Haar.", "immediate from definitions", "part", "Integral formula proved for every finite datum (integral_entangled_finite) and for the trivial and cyclotomic data; invariance not yet."),
    ("Theorem 2.8", "Forcing: for prime values f(n) = p, the Artin symbol at (n − θ) is the Artin map of n − θ and depends only on n mod m₀.", "class field theory", "blk", "Needs global class field theory (Artin map)."),
    ("Prop. 2.10", "Local measures of pattern families, assuming Hardy–Littlewood in progressions.", "short argument", "no", "Feasible: Legendre-symbol counts."),
    ("Prop. 2.16", "Non-abelian invisibility: decorations by characters not factoring through the shadow average to o(x^d).", "representation theory", "part", "The AHH step is proved for every compact datum (AHH_invisible, integral_entangled_eq_zero), with mean zero on the cosets of ker α as hypothesis; the representation-theoretic step and part (ii) are not formalized."),
    ("Cor. 2.17", "Sato–Tate angles of prime tuples are asymptotically independent (non-CM E, assuming AHH).", "from 2.16", "no", "Needs an SU(2) datum; the S₃ analogue (r(p) − 1 along twin primes) is proved: BRH_implies_twin_invisible_cubic."),
    ("Theorem 2.18", "Goldbach reciprocity: μ for (n, N−n) is μ for (n, n−N) twisted by a lift of complex conjugation.", "algebraic", "part", "Part (i) proved: singularSeries_goldbach_eq, hlProb_goldbach_eq; part (ii) not yet."),
    ("Prop. 2.19", "Decorated Goldbach and Hardy–Littlewood statistics differ exactly by η₂(−1).", "from AHH", "ok", "BRH_implies_goldbach_character_law and BRH_implies_hl_character_law."),
    ("Prop. 2.20", "Functoriality of entangled measures for linear patterns.", "from definitions and FD2", "no", "Feasible; in Lean it is part of the hypothesis."),
    ("Prop. 3.1", "One-point AHH with square-root error ⇒ no zeros of L(s, r) in Re s > ½; converse under automorphy.", "analytic", "part", "Forward direction proved for ζ and all Dirichlet L-functions; Artin/automorphic and converse not."),
    ("Prop. 3.3", "If {p : p+2 prime} is Frobenian, it is finite.", "Chebotarev + Brun", "blk", "Needs the Chebotarev density theorem."),
    ("Prop. 3.6", "Bateman–Horn constants through h_K R_K and an absolutely convergent product.", "class number formula", "no", "Heavy."),
    ("Prop. 3.8", "Archimedean forcing: Sato–Tate angles of CM curves along f(n) converge on residue classes.", "CM theory", "blk", "Needs CM theory and Hecke characters."),
    ("Prop. 3.10", "RH + Hardy–Littlewood with power saving ⇒ pair correlation for α < 2 (Montgomery, Bolanz, Goldston–Gonek).", "classical, analytic", "no", "Heavy: explicit formula."),
    ("Theorem 3.11", "Decorated Montgomery–Soundararajan: ∑(H−h) C_q(h) = −½ H log H + (c₀ + ½ log q) H + O(H^{1/2+ε}).", "analytic, unconditional", "no", "Feasible but heavy: contour estimates."),
    ("Prop. 3.12", "Degree-two diagonal regime of prime-sum variances, from the strong form of (I).", "analytic + invisibility", "no", "Heavy."),
    ("Prop. 4.2", "Pattern Goursat ⇒ AHH for (f, f+h) over F_q[T] as q → ∞.", "étale monodromy", "blk", "Needs étale cohomology and Deligne's theorem."),
    ("Conj. 4.3", "Cohomological AHH over F_q[T]: high weights give the main term, and a weighted Betti bound; implies AHH for (f, f+h) when q > C^{2/c} (F tamely ramified at ∞).", "Lefschetz + Deligne", "part", "The deduction is proved: cohomological_AHH_implies_AHH, with the trace formula and Deligne's bound as hypotheses. The cohomology itself needs étale cohomology."),
    ("Examples 3.4, 3.7", "Explicit predictions: 35/81 for 11a1 along twin primes; 7/9 for 2 a cube mod n²+1.", "finite computations", "part", "35/81 and the Goldbach constants (3.3) derived from BRH in Lean; 7/9 (a polynomial pattern) not yet."),
]
classical = [
    ("riemannHypothesis_of_theta_isBigO", "θ(x) = x + O(x^{1/2+ε}) for all ε ⇒ RH"),
    ("grh_of_theta_isBigO", "… and θ(x, χ) = O(x^{1/2+ε}) for all χ ≠ 1 ⇒ GRH for Dirichlet L-functions"),
    ("dickson_of_hardyLittlewood", "Hardy–Littlewood ⇒ Dickson"),
    ("polignac_of_hardyLittlewood", "Hardy–Littlewood ⇒ de Polignac (consecutive primes)"),
    ("goldbachForLargeEven_of_hardyLittlewood", "Hardy–Littlewood ⇒ Goldbach for large even N"),
]


def cw(s):
    return E(s).replace("_", "_<wbr>")


def chip(s):
    return f'<span class="chip c-{s}">{E(CHIP[s])}</span>'



# ---------------------------------------------------------------- Figure 4: new predictions
P0, P1, P2 = 16, 300, 640
f4n = {
    "pa": dict(x=P0, y=120, t="Prime side (AHH),\ncubic S₃ data", s="ok"),
    "ph": dict(x=P0, y=286, t="Hardy–Littlewood\nmeasures (2.2)", s="ok"),
    "pe": dict(x=P1, y=86, t="Entangled integral = average\nover n mod q", s="ok"),
    "pi": dict(x=P1, y=192, t="Invisibility, AHH step (2.16)", s="ok"),
    "q1": dict(x=P2, y=50, t="Twin primes: 35/81 (11a1 parities)", s="ok"),
    "q2": dict(x=P2, y=94, t="Twin primes: 5/189 (both x² + 23y²)", s="ok"),
    "q3": dict(x=P2, y=144, t="Goldbach: 1/3, 41/81, 11/27 by (N/11);\n0, 5/189, 2/63 by (N/23)", s="ok"),
    "q4": dict(x=P2, y=204, t="r(p) − 1 invisible along twin primes", s="ok"),
    "q5": dict(x=P2, y=286, t="Goldbach reciprocity (i):\n𝔖(G_N) = 𝔖(T_N), ν_G = (id × neg)_* ν_T", s="ok"),
}
f4e = [
    ("pa", "pe", "p", "ok", ("finite data", (P0 + 196, 112))),
    ("pe", "q1", "p", "ok", ""), ("pe", "q2", "p", "ok", ""), ("pe", "q3", "p", "ok", ""),
    ("pa", "pi", "p", "ok", ""), ("pi", "q4", "p", "ok", ""),
    ("ph", "q5", "p", "ok", ("unconditional", (P1 + 160, 280))),
]
fig4 = svg_dag(f4n, f4e, 1000, 326,
               "Dependency graph from BRH to the new predictions; all of it is checked in Lean.",
               notes=[(P0, 14, "BRH and definitions", "hd"), (P1, 14, "Lean lemmas", "hd"),
                      (P2, 14, "Proved in Lean from BRH (or unconditionally)", "hd")])

# predictions table, filled from the LaTeX tables written by code/exp7_tables.py
PRED_LABELS = [
    ("11a1: a(p) and a(p+2) both even", "twin (p, p+2)", "ok", "BRH_implies_twin_root_law_11a1"),
    ("11a1: a(p) and a(p+4) both even", "cousin (p, p+4)", "no", "—"),
    ("11a1: a(p) and a(2p+1) both even", "Sophie Germain", "no", "—"),
    ("11a1: a(p), a(p+2), a(p+6) all even", "triplet", "no", "—"),
    ("τ(p) ≡ τ(p+2) ≡ 2 mod 23 (both x² + 23y²)", "twin", "ok", "BRH_implies_twin_split_law_23"),
    ("τ(p) ≡ τ(p+2) ≡ 0 mod 23", "twin", "part", "twin_law_of_AHH"),
    ("τ(p) ≡ τ(p+2) ≡ −1 mod 23", "twin", "part", "twin_law_of_AHH"),
    ("τ(p) ≡ 2, τ(p+2) ≡ −1 mod 23", "twin", "part", "twin_law_of_AHH"),
    ("p, p+2 both x² + 31y²", "twin", "part", "twin_law_of_AHH"),
    ("2 a cube mod p and mod p+2", "twin", "part", "twin_law_of_AHH"),
    ("2 a cube mod p and mod p+6", "sexy (p, p+6)", "no", "—"),
    ("x⁴ − x − 1: both Frobenius of type (2,2)", "twin", "no", "— (S₄ datum not in Lean)"),
]
GOLD_LABELS = [
    ("11a1: a(p), a(q) even, 11 | N", "ok"), ("11a1: a(p), a(q) even, (N/11) = +1", "ok"),
    ("11a1: a(p), a(q) even, (N/11) = −1", "ok"),
    ("p, q both x² + 23y², 23 | N", "ok"), ("p, q both x² + 23y², (N/23) = +1", "ok"),
    ("p, q both x² + 23y², (N/23) = −1", "ok"),
]


def tex_cells(line):
    return [c.strip().strip("$").replace("\\\\", "").strip().strip("$") for c in line.split("&")]


ev_lines = (ROOT / "conjecture" / "tab_exp7_events.tex").read_text().strip().splitlines()
gd_lines = (ROOT / "conjecture" / "tab_exp7_goldbach.tex").read_text().strip().splitlines()
XMAX = (ROOT / "conjecture" / "exp7_macros.tex").read_text().split("XSEVEN}{")[1].split("}}")[0] + "}"
XMAX = XMAX.replace("10^{", "10^").rstrip("}")
SUP = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")
XMAX = "10" + XMAX.split("^")[1].translate(SUP)
rows_pred = ""
for (lab, pat, st, thm), line in zip(PRED_LABELS, ev_lines):
    c = tex_cells(line)
    pred, obs, z, naive, zn = c[2], c[3], c[4], c[5], c[6]
    rows_pred += (f"<tr><td><b>{E(lab)}</b></td><td>{E(pat)}</td><td>{E(pred)}</td><td>{E(obs)}</td>"
                  f"<td>{E(z)}</td><td>{E(naive)} ({E(zn)}σ)</td><td>{chip(st)}</td><td><code>{cw(thm)}</code></td></tr>")
for (lab, st), line in zip(GOLD_LABELS, gd_lines):
    c = tex_cells(line)
    pred, notwist, obs, z = c[4], c[5], c[6], c[7]
    thm = "BRH_implies_goldbach_root_law_11a1" if lab.startswith("11a1") else "BRH_implies_goldbach_split_law_23"
    rows_pred += (f"<tr><td><b>{E(lab)}</b></td><td>Goldbach, N ≈ 8·10⁹</td><td>{E(pred)}</td><td>{E(obs)}</td>"
                  f"<td>{E(z)}</td><td>{E(notwist)} (no twist)</td><td>{chip(st)}</td><td><code>{cw(thm)}</code></td></tr>")

rows_imp = "".join(f"<tr><td><b>{E(a)}</b></td><td>{E(b)}</td><td>{chip(s)}</td><td><code>{cw(c)}</code></td></tr>" for a, b, s, c in implications)
rows_pap = "".join(f"<tr><td><b>{E(a)}</b></td><td>{E(b)}</td><td>{E(k)}</td><td>{chip(s)}</td><td>{E(n)}</td></tr>" for a, b, k, s, n in paper)
rows_cls = "".join(f"<li><code>{cw(a)}</code>: {E(b)}</li>" for a, b in classical)

n_imp_ok = sum(1 for r in implications if r[2] == "ok")
n_pap = len(paper)
n_pap_part = sum(1 for r in paper if r[3] in ("ok", "part"))

page = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>BRH theorem map</title>
<meta name="claude:search" content="A one-page map of the BRH Conjecture project: which famous conjectures the conjecture implies, which theorems the paper proves, and how they depend on each other, with the parts checked in Lean marked green. It shows three node-and-arrow dependency graphs and two status tables, in the style of a technical monograph.">
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Hanken+Grotesk:wght@400;500;700&display=swap" rel="stylesheet">
<style>
:root{{color-scheme:light dark;--bg:light-dark(#ffffff,#1a1a19);--ink:light-dark(#111111,#ececea);--mute:light-dark(#5b5b57,#a6a6a1);
--plane:light-dark(#ededea,#262624);--rule:light-dark(#d8d8d4,#3a3a37);
--ok:light-dark(#e2f3e7,#14361f);--okline:light-dark(#1d7a3c,#5fd28a);
--part:light-dark(#fff3a6,#3d3508);--partline:light-dark(#8a7400,#f1d34a);
--no:light-dark(#f2f2ef,#242422);--noline:light-dark(#8d8d88,#80807b)}}
:root[data-theme=light]{{color-scheme:light}}:root[data-theme=dark]{{color-scheme:dark}}
*{{box-sizing:border-box;min-width:0}}
body{{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 "Hanken Grotesk",system-ui,-apple-system,"Segoe UI",sans-serif;overflow-x:clip}}
.band{{padding-block:clamp(24px,4vw,56px);padding-left:max(5vw,16px,env(safe-area-inset-left,0px));padding-right:max(5vw,16px,env(safe-area-inset-right,0px))}}
.wrap{{max-width:1240px;margin:0 auto}}
h1{{font-size:clamp(32px,5vw,48px);line-height:1.05;margin:0 0 12px;font-weight:700}}
h2{{font-size:clamp(22px,3vw,30px);line-height:1.15;margin:0 0 10px;font-weight:700}}
p{{max-width:70ch}}
.lead{{font-size:18px;max-width:72ch;margin:0 0 18px}}
.figs{{display:flex;flex-wrap:wrap;gap:10px 28px;margin:18px 0 6px}}
.fig b{{display:block;font-size:34px;line-height:1.05}}
.fig span{{color:var(--mute);font-size:14px}}
.key{{display:flex;flex-wrap:wrap;gap:8px 14px;margin:10px 0 0;font-size:14px;color:var(--mute)}}
.chip{{display:inline-block;border-radius:999px;padding:2px 10px;font-size:13px;font-weight:500;border:1.5px solid;white-space:nowrap}}
.c-ok{{background:var(--ok);border-color:var(--okline);color:var(--ink)}}
.c-part{{background:var(--part);border-color:var(--partline);color:var(--ink)}}
.c-no{{background:var(--no);border-color:var(--noline);color:var(--ink)}}
.c-blk{{background:var(--no);border-color:var(--noline);border-style:dashed;color:var(--ink)}}
figure{{margin:14px 0 0}}
figcaption{{color:var(--mute);font-size:14px;max-width:80ch;margin-top:8px}}
.scroll{{overflow-x:auto;-webkit-overflow-scrolling:touch}}
svg{{display:block;width:100%;min-width:860px;height:auto;color:var(--ink)}}
.f3 svg{{min-width:980px}}
svg .nt{{font:500 {FONT}px "Hanken Grotesk",system-ui,sans-serif;fill:var(--ink)}}
svg .el{{font:400 11.5px "Hanken Grotesk",system-ui,sans-serif;fill:var(--mute)}}
svg .hd{{font:700 13px "Hanken Grotesk",system-ui,sans-serif;fill:var(--mute)}}
svg .n-ok{{fill:var(--ok);stroke:var(--okline);stroke-width:1.6}}
svg .n-part{{fill:var(--part);stroke:var(--partline);stroke-width:1.6}}
svg .n-no,svg .n-blk{{fill:var(--no);stroke:var(--noline);stroke-width:1.4}}
.plane{{background:var(--plane)}}
table{{border-collapse:collapse;width:100%;font-size:15px}}
th,td{{text-align:left;vertical-align:top;padding:9px 10px;border-bottom:1px solid var(--rule)}}
th{{font-size:13px;color:var(--mute);font-weight:700}}
td code,li code{{font-size:13px;overflow-wrap:normal;word-break:normal}}
code{{overflow-wrap:anywhere;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}}
ul{{padding-left:20px}} li{{margin:4px 0}}
.note{{color:var(--mute);font-size:14px}}
@media(max-width:600px){{table{{font-size:13px}}.stack thead{{display:none}}.stack tr{{display:grid;padding-block:10px;border-bottom:1px solid var(--rule)}}.stack td{{display:flow-root;border:0;padding:3px 0;padding-inline-start:8em;text-align:start}}.stack td::before{{content:attr(data-l);float:inline-start;width:7.5em;margin-inline-start:-8em;white-space:normal;color:var(--mute)}}.stack td:empty{{display:none}}}}
</style>
<script>new MutationObserver(()=>{{for(const c of document.querySelectorAll('.stack td:not([data-l])')){{let i=0,p=c;while(p=p.previousElementSibling)i+=p.colSpan;c.dataset.l=c.closest('table').rows[0].cells[i]?.textContent||''}}}}).observe(document,{{childList:true,subtree:true}})</script>
</head>
<body>
<header class="band"><div class="wrap">
<h1>BRH theorem map</h1>
<p class="lead">Lean checks every implication from BRH to a famous conjecture that runs through the prime side: RH, GRH for Dirichlet L-functions, Hardy–Littlewood, twin primes, de Polignac, Dickson and Goldbach. It also derives new predictions from BRH (exact Frobenius laws along twin primes and Goldbach pairs, confirmed by data to {XMAX}) and parts of the paper\'s structural results: the AHH step of non-abelian invisibility, part (i) of Goldbach reciprocity, and Proposition 2.19.</p>
<div class="figs">
<div class="fig"><b>{n_imp_ok}</b><span>implications in green below</span></div>
<div class="fig"><b>13</b><span>theorems checked by lake comparator</span></div>
<div class="fig"><b>5</b><span>new predictions derived in Lean</span></div>
<div class="fig"><b>{n_pap_part} of {n_pap}</b><span>paper results partly in Lean</span></div>
</div>
<div class="key">{chip("ok")} {chip("part")} {chip("no")} {chip("blk")} <span>Solid arrow: proof. Dotted arrow: instance (a special case of the statement).</span></div>
<figure>
<div class="scroll">{fig1}</div>
<figcaption>How BRH reaches the famous conjectures. Every green arrow is a Lean proof; together they use only the prime side for the trivial and cyclotomic data. The zero side, polynomial patterns and FD2 contain their conclusions as special cases. Functoriality (part III) is part of the hypothesis but no implication uses it.</figcaption>
</figure>
</div></header>

<section class="band plane"><div class="wrap">
<h2>What BRH implies, row by row</h2>
<p>The rows follow Table 1 of the conjecture paper (<code>BRH_conjecture.pdf</code>); theorem names are in <code>lean/Solution.lean</code> and <code>lean/BRH/Main.lean</code>.</p>
<div class="scroll"><table class="stack"><thead><tr><th>Statement</th><th>How it follows</th><th>Status</th><th>Lean theorem</th></tr></thead><tbody>{rows_imp}</tbody></table></div>
<h2 style="margin-top:28px">Classical reductions proved along the way</h2>
<p>These five are also advertised for Palomar. They hold with standard hypotheses, independently of BRH:</p>
<ul>{rows_cls}</ul>
</div></section>


<section class="band"><div class="wrap">
<h2>New predictions, derived in Lean and tested to {XMAX}</h2>
<p>For an S₃-field the conjecture fixes the joint law of the Frobenius classes along a prime pattern: the signs follow the Hardy–Littlewood law modulo the conductor, and given the signs the classes are uniform on the cosets of A₃. The resulting constants are exact rationals. Lean derives them from the formal statement of BRH (assuming the datum is in the context); the data come from <code>code/exp7_frobenius.c</code> and <code>code/exp7_goldbach.c</code> (Appendix A.2 of the conjecture paper).</p>
<figure>
<div class="scroll">{fig4}</div>
<figcaption>How BRH reaches the new predictions. The classical facts that link root counts to 11a1 (2-division field), to x² + 23y² and to τ(p) mod 23 (class field theory), and FD1 for these data (Stickelberger), are not formalized; the Lean statements are about root counts modulo p.</figcaption>
</figure>
<div class="scroll"><table class="stack"><thead><tr><th>Prediction</th><th>Pattern</th><th>BRH value</th><th>Observed</th><th>z</th><th>Naive model (z)</th><th>Status</th><th>Lean</th></tr></thead><tbody>{rows_pred}</tbody></table></div>
<p class="note">Green: the constant itself is derived from BRH in Lean. Yellow: Lean proves that the proportion tends to the entangled integral (<code>twin_law_of_AHH</code>, <code>goldbach_law_of_AHH</code>); the constant was evaluated numerically. z is the deviation from the BRH value in standard errors. Observed values for twin, cousin, Sophie Germain, triplet and sexy primes are over p ≤ {XMAX}.</p>
</div></section>

<section class="band plane"><div class="wrap">
<h2>Theorems the paper proves</h2>
<p>Every lemma, theorem, proposition and corollary of the conjecture paper, with how hard it is and what formalizing it would need.</p>
<div class="scroll"><table class="stack"><thead><tr><th>Result</th><th>Statement</th><th>Kind of proof</th><th>Status</th><th>For Lean</th></tr></thead><tbody>{rows_pap}</tbody></table></div>
<figure>
<div class="scroll">{fig2}</div>
<figcaption>Dependencies among the paper's results. Arrows point from what a proof uses to what it proves; results that also assume part of the conjecture say so in their box (Prop. 3.1 assumes the square-root form of AHH). Yellow boxes are partly in Lean; dashed boxes need mathematics that Mathlib does not have yet.</figcaption>
</figure>
</div></section>

<section class="band"><div class="wrap">
<h2>Lean project structure</h2>
<p><code>Statement</code> holds every definition. <code>Challenge</code> is the statement of record for Palomar: a verbatim copy of those definitions plus the 13 theorems with <code>sorry</code>. <code>Solution</code> proves them; <code>Main</code> holds the immediate consequences; <code>Verify</code> prints the axioms.</p>
<figure class="f3">
<div class="scroll">{fig3}</div>
<figcaption>Import graph of the Lean modules (Deductions modules shown by short name). Every module builds without <code>sorry</code> except Challenge, whose holes are deliberate; lake comparator checks that Solution proves exactly Challenge's statements, using only propext, Classical.choice and Quot.sound.</figcaption>
</figure>
<p class="note">Green means proved in Lean 4 with Mathlib, standard axioms only. For a conjecture, green means its statement is formalized and the arrow into it is a proof. Status as of the commit adding the prediction theorems (lean/BRH/Predictions).</p>
</div></section>
</body>
</html>
"""
if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(page, encoding="utf-8")
    print("wrote", OUT, len(page), "bytes;", n_imp_ok, "green implications;", n_pap_part, "of", n_pap, "paper results partly in Lean")
