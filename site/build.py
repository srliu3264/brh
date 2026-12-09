#!/usr/bin/env python3
"""Build the project website into _site/.

Everything quantitative on the page is read from files the paper itself is built from: the
generated LaTeX tables and macros in conjecture/, the Lean sources (theorem names and lines), and
the curated lists of implications and results in docs/gen_map.py. The paper PDF and the theorem map
are copied next to index.html.

Usage: python3 site/build.py            # writes _site/
       python3 -m http.server 8000 -d _site
"""
import datetime
import html
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "_site"
REPO = "https://github.com/srliu3264/brh"
BLOB = REPO + "/blob/master/"
TREE = REPO + "/tree/master/"
TEX = ROOT / "conjecture"
sys.path.insert(0, str(ROOT / "docs"))
import gen_map as M  # noqa: E402  (curated lists of implications, results and Lean statuses)

E = html.escape


def macros():
    d = {}
    for f in ("exp7_macros.tex", "large_macros.tex", "exp8_macros.tex"):
        for m in re.finditer(r"\\newcommand\{\\(\w+)\}\{(.*)\}\s*$", (TEX / f).read_text(), re.M):
            d[m.group(1)] = m.group(2)
    return d


def rows(name):
    out = []
    for line in (TEX / name).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("\\midrule") or line.startswith("\\multicolumn"):
            continue
        out.append([c.strip() for c in line.rstrip("\\").split("&")])
    return out


def strip_math(c):
    return c.strip().strip("$").strip()


def tex(c):
    """A LaTeX table cell as HTML text in which KaTeX renders the $...$ parts."""
    c = re.sub(r"\\phantom\{[^{}]*\}", "", c).strip()
    return E(c, quote=False)


def big(n):
    """An integer (possibly written with LaTeX thin spaces) with thin-space thousands separators."""
    return f"{int(re.sub(r'[^0-9]', '', str(n))):,}".replace(",", "\u2009")


def lean_index():
    idx = {}
    for f in sorted((ROOT / "lean").rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.'₀-₉]+)", line)
            if m and m.group(1) not in idx and f.name != "Challenge.lean":
                idx[m.group(1)] = (f.relative_to(ROOT).as_posix(), i)
    return idx


LEAN = lean_index()


def ident(name):
    """A Lean identifier that may break only after underscores."""
    return E(name).replace("_", "_<wbr>")


def sup(text):
    """Plain text with ^{...} and ^x written as superscripts."""
    t = E(text)
    t = re.sub(r"\^\{([^{}]*)\}", r"<sup>\1</sup>", t)
    return re.sub(r"\^([A-Za-z0-9])", r"<sup>\1</sup>", t)


def fz(z):
    """z-values with a true minus sign and no negative zero."""
    out = []
    for t in str(z).split(","):
        t = t.strip()
        if t in ("-0.0", "+0.0"):
            t = "0.0"
        out.append(t.replace("-", "\u2212"))
    return ", ".join(out)


def lean_links(field):
    """Turn 'A, B (instance)' into links to the theorem sources on GitHub."""
    if not field or field in ("—", "-"):
        return "—"
    parts = []
    for tok in re.split(r",\s*", field):
        m = re.match(r"([\w.']+)(.*)", tok)
        name, rest = (m.group(1), m.group(2)) if m else (tok, "")
        if name in LEAN:
            path, line = LEAN[name]
            parts.append(f'<a href="{BLOB}{path}#L{line}"><code>{ident(name)}</code></a>{E(rest)}')
        else:
            parts.append(E(tok))
    return ", ".join(parts)


def git(*args):
    try:
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    except Exception:
        return ""


MAC = macros()
EV = rows("tab_exp7_events.tex")
GB = rows("tab_exp7_goldbach.tex")
FO = rows("tab_exp2_forcing.tex")
CL = rows("tab_exp3_classno.tex")
GE = rows("tab_exp9_geodesics.tex")
def pdf_pages(path):
    try:
        out = subprocess.run(["pdfinfo", str(path)], capture_output=True, text=True, check=True).stdout
        return re.search(r"Pages:\s*(\d+)", out).group(1)
    except Exception:
        counts = re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", path.read_bytes())
        return max(counts, key=int).decode() if counts else None


PAGES = pdf_pages(ROOT / "BRH_conjecture.pdf")
N_AUDIT = len(re.findall(r"^#print axioms", (ROOT / "lean/BRH/Verify.lean").read_text(), re.M))


def ev(i):
    c = EV[i]
    return dict(n=strip_math(c[1]), pred=strip_math(c[2]), obs=strip_math(c[3]), z=strip_math(c[4]),
                naive=strip_math(c[5]), zn=strip_math(c[6]))


def gb(i):
    c = GB[i]
    return dict(pred=strip_math(c[4]), nt=strip_math(c[5]), obs=strip_math(c[6]), z=strip_math(c[7]))


fo = {r[0]: r[1:] for r in FO}
cube_obs = strip_math(next(v for k, v in fo.items() if k.startswith("$2$ a cube mod $p$: observed"))[0])
par_obs = [strip_math(x) for x in next(v for k, v in fo.items() if k.startswith("$a_p(11a1)$ even: observed"))]
par_z = [strip_math(x) for x in next(v for k, v in fo.items() if "$z$" in k)]
n_force = strip_math(next(v for k, v in fo.items() if k.startswith("number of primes"))[0])
cl = {strip_math(r[0]): r for r in CL}
cl4 = cl["(p,p+4)"]
cl2 = cl["(p,p+2)"]
geo = {strip_math(r[0]): r for r in GE}
g8 = geo["8"]

e_tw, e_sg, e_trip, e_23, e_cube6, e_s4 = ev(0), ev(2), ev(3), ev(4), ev(10), ev(11)
g_p11, g_m23 = gb(1), gb(5)


def frac_val(s):
    """'35/81=0.43210' -> ('35/81', '0.43210')."""
    a, _, b = s.partition("=")
    return a, b


# ---------------------------------------------------------------- headline predictions
# (what, data, BRH, alternative, observed, z, |z| of the alternative or None, Lean status, Lean theorem)
P = []


def pred(what, data, brh, alt, obs, z, zalt, st, thm, chart=None):
    P.append(dict(what=what, data=data, brh=brh, alt=alt, obs=obs, z=z, zalt=zalt, st=st, thm=thm, chart=chart))


f, v = frac_val(e_tw["pred"])
pred("Twin primes: $a_p$ and $a_{p+2}$ of the curve $11a1$ both even", f"{big(e_tw['n'])} twin pairs, $p\\le {MAC['XSEVEN']}$",
     f"${f}={v}$", f"${e_tw['naive']}$ (independent)", f"${e_tw['obs']}$", e_tw["z"], e_tw["zn"], "ok",
     "BRH_implies_twin_root_law_11a1", "Twin primes, 11a1 parities")
f, v = frac_val(e_23["pred"])
pred("Twin primes: $p$ and $p+2$ both of the form $x^2+23y^2$ (both $\\tau(p)\\equiv2\\bmod 23$)",
     f"{big(e_23['n'])} twin pairs, $p\\le {MAC['XSEVEN']}$", f"${f}={v}$", f"${e_23['naive']}$", f"${e_23['obs']}$",
     e_23["z"], e_23["zn"], "ok", "BRH_implies_twin_split_law_23", "Twin primes, both x²+23y²")
f, v = frac_val(e_sg["pred"])
pred("Sophie Germain pairs $(p,2p+1)$: $a_p,a_{2p+1}(11a1)$ both even", f"{big(e_sg['n'])} pairs, $p\\le {MAC['XSEVEN']}$",
     f"${f}={v}$", f"${e_sg['naive']}$", f"${e_sg['obs']}$", e_sg["z"], e_sg["zn"], "no", "", "Sophie Germain pairs")
f, v = frac_val(e_cube6["pred"])
pred("$2$ a cube modulo both $p$ and $p+6$", f"{big(e_cube6['n'])} pairs, $p\\le {MAC['XSEVEN']}$", f"${f}={v}$",
     f"${e_cube6['naive']}$", f"${e_cube6['obs']}$", e_cube6["z"], e_cube6["zn"], "no", "", "2 a cube mod p, p+6")
f, v = frac_val(e_s4["pred"])
pred("$S_4$-field $x^4-x-1$: Frobenius at $p$ and $p+2$ both of type $(2,2)$", f"{big(e_s4['n'])} twin pairs",
     f"${f}={v}$", f"${e_s4['naive']}$", f"${e_s4['obs']}$", e_s4["z"], e_s4["zn"], "no", "", "S₄ field, type (2,2)")
f, v = frac_val(g_p11["pred"])
pred("Goldbach $N=p+p'$, $(N/11)=+1$: $a_p,a_{p'}(11a1)$ both even", "100 even $N$ near $8\\cdot10^9$",
     f"${f}={v}$", f"${g_p11['nt']}$ (no twist)", f"${g_p11['obs']}$", g_p11["z"], None, "ok",
     "BRH_implies_goldbach_root_law_11a1")
f, v = frac_val(g_m23["pred"])
pred("Goldbach, $(N/23)=-1$: $p$ and $p'$ both $x^2+23y^2$", "100 even $N$ near $8\\cdot10^9$", f"${f}={v}$",
     f"${g_m23['nt']}$ (no twist)", f"${g_m23['obs']}$", g_m23["z"], None, "ok", "BRH_implies_goldbach_split_law_23")
pred("Primes $p=n^2+1$: $2$ a cube modulo $p$", f"{big(n_force)} primes, $n\\le10^7$", "$7/9=0.77778$", "$2/3$",
     f"${cube_obs}$", MAC["ForceCubeZ"], 181, "no", "", "Primes n²+1, cubes")
pred("Primes $n^2+1$, $n^2+3$, $n^2+27$: $a_p(11a1)$ even", "$n\\le10^7$", "$23/33=0.69697$", "$2/3$",
     ", ".join(f"${o}$" for o in par_obs), ", ".join(par_z), None, "no", "")
pred("Class numbers along $(p,p+4)$: coupling $\\kappa$ of $L(1,\\chi_{p^*})$ and $L(1,\\chi_{(p+4)^*})$",
     f"{big(strip_math(cl4[1]))} pairs, $p\\le10^9$", f"${strip_math(cl4[6])}$", "$1$ (independent)",
     f"${strip_math(cl4[5])}$", strip_math(cl4[7]), 3720, "no", "", "Class numbers, (p, p+4)")
pred("Closed geodesics of the modular surface, discriminants $(p,p+8)$: coupling of normalized lengths",
     f"{big(strip_math(g8[1]))} pairs, $p\\le10^9$", f"${strip_math(g8[2])}$", "$1$", f"${strip_math(g8[3])}$",
     strip_math(g8[4]), None, "no", "")
pred("Variance of prime sums for $11a1$, $37a1$ in short intervals $h\\ll\\sqrt X$ (diagonal regime)", "$X=10^9$",
     "$-1$", "—", f"${MAC['DegTwoMin']}$ to ${MAC['DegTwoMax']}$", "—", None, "no", "")


def zabs(s):
    try:
        return abs(float(str(s).replace("−", "-").replace("+", "")))
    except ValueError:
        return None


# ---------------------------------------------------------------- hero chart: |z| on a log scale
def pos(z):
    import math
    z = max(z, 0.1)
    return min(100.0, (math.log10(z) + 1) / 5 * 100)


chart_rows = []
for p in P:
    if not p["chart"] or p["zalt"] is None:
        continue
    zb, za = zabs(p["z"]), zabs(p["zalt"])
    chart_rows.append(
        f'<div class="crow"><div class="clab">{E(p["chart"])}</div><div class="track">'
        f'<span class="seg" style="left:{pos(zb):.1f}%;width:{max(pos(za) - pos(zb), 0):.1f}%"></span>'
        f'<span class="dot alt" style="left:{pos(za):.1f}%" title="naive model: {za:g} standard errors"></span>'
        f'<span class="dot brh" style="left:{pos(zb):.1f}%" title="BRH: {zb:g} standard errors"></span>'
        f'<span class="zl" style="left:{pos(za):.1f}%">{za:,.0f}σ</span></div></div>')
ticks = "".join(f'<span style="left:{pos(t):.0f}%">{lab}</span>' for t, lab in
                ((0.1, "0.1"), (1, "1"), (10, "10"), (100, "100"), (1000, "10³"), (10000, "10⁴")))
CHART = f"""<figure class="chart" aria-label="Deviation of the data from BRH and from the naive model, in standard errors">
<div class="crows">{''.join(chart_rows)}</div>
<div class="axis"><div class="clab"></div><div class="ticks">{ticks}</div></div>
<figcaption><span class="key brh"></span> deviation of the data from the BRH prediction &nbsp;
<span class="key alt"></span> from the naive model (independent Frobenius classes), in standard errors, log scale.
The shaded band is 2 standard errors.</figcaption></figure>"""

# ---------------------------------------------------------------- tables
CHIPS = {"ok": "Lean-checked", "part": "partly in Lean", "no": "not formalized", "blk": "blocked in Mathlib"}


def chip(st):
    return f'<span class="chip {st}">{CHIPS[st]}</span>'


pred_rows = "".join(
    f"<tr><td>{p['what']}</td><td>{p['data']}</td><td>{p['brh']}</td><td>{p['alt']}</td><td>{p['obs']}</td>"
    f"<td>{E(fz(p['z']))}</td><td>{chip(p['st'])}{('<br>' + lean_links(p['thm'])) if p['thm'] else ''}</td></tr>"
    for p in P)

imp_rows = "".join(
    f"<tr><td>{sup(a)}</td><td>{sup(b)}</td><td>{chip(st)}</td><td>{lean_links(t) if st in ('ok', 'part') else E(t)}</td></tr>"
    for a, b, st, t in M.implications)

pap_rows = "".join(
    f"<tr><td>{E(a)}</td><td>{sup(b)}</td><td>{chip(st)}</td><td>{sup(note)}</td></tr>"
    for a, b, how, st, note in M.paper)

n_ok = sum(1 for x in M.implications if x[2] == "ok")
commit = git("rev-parse", "--short", "HEAD")
built = datetime.date.today().isoformat()

THEME_HEAD = ('<script>try{var t=localStorage.getItem("brh-theme");'
              'if(t==="dark"||t==="light")document.documentElement.dataset.theme=t}catch(e){}</script>')
THEME_JS = """
{
  const b = document.getElementById("theme"), r = document.documentElement;
  const show = () => {
    const d = r.dataset.theme === "dark";
    b.textContent = d ? "Light mode" : "Dark mode";
    b.setAttribute("aria-pressed", d ? "true" : "false");
  };
  b.addEventListener("click", () => {
    r.dataset.theme = r.dataset.theme === "dark" ? "light" : "dark";
    try { localStorage.setItem("brh-theme", r.dataset.theme); } catch (e) {}
    show();
  });
  show();
}
"""

PAGE = f"""<!DOCTYPE html>
<html lang="en" data-theme="light">
<head>
<meta charset="utf-8">
{THEME_HEAD}
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Prime patterns beyond the Riemann Hypothesis</title>
<meta name="description" content="The BRH Conjecture, whose prime side is the Adelic Haar Hypothesis: one conjecture on Frobenius data along prime patterns that contains the Riemann Hypothesis, GRH, Hardy–Littlewood, twin primes and Goldbach, with new predictions tested against data and a Lean 4 formalization.">
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600&family=Spectral:ital,wght@0,500;0,600;1,500&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" integrity="sha384-nB0miv6/jRmo5UMMR1wu3Gz6NLsoTkbqJghGIsx//Rlm+ZU03BU6SQNC66uf4l5+" crossorigin="anonymous">
<style>
:root{{color-scheme:light;--bg:light-dark(#ffffff,#0d0e18);--ink:light-dark(#14110f,#e9e9f2);--mute:light-dark(#5d6172,#a4a8bd);
--line:light-dark(#e3e5ec,#262838);--soft:light-dark(#f4f5f9,#151726);--acc:light-dark(#1d2bd8,#8f99ff);--band:light-dark(#eef0ff,#181b36);
--ok:light-dark(#0f7b3f,#5fd38f);--part:light-dark(#9a6200,#f2b84b);--no:light-dark(#6b6f80,#8d91a6);--blk:light-dark(#b42318,#ff8a80)}}
:root[data-theme=light]{{color-scheme:light}}:root[data-theme=dark]{{color-scheme:dark}}
*{{box-sizing:border-box;min-width:0}}
html{{scroll-padding-top:64px}}
body{{margin:0;background:var(--bg);color:var(--ink);font:16.5px/1.6 Inter,system-ui,-apple-system,"Segoe UI",sans-serif;overflow-x:clip}}
a{{color:var(--acc)}}
h1,h2,h3{{font-family:Spectral,Georgia,"Times New Roman",serif;font-weight:600;line-height:1.1;margin:0 0 .4em}}
h1{{font-size:clamp(34px,5vw,52px);letter-spacing:-.01em}}
h2{{font-size:clamp(26px,3.2vw,36px);margin-top:.2em}}
h3{{font-size:21px;margin-top:1.4em}}
p{{max-width:72ch}}
code{{font:13.5px/1.4 ui-monospace,SFMono-Regular,Menlo,monospace;overflow-wrap:anywhere}}
pre{{overflow-x:auto;background:var(--bg);border:1px solid var(--line);padding:14px 16px;border-radius:8px;font-size:13.5px}}
.katex{{white-space:nowrap}}.katex-display{{overflow-x:auto;overflow-y:hidden;padding:2px 0}}
.band{{padding-block:clamp(28px,4vw,60px);padding-left:max(5vw,16px,env(safe-area-inset-left,0px));padding-right:max(5vw,16px,env(safe-area-inset-right,0px))}}
.wrap{{max-width:1240px;margin:0 auto}}
.hero{{background:var(--band)}}
.hero .wrap{{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.15fr);gap:clamp(24px,4vw,56px);align-items:center}}
.lede{{font-size:18px;color:var(--ink)}}
.btns{{display:flex;flex-wrap:wrap;gap:10px;margin:22px 0 14px}}
.btns a{{display:inline-flex;align-items:center;min-height:44px;padding:0 18px;border-radius:8px;text-decoration:none;font-weight:600;border:1.5px solid var(--acc);color:var(--acc)}}
.btns a.main{{background:var(--acc);color:var(--bg)}}
.btns a:focus-visible,nav a:focus-visible{{outline:3px solid var(--acc);outline-offset:2px}}
.meta{{color:var(--mute);font-size:14px}}
nav{{position:sticky;top:0;z-index:5;background:var(--bg);border-bottom:1px solid var(--line)}}
nav .bar{{display:flex;align-items:center;gap:16px;max-width:1240px;margin:0 auto;padding:0 max(5vw,16px)}}
nav .scroll{{display:flex;gap:22px;overflow-x:auto;flex:1;padding:12px 0}}
#theme{{flex:none;min-height:44px;padding:0 14px;border:1.5px solid var(--line);border-radius:8px;background:var(--bg);color:var(--ink);font:500 14px/1 Inter,system-ui,sans-serif;cursor:pointer}}
#theme:hover{{border-color:var(--acc);color:var(--acc)}}#theme:focus-visible{{outline:3px solid var(--acc);outline-offset:2px}}
nav a{{flex:none;text-decoration:none;color:var(--ink);font-weight:500;font-size:15px}}
nav a:hover{{color:var(--acc)}}
.chart{{margin:0;background:var(--bg);border:1px solid var(--line);border-radius:12px;padding:18px 18px 14px}}
.crow,.axis{{display:grid;grid-template-columns:minmax(0,11em) minmax(0,1fr);gap:12px;align-items:center}}
.crow{{padding:7px 0}}
.clab{{font-size:14px;line-height:1.25}}
.track{{position:relative;height:22px;background:linear-gradient(90deg,var(--band) 0 26%,transparent 26%);border-radius:4px}}
.seg{{position:absolute;top:10px;height:2px;background:var(--line)}}
.dot{{position:absolute;top:4px;width:14px;height:14px;margin-left:-7px;border-radius:50%}}
.dot.brh{{background:var(--acc)}}
.dot.alt{{border:2px solid var(--mute);background:var(--bg)}}
.zl{{position:absolute;top:-15px;transform:translateX(-50%);font-size:11.5px;color:var(--mute);white-space:nowrap}}
.ticks{{position:relative;height:18px;font-size:12px;color:var(--mute);border-top:1px solid var(--line)}}
.ticks span{{position:absolute;transform:translateX(-50%);top:2px}}
.ticks span:first-child{{transform:none}}.ticks span:last-child{{transform:translateX(-100%)}}
figcaption{{color:var(--mute);font-size:13.5px;margin-top:12px}}
.key{{display:inline-block;width:11px;height:11px;border-radius:50%;vertical-align:-1px;margin-right:4px}}
.key.brh{{background:var(--acc)}}.key.alt{{border:2px solid var(--mute)}}
.figs{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,190px),1fr));gap:18px;margin:26px 0 8px}}
.fig b{{display:block;font-family:Spectral,Georgia,serif;font-size:34px;line-height:1.05;color:var(--acc)}}
.fig span{{color:var(--mute);font-size:14px}}
.defs{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,420px),1fr));gap:22px 36px}}
.defs > div{{border-top:2px solid var(--ink);padding-top:10px}}
.defs h3{{margin-top:0}}
.conj{{background:var(--soft);border-left:4px solid var(--acc);padding:18px 22px;border-radius:0 10px 10px 0;margin:24px 0}}
.conj ol{{padding-left:1.4em}}.conj li{{margin:.5em 0}}
.tbl{{overflow-x:auto;margin:16px 0}}
table{{border-collapse:collapse;width:100%;font-size:14.5px}}
th{{text-align:left;font-weight:600;color:var(--mute);font-size:13px;border-bottom:1.5px solid var(--ink);padding:8px 10px}}
td{{border-bottom:1px solid var(--line);padding:9px 10px;vertical-align:top}}
.chip{{display:inline-block;font-size:12.5px;font-weight:600;padding:2px 8px;border-radius:999px;white-space:nowrap;border:1.5px solid currentColor}}
.chip.ok{{color:var(--ok)}}.chip.part{{color:var(--part)}}.chip.no{{color:var(--no)}}.chip.blk{{color:var(--blk)}}
.cols{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,340px),1fr));gap:28px}}
.note{{color:var(--mute);font-size:14.5px}}
.nobr{{white-space:nowrap}}
ul.tight li{{margin:.45em 0;max-width:80ch}}
footer{{border-top:1px solid var(--line);color:var(--mute);font-size:14px}}
footer p{{max-width:none}}
@media(max-width:860px){{.hero .wrap{{grid-template-columns:minmax(0,1fr)}}}}
@media(max-width:600px){{table{{font-size:13px}}.stack thead{{display:none}}.stack tr{{display:grid;padding-block:10px;border-bottom:1px solid var(--line)}}
.stack td{{display:flow-root;border:0;padding:3px 0;padding-inline-start:8em;text-align:start}}
.stack td::before{{content:attr(data-l);float:inline-start;width:7.5em;margin-inline-start:-8em;white-space:normal;color:var(--mute);font-size:12.5px}}
.stack td:empty{{display:none}}.crow,.axis{{grid-template-columns:minmax(0,8em) minmax(0,1fr)}}
.katex-display{{font-size:.86em}}.conj{{padding:14px 14px}}}}
@media(prefers-reduced-motion:reduce){{*{{scroll-behavior:auto}}}}
</style>
</head>
<body>
<header class="hero band"><div class="wrap">
<div>
<h1>Prime Patterns Beyond the Riemann Hypothesis</h1>
<p class="lede">The BRH Conjecture is one conjecture on how the Frobenius data of Galois groups, elliptic curves and
modular forms are distributed along prime patterns such as twin primes and Goldbach pairs (the Adelic Haar Hypothesis,
its prime side), together with its counterpart for the zeros of $L$-functions. It contains the Riemann Hypothesis, GRH, the Hardy–Littlewood, twin prime and Goldbach conjectures and
Bateman–Horn, and it makes new predictions, which the data confirm.</p>
<div class="btns"><a class="main" href="BRH_conjecture.pdf">Read the paper (PDF)</a><a href="{TREE}lean">Lean formalization</a>
<a href="map.html">Theorem map</a><a href="{REPO}">Source on GitHub</a></div>
<p class="meta">Shurui Liu · unrefereed preprint, December 2026{f" · {PAGES} pages" if PAGES else ""} · {N_AUDIT} theorems checked by Lean's kernel, standard axioms only</p>
</div>
{CHART}
</div></header>

<nav aria-label="Sections"><div class="bar"><div class="scroll"><a href="#idea">The idea</a><a href="#conjecture">The conjecture</a>
<a href="#implies">What it implies</a><a href="#predictions">New predictions</a><a href="#theorems">Theorems</a>
<a href="#lean">Lean</a><a href="#status">Status</a></div><button type="button" id="theme" aria-pressed="false">Dark mode</button></div></nav>

<main>
<section id="idea" class="band"><div class="wrap">
<h2>Congruences see only the abelian shadow</h2>
<p>Take a prime pattern, such as twin primes $(p,p+2)$, Goldbach pairs $(p,N-p)$ or primes $n^2+1$, and a
<em>Frobenius datum</em>: for every prime $p$ a conjugacy class $\\Phi(p)$ in a compact group $G$, for instance the
Frobenius of $p$ in a Galois extension, or the Sato–Tate angle of $p$ for an elliptic curve. How are $\\Phi(p)$ and
$\\Phi(p+2)$ distributed jointly? The Adelic Haar Hypothesis, the prime side of BRH, answers: only the abelian part of the datum, the part that congruences can detect
by class field theory over $\\mathbb Q$, is correlated along the pattern, and it follows the Hardy–Littlewood law of the
pattern; everything else is independent and Haar-random. The resulting law is the <em>entangled Haar measure</em>
$\\mu_{{\\Psi,\\mathcal D}}$.</p>
<div class="figs">
<div class="fig"><b>GRH</b><span>is the one-point case with square-root error terms</span></div>
<div class="fig"><b>Twin primes</b><span>and Goldbach are the trivial datum: Hardy–Littlewood</span></div>
<div class="fig"><b>35/81</b><span>predicted for $a_p,a_{{p+2}}(11a1)$ both even among twin primes; observed {e_tw['obs']}</span></div>
<div class="fig"><b>{N_AUDIT}</b><span>theorems checked by Lean, including RH and twin primes from BRH</span></div>
</div>
<p>Goldbach and Hardy–Littlewood statistics differ by complex conjugation: the Goldbach law is the Hardy–Littlewood
law of $(n,n-N)$ twisted by $n\\mapsto -n$, which acts on the abelian shadow as the archimedean Frobenius. The same
sign selects the Katz–Sarnak symmetry types on the zero side.</p>
</div></section>

<section id="conjecture" class="band" style="background:var(--soft)"><div class="wrap">
<h2>The conjecture</h2>
<p class="note">A condensed version of Section 2 of the paper, which states the conjecture with all definitions.
$\\vartheta(n)=\\log n$ if $n$ is prime and $0$ otherwise; $G^\\natural$ is the set of conjugacy classes of $G$.</p>
<div class="defs">
<div><h3>Linear patterns</h3><p>$\\Psi=(\\psi_1,\\dots,\\psi_k)$ with $\\psi_i(n)=\\langle a_i,n\\rangle+b_i$ affine-linear on
$\\mathbb Z^d$, no two proportional, $|b_i|\\le Cx$, and a convex body $\\mathcal B\\subseteq[-x,x]^d$. It is admissible if for
every prime $\\ell$ some $n$ has $\\ell\\nmid\\psi_1(n)\\cdots\\psi_k(n)$. Examples: $T_{{\\mathbf h}}(n)=(n+h_1,\\dots,n+h_k)$
and $G_N(n)=(n,N-n)$.</p></div>
<div><h3>Hardy–Littlewood measure</h3><p>$\\nu_{{\\Psi,\\ell}}$ is the image of Haar measure on
$U_\\ell=\\{{n\\in\\mathbb Z_\\ell^d:\\psi_i(n)\\in\\mathbb Z_\\ell^\\times\\ \\forall i\\}}$ under
$n\\mapsto(\\psi_i(n))_i$, and $\\nu_\\Psi=\\bigotimes_\\ell\\nu_{{\\Psi,\\ell}}$ on $(\\widehat{{\\mathbb Z}}^\\times)^k$.
The singular series is $\\mathfrak S(\\Psi)=\\prod_\\ell\\beta_\\ell(1-\\tfrac1\\ell)^{{-k}}$ with
$\\beta_\\ell=\\mathrm{{Haar}}(U_\\ell)$.</p></div>
<div><h3>Frobenius data</h3><p>$\\mathcal D=(G,S,\\Phi,\\alpha,\\kappa)$: a compact group $G$, a finite set $S$ of primes,
classes $\\Phi(p)\\in G^\\natural$ for $p\\notin S$, a surjection $\\alpha:G\\to A$ onto a finite abelian group (the
<em>abelian shadow</em>) and $\\kappa:(\\mathbb Z/m)^\\times\\to A$, such that (FD1) $\\alpha(\\Phi(p))=\\kappa(p\\bmod m)$,
and (FD2) the $\\Phi(p)$ with $p\\equiv b\\bmod m'$ are equidistributed for Haar measure on the coset
$\\alpha^{{-1}}(\\kappa(b))$, for every multiple $m'$ of $m$.</p></div>
<div><h3>Entangled Haar measure</h3><p>$$\\mu_{{\\Psi,\\mathcal D}}=\\int_{{(\\widehat{{\\mathbb Z}}^\\times)^k}}\\ \\bigotimes_{{i=1}}^k
\\mathrm{{Haar}}_{{\\kappa(u_i\\bmod m)}}\\,d\\nu_\\Psi(u)$$ on $G^k$: draw the congruence classes of the pattern values from
the Hardy–Littlewood measure, then the Frobenius elements independently and Haar-randomly in the fibres of $\\alpha$.</p></div>
</div>
<div class="conj">
<p><b>Adelic Haar Hypothesis (AHH).</b> For an admissible linear pattern $\\Psi$, a Frobenius datum $\\mathcal D$ and
continuous class functions $f_1,\\dots,f_k$ on $G$,
$$\\begin{{aligned}}&\\sum_{{\\substack{{n\\in\\mathbb Z^d\\cap\\mathcal B\\\\ \\psi_i(n)\\notin S}}}}\\ \\prod_{{i=1}}^k\\vartheta(\\psi_i(n))\\,f_i\\bigl(\\Phi(\\psi_i(n))\\bigr)\\\\
&\\qquad=\\mathfrak S(\\Psi)\\operatorname{{vol}}(\\mathcal B_+)\\int_{{G^k}}\\prod_i f_i\\,d\\mu_{{\\Psi,\\mathcal D}}+o(x^d),\\end{{aligned}}$$
uniformly in $|b_i|\\le Cx$ and convex $\\mathcal B$; in the strong form ($d=1$, $f_i$ characters of unitary representations) the
error is $O_\\varepsilon(x^{{1/2+\\varepsilon}})$.</p>
<p><b>BRH Conjecture.</b> For Frobenius data of motivic or automorphic origin over $\\mathbb Q$:</p>
<ol type="I">
<li><b>Prime side.</b> AHH holds for every admissible linear pattern, with square-root error for one-parameter patterns,
and its analogue holds for polynomial patterns with Galois pattern fields (for the trivial datum: Bateman–Horn).</li>
<li><b>Zero side.</b> Harmonic families have the Katz–Sarnak symmetry types and the CFKRS moments and CFZ ratios at leading
order, with arithmetic factors from the local measures; zeros in the $t$-aspect are GUE. Pattern families, such as
$L(s,\\chi_{{p^*}})$ for $p$ running over twin primes, have low-lying zeros and moments whose constants are computed from
$\\nu_\\Psi$.</li>
<li><b>Functoriality.</b> $\\beta_*\\mu_{{\\Psi,\\mathcal D}}=\\mu_{{\\Psi,\\mathcal D'}}$ for every morphism of data $\\beta$.</li>
</ol></div>
<p class="note">Part (III) is a theorem for linear patterns. The paper also states the conjecture over $\\mathbb F_q[T]$,
where it has a cohomological form (Conjecture 4.3).</p>
</div></section>

<section id="implies" class="band"><div class="wrap">
<h2>What it implies</h2>
<p>{n_ok} of these deductions are checked in Lean 4 with Mathlib. "Instance" means the statement is a special case of an
axiom of BRH; the proofs of RH, GRH, twin primes, Polignac, Dickson and Goldbach follow the classical routes, now
machine-checked.</p>
<div class="tbl"><table class="stack"><thead><tr><th>Statement</th><th>How it follows</th><th>Status</th><th>Lean theorem</th></tr></thead>
<tbody>{imp_rows}</tbody></table></div>
</div></section>

<section id="predictions" class="band" style="background:var(--soft)"><div class="wrap">
<h2>New predictions, tested</h2>
<p>All predictions were computed from the conjecture before comparison with the data; the exact values are rational
numbers or Euler products. The column <i>z</i> is the deviation from the BRH value in standard errors. Section 5 of the paper
summarizes the tests, and Appendix A gives all tables, the statistical method and the code.</p>
<div class="tbl"><table class="stack"><thead><tr><th>Prediction</th><th>Data</th><th>BRH</th><th>Alternative</th>
<th>Observed</th><th><i>z</i></th><th>Derivation</th></tr></thead><tbody>{pred_rows}</tbody></table></div>
<p class="note">For Goldbach, the standard errors account for the primes shared by different $N$. In the
class-number couplings along highly composite Goldbach numbers the data show a systematic secondary term of relative
order $N^{{-1/2}}$, the size allowed by the conjecture (Appendix A.4).</p>
</div></section>

<section id="theorems" class="band"><div class="wrap">
<h2>Theorems proved in the paper</h2>
<p>Structural results about the entangled measures, unconditional theorems, and consequences of BRH, with their status in
Lean. Numbers refer to the paper.</p>
<div class="tbl"><table class="stack"><thead><tr><th>Result</th><th>Statement</th><th>Status</th><th>Note</th></tr></thead>
<tbody>{pap_rows}</tbody></table></div>
</div></section>

<section id="lean" class="band" style="background:var(--soft)"><div class="wrap">
<h2>Lean formalization</h2>
<div class="cols">
<div>
<p>The definitions of Section 2 and the BRH Conjecture are stated in Lean 4 with Mathlib (<code>lean/BRH/Statement.lean</code>); Appendix C of the paper describes the formalization.
From this statement Lean's kernel checks the deductions of Mathlib's <code>RiemannHypothesis</code>, GRH for Dirichlet
$L$-functions, Hardy–Littlewood in progressions, Dickson, prime $k$-tuples, twin primes, de Polignac and Goldbach for large
even numbers, the explicit predictions $35/81$, $5/189$ and the Goldbach constants, and structural results.
All {N_AUDIT} audited theorems use only the axioms <code>propext</code>, <code>Classical.choice</code> and
<code>Quot.sound</code>; there is no <code>sorry</code> outside the statement file used by <code>lake comparator</code>.</p>
<p>Not formalized: Chebotarev's density theorem, global class field theory, Artin and automorphic $L$-functions and étale
cohomology are not in Mathlib, so the forcing theorem, GRH beyond Dirichlet $L$-functions and the cohomology of
Conjecture 4.3 are not formalized (its deduction of AHH is).</p>
</div>
<div>
<pre><code>git clone {REPO}.git
cd brh/lean
lake exe cache get &amp;&amp; lake build
lake env lean BRH/Verify.lean   # #print axioms</code></pre>
<p class="note">Lean and Mathlib v4.35.0. See <a href="{BLOB}lean/README.md">lean/README.md</a> for the full list of
theorems and what is formalized.</p>
</div></div>
</div></section>

<section id="status" class="band"><div class="wrap">
<h2>Status and caveats</h2>
<ul class="tight">
<li>This is an unrefereed preprint. The conjecture is open; it contains the Hardy–Littlewood conjecture with
square-root error terms.</li>
<li>The Lean theorems are implications from BRH; they are not evidence that BRH is true. The evidence is the numerical
agreement of its new predictions, against naive alternatives that the data reject by tens to thousands of standard
errors.</li>
<li>The deductions of the famous conjectures follow classical routes. What is new is the conjecture itself, its
structural theorems (non-abelian invisibility, Goldbach reciprocity, forcing, the decorated Montgomery–Soundararajan
identity) and its predictions.</li>
<li>Open problems are listed in Section 6 of the paper.</li>
</ul>
</div></section>
</main>

<footer class="band"><div class="wrap">
<p><i>Prime Patterns Beyond the Riemann Hypothesis</i>, by Shurui Liu (<a href="mailto:srliu@stanford.edu">srliu@stanford.edu</a>).
The work was developed with an AI agent at the direction of the author; Appendix B of the paper describes the
workflow, which Clotho (Conjecture Loop with Orchestrated Testing and Human Oversight, in preparation) implements in
code. Code, data and paper are under the Apache License 2.0 at
<a href="{REPO}">{REPO.removeprefix('https://')}</a>.
Built from commit <code>{E(commit)}</code> on {built}.</p>
</div></footer>

<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" integrity="sha384-7zkQWkzuo3B5mTepMUcHkMB5jZaolc2xDwL6VFqjFALcbeS9Ggm/Yr2r3Dy4lfFg" crossorigin="anonymous"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" integrity="sha384-43gviWU0YVjaDtb/GhzOouOXtZMP/7XUzwPTstBeZFe/+rCMvRwr4yROQP43s0Xk" crossorigin="anonymous"></script>
<script>
{{
  const glue = () => {{
    for (const k of document.querySelectorAll(".katex")) {{
      const n = k.nextSibling;
      if (k.parentElement.classList.contains("katex-display") || !n || n.nodeType !== 3) continue;
      const m = n.data.match(/^(?:-[A-Za-z]+|[.,;:!?)]+)/);
      if (!m) continue;
      const w = document.createElement("span");
      w.className = "nobr";
      k.replaceWith(w);
      w.append(k, m[0]);
      n.data = n.data.slice(m[0].length);
    }}
  }};
  const go = () => {{
    if (!window.renderMathInElement) return;
    renderMathInElement(document.body, {{
      delimiters: [{{left: "$$", right: "$$", display: true}}, {{left: "$", right: "$", display: false}}],
      throwOnError: false
    }});
    glue();
  }};
  const label = () => {{
    for (const c of document.querySelectorAll(".stack td:not([data-l])")) {{
      let i = 0, p = c;
      while ((p = p.previousElementSibling)) i += p.colSpan;
      c.dataset.l = c.closest("table").rows[0].cells[i]?.textContent || "";
    }}
  }};
  label();
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", go); else go();
}}
{THEME_JS.replace("{", "{{").replace("}", "}}")}
</script>
</body>
</html>
"""

OUT.mkdir(exist_ok=True)
(OUT / "index.html").write_text(PAGE, encoding="utf-8")
shutil.copy(ROOT / "BRH_conjecture.pdf", OUT / "BRH_conjecture.pdf")
mp = (ROOT / "docs" / "brh-map.html").read_text(encoding="utf-8")
assert mp.count('<html lang="en">') == 1 and mp.count("<head>") == 1 and mp.count("</body>") == 1
mp = mp.replace('<html lang="en">', '<html lang="en" data-theme="light">')
mp = mp.replace("<head>", "<head>\n" + THEME_HEAD, 1)
mp = mp.replace("</body>", (
    '<div class="brhbar"><a href="index.html">BRH home</a>'
    '<button type="button" id="theme" aria-pressed="false">Dark mode</button></div>'
    '<style>.brhbar{position:fixed;top:10px;right:12px;z-index:9;display:flex;gap:8px}'
    '.brhbar a,.brhbar button{font:600 13px/1 Inter,system-ui,sans-serif;min-height:44px;padding:0 14px;display:inline-flex;'
    'align-items:center;border-radius:8px;border:1px solid var(--rule);background:var(--bg);color:var(--ink);'
    'text-decoration:none;cursor:pointer}</style>'
    "<script>" + THEME_JS + "</script></body>"), 1)
(OUT / "map.html").write_text(mp, encoding="utf-8")
(OUT / ".nojekyll").write_text("")
print(f"wrote {OUT / 'index.html'} ({len(PAGE)} bytes), {len(P)} predictions, {len(M.implications)} implications, "
      f"{len(M.paper)} results; Lean theorems linked: {len(LEAN)}")
