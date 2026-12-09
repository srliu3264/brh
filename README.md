# BRH — Prime Patterns Beyond the Riemann Hypothesis

**Author:** Shurui Liu (srliu@stanford.edu)

A conjectural framework that unifies the Riemann Hypothesis, the Hardy–Littlewood
k-tuple, twin prime and Goldbach conjectures, Bateman–Horn, Chebotarev/Sato–Tate, and the
Katz–Sarnak symmetry types, with numerical tests of its new predictions.

**Paper:** [`BRH_conjecture.pdf`](BRH_conjecture.pdf) (source in [`conjecture/`](conjecture/)).
Section 2 states the conjecture in a self-contained way; Section 3 relates it to RH/GRH, Hardy-Littlewood,
twin primes, Goldbach, Bateman-Horn, Chebotarev/Sato-Tate, pair correlation and Katz-Sarnak; Section 4
treats the function field case and geometric Langlands; Section 5 summarizes the evidence and Section 6 lists
open problems. Appendix A gives the numerical tests in full (tables, methods, data), Appendix B the details of
the agentic workflow (how the work was done with an AI agent, following the workflow that Clotho, in
preparation, implements in code), and Appendix C the Lean formalization.

## Main ideas

* **Entangled Haar measure** `μ_{Ψ,D}`: for an additive prime pattern `Ψ` and a Frobenius
  datum `D` (a Galois/Sato–Tate group with Frobenius classes), first draw congruence classes
  from the Hardy–Littlewood local measures of `Ψ`, then draw Frobenius elements Haar-randomly
  in the fibres of the *abelian shadow* (the part of the datum seen by congruences).
* **Adelic Haar Hypothesis (AHH):** Frobenius data along prime patterns are equidistributed
  w.r.t. `μ_{Ψ,D}`. One-point case with square-root error = GRH; trivial datum = Hardy–Littlewood.
* **BRH Conjecture:** AHH is its prime side; its zero side gives the symmetry types, moments and
  low-lying zeros of families of `L`-functions, with local factors computed from the same measures;
  and a functoriality axiom ties data together.
* **Non-abelian invisibility:** linear patterns see Frobenius elements only through class field theory over Q.
* **Goldbach reciprocity:** Goldbach = Hardy–Littlewood twisted by complex conjugation; Goldbach
  detects the same self-duality that the Frobenius–Schur indicator uses for Katz–Sarnak types.
* **Frobenius forcing:** along polynomial patterns `p = f(n)`, class field theory of `Q(θ)` forces
  Frobenius elements (and Sato–Tate angles of CM forms); the rest is Haar.
* **Pattern families:** the same local measures give symmetry types and moment constants of
  families indexed by prime patterns (e.g. class-number correlations along twin primes).
* **Pattern Goursat conjecture:** the function-field (monodromy) form of AHH.
* **Twin primes (Sections 3.3 and 3.6):** the twin prime conjecture is an instance of the prime side, not a
  specialization of its one-point (GRH) part (twin primality is not Frobenian); conversely the prime
  side implies pieces of the zero side (pair correlation for alpha < 2 under RH, the conductor in
  degree-one variances, the diagonal regime in degree two).

## Lean formalization (`lean/`)

A Lean 4 / Mathlib formalization of the BRH Conjecture, prepared for the
[Palomar registry](https://palomar-registry.org/). It contains machine-checked proofs (no `sorry`,
standard axioms only, checked with `lake comparator`) that the conjecture implies:
- the Riemann Hypothesis and GRH for all Dirichlet `L`-functions;
- the Hardy–Littlewood conjecture in arithmetic progressions;
- Dickson's conjecture and the prime `k`-tuples conjecture for every `k`;
- de Polignac's conjecture (consecutive primes) and the twin prime conjecture;
- Goldbach's conjecture for all sufficiently large even numbers.

The classical reductions behind these implications are proved with standard hypotheses.
`lean/Challenge.lean` is the statement of record. See [`lean/README.md`](lean/README.md).

`lean/BRH/Predictions/` derives the conjecture's *new* predictions from the same formal statement:
- among twin primes, `x³ − x² + x + 1` has a root modulo both `p` and `p + 2` (equivalently,
  `a_p` and `a_{p+2}` of the elliptic curve 11a1 are both even) with frequency **35/81**;
- both members of a twin prime pair are of the form `x² + 23y²` (equivalently
  `τ(p) ≡ τ(p+2) ≡ 2 mod 23`) with frequency **5/189**;
- among Goldbach representations `N = p + q`, the 11a1 parities are both even with frequency
  **1/3, 41/81 or 11/27** according as `11 | N`, `(N/11) = 1` or `(N/11) = −1`; and both `p`, `q`
  are of the form `x² + 23y²` with frequency **0, 5/189 or 2/63** according to `(N/23)`;
- the AHH step of non-abelian invisibility (Proposition 2.16(i): a decoration with mean zero on
  every coset of `ker α` gives `o(x^d)`, for every compact datum), part (i) of Goldbach reciprocity
  (Theorem 2.18), and Proposition 2.19 (Goldbach and Hardy–Littlewood statistics of Dirichlet
  characters differ exactly by the sign `η₂(−1)`).

[`docs/brh-map.html`](docs/brh-map.html) maps what is proved, what is in Lean, and how the results
depend on each other (regenerate with `python3 docs/gen_map.py`).

## Numerical experiments (`code/`, outputs in `data/`)

| script | what it tests |
|---|---|
| `exp1_parity_patterns.py [X]` | parity of `a_p(11a1)` along prime pairs (35/81, 5/9) and Sato–Tate cross-moments along twins; for `X > 2·10^7` reads `a_p` from `cache/` (run to `10^9`; the Goldbach part, for `X ≤ 2·10^7`, is superseded by experiment 7) |
| `ap_curve.py label X [processes]` | `a_p` of 11a1 or 37a1 for all `p ≤ X` with PARI in parallel, written to `cache/` (not in the repository; about 6 minutes for `10^9` on 12 cores) |
| `exp2_forcing.py [NMAX] [processes]` | forcing along `n^2+1, n^2+3, n^2+27` (cubic residuacity of 2, CM angles, 23/33); run to `NMAX = 10^7` |
| `exp3_classnumber_correlations.py [X] [L] [scaling]` | correlations of `L(1, χ_{p*})` along `(p,p+h)` and Goldbach pairs, with block-jackknife errors (run to `10^9`); `scaling` tests the `N^{-1/2}` secondary term of the Goldbach couplings |
| `exp4_singular_series_average.py` | Montgomery–Soundararajan constant from singular series averages |
| `pattern_constants.py [LMAX]` | coupling constants `κ_{(n,n+h)}(1)` and `κ(1/2)` |
| `goldbach_twist_compare.py` | twisted vs untwisted Goldbach predictions for even decorations |
| `exp5_decorated_BK.py` | decorated singular series vs the conductor term: `c_q = c_0 + (1/2) log q` (Theorem 3.11 of the conjecture paper) |
| `exp6_degree2_variance.py [X]`, `exp6_variance.c X file conductor` (C, OpenMP) | short-interval variance of prime sums for 11a1 and 37a1: diagonal regime and the transition near `sqrt(X)` (Python to `10^7`; C, from the `cache/` coefficients, to `10^9`) |
| `exp7_frobenius.c X` (C, OpenMP) | Frobenius classes of five S₃/S₄ fields along twin, cousin, sexy, Sophie Germain and triplet primes up to `X` (run to `10^11`) |
| `exp7_goldbach.c Nmax N…` (C, OpenMP) | the same along Goldbach pairs `p + q = N` (466 values of `N` in six windows up to `8·10^9`), with class counts of all primes and the null-model covariances from primes shared by different `N` |
| `exp7_predictions.py`, `exp7_analyze.py X`, `exp7_tables.py X` | exact BRH predictions, χ² tests and z-scores (`data/exp7_report_*.txt`), and the paper's tables |
| `exp8_artin_variance.c X` (C, OpenMP) | short-interval variance of prime sums for the weight-one form `η(z)η(23z)`: the diagonal regime up to `√X` predicted by invisibility (run to `10^10`) |
| `exp9_geodesics.py [X] [L]` | closed geodesics of the modular surface along prime patterns of discriminants `p, p+h ≡ 1 mod 4`: coupling of the normalized total lengths `L(1, χ_p)` against the Hardy–Littlewood prediction (run to `10^9`) |
| `tables_large.py`, `exp89_tables.py` | the paper's tables for experiments 1–3, 6, 8 and 9, generated from `data/` |

Requirements: Python 3, `numpy`, `sympy`, `scipy`, and `cypari2` (PARI/GP) for experiments 1–2; a C
compiler with OpenMP for experiment 7 (`gcc -O3 -march=native -fopenmp exp7_frobenius.c -o exp7 -lm`).
Run scripts from the `code/` directory, e.g. `cd code && python exp1_parity_patterns.py 10000000`.

## Building the paper

```
cd conjecture && latexmk -pdf main.tex
```

## Website (`site/`)

`site/build.py` generates the project website in `_site/` from the paper's generated tables and
macros, the Lean sources and `docs/gen_map.py`, and copies the paper and the theorem map next to it.
Build and serve it locally with

```
python3 site/build.py && python3 -m http.server 8000 -d _site
```

`.github/workflows/pages.yml` builds and deploys it to GitHub Pages on every push that changes the
site, the paper, the docs or the Lean sources (Settings -> Pages -> Source: GitHub Actions).

## Licence

Apache-2.0; see [`LICENSE`](LICENSE). Cited papers and dependencies keep their own licences.
