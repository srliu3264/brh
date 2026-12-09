# BRH in Lean 4

A Lean 4 / Mathlib formalization of the **BRH Conjecture** of the paper *Prime Patterns Beyond the
Riemann Hypothesis* ([`../BRH_conjecture.pdf`](../BRH_conjecture.pdf)), whose prime side is the
Adelic Haar Hypothesis (AHH), with machine-checked proofs that it implies the
Riemann Hypothesis, GRH for Dirichlet `L`-functions, the Hardy–Littlewood conjecture in
arithmetic progressions, Dickson's conjecture, the prime `k`-tuples conjecture, de Polignac's and the
twin prime conjectures, and Goldbach's conjecture for all sufficiently large even numbers. The
classical reductions behind these implications are proved with their standard hypotheses.

This project is prepared for submission to the [Palomar registry](https://palomar-registry.org/):

* `Challenge.lean` is the statement of record. It may import only Mathlib, so it contains every
  definition the advertised theorems use, followed by the thirteen theorems with `sorry`.
* `Solution.lean` proves the same thirteen theorems from the library in `BRH/`.
* `comparator.json` lists them for `lake comparator`.
* `formalization.yaml` is the metadata.
* The licence is the Apache-2.0 file at the repository root.

Lean `v4.35.0`, Mathlib `v4.35.0`. No `sorry` outside the deliberate holes in `Challenge.lean`.

## The advertised theorems

All thirteen are in namespace `BRH`. Every one depends only on `propext`, `Classical.choice` and
`Quot.sound`.

**Consequences of the BRH Conjecture.** Each has the form
`∀ X : BRHContext, BRHConjecture X → T`:

| theorem | conclusion `T` |
|---|---|
| `BRH_implies_RiemannHypothesis` | Mathlib's `RiemannHypothesis` |
| `BRH_implies_GRH` | `GRHDirichlet`: for every Dirichlet character `χ` (any modulus `N ≥ 1`), every zero of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2` |
| `BRH_implies_HardyLittlewoodAP` | `HardyLittlewoodAP`: the Hardy–Littlewood asymptotic for every non-degenerate linear pattern, restricted to `ψᵢ(n) ≡ cᵢ (mod m)` for units `cᵢ`, with main term `𝔖(Ψ) ν_Ψ(c) vol(K₊)`, uniformly in the constant terms and the convex region |
| `BRH_implies_Dickson` | `DicksonConjecture`: distinct forms `aᵢ n + bᵢ` with `aᵢ ≥ 1` and no fixed prime divisor are simultaneously prime for infinitely many `n` |
| `BRH_implies_PrimeTuples` | `PrimeTuplesConjecture`: an admissible tuple of distinct shifts is simultaneously prime infinitely often |
| `BRH_implies_TwinPrime` | `TwinPrimeConjecture` |
| `BRH_implies_Polignac` | `PolignacConjecture` (de Polignac): every even `h > 0` is the difference of two consecutive primes infinitely often |
| `BRH_implies_GoldbachForLargeEven` | `GoldbachForLargeEven`: every sufficiently large even number is a sum of two primes |

**Classical reductions, with standard hypotheses.**

| theorem | statement |
|---|---|
| `riemannHypothesis_of_theta_isBigO` | if `θ(x) - x = O(x^{1/2+ε})` for every `ε > 0` (Mathlib's `Chebyshev.theta`), then `RiemannHypothesis` |
| `grh_of_theta_isBigO` | if moreover `θ(x, χ) = ∑_{p ≤ x} χ(p) log p = O(x^{1/2+ε})` for every non-trivial Dirichlet character of every modulus, then `GRHDirichlet` |
| `dickson_of_hardyLittlewood` | `HardyLittlewoodConjecture → DicksonConjecture` |
| `polignac_of_hardyLittlewood` | `HardyLittlewoodConjecture → PolignacConjecture` (consecutive primes) |
| `goldbachForLargeEven_of_hardyLittlewood` | `HardyLittlewoodConjecture → GoldbachForLargeEven` |

The further consequences that are immediate are not advertised. They are proved in
`BRH/Main.lean`:
- the Hardy–Littlewood conjecture itself (the case `m = 1` of the version in progressions);
- projections of the statement: Bateman–Horn, Montgomery's pair correlation, Katz–Sarnak and
  Chebotarev–Sato–Tate;
- Schinzel's Hypothesis H, conditional on positive Bateman–Horn constants.

## What the BRH hypothesis is, and what the proofs use

`BRHConjecture X` is the conjunction of the three parts of the conjecture in Section 2 of the
paper:
- **(I) the prime side.** For every datum of the context, the conditions (FD1)–(FD2), the Adelic
  Haar Hypothesis `AHH` for linear patterns and its square-root form `AHHStrong`, AHH for
  polynomial patterns with forced classes, and Bateman–Horn.
- **(II) the zero side.** The Katz–Sarnak density and leading-order moments for harmonic families,
  GUE pair correlation and independence for primitive `L`-functions, and the pattern-family
  conjectures for `(n, n+h)` and Goldbach patterns.
- **(III) functoriality.** For admissible patterns.

Mathlib has no motives, automorphic `L`-functions or Artin map. The notions that need them are
therefore abstract fields of a `BRHContext`: data of motivic or automorphic origin, harmonic
families, primitive `L`-functions attached to a datum, and forced classes. A context must contain:
- the trivial datum;
- the cyclotomic data `cycloDatum m` (`G = A = (ℤ/m)ˣ`, `Φ(p) = p mod m`, the Artin motives of
  the fields `ℚ(ζ_m)`);
- the zeros of `ζ`, as the primitive `L`-function of the trivial datum.

The theorems hold for every context.

The proofs use only part (I) for the trivial and cyclotomic data. That part contains the
Hardy–Littlewood conjecture in arithmetic progressions with square-root error terms, so the BRH
implications are the classical reductions applied to it, after computing the entangled Haar
measures of these data. Concretely:
- for the trivial datum the entangled measure is a probability measure, so AHH is the
  Hardy–Littlewood conjecture;
- for the cyclotomic datum of level `m` the coset Haar measures are point masses and the
  entangled measure is the Hardy–Littlewood law of the residues modulo `m`;
- tested on a non-trivial character `χ`, its integral is `φ(m)⁻¹ ∑_u χ(u) = 0`.

**Is the hypothesis satisfiable?** It is an open conjecture: it contains the Hardy–Littlewood
conjecture in arithmetic progressions with square-root error terms. An independent audit checked
every conjunct for the minimal context (nothing beyond what a context must contain), by hand, with
Lean and with Python replicas of the definitions. It found:
- true theorems: (FD1) and (FD2) for the trivial and cyclotomic data (for these data the
  decorated sums in (FD2) equal their main terms exactly), and functoriality between these data;
- widely believed conjectures: the Hardy–Littlewood conjecture in progressions with square-root
  errors, Bateman–Horn, and Montgomery's pair correlation conjecture for `ζ` (correctly
  normalized);
- new conjectures of the paper: the pattern-family moments and low-lying zeros for `(n, n+h)` and
  Goldbach patterns, at leading order. Their Lean constants reproduce the paper's numerical
  predictions;
- vacuous conjuncts: polynomial patterns with forcing, harmonic families, and independence.

The morphisms between the required data are the reductions `(ℤ/m)ˣ → (ℤ/m')ˣ` with `m' ∣ m`
compatible with `Φ` outside the exceptional sets (for example `15 → 5`), and the maps to trivial
groups. Pushforward of the Hardy–Littlewood law along them is again a Hardy–Littlewood law.

While preparing the submission we found that functoriality, stated for all patterns, failed for
non-admissible ones: the level-`m` Hardy–Littlewood law is `0/0 = 0` there, while the level-`1` law
is `1`. That made the hypothesis unsatisfiable. It is now restricted to admissible patterns, as in
the paper (Proposition 2.20). The audit also led to stating de Polignac's conjecture with
consecutive primes, aligning morphisms of data with the paper, and correcting several docstrings.

## Proof outline

* **RH** (`Deductions/Mellin.lean`, `RH.lean`, `Bridge.lean`).
  - For the trivial datum and the one-form pattern `ψ(n) = n` on `[0, x]`, the decorated sum is
    `θ(x)` and the main term is `x`, so the square-root form gives `θ(x) = x + O(x^{1/2+ε})`.
  - Since `ψ(x) - θ(x) = O(√x log x)`, the partial sums of `Λ(n) - 1` are `O(x^r)` for every
    `r > 1/2`.
  - So `s ∫₁^∞ (∑_{n≤t} (Λ(n) - 1)) t^{-s-1} dt` continues `-ζ'/ζ - ζ` holomorphically to
    `Re s > r`.
  - On the slit half-plane `{Re s > r} ∖ [1, ∞)` the identity theorem gives `ζ' = -ζ(F + ζ)`. At a
    zero, the analytic order of `ζ'` would be both one less than and at least that of `ζ`, so
    there are no zeros with `Re s > 1/2`.
  - The functional equation excludes non-trivial zeros with `Re s < 1/2`.
* **GRH** (`Cyclotomic.lean`, `GRH.lean`).
  - The same continuation, for the entire `L(s, χ)` with `χ ≠ 1`, gives a zero-free half-plane
    `Re s > 1/2`.
  - For imprimitive `χ`, `L(s, χ) = L(s, χ*) ∏_{p ∣ N} (1 - χ*(p) p^{-s})`, and these Euler
    factors do not vanish for `Re s > 0`.
  - For primitive `χ*`, the functional equation of the completed `L`-function sends a zero with
    `Re s < 1/2` to a zero of `L(1 - s, χ̄*)`.
  - For the principal character, `L(s, 1) = ζ(s) ∏_{p ∣ N} (1 - p^{-s})`, and RH applies.
* **Dickson, prime tuples, twin primes, Goldbach** (`Singular.lean`, `Additive.lean`,
  `Dickson.lean`).
  - Admissibility forces distinct forms `aᵢn + bᵢ` with `aᵢ ≥ 1` to be pairwise non-proportional
    (by comparing prime factorizations).
  - At every prime `ℓ` at most `k` residues are bad. So the local factors are positive, at least
    `1 - k²/ℓ²` for `ℓ ≥ k`, and at most `1` for `ℓ` prime to all `aᵢ` and `aᵢbⱼ - aⱼbᵢ`
    (Bernoulli's inequality).
  - Hence the singular series converges to a positive limit (Weierstrass's product inequality on
    the tail).
  - For `(n, n+h)` and `(n, N-n)` it is at least `1`, uniformly in `N`.
  - The Hardy–Littlewood asymptotic on `[0, x]` then forces infinitely many prime tuples,
    respectively a Goldbach representation of every large even `N`.
* **De Polignac** (`Polignac.lean`).
  - For even `h > 0`, the Hardy–Littlewood asymptotic gives `∑_{m ≤ x} ϑ(m)ϑ(m+h) ≥ x/2` for large
    `x`.
  - For each `0 < j < h`, it bounds `∑_{m ≤ x} ϑ(m)ϑ(m+j)ϑ(m+h)` by `K_j x`.
  - If beyond some point every prime pair `(p, p+h)` had a prime `p + j` in between, then beyond a
    threshold `M` each pair would carry a factor `ϑ(p+j) ≥ log M`. That would bound the pair sum
    by `O(1) + x ∑_j K_j / log M < x/2`.
* **Hardy–Littlewood in progressions** (`Cyclotomic.lean`). AHH for the cyclotomic datum, tested
  on indicator functions of points of `(ℤ/m)ˣ`.

## Predictions (`BRH/Predictions/`, not part of the Palomar submission)

These theorems derive the conjecture's new, explicit predictions from `BRHConjecture`, for any
context that contains the relevant Frobenius datum. They use AHH for that datum and an exact
evaluation of its entangled measure.

| theorem | statement |
|---|---|
| `BRH_implies_twin_root_law_11a1` | among twin primes `p, p + 2 ∉ {2, 11}` (weights `log p log(p+2)`), `x³ − x² + x + 1` has a root modulo both members with frequency `35/81` |
| `BRH_implies_twin_split_law_23` | among twin primes, `x³ − x − 1` splits completely modulo both members with frequency `5/189` |
| `BRH_implies_goldbach_root_law_11a1` | among representations `N = p + q`, `x³ − x² + x + 1` has a root modulo `p` and `q` with frequency within any `η` of `1/3`, `41/81` or `11/27` (as `11 ∣ N`, `N` a non-zero square or a non-square mod 11), for all large even `N` |
| `BRH_implies_goldbach_split_law_23` | the same with `x³ − x − 1` splitting completely modulo `p` and `q` (both of the form `x² + 23y²`): `0`, `5/189` or `2/63` according as `23 ∣ N`, `(N/23) = 1` or `−1` |
| `BRH_implies_twin_invisible_cubic` | for every cubic `S₃`-datum, `∑ log p log(p+2) (r(p) − 1)(r(p+2) − 1) = o(x)` over twin primes (`r` = number of roots) |
| `twin_law_of_AHH`, `goldbach_law_of_AHH` | for a cubic datum, AHH implies that these proportions tend to the entangled integral, for any pair of class-function events |
| `AHH_invisible` | the AHH step of Proposition 2.16(i): under AHH, a decoration with mean zero on every coset of `ker α` gives `o(x^d)`, for every compact datum (that characters of irreducible representations not factoring through `α` have mean zero on the cosets is not formalized) |
| `BRH_implies_goldbach_character_law`, `BRH_implies_hl_character_law` | Proposition 2.19: for Dirichlet characters `η₁, η₂` mod `m` and even `N ≡ 0 (mod m)`, `∑_{p+q=N} log p log q η₁(p)η₂(q) / ∑ log p log q → η₂(−1) 𝟙[η₁η₂ = 1]`; for fixed even `h ≡ 0 (mod m)`, the twin-type ratio tends to `𝟙[η₁η₂ = 1]` |
| `singularSeries_goldbach_eq`, `hlProb_goldbach_eq` | Theorem 2.18(i), unconditional: `𝔖(n, N − n) = 𝔖(n, n + N) = 𝔖(n, n − N)`, and the Hardy–Littlewood laws correspond under `(u₁, u₂) ↦ (u₁, −u₂)` |

## Function fields (`BRH/Predictions/Lefschetz.lean`)

| theorem | statement |
|---|---|
| `lefschetz_error_bound` | a trace `∑ᵢ mᵢ αᵢ` whose high-weight part is within `ε` of `M`, and whose low-weight eigenvalues have `‖αᵢ‖ ≤ Q` and total multiplicity `∑ ‖mᵢ‖ ≤ B` (complex `mᵢ`), is within `ε + B·Q` of `M` |
| `cohomological_AHH_error`, `cohomological_AHH_threshold` | with `M = qⁿμ`, an error at most `K q^{(1−c/2)n}` on the high weights, `‖αᵢ‖ ≤ q^{(2−c)n/2}` and `∑ ‖mᵢ‖ ≤ Cⁿ Φ` on the low weights, the normalized error is at most `(K q^{-cn/2} + Φ (C q^{-c/2})ⁿ) / ‖μ‖`, which tends to `0` when `q > C^{2/c}` |
| `cohomological_AHH_implies_AHH` | hence Conjecture 4.3 (i)–(ii), with the Lefschetz formula and Deligne's bound as hypotheses, implies that the normalized decorated pattern sums tend to `1` |

Mathlib has no étale cohomology or weights, so the cohomological objects of Conjecture 4.3 are
not formalized: the theorem checks the deduction from them. The multiplicities `mᵢ` appear
explicitly; an earlier version of the paper used a Betti bound without them, which does not
suffice.

The cubic datum `cubicDatum c q S` has `G = S₃` (discrete), `A = {±1}`, `α = sign`, `κ` the
quadratic character modulo `q`, and `Φ(p)` read off from the number of roots modulo `p`. That this
is the Frobenius datum of the splitting field rests on classical theorems that are not formalized:
Dedekind's theorem (the class from the factorization modulo `p`), Stickelberger's theorem ((FD1):
`sign Φ(p) = (p/q)`) and Chebotarev's theorem ((FD2)). The BRH Conjecture asserts (FD1) and (FD2)
for the data in its context; for these data they hold by those theorems. The identifications "root modulo `p` ⟺ `a_p(11a1)` even" and "splits completely
⟺ `p = x² + 23y²` ⟺ `τ(p) ≡ 2 mod 23`" are classical as well; the Lean statements are about root
counts. The numerical tests of all these predictions, to `10^11`, are in Appendix A of the
conjecture paper (summarized in its Section 5) and in `code/exp7_*`.

## Files

| file | content |
|---|---|
| `Challenge.lean` | statement of record: a verbatim copy of the definitions in `BRH/Statement.lean`, then the thirteen theorems with `sorry` |
| `Solution.lean` | the thirteen theorems, proved from `BRH.Deductions` |
| `BRH/Statement.lean` | all definitions used by the statements: patterns, Hardy–Littlewood measures and singular series, Frobenius data, the entangled Haar measure, AHH and its square-root form, the trivial and cyclotomic data, polynomial patterns and Bateman–Horn, the zero side, the context and `BRHConjecture`, and the classical conjectures |
| `BRH/Deductions/Trivial.lean`, `Cyclotomic.lean` | entangled measures of the trivial and cyclotomic data |
| `BRH/Deductions/Singular.lean`, `Additive.lean`, `Dickson.lean`, `Polignac.lean` | singular series and the counting arguments |
| `BRH/Deductions/Mellin.lean`, `RH.lean`, `Bridge.lean`, `GRH.lean` | analytic continuation and zero-free half-planes |
| `BRH/Main.lean` | the non-advertised consequences |
| `BRH/Predictions/FiniteData.lean` | Haar and entangled measures of finite data; regrouping by residues |
| `BRH/Predictions/S3Datum.lean` | `S₃` as a compact group, the cubic datum, coset averages |
| `BRH/Predictions/Laws.lean` | the entangled integral of pair patterns; AHH ⇒ twin and Goldbach laws |
| `BRH/Predictions/Constants.lean` | the explicit constants and the four prediction theorems |
| `BRH/Predictions/Structure.lean` | non-abelian invisibility and Goldbach reciprocity (i) |
| `BRH/Predictions/GoldbachCharacters.lean` | Proposition 2.19: Goldbach statistics of Dirichlet characters |
| `BRH/Predictions/Lefschetz.lean` | Conjecture 4.3 ⇒ AHH over `𝔽_q[T]` for `q > C^{2/c}`: the bookkeeping from the Lefschetz trace formula |
| `BRH/Verify.lean` | `#print axioms` for every theorem |
| `scripts/sync-challenge.py` | keeps the definitions in `Challenge.lean` identical to `BRH/Statement.lean` |
| `scripts/check-lean-sources.py`, `verify-comparator.sh`, `validate-formalization.rb` | Palomar's checks, from the Apache-2.0 PalomarTemplate |

Comparator requires every declaration used by the statements to be identical in the Challenge
and Solution environments. This includes auxiliary proof terms and private auxiliary lemmas,
whose names involve the module. So all definitions live in the single module
`BRH/Statement.lean`, in the same order as in `Challenge.lean`, and contain no tactic proofs.
Edit `BRH/Statement.lean`, then run `python3 scripts/sync-challenge.py --write`.

## Checking

From this directory:

```text
python3 scripts/check-lean-sources.py      # module system, file sizes
python3 scripts/sync-challenge.py          # Challenge definitions match BRH/Statement.lean
lake exe cache get && lake build           # builds the library, Challenge and Solution
ruby scripts/validate-formalization.rb     # metadata has no template values
./scripts/verify-comparator.sh             # lake comparator, as Palomar runs it (needs bwrap)
```

The last command checks that `Solution` proves exactly the theorems stated in `Challenge`, with
the permitted axioms only. It replays the proofs through Lean's kernel and the independent kernels
con-ron and NanoDa. The GitHub workflow `.github/workflows/lean.yml` runs all of these. The manual
workflow `palomar-preflight.yml` runs Palomar's own verification pipeline on a commit.

## Sources, prior work, authorship

* **Sources.**
  - The conjecture and the implications are those of the accompanying paper
    `BRH_conjecture.pdf`, which is unrefereed.
  - The reductions are classical: the error term in the prime number theorem and the zeros of
    `ζ` and `L(s, χ)` (see Ingham, *The Distribution of Prime Numbers*, 1932; Davenport,
    *Multiplicative Number Theory*).
  - The Hardy–Littlewood conjectures and their singular series: Hardy–Littlewood, *Partitio
    numerorum III*, 1923; Green–Tao, *Linear equations in primes*, 2010.
  - Dickson's conjecture: Dickson, 1904.

  The Lean proofs are independent of these sources.
* **Prior formalizations.** Mathlib provides `RiemannHypothesis`, Dirichlet `L`-functions with
  their functional equation and non-vanishing on `Re s = 1`, Chebyshev functions, and Mellin
  transforms. We did not search systematically for earlier formalizations of the implications
  proved here, so the novelty of the formalization is unknown.
* **Authorship and process.**
  - The conjecture, the paper and this formal development were produced by an AI agent (Claude
    Code, by Anthropic) at the direction of Shurui Liu (srliu@stanford.edu). Appendix B of the
    paper describes the workflow. Shurui Liu set the goals, made the
    editorial decisions and is responsible for the submission.
  - The proofs are machine-checked. The statements were audited by independent AI agent
    sessions; no human expert has reviewed the work.
* **Licence.** Apache-2.0 (the `LICENSE` file at the repository root).
