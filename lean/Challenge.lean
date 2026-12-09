module

public import Mathlib

/-!
# The BRH Conjecture implies RH, GRH, Hardy–Littlewood in progressions, Dickson and Goldbach

This file is the statement of record. It contains the definitions of the formal BRH Conjecture
of the accompanying paper `BRH_conjecture.pdf` (whose prime side is the Adelic Haar Hypothesis)
and of the classical conjectures, followed by the advertised theorems with `sorry`.
`Solution.lean` proves them, and Comparator checks that the two files state the same theorems.

**Proved, with standard hypotheses (classical reductions).**
* `riemannHypothesis_of_theta_isBigO`: if `θ(x) = x + O(x^{1/2+ε})` for every `ε > 0`, the Riemann
  Hypothesis holds (Mathlib's `RiemannHypothesis`).
* `grh_of_theta_isBigO`: if moreover `θ(x, χ) = O(x^{1/2+ε})` for every non-trivial Dirichlet
  character `χ`, every zero of every Dirichlet `L`-function with `0 < Re s < 1` has `Re s = 1/2`.
* `dickson_of_hardyLittlewood`, `polignac_of_hardyLittlewood`,
  `goldbachForLargeEven_of_hardyLittlewood`: the Hardy–Littlewood conjecture for linear patterns
  implies Dickson's conjecture, de Polignac's conjecture (consecutive primes with every even gap)
  and Goldbach's conjecture for all sufficiently large even numbers.

**Proved, assuming the BRH Conjecture.** For every context `X`, `BRHConjecture X` implies RH,
GRH for Dirichlet `L`-functions, the Hardy–Littlewood conjecture in arithmetic progressions,
Dickson's conjecture, the prime `k`-tuples conjecture, Polignac's and the twin prime conjecture,
and Goldbach's conjecture for all sufficiently large even numbers.

**What the BRH implications use.** The BRH Conjecture is unproved. Among its components is the
Hardy–Littlewood conjecture in arithmetic progressions with square-root error terms (part (I)
for the trivial and cyclotomic data, `AHH` and `AHHStrong`). The proofs compute the entangled Haar
measures of these data and then apply the classical reductions above. They do not use the zero
side, the polynomial patterns or functoriality.

**How to read the definitions.** The definitions below are a verbatim copy of the library module
`BRH.Statement`: prime patterns, Frobenius data and the entangled Haar measure, polynomial
patterns, the zero side, the BRH Conjecture, and the classical conjectures. Mathlib has no
motives, automorphic `L`-functions or Artin map, so the notions of the conjecture that depend on
them ("data of motivic origin", "harmonic families", "primitive `L`-functions attached to a
datum", "forced classes") are fields of a `BRHContext`. The theorems hold for every context; a
context only has to contain the trivial and the cyclotomic data and list the zeros of `ζ` as the
primitive `L`-function of the trivial datum.
-/

-- BEGIN DEFINITIONS

/-!
## Prime patterns and Hardy–Littlewood measures

Definitions of Section 2.2 of the paper: the prime weight `ϑ`, linear patterns `Ψ` of rank
`d` and length `k`, admissibility, the local Hardy–Littlewood densities `β_ℓ(Ψ)`, the singular
series `𝔖(Ψ)`, the Hardy–Littlewood measure at finite level `m`, and lattice-point sums
over convex regions.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-- The prime weight: `ϑ(n) = log n` if `n` is a positive prime, and `0` otherwise. -/
noncomputable def vartheta (n : ℤ) : ℝ :=
  if 0 < n ∧ n.natAbs.Prime then Real.log n else 0

/-- A linear pattern of rank `d` and length `k`: the affine-linear forms
`ψᵢ(n) = ∑ⱼ aᵢⱼ nⱼ + bᵢ` on `ℤ^d`. -/
structure LinearPattern (d k : ℕ) where
  /-- linear parts -/
  a : Fin k → Fin d → ℤ
  /-- constant terms -/
  b : Fin k → ℤ

namespace LinearPattern

variable {d k : ℕ} (Ψ : LinearPattern d k)

/-- The value `ψᵢ(n)`. -/
def eval (i : Fin k) (n : Fin d → ℤ) : ℤ := (∑ j, Ψ.a i j * n j) + Ψ.b i

/-- The real extension of `ψᵢ`, used to define the region `K₊`. -/
noncomputable def evalReal (i : Fin k) (t : Fin d → ℝ) : ℝ := (∑ j, (Ψ.a i j : ℝ) * t j) + Ψ.b i

/-- The reduction of `ψᵢ` modulo `m`. -/
def evalMod (m : ℕ) (i : Fin k) (n : Fin d → ZMod m) : ZMod m :=
  (∑ j, (Ψ.a i j : ZMod m) * n j) + (Ψ.b i : ZMod m)

/-- Non-degeneracy: every form is non-constant and no two forms are proportional
(as affine-linear functions). -/
def NonDegenerate : Prop :=
  (∀ i, Ψ.a i ≠ 0) ∧
    ∀ i j, i ≠ j → ¬ ∃ c : ℚ, (∀ l, (Ψ.a j l : ℚ) = c * Ψ.a i l) ∧ (Ψ.b j : ℚ) = c * Ψ.b i

/-- Admissibility: for every prime `ℓ` some value of `n` makes all forms prime to `ℓ`
(equivalently, `ℓ ∤ ψ₁(n) ⋯ ψ_k(n)`). -/
def Admissible : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ n : Fin d → ℤ, ∀ i, ¬ ((ℓ : ℤ) ∣ Ψ.eval i n)

/-- The local density `β_ℓ(Ψ)`: the proportion of `n mod ℓ` at which all forms are units. -/
noncomputable def localDensity (ℓ : ℕ) : ℝ :=
  (Nat.card {n : Fin d → ZMod ℓ // ∀ i, Ψ.evalMod ℓ i n ≠ 0} : ℝ) / (ℓ : ℝ) ^ d

/-- The local factor `β_ℓ(Ψ) (1 - 1/ℓ)^{-k}` of the singular series. -/
noncomputable def singularFactor (ℓ : ℕ) : ℝ := Ψ.localDensity ℓ / (1 - 1 / (ℓ : ℝ)) ^ k

/-- The primes up to `y`. -/
def primesUpTo (y : ℕ) : Finset ℕ := (range (y + 1)).filter Nat.Prime

/-- Partial products `∏_{ℓ ≤ y} β_ℓ(Ψ)(1-1/ℓ)^{-k}`. -/
noncomputable def partialSingular (y : ℕ) : ℝ := ∏ ℓ ∈ primesUpTo y, Ψ.singularFactor ℓ

/-- The singular series `𝔖(Ψ) = ∏_ℓ β_ℓ(Ψ)(1-1/ℓ)^{-k}` (limit of the partial products). -/
noncomputable def singularSeries : ℝ := limUnder atTop Ψ.partialSingular

/-- The Hardy–Littlewood measure at level `m`: the probability that `(ψᵢ(n) mod m)ᵢ = c`, for `n`
uniform modulo `m` conditioned on all values being units modulo `m`. By the Chinese remainder
theorem this is the image modulo `m` of the measure `ν_Ψ = ⊗_ℓ ν_{Ψ,ℓ}` of Definition 2.2. -/
noncomputable def hlProb (m : ℕ) (c : Fin k → ZMod m) : ℝ :=
  (Nat.card {n : Fin d → ZMod m // ∀ i, IsUnit (Ψ.evalMod m i n) ∧ Ψ.evalMod m i n = c i} : ℝ) /
    (Nat.card {n : Fin d → ZMod m // ∀ i, IsUnit (Ψ.evalMod m i n)} : ℝ)

/-- The region `K₊ = {t ∈ K : ψᵢ(t) > 0 for all i}`. -/
def Kplus (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := {t | t ∈ K ∧ ∀ i, 0 < Ψ.evalReal i t}

end LinearPattern

/-- The box `[-x, x]^d`. -/
def box (d : ℕ) (x : ℝ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-x) x)

/-- The sum `∑_{n ∈ ℤ^d ∩ K} F(n)` (a finite sum when `K` is bounded). -/
noncomputable def latticeSum {d : ℕ} (K : Set (Fin d → ℝ)) (F : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ᶠ n ∈ {n : Fin d → ℤ | (fun j => (n j : ℝ)) ∈ K}, F n

/-- The pattern sum `∑_{n ∈ ℤ^d ∩ K} ∏ᵢ ϑ(ψᵢ(n))`, restricted to `ψᵢ(n) ≡ cᵢ (mod m)`. -/
noncomputable def patternSumAP {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ))
    (m : ℕ) (c : Fin k → ZMod m) : ℂ :=
  latticeSum K (fun n => if ∀ i, ((Ψ.eval i n : ℤ) : ZMod m) = c i then
    ∏ i, (vartheta (Ψ.eval i n) : ℂ) else 0)

/-- **The Hardy–Littlewood conjecture for linear patterns, in arithmetic progressions**
(Section 2.2 of the paper: the image modulo `m` of `ν_Ψ` is the limiting law of `(ψᵢ(n) mod m)ᵢ`
along prime tuples). For a modulus `m ≥ 1` and unit classes `cᵢ ∈ (ℤ/m)ˣ`, the pattern sum of a
non-degenerate pattern restricted to `ψᵢ(n) ≡ cᵢ (mod m)` is `𝔖(Ψ) ν_Ψ(c) vol(K₊) + o(x^d)`,
uniformly in the constant terms `|bᵢ| ≤ C x` and in the convex region `K ⊆ [-x,x]^d`. -/
def HardyLittlewoodAP : Prop :=
  ∀ (d k : ℕ) (a : Fin k → Fin d → ℤ) (C : ℝ) (m : ℕ) [NeZero m] (c : Fin k → (ZMod m)ˣ) (ε : ℝ),
    0 < ε → ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ b : Fin k → ℤ, (∀ i, |(b i : ℝ)| ≤ C * x) →
      (LinearPattern.mk a b).NonDegenerate →
      ∀ K : Set (Fin d → ℝ), Convex ℝ K → K ⊆ box d x →
        ‖patternSumAP ⟨a, b⟩ K m (fun i => (c i : ZMod m)) -
            (((LinearPattern.mk a b).singularSeries *
                (LinearPattern.mk a b).hlProb m (fun i => (c i : ZMod m)) *
              (volume ((LinearPattern.mk a b).Kplus K)).toReal : ℝ) : ℂ)‖ ≤ ε * x ^ d

end BRH

end

/-!
## Frobenius data, abelian shadows and the entangled Haar measure

Definitions of Sections 2.3–2.4 of the paper and the prime side (I) for linear patterns
(Conjecture 2.11 and its square-root form).
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

/-- A *Frobenius datum* (Definition 2.3): a compact group `G` with Frobenius classes `Φ(p)`
(represented by elements of `G`), a finite exceptional set `S`,
and an abelian shadow `α : G → A` matched by `κ : (ℤ/m)ˣ → A` with congruences.
Conditions (FD1)–(FD2) are *not* fields: for data of motivic or automorphic origin they are part
of the conjecture (BRH, preamble). -/
structure FrobeniusDatum where
  /-- the compact group -/
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  /-- Frobenius elements (representatives of the classes `Φ(p)`) -/
  Φ : ℕ → G
  /-- the finite exceptional set of primes -/
  S : Finset ℕ
  /-- the abelian shadow -/
  A : Type
  [commGroup : CommGroup A]
  [fintype : Fintype A]
  [decEq : DecidableEq A]
  α : G →* A
  α_surj : Function.Surjective α
  α_open : ∀ a : A, IsOpen (α ⁻¹' {a})
  /-- the cyclotomic modulus of the shadow -/
  m : ℕ
  κ : (ZMod m)ˣ →* A
  κ_surj : Function.Surjective κ
  S_dvd : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S

attribute [instance] FrobeniusDatum.group FrobeniusDatum.top FrobeniusDatum.topGroup
  FrobeniusDatum.compact FrobeniusDatum.t2 FrobeniusDatum.meas FrobeniusDatum.borel
  FrobeniusDatum.commGroup FrobeniusDatum.fintype FrobeniusDatum.decEq

/-- Class functions on a group. -/
def IsClassFunction {G : Type} [Group G] (f : G → ℂ) : Prop := ∀ g h : G, f (g * h * g⁻¹) = f h

/-- A finite-dimensional continuous unitary representation of `G`. -/
structure UnitaryRep (G : Type) [Group G] [TopologicalSpace G] where
  r : ℕ
  ρ : G →* Matrix.unitaryGroup (Fin r) ℂ
  cont : Continuous (fun g => ((ρ g : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))

/-- The character `g ↦ tr ρ(g)` of a unitary representation. -/
noncomputable def UnitaryRep.character {G : Type} [Group G] [TopologicalSpace G] (π : UnitaryRep G)
    (g : G) : ℂ :=
  Matrix.trace ((π.ρ g : Matrix.unitaryGroup (Fin π.r) ℂ) : Matrix (Fin π.r) (Fin π.r) ℂ)

namespace FrobeniusDatum

variable (D : FrobeniusDatum)

/-- The normalized Haar (probability) measure of the compact group `G`. -/
noncomputable def haar : Measure D.G := Measure.haarMeasure ⊤

/-- The normalized Haar measure on the coset `α⁻¹(a)`. -/
noncomputable def cosetHaar (a : D.A) : Measure D.G := ProbabilityTheory.cond D.haar (D.α ⁻¹' {a})

/-- (FD1) Cyclotomic shadow: `α(Φ(p)) = κ(p mod m)` for `p ∉ S`. -/
def FD1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ D.S → ∀ hcop : Nat.Coprime p D.m,
    D.α (D.Φ p) = D.κ (ZMod.unitOfCoprime p hcop)

/-- (FD2) Chebotarev–Sato–Tate in progressions: for `m ∣ m'` and `b ∈ (ℤ/m')ˣ`, the classes
`Φ(p)`, `p ≡ b (mod m')`, are equidistributed for the Haar measure of the coset
`α⁻¹(κ(b mod m))`. -/
def FD2 : Prop :=
  ∀ (m' : ℕ) (hm : D.m ∣ m') (b : (ZMod m')ˣ) (f : D.G → ℂ), Continuous f → IsClassFunction f →
    (fun x : ℕ =>
        (∑ p ∈ (range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p ∉ D.S ∧ ((p : ZMod m') = (b : ZMod m'))), f (D.Φ p)) -
          (∫ g, f g ∂(D.cosetHaar (D.κ (ZMod.unitsMap hm b)))) *
            (((range (x + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod m') = (b : ZMod m')))).card : ℂ))
      =o[atTop]
        (fun x : ℕ => (((range (x + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod m') = (b : ZMod m')))).card : ℝ))

/-- The image `ν̄_Ψ` of the Hardy–Littlewood measure on `A^k` (via reduction modulo `m` and `κ`). -/
noncomputable def shadowLaw {d k : ℕ} (Ψ : LinearPattern d k) (a : Fin k → D.A) : ℝ :=
  ∑ᶠ c ∈ {c : Fin k → (ZMod D.m)ˣ | ∀ i, D.κ (c i) = a i}, Ψ.hlProb D.m (fun i => (c i : ZMod D.m))

/-- **The entangled Haar measure** `μ_{Ψ,D}` on `G^k` (Definition 2.6): a mixture, weighted by the
Hardy–Littlewood law of the abelian shadows, of products of Haar measures on the fibres of `α`.
For an admissible pattern it is a probability measure. The paper defines it only in that case. -/
noncomputable def entangled {d k : ℕ} (Ψ : LinearPattern d k) : Measure (Fin k → D.G) :=
  ∑ a : Fin k → D.A, ENNReal.ofReal (D.shadowLaw Ψ a) • Measure.pi (fun i => D.cosetHaar (a i))

/-- The decorated pattern sum `∑_{n ∈ ℤ^d ∩ K, ψᵢ(n) ∉ S} ∏ᵢ ϑ(ψᵢ(n)) fᵢ(Φ(ψᵢ(n)))`. -/
noncomputable def decoratedSum {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ))
    (f : Fin k → D.G → ℂ) : ℂ :=
  latticeSum K (fun n => if ∀ i, (Ψ.eval i n).toNat ∉ D.S then
    ∏ i, (vartheta (Ψ.eval i n) : ℂ) * f i (D.Φ (Ψ.eval i n).toNat) else 0)

/-- The predicted main term `𝔖(Ψ) vol(K₊) ∫ ∏ fᵢ dμ_{Ψ,D}`. -/
noncomputable def mainTerm {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ))
    (f : Fin k → D.G → ℂ) : ℂ :=
  ((Ψ.singularSeries * (volume (Ψ.Kplus K)).toReal : ℝ) : ℂ) *
    ∫ g, ∏ i, f i (g i) ∂(D.entangled Ψ)

/-- **AHH for linear patterns** (Conjecture 2.11): for continuous class functions `fᵢ`,
decorated pattern sums equal the main term up to `o(x^d)`, uniformly in the constant terms
`|bᵢ| ≤ C x` and in convex regions `K ⊆ [-x,x]^d`. -/
def AHH : Prop :=
  ∀ (d k : ℕ) (a : Fin k → Fin d → ℤ) (C : ℝ) (f : Fin k → D.G → ℂ),
    (∀ i, Continuous (f i)) → (∀ i, IsClassFunction (f i)) →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ b : Fin k → ℤ, (∀ i, |(b i : ℝ)| ≤ C * x) →
      (LinearPattern.mk a b).NonDegenerate →
      ∀ K : Set (Fin d → ℝ), Convex ℝ K → K ⊆ box d x →
        ‖D.decoratedSum ⟨a, b⟩ K f - D.mainTerm ⟨a, b⟩ K f‖ ≤ ε * x ^ d

/-- **The square-root form** of AHH (part (I) of the BRH Conjecture): for one-parameter linear
patterns and characters of finite-dimensional unitary representations, the error term is
`O(x^{1/2+ε})`. -/
def AHHStrong : Prop :=
  ∀ (k : ℕ) (a : Fin k → Fin 1 → ℤ) (C : ℝ) (π : Fin k → UnitaryRep D.G) (ε : ℝ), 0 < ε →
    ∃ X₀ M : ℝ, ∀ x ≥ X₀, ∀ b : Fin k → ℤ, (∀ i, |(b i : ℝ)| ≤ C * x) →
      (LinearPattern.mk a b).NonDegenerate →
      ∀ K : Set (Fin 1 → ℝ), Convex ℝ K → K ⊆ box 1 x →
        ‖D.decoratedSum ⟨a, b⟩ K (fun i => (π i).character) -
            D.mainTerm ⟨a, b⟩ K (fun i => (π i).character)‖ ≤ M * x ^ ((1 : ℝ) / 2 + ε)

end FrobeniusDatum

/-- A morphism of Frobenius data `D → D'`: a continuous surjective homomorphism `β : G → G'`
with `Φ' = β ∘ Φ` at every prime outside both exceptional sets (e.g. a symmetric power or tensor
product, onto its image, or the restriction to a quotient field). -/
structure DatumMorphism (D D' : FrobeniusDatum) where
  β : D.G →* D'.G
  cont : Continuous β
  surj : Function.Surjective β
  comm : ∀ p, p.Prime → p ∉ D.S → p ∉ D'.S → D'.Φ p = β (D.Φ p)

/-- **Functoriality** (part (III)): for admissible patterns, entangled measures are natural in the
datum. (The entangled measure of the paper is defined for admissible patterns only. For a
non-admissible pattern the formal `entangled` need not be a probability measure, but the main
term of AHH vanishes anyway because `𝔖(Ψ) = 0`.) -/
def Functoriality (D D' : FrobeniusDatum) : Prop :=
  ∀ (μ : DatumMorphism D D') (d k : ℕ) (Ψ : LinearPattern d k), Ψ.Admissible →
    (D.entangled Ψ).map (fun g i => μ.β (g i)) = D'.entangled Ψ

/-- The trivial datum (the trivial motive): `G = A = 1`, `m = 1`, `S = ∅`. -/
def trivialDatum : FrobeniusDatum where
  G := Unit
  Φ := fun _ => ()
  S := ∅
  A := Unit
  α := 1
  α_surj := fun _ => ⟨(), rfl⟩
  α_open := fun _ => isOpen_discrete _
  m := 1
  κ := 1
  κ_surj := fun _ => ⟨1, rfl⟩
  S_dvd := fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (not_le.mpr hp.one_lt)

/-! ### The cyclotomic data -/

/-- The discrete group `(ℤ/m)ˣ ≅ Gal(ℚ(ζ_m)/ℚ)` carries the discrete σ-algebra. -/
instance ZMod.units_discreteMeasurableSpace (m : ℕ) : DiscreteMeasurableSpace (ZMod m)ˣ :=
  ⟨fun s => MeasurableSpace.measurableSet_comap.mpr
    ⟨Units.val '' s, MeasurableSpace.measurableSet_top, Set.preimage_image_eq s Units.val_injective⟩⟩

instance ZMod.units_borelSpace (m : ℕ) : BorelSpace (ZMod m)ˣ :=
  ⟨(eq_top_iff.mpr fun s _ => DiscreteMeasurableSpace.forall_measurableSet s).trans
    borel_eq_top_of_discrete.symm⟩

/-- The cyclotomic datum of level `m` (the Artin motive of `ℚ(ζ_m)`): `G = A = (ℤ/m)ˣ`,
`Φ(p) = p mod m`, `S` the primes dividing `m`, and `α = κ = id`. Its decorated sums are sums over
primes in arithmetic progressions modulo `m`, twisted by Dirichlet characters. -/
@[reducible] def cycloDatum (m : ℕ) [NeZero m] : FrobeniusDatum where
  G := (ZMod m)ˣ
  Φ := fun p => if h : Nat.Coprime p m then ZMod.unitOfCoprime p h else 1
  S := m.primeFactors
  A := (ZMod m)ˣ
  α := MonoidHom.id _
  α_surj := Function.surjective_id
  α_open := fun _ => isOpen_discrete _
  m := m
  κ := MonoidHom.id _
  κ_surj := Function.surjective_id
  S_dvd := fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne m⟩

end BRH

end

/-!
## Polynomial patterns, Bateman–Horn constants and forced classes

Section 2.5 of the paper: polynomial patterns `f₁(n), …, f_k(n)`, their local densities and
Bateman–Horn constant `𝔖(f)`, the Hardy–Littlewood law of `n` at finite level, forced classes,
and the polynomial form of the prime side (Conjecture 2.12), including the Bateman–Horn
conjecture (its trivial-datum case, for arbitrary irreducible polynomials).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-- A polynomial pattern: `k` integer polynomials in one variable. -/
structure PolyPattern (k : ℕ) where
  f : Fin k → Polynomial ℤ

namespace PolyPattern

variable {k : ℕ} (P : PolyPattern k)

/-- `fᵢ(n) mod ℓ`. -/
noncomputable def evalMod (ℓ : ℕ) (i : Fin k) (n : ZMod ℓ) : ZMod ℓ :=
  ((P.f i).map (Int.castRingHom (ZMod ℓ))).eval n

/-- The local density: the proportion of `n mod ℓ` at which all `fᵢ(n)` are units. -/
noncomputable def localDensity (ℓ : ℕ) : ℝ :=
  (Nat.card {n : ZMod ℓ // ∀ i, P.evalMod ℓ i n ≠ 0} : ℝ) / (ℓ : ℝ)

/-- The local factor `(1 - ω(ℓ)/ℓ)(1 - 1/ℓ)^{-k}`. -/
noncomputable def factor (ℓ : ℕ) : ℝ := P.localDensity ℓ / (1 - 1 / (ℓ : ℝ)) ^ k

/-- Partial Bateman–Horn products over `ℓ ≤ y`. -/
noncomputable def partialConstant (y : ℕ) : ℝ := ∏ ℓ ∈ LinearPattern.primesUpTo y, P.factor ℓ

/-- The Bateman–Horn constant `𝔖(f)` (limit of the partial products, taken in increasing order of
`ℓ`; the product converges conditionally). -/
noncomputable def constant : ℝ := limUnder atTop P.partialConstant

/-- The hypotheses of Bateman–Horn: distinct irreducible polynomials of positive degree with
positive leading coefficients. -/
def Valid : Prop :=
  (∀ i, Irreducible (P.f i)) ∧ (∀ i, 0 < (P.f i).natDegree) ∧ (∀ i, 0 < (P.f i).leadingCoeff) ∧
    Function.Injective P.f

/-- `∑_{1 ≤ n ≤ x} ∏ᵢ ϑ(fᵢ(n))`. -/
noncomputable def primeSum (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, ∏ i, vartheta ((P.f i).eval (n : ℤ))

open Classical in
/-- The Hardy–Littlewood law of `n mod M`: uniform on the classes where all `fᵢ(n)` are units
(the image of `ν_f = ⊗_ℓ ν_{f,ℓ}` modulo `M`). -/
noncomputable def hlLaw (M : ℕ) (r : ZMod M) : ℝ :=
  if ∀ i, IsUnit (P.evalMod M i r) then
    1 / (Nat.card {r' : ZMod M // ∀ i, IsUnit (P.evalMod M i r')} : ℝ)
  else 0

end PolyPattern

/-- **The Bateman–Horn conjecture** (with `ϑ`-weights): `∑_{n ≤ x} ∏ ϑ(fᵢ(n)) = 𝔖(f) x + o(x)`. -/
def BatemanHorn : Prop :=
  ∀ (k : ℕ) (P : PolyPattern k), P.Valid →
    Tendsto (fun x : ℕ => P.primeSum x / x) atTop (𝓝 P.constant)

/-- Forced-class data for a datum `D` and a polynomial pattern `P` with Galois pattern fields
(Theorem 2.8): for each `i`, the restriction `res i : G → Γ i = Gal(Fᵢ/ℚ)` with
`Fᵢ = L ∩ Kᵢ^{ab}`, and for `n` in a class modulo `M` the forced conjugacy class of `Frob_{fᵢ(n)}`.
Class field theory determines these data (the Artin map at the principal prime `(n - θᵢ)`);
Mathlib has no Artin map yet, so they enter the formal conjecture as parameters of the context. -/
structure ForcingData (D : FrobeniusDatum) {k : ℕ} (P : PolyPattern k) where
  Γ : Fin k → Type
  [grp : ∀ i, Group (Γ i)]
  res : ∀ i, D.G →* Γ i
  M : ℕ
  forced : ∀ i, ZMod M → Set (Γ i)

attribute [instance] ForcingData.grp

/-- **AHH for polynomial patterns** (Conjecture 2.12): Frobenius data of the prime values `fᵢ(n)`
are Haar-distributed on the fibres over the forced classes, the forced classes being distributed by
the Hardy–Littlewood law of `n`. -/
def AHHpoly (D : FrobeniusDatum) {k : ℕ} (P : PolyPattern k) (Fd : ForcingData D P) : Prop :=
  ∀ g : Fin k → D.G → ℂ, (∀ i, Continuous (g i)) → (∀ i, IsClassFunction (g i)) →
    Tendsto (fun x : ℕ =>
        (∑ n ∈ Icc 1 x, if ∀ i, ((P.f i).eval (n : ℤ)).toNat ∉ D.S then
            ∏ i, (vartheta ((P.f i).eval (n : ℤ)) : ℂ) * g i (D.Φ ((P.f i).eval (n : ℤ)).toNat)
          else 0) / (x : ℂ))
      atTop
      (𝓝 ((P.constant : ℂ) * ∑ᶠ r : ZMod Fd.M, (P.hlLaw Fd.M r : ℂ) *
        ∏ i, ∫ h, g i h ∂(ProbabilityTheory.cond D.haar ((Fd.res i) ⁻¹' Fd.forced i r))))

end BRH

end

/-!
## The zero side

Section 2.6 and Conjectures 2.13–2.15 of the paper: test functions, the Katz–Sarnak densities
`W_U, W_Sp, W_O`, zero data of individual `L`-functions (with the concrete cases of `ζ` and of
Dirichlet `L`-functions), GUE pair correlation and independence, harmonic families (indicator,
`1`-level density, leading-order moments), and pattern families of quadratic Dirichlet
`L`-functions (low-lying zeros and moments at `σ = 1` and `σ = 1/2`).
-/

@[expose] public section

open Finset Filter MeasureTheory Complex
open scoped Topology

namespace BRH

/-! ## Test functions and symmetry types -/

/-- The Fourier transform `φ̂(ξ) = ∫ φ(x) e^{-2πixξ} dx`. -/
noncomputable def fourierHat (φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, φ x * Complex.exp (-2 * Real.pi * I * x * ξ)

/-- Test functions for low-lying zeros: even Schwartz functions whose Fourier transform vanishes
for `|ξ| ≥ 1`. -/
structure TestFunction where
  φ : SchwartzMap ℝ ℂ
  even : ∀ x, φ (-x) = φ x
  supp : ∀ ξ : ℝ, 1 ≤ |ξ| → fourierHat φ ξ = 0

/-- The three symmetry types. -/
inductive SymmetryType
  | U | Sp | O

/-- The `1`-level densities as functionals: `W_U = 1`, `W_Sp = 1 - sin(2πx)/(2πx)`,
`W_O = 1 + δ₀/2`. -/
noncomputable def W : SymmetryType → TestFunction → ℂ
  | .U, φ => ∫ x, φ.φ x
  | .Sp, φ => ∫ x, φ.φ x * (1 - (Real.sinc (2 * Real.pi * x) : ℂ))
  | .O, φ => (∫ x, φ.φ x) + φ.φ 0 / 2

/-- The symmetry type selected by the indicator (`+1 ↦ Sp`, `-1 ↦ O`, otherwise `U`). -/
noncomputable def symmetryOfIndicator (i : ℝ) : SymmetryType :=
  if i = 1 then .Sp else if i = -1 then .O else .U

/-! ## Zeros of individual `L`-functions -/

/-- Zero data of an `L`-function: the multiplicity of the zero `1/2 + iγ`, and the degree. -/
structure ZeroData where
  mult : ℝ → ℕ
  degree : ℕ

namespace ZeroData

variable (Z : ZeroData)

/-- `N(T) = ∑_{0 < γ ≤ T} mult(γ)`. -/
noncomputable def count (T : ℝ) : ℝ := ∑ᶠ γ ∈ Set.Ioc 0 T, (Z.mult γ : ℝ)

/-- The pair-correlation sum over pairs of distinct zeros (with multiplicity) in `(0, T]`,
at the scale of the mean spacing `2π / (d log T)`. -/
noncomputable def pairSum (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ᶠ γ ∈ Set.Ioc 0 T, ∑ᶠ γ' ∈ Set.Ioc 0 T,
    (if γ = γ' then (Z.mult γ : ℝ) * ((Z.mult γ : ℝ) - 1) else (Z.mult γ : ℝ) * Z.mult γ') *
      f ((γ - γ') * Z.degree * Real.log T / (2 * Real.pi))

/-- **GUE pair correlation** (Montgomery; Rudnick–Sarnak): for continuous compactly supported
`f`, `N(T)⁻¹ ∑_{γ ≠ γ'} f(…) → ∫ f(u) (1 - (sin πu / πu)²) du`. -/
def GUEPairCorrelation : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun T => Z.pairSum T f / Z.count T) atTop
      (𝓝 (∫ u, f u * (1 - Real.sinc (Real.pi * u) ^ 2)))

end ZeroData

/-- **Independence** of the zeros of two distinct primitive `L`-functions: their
cross-correlation is Poissonian. -/
def ZeroData.Independent (Z Z' : ZeroData) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun T => (∑ᶠ γ ∈ Set.Ioc 0 T, ∑ᶠ γ' ∈ Set.Ioc 0 T,
        (Z.mult γ : ℝ) * Z'.mult γ' * f ((γ - γ') * Z'.degree * Real.log T / (2 * Real.pi))) /
        Z.count T) atTop (𝓝 (∫ u, f u))

/-- The zeros of `ζ` on the critical line, with multiplicity. -/
noncomputable def zetaZeros : ZeroData where
  mult γ := (analyticOrderAt riemannZeta (1 / 2 + γ * I)).toNat
  degree := 1

/-- The zeros of a Dirichlet `L`-function on the critical line, with multiplicity. -/
noncomputable def dirichletZeros {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ZeroData where
  mult γ := (analyticOrderAt (DirichletCharacter.LFunction χ) (1 / 2 + γ * I)).toNat
  degree := 1

/-! ## Harmonic families -/

/-- A harmonic family of `L`-functions (abstract: Mathlib has no automorphic `L`-functions), with
its members of conductor `≤ X`, log-conductors, zeros, central values, the second moments
`∫ tr(g²) dμ_p^F` of its local measures, and the arithmetic factors of its moment recipe. -/
structure LFamily where
  ι : Type
  members : ℕ → Finset ι
  logCond : ι → ℝ
  zeros : ι → ZeroData
  centralValue : ι → ℂ
  traceSq : ℕ → ℝ
  arithFactor : ℕ → ℝ

namespace LFamily

variable (F : LFamily)

/-- The indicator `i(F)`: the average over primes of `∫ tr(g²) dμ_p^F`. -/
noncomputable def indicator : ℝ :=
  limUnder atTop (fun y : ℕ =>
    (∑ p ∈ LinearPattern.primesUpTo y, F.traceSq p) / (LinearPattern.primesUpTo y).card)

/-- The `1`-level density `D(π, φ) = ∑_γ φ(γ log c_π / 2π)`. -/
noncomputable def oneLevel (π : F.ι) (φ : TestFunction) : ℂ :=
  ∑' γ : ℝ, ((F.zeros π).mult γ : ℂ) * φ.φ (γ * F.logCond π / (2 * Real.pi))

/-- **Katz–Sarnak** (Conjecture 2.13(a)): the averaged `1`-level density is `W_G`, with `G`
selected by the indicator. -/
def KatzSarnak : Prop :=
  ∀ φ : TestFunction,
    Tendsto (fun X : ℕ => (∑ π ∈ F.members X, F.oneLevel π φ) / ((F.members X).card : ℂ)) atTop
      (𝓝 (W (symmetryOfIndicator F.indicator) φ))

/-- The random-matrix exponent of the `k`-th moment. -/
def rmtExponent : SymmetryType → ℕ → ℕ
  | .U, k => k ^ 2
  | .Sp, k => k * (k + 1) / 2
  | .O, k => k * (k - 1) / 2

/-- The random-matrix factor of the `k`-th moment (Keating–Snaith, Conrey–Farmer). -/
noncomputable def rmtFactor : SymmetryType → ℕ → ℝ
  | .U, k => ∏ j ∈ range k, ((j.factorial : ℝ) / (j + k).factorial)
  | .Sp, k => 2 ^ (k * (k + 1) / 2) * ∏ j ∈ Icc 1 k, ((j.factorial : ℝ) / (2 * j).factorial)
  | .O, k => 2 ^ (k * (k - 1) / 2) * ∏ j ∈ Icc 1 (k - 1), ((j.factorial : ℝ) / (2 * j).factorial)

/-- The `k`-th moment statistic: `|L(½)|^{2k}` for unitary families, `L(½)^k` otherwise. -/
noncomputable def momentStat (G : SymmetryType) (k : ℕ) (z : ℂ) : ℂ :=
  match G with
  | .U => ((‖z‖ ^ (2 * k) : ℝ) : ℂ)
  | _ => z ^ k

/-- **Leading-order moments** (Conjecture 2.13(b)): the `k`-th moment is asymptotic to
`a_k(F) g_k(G) (log X)^{e_k(G)}` (the CFKRS recipe at leading order). -/
def LeadingMoments : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun X : ℕ =>
        (∑ π ∈ F.members X, momentStat (symmetryOfIndicator F.indicator) k (F.centralValue π)) /
          (((F.members X).card : ℂ) *
            ((Real.log X) ^ (rmtExponent (symmetryOfIndicator F.indicator) k) : ℝ)))
      atTop (𝓝 ((F.arithFactor k * rmtFactor (symmetryOfIndicator F.indicator) k : ℝ) : ℂ))

end LFamily

/-! ## Pattern families of quadratic Dirichlet `L`-functions -/

/-- `χ_{p*}`, the quadratic character modulo an odd prime `p` (`χ_{p*}(n) = (n/p)`), and the
trivial character modulo `p` otherwise. -/
noncomputable def quadChar (p : ℕ) : DirichletCharacter ℂ p :=
  if hp : p.Prime ∧ p ≠ 2 then
    haveI : Fact p.Prime := ⟨hp.1⟩
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  else 1

/-- `L(s, χ_{p*})` (and `0` for `p = 0`). -/
noncomputable def quadL (p : ℕ) (s : ℂ) : ℂ :=
  if hp : p ≠ 0 then
    haveI : NeZero p := ⟨hp⟩
    DirichletCharacter.LFunction (quadChar p) s
  else 0

/-- The zeros of `L(s, χ_{p*})`. -/
noncomputable def quadZeros (p : ℕ) : ZeroData :=
  if hp : p ≠ 0 then
    haveI : NeZero p := ⟨hp⟩
    dirichletZeros (quadChar p)
  else ⟨fun _ => 0, 1⟩

/-- The Kronecker symbol `(D/ℓ)` for a prime `ℓ` (`χ₈` at `ℓ = 2`). -/
noncomputable def kron (D : ℤ) (ℓ : ℕ) : ℤ :=
  if ℓ = 2 then ZMod.χ₈ (D : ZMod 8)
  else if h : ℓ.Prime then
    haveI : Fact ℓ.Prime := ⟨h⟩
    legendreSym ℓ D
  else 0

/-- `t* = ±t ≡ 1 (mod 4)`. -/
def pstar (t : ℤ) : ℤ := if t % 4 = 1 then t else -t

/-- A two-form one-parameter pattern `ψᵢ(n) = aᵢ n + bᵢ` (e.g. `(n, n+h)` or `(n, N-n)`). -/
structure PairPattern where
  a : Fin 2 → ℤ
  b : Fin 2 → ℤ

namespace PairPattern

variable (Ψ : PairPattern)

/-- `ψᵢ(n)`. -/
def val (i : Fin 2) (n : ℤ) : ℤ := Ψ.a i * n + Ψ.b i

/-- The `n ≤ x` at which both values are odd primes. -/
noncomputable def primePairs (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => ∀ i, 2 < Ψ.val i n ∧ (Ψ.val i n).natAbs.Prime)

open Classical in
/-- The local factor `G^{(·)}_{ℓ,σ}(r)`: the average, over `n mod 8ℓ` with `n ≡ r (mod 8)` and both
values prime to `8ℓ` (the Hardy–Littlewood law), of `∏_{i ∈ I} (1 - χ_{ψᵢ(n)*}(ℓ) ℓ^{-σ})^{-1}`. -/
noncomputable def localFactor (I : Finset (Fin 2)) (σ : ℝ) (ℓ : ℕ) (r : ℕ) : ℝ :=
  let cls := (range (8 * ℓ)).filter
    (fun n : ℕ => n % 8 = r ∧ ∀ i, Int.gcd (Ψ.val i (n : ℤ)) (8 * ℓ) = 1)
  (∑ n ∈ cls, ∏ i ∈ I, (1 - (kron (pstar (Ψ.val i (n : ℤ))) ℓ : ℝ) * (ℓ : ℝ) ^ (-σ))⁻¹) / cls.card

open Classical in
/-- The regularized Euler product `E_r ∏_{ℓ ≤ y} (1 - 1/ℓ)^{c|I|} G_{ℓ,σ}(r)`, the average over
`r mod 8` being taken with respect to the Hardy–Littlewood law at `2`. -/
noncomputable def partialEuler (I : Finset (Fin 2)) (σ : ℝ) (c : ℕ) (y : ℕ) : ℝ :=
  let rs := (range 8).filter (fun r : ℕ => ∀ i, Int.gcd (Ψ.val i (r : ℤ)) 2 = 1)
  (∑ r ∈ rs, ∏ ℓ ∈ LinearPattern.primesUpTo y,
      (1 - 1 / (ℓ : ℝ)) ^ (c * I.card) * Ψ.localFactor I σ ℓ r) / rs.card

/-- The constants `B_Ψ, B_i` (at `σ = 1`, no regularization) and `A_Ψ, A_i` (at `σ = 1/2`). -/
noncomputable def eulerConstant (I : Finset (Fin 2)) (σ : ℝ) (c : ℕ) : ℝ :=
  limUnder atTop (Ψ.partialEuler I σ c)

/-- **Pattern moments at `σ = 1`** (Conjecture 2.15(a)): along the prime pairs of the pattern,
`E[L(1, χ_{ψ₁*}) L(1, χ_{ψ₂*})] → B_Ψ`. -/
def MomentsAtOne : Prop :=
  Tendsto (fun x : ℕ => (∑ n ∈ Ψ.primePairs x,
      quadL (Ψ.val 0 n).natAbs 1 * quadL (Ψ.val 1 n).natAbs 1) / ((Ψ.primePairs x).card : ℂ))
    atTop (𝓝 ((Ψ.eulerConstant Finset.univ 1 0 : ℝ) : ℂ))

/-- **Pattern moments at `σ = 1/2`** (Conjecture 2.15(b)):
`E[L(½, χ_{ψ₁*}) L(½, χ_{ψ₂*})] ~ (A_Ψ / 4) (log x)²`. -/
def MomentsAtHalf : Prop :=
  Tendsto (fun x : ℕ => (∑ n ∈ Ψ.primePairs x,
      quadL (Ψ.val 0 n).natAbs (1 / 2) * quadL (Ψ.val 1 n).natAbs (1 / 2)) /
        (((Ψ.primePairs x).card : ℂ) * ((Real.log x) ^ 2 : ℝ)))
    atTop (𝓝 ((Ψ.eulerConstant Finset.univ (1 / 2) 1 / 4 : ℝ) : ℂ))

/-- **Low-lying zeros of a pattern family** (Conjecture 2.14, leading order): the joint
`1`-level density of `L(s, χ_{ψ₁(n)*})` and `L(s, χ_{ψ₂(n)*})` is `W_Sp(φ₁) W_Sp(φ₂)`. -/
def LowLyingZeros : Prop :=
  ∀ φ : Fin 2 → TestFunction,
    Tendsto (fun x : ℕ => (∑ n ∈ Ψ.primePairs x, ∏ i, ∑' γ : ℝ,
        ((quadZeros (Ψ.val i n).natAbs).mult γ : ℂ) *
          (φ i).φ (γ * Real.log (Ψ.val i n).natAbs / (2 * Real.pi))) /
        ((Ψ.primePairs x).card : ℂ))
      atTop (𝓝 (∏ i, W .Sp (φ i)))

end PairPattern

end BRH

end

/-!
## The BRH Conjecture

The statement of Section 2.7 of the paper, assembled from the prime side (Conjectures 2.11, 2.12,
the square-root form, and Bateman–Horn), the zero side (Conjectures 2.13–2.15) and functoriality.

The informal notions "data of motivic or automorphic origin", "harmonic families attached to `D`",
"primitive `L`-functions attached to `D`" and "the forced classes given by class field theory"
cannot be defined in Mathlib today. They are packaged in a `BRHContext`. The context is arbitrary
except that it must contain the trivial datum (the trivial motive) and the cyclotomic data (the
Artin motives of the fields `ℚ(ζ_m)`), and must list `ζ` as the primitive `L`-function attached to
the trivial datum; these are the only properties used by the deductions in `BRH.Deductions`.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-- The data the conjecture quantifies over. -/
structure BRHContext where
  /-- Frobenius data of motivic or automorphic origin. -/
  data : Set FrobeniusDatum
  trivial_mem : trivialDatum ∈ data
  /-- the cyclotomic data (Dirichlet characters) are of motivic origin -/
  cyclo_mem : ∀ (m : ℕ) [NeZero m], cycloDatum m ∈ data
  /-- the class-field-theoretic forced classes, when the pattern fields are Galois -/
  forcing : ∀ (D : FrobeniusDatum) (k : ℕ) (P : PolyPattern k), Option (ForcingData D P)
  /-- harmonic families attached to a datum -/
  harmonic : FrobeniusDatum → Set LFamily
  /-- primitive `L`-functions attached to a datum (through their zeros) -/
  primitive : FrobeniusDatum → Set ZeroData
  zeta_mem : zetaZeros ∈ primitive trivialDatum

/-- The Hardy–Littlewood pair pattern `(n, n + h)`. -/
def hlPattern (h : ℤ) : PairPattern := ⟨![1, 1], ![0, h]⟩

/-- The Goldbach pair pattern `(n, N - n)`. -/
def goldbachPattern (N : ℤ) : PairPattern := ⟨![1, -1], ![0, N]⟩

/-- **Pattern moments for Goldbach patterns** (the Goldbach version of Conjecture 2.15(a)): along
`p + q = N`, the mean of `L(1, χ_{p*}) L(1, χ_{q*})` is `B_{G_N} + o(1)` as `N → ∞` through even
integers. -/
def GoldbachMomentsAtOne : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(∑ n ∈ (goldbachPattern (2 * N)).primePairs (2 * N),
          quadL ((goldbachPattern (2 * N)).val 0 n).natAbs 1 *
            quadL ((goldbachPattern (2 * N)).val 1 n).natAbs 1) /
          (((goldbachPattern (2 * N)).primePairs (2 * N)).card : ℂ) -
        (((goldbachPattern (2 * N)).eulerConstant Finset.univ 1 0 : ℝ) : ℂ)‖)
    atTop (𝓝 0)

/-- **The BRH Conjecture**: a formal version of the conjecture of Section 2.7 of the paper. Its
divergences from the paper are listed in `formalization.yaml`. -/
def BRHConjecture (X : BRHContext) : Prop :=
  -- (I) prime side: (FD1)–(FD2) for data of motivic origin, AHH for linear patterns, its
  -- square-root form, AHH for polynomial patterns, and Bateman–Horn (trivial datum, arbitrary
  -- irreducible polynomials)
  (∀ D ∈ X.data, D.FD1 ∧ D.FD2 ∧ D.AHH ∧ D.AHHStrong) ∧
  (∀ D ∈ X.data, ∀ (k : ℕ) (P : PolyPattern k) (Fd : ForcingData D P),
      X.forcing D k P = some Fd → AHHpoly D P Fd) ∧
  BatemanHorn ∧
  -- (II.a) harmonic families and the t-aspect
  (∀ D ∈ X.data, ∀ F ∈ X.harmonic D, F.KatzSarnak ∧ F.LeadingMoments) ∧
  (∀ D ∈ X.data, ∀ Z ∈ X.primitive D, Z.GUEPairCorrelation) ∧
  (∀ D ∈ X.data, ∀ D' ∈ X.data, ∀ Z ∈ X.primitive D, ∀ Z' ∈ X.primitive D',
      Z ≠ Z' → Z.Independent Z') ∧
  -- (II.b) pattern families
  (∀ h : ℤ, Even h → h ≠ 0 →
      (hlPattern h).MomentsAtOne ∧ (hlPattern h).MomentsAtHalf ∧ (hlPattern h).LowLyingZeros) ∧
  GoldbachMomentsAtOne ∧
  -- (III) functoriality
  (∀ D ∈ X.data, ∀ D' ∈ X.data, Functoriality D D')

end BRH

end

/-!
## The famous conjectures

Statements of the classical conjectures that the BRH Conjecture implies (Sections 3 and 4), and the
twisted Chebyshev function used to state the square-root form of the prime number theorem in
arithmetic progressions. The Riemann Hypothesis is Mathlib's `RiemannHypothesis`.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-- The twin prime conjecture. -/
def TwinPrimeConjecture : Prop := ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + 2).Prime

/-- **De Polignac's conjecture**: every positive even number is the difference of two consecutive
primes infinitely often. That is, for every even `h > 0` there are infinitely many primes `p` such
that `p + h` is prime and no number strictly between `p` and `p + h` is prime. -/
def PolignacConjecture : Prop :=
  ∀ h : ℕ, 0 < h → Even h → ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + h).Prime ∧
    ∀ q, p < q → q < p + h → ¬ q.Prime

/-- Goldbach's conjecture for all sufficiently large even numbers. -/
def GoldbachForLargeEven : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n

/-- The pattern sum `∑_{n ∈ ℤ^d ∩ K} ∏ᵢ ϑ(ψᵢ(n))`. -/
noncomputable def patternSum {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ)) : ℂ :=
  latticeSum K (fun n => ∏ i, (vartheta (Ψ.eval i n) : ℂ))

/-- **The Hardy–Littlewood conjecture** for all non-degenerate linear patterns (uniform in the
constant terms and in convex regions); it contains the asymptotic twin prime, prime `k`-tuple and
Goldbach conjectures. -/
def HardyLittlewoodConjecture : Prop :=
  ∀ (d k : ℕ) (a : Fin k → Fin d → ℤ) (C : ℝ) (ε : ℝ), 0 < ε →
    ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ b : Fin k → ℤ, (∀ i, |(b i : ℝ)| ≤ C * x) →
      (LinearPattern.mk a b).NonDegenerate →
      ∀ K : Set (Fin d → ℝ), Convex ℝ K → K ⊆ box d x →
        ‖patternSum ⟨a, b⟩ K -
            (((LinearPattern.mk a b).singularSeries *
              (volume ((LinearPattern.mk a b).Kplus K)).toReal : ℝ) : ℂ)‖ ≤ ε * x ^ d

/-- **Dickson's conjecture** (1904): if the distinct linear forms `aᵢ n + bᵢ` with `aᵢ ≥ 1` have no
fixed prime divisor (for every prime `ℓ` some `n` makes all of them prime to `ℓ`), then they are
simultaneously prime for infinitely many `n`. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ), (∀ i, 0 < a i) → Function.Injective (fun i => (a i, b i)) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ∀ i, ¬ (ℓ : ℤ) ∣ a i * n + b i) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, 0 < a i * n + b i ∧ (a i * n + b i).natAbs.Prime

/-- **The prime `k`-tuples conjecture**: an admissible tuple of distinct shifts `h₁, …, h_k` is
simultaneously prime for infinitely many `n`. -/
def PrimeTuplesConjecture : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℕ), Function.Injective h →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℕ, ∀ i, ¬ ℓ ∣ n + h i) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, (n + h i).Prime

/-- **The Generalized Riemann Hypothesis for Dirichlet `L`-functions**: for every Dirichlet
character `χ`, every zero of `L(s, χ)` in the critical strip `0 < Re s < 1` has real part `1/2`. -/
def GRHDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The twisted Chebyshev function `θ(x, χ) = ∑_{p ≤ x} χ(p) log p`. -/
noncomputable def thetaChi {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p * Real.log p

end BRH

end

-- END DEFINITIONS

/-! ## Advertised theorems -/

public section

open Filter Asymptotics

namespace BRH

/-! ### Consequences of the BRH Conjecture -/

/-- **BRH implies the Riemann Hypothesis.** The square-root form of the conjecture for the trivial
datum gives `θ(x) = x + O(x^{1/2+ε})`, and `riemannHypothesis_of_theta_isBigO` applies. -/
theorem BRH_implies_RiemannHypothesis (X : BRHContext) (h : BRHConjecture X) :
    RiemannHypothesis := by
  sorry

/-- **BRH implies GRH for all Dirichlet `L`-functions.** The square-root form for the cyclotomic
data, tested on a non-trivial character `χ`, gives `θ(x, χ) = O(x^{1/2+ε})`, and
`grh_of_theta_isBigO` applies. -/
theorem BRH_implies_GRH (X : BRHContext) (h : BRHConjecture X) : GRHDirichlet := by
  sorry

/-- **BRH implies the Hardy–Littlewood conjecture in arithmetic progressions**, for every modulus
`m ≥ 1` and all unit classes: for the cyclotomic datum of level `m` the entangled measure is the
Hardy–Littlewood law of the residues modulo `m`. The case `m = 1` is the Hardy–Littlewood
conjecture itself. -/
theorem BRH_implies_HardyLittlewoodAP (X : BRHContext) (h : BRHConjecture X) :
    HardyLittlewoodAP := by
  sorry

/-- **BRH implies Dickson's conjecture**, for distinct admissible forms `aᵢ n + bᵢ` with
`aᵢ ≥ 1`. -/
theorem BRH_implies_Dickson (X : BRHContext) (h : BRHConjecture X) : DicksonConjecture := by
  sorry

/-- **BRH implies the prime `k`-tuples conjecture**, for every `k`. -/
theorem BRH_implies_PrimeTuples (X : BRHContext) (h : BRHConjecture X) :
    PrimeTuplesConjecture := by
  sorry

/-- **BRH implies the twin prime conjecture.** -/
theorem BRH_implies_TwinPrime (X : BRHContext) (h : BRHConjecture X) : TwinPrimeConjecture := by
  sorry

/-- **BRH implies de Polignac's conjecture**: every positive even number is the difference of two
consecutive primes infinitely often. -/
theorem BRH_implies_Polignac (X : BRHContext) (h : BRHConjecture X) : PolignacConjecture := by
  sorry

/-- **BRH implies Goldbach's conjecture for all sufficiently large even numbers.** -/
theorem BRH_implies_GoldbachForLargeEven (X : BRHContext) (h : BRHConjecture X) :
    GoldbachForLargeEven := by
  sorry

/-! ### The classical reductions -/

/-- **The square-root prime number theorem implies the Riemann Hypothesis.** If
`θ(x) - x = O(x^{1/2+ε})` for every `ε > 0`, where `θ(x) = ∑_{p ≤ x} log p` is Mathlib's
`Chebyshev.theta`, then Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_theta_isBigO
    (h : ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  sorry

/-- **Square-root bounds in arithmetic progressions imply GRH.** If `θ(x) = x + O(x^{1/2+ε})`,
and `θ(x, χ) = ∑_{p ≤ x} χ(p) log p = O(x^{1/2+ε})` for every non-trivial Dirichlet character
`χ` of every modulus `N ≥ 1`, for every `ε > 0`, then `GRHDirichlet` holds. -/
theorem grh_of_theta_isBigO
    (h₀ : ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε))
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => thetaChi χ x) =O[atTop] fun x => x ^ (1 / 2 + ε)) :
    GRHDirichlet := by
  sorry

/-- **The Hardy–Littlewood conjecture implies Dickson's conjecture.** -/
theorem dickson_of_hardyLittlewood (h : HardyLittlewoodConjecture) : DicksonConjecture := by
  sorry

/-- **The Hardy–Littlewood conjecture implies de Polignac's conjecture.** The pair sums for
`(n, n + h)` are at least `x / 2`, while the triple sums for `(n, n + j, n + h)`, `0 < j < h`, are
`O(x)`; so the pairs with a prime in between cannot account for all prime pairs. -/
theorem polignac_of_hardyLittlewood (h : HardyLittlewoodConjecture) : PolignacConjecture := by
  sorry

/-- **The Hardy–Littlewood conjecture implies Goldbach's conjecture for all sufficiently large
even numbers.** -/
theorem goldbachForLargeEven_of_hardyLittlewood (h : HardyLittlewoodConjecture) :
    GoldbachForLargeEven := by
  sorry

end BRH

end
