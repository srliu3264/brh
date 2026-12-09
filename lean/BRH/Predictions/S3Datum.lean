module

public import BRH.Predictions.FiniteData

/-!
# `S₃`-data attached to cubic polynomials

Let `f = x³ + c₂x² + c₁x + c₀ ∈ ℤ[x]` have Galois group `S₃`, with quadratic resolvent field
`ℚ(√D)` of prime conductor `q` (so `(D/p) = (p/q)` for `p ∤ 2q`). Its splitting field gives the
Frobenius datum `cubicDatum c q S`:

* `G = S₃` (discrete), `A = {±1}`, `α = sign`, `m = q`, `κ` the quadratic character modulo `q`;
* `Φ(p)` is read off from the number `r(p)` of roots of `f` modulo `p` (Dedekind): `r = 3`
  gives the identity, `r = 0` a 3-cycle, and otherwise a transposition.

That this is the Frobenius datum of the splitting field rests on classical theorems that are not
formalized: Dedekind's theorem (the class from the factorization modulo `p`), Stickelberger's
theorem ((FD1): `sign Φ(p) = (p/q)`) and Chebotarev's theorem ((FD2)). The BRH Conjecture asserts
(FD1) and (FD2) for the data in its context; for these data they hold by those theorems.

The two class functions used below are the indicators of "`f` has a root modulo `p`"
(`S3.rootInd`, the elements with a fixed point) and of "`f` splits completely modulo `p`"
(`S3.splitInd`, the identity). Their averages over the two cosets of `A₃` are
`1/3, 1` and `1/3, 0` (`cosetAvg_rootInd`, `cosetAvg_splitInd`).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-! ### `S₃` as a compact group -/

/-- The symmetric group on three letters, with the discrete topology. -/
def S3 : Type := Equiv.Perm (Fin 3)

namespace S3

instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))
instance : Fintype S3 := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))
instance : DecidableEq S3 := inferInstanceAs (DecidableEq (Equiv.Perm (Fin 3)))
instance : TopologicalSpace S3 := ⊥
instance : DiscreteTopology S3 := ⟨rfl⟩
instance : MeasurableSpace S3 := ⊤
instance : DiscreteMeasurableSpace S3 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : BorelSpace S3 := ⟨borel_eq_top_of_discrete.symm⟩

/-- The sign character `S₃ → {±1}`. -/
def sign : S3 →* ℤˣ := Equiv.Perm.sign

/-- A 3-cycle. -/
def c3 : S3 := (finRotate 3 : Equiv.Perm (Fin 3))

/-- A transposition. -/
def t : S3 := (Equiv.swap 0 1 : Equiv.Perm (Fin 3))

/-- The indicator of the elements with a fixed point (`f` has a root modulo `p`). -/
def rootInd (g : S3) : ℂ := if g = c3 ∨ g = c3⁻¹ then 0 else 1

/-- The indicator of the identity (`f` splits completely modulo `p`). -/
def splitInd (g : S3) : ℂ := if g = 1 then 1 else 0

lemma sign_surjective : Function.Surjective sign := by
  intro a
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨t, by decide⟩

lemma rootInd_class : IsClassFunction rootInd := by
  have key : ∀ g h : S3, (g * h * g⁻¹ = c3 ∨ g * h * g⁻¹ = c3⁻¹) ↔ (h = c3 ∨ h = c3⁻¹) := by
    decide
  intro g h
  unfold rootInd
  rw [if_congr (key g h) rfl rfl]

lemma splitInd_class : IsClassFunction splitInd := by
  have key : ∀ g h : S3, g * h * g⁻¹ = 1 ↔ h = 1 := by decide
  intro g h
  unfold splitInd
  rw [if_congr (key g h) rfl rfl]

end S3

/-! ### The datum -/

/-- The number of roots of `x³ + c₂x² + c₁x + c₀` modulo `p` (residues `0 ≤ r < p`). -/
def cubicRootCount (c : Fin 3 → ℤ) (p : ℕ) : ℕ :=
  ((range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) ^ 3 + c 2 * (r : ℤ) ^ 2 + c 1 * r + c 0)).card

/-- The Frobenius class of `p`, read off from the number of roots modulo `p`. -/
def cubicFrob (c : Fin 3 → ℤ) (p : ℕ) : S3 :=
  if cubicRootCount c p = 0 then S3.c3 else if cubicRootCount c p = 3 then 1 else S3.t

/-- The quadratic character modulo an odd prime `q`, as a homomorphism `(ℤ/q)ˣ → {±1}`. -/
noncomputable def quadUnitChar (q : ℕ) [Fact q.Prime] : (ZMod q)ˣ →* ℤˣ :=
  (quadraticChar (ZMod q)).toUnitHom

lemma quadUnitChar_surjective (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    Function.Surjective (quadUnitChar q) := by
  intro a
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact ⟨1, map_one _⟩
  · obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact hq)
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    refine ⟨Units.mk0 b hb0, Units.ext ?_⟩
    simp [quadUnitChar, hb]

/-- **The Frobenius datum of the splitting field of a cubic** with Galois group `S₃` whose
quadratic resolvent field has prime conductor `q`; `S` is a finite set of primes containing `q`
(and the other primes dividing the discriminant). -/
@[reducible] noncomputable def cubicDatum (c : Fin 3 → ℤ) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (S : Finset ℕ)
    (hS : q ∈ S) : FrobeniusDatum where
  G := S3
  Φ := cubicFrob c
  S := S
  A := ℤˣ
  α := S3.sign
  α_surj := S3.sign_surjective
  α_open := fun _ => isOpen_discrete _
  m := q
  κ := quadUnitChar q
  κ_surj := quadUnitChar_surjective q hq
  S_dvd := fun p hp hd => by
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp (Fact.out)).mp hd
    exact this ▸ hS

/-! ### Coset averages -/

section

variable (c : Fin 3 → ℤ) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (S : Finset ℕ) (hS : q ∈ S)

instance : NeZero (cubicDatum c q hq S hS).m := ⟨(Fact.out : q.Prime).ne_zero⟩

lemma cosetAvg_eq (f : S3 → ℂ) (a : ℤˣ) :
    (cubicDatum c q hq S hS).cosetAvg f a =
      (∑ g ∈ (univ : Finset S3).filter (fun g => S3.sign g = a), f g) /
        (((univ : Finset S3).filter (fun g => S3.sign g = a)).card : ℂ) := rfl

lemma cosetAvg_rootInd_one : (cubicDatum c q hq S hS).cosetAvg S3.rootInd 1 = 1 / 3 := by
  rw [cosetAvg_eq]
  unfold S3.rootInd
  have h1 : ((univ : Finset S3).filter (fun g => S3.sign g = 1)).card = 3 := by decide
  have h2 : ((univ : Finset S3).filter (fun g => S3.sign g = 1 ∧ ¬ (g = S3.c3 ∨ g = S3.c3⁻¹))).card = 1 := by
    decide
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_filter, h1, h2]
  norm_num

lemma cosetAvg_rootInd_neg_one : (cubicDatum c q hq S hS).cosetAvg S3.rootInd (-1) = 1 := by
  rw [cosetAvg_eq]
  unfold S3.rootInd
  have h1 : ((univ : Finset S3).filter (fun g => S3.sign g = -1)).card = 3 := by decide
  have h2 : ((univ : Finset S3).filter (fun g => S3.sign g = -1 ∧ ¬ (g = S3.c3 ∨ g = S3.c3⁻¹))).card = 3 := by
    decide
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_filter, h1, h2]
  norm_num

lemma cosetAvg_splitInd_one : (cubicDatum c q hq S hS).cosetAvg S3.splitInd 1 = 1 / 3 := by
  rw [cosetAvg_eq]
  unfold S3.splitInd
  have h1 : ((univ : Finset S3).filter (fun g => S3.sign g = 1)).card = 3 := by decide
  have h2 : ((univ : Finset S3).filter (fun g => S3.sign g = 1 ∧ g = 1)).card = 1 := by decide
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, filter_filter, h1, h2]
  norm_num

lemma cosetAvg_splitInd_neg_one : (cubicDatum c q hq S hS).cosetAvg S3.splitInd (-1) = 0 := by
  rw [cosetAvg_eq]
  unfold S3.splitInd
  have h2 : ((univ : Finset S3).filter (fun g => S3.sign g = -1 ∧ g = 1)).card = 0 := by decide
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, filter_filter, h2]
  simp

end

end BRH
