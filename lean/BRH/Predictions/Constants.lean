module

public import BRH.Predictions.Laws

/-!
# Explicit Frobenius laws implied by the BRH Conjecture

Two `S₃`-fields:

* `x³ - x² + x + 1` (`c11`), whose splitting field is the 2-division field of the elliptic curve
  `X₀(11)` (Cremona 11a1), with quadratic resolvent `ℚ(√-11)`. For `p ≠ 2, 11` it has a root modulo
  `p` exactly when `a_p(11a1)` is even.
* `x³ - x - 1` (`c23`), whose splitting field is the Hilbert class field of `ℚ(√-23)`. For
  `p ≠ 23` it splits completely modulo `p` exactly when `p = x² + 23y²`, equivalently
  `τ(p) ≡ 2 (mod 23)` for Ramanujan's `τ`.

These identifications are classical and are not formalized; the theorems below are stated in terms
of root counts modulo `p`. From the BRH Conjecture, for any context containing the corresponding
datum:

* `BRH_implies_twin_root_law_11a1`: among twin primes `(p, p + 2)`, the cubic has a root modulo
  both members with (log-weighted) frequency `35/81` (the naive model gives `(2/3)² = 4/9`);
* `BRH_implies_twin_split_law_23`: both members of a twin prime pair are of the form
  `x² + 23y²` with frequency `5/189` (naive: `(1/6)² = 1/36`);
* `BRH_implies_goldbach_root_law_11a1`: among representations `N = p + q`, the cubic has a root
  modulo both `p` and `q` with frequency `1/3`, `41/81` or `11/27` according as `11 ∣ N`, `N` is a
  non-zero square modulo `11`, or a non-square — the dependence on `N` is through its Legendre
  symbol modulo `11`, as in equation (5.2) of the paper.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `x³ - x² + x + 1` (coefficients `c₀, c₁, c₂`): the 2-division field of 11a1. -/
def c11 : Fin 3 → ℤ := ![1, 1, -1]

/-- `x³ - x - 1` (coefficients `c₀, c₁, c₂`): the Hilbert class field of `ℚ(√-23)`. -/
def c23 : Fin 3 → ℤ := ![-1, -1, 0]

/-- The Frobenius datum of the 2-division field of 11a1 (`S = {2, 11}`). -/
noncomputable abbrev E11 : FrobeniusDatum := cubicDatum c11 11 (by norm_num) {2, 11} (by simp)

/-- The Frobenius datum of the Hilbert class field of `ℚ(√-23)` (`S = {23}`). -/
noncomputable abbrev H23 : FrobeniusDatum := cubicDatum c23 23 (by norm_num) {23} (by simp)

/-! ### The indicator functions at Frobenius classes -/

lemma rootInd_frob (c : Fin 3 → ℤ) (n : ℕ) :
    S3.rootInd (cubicFrob c n) = if 0 < cubicRootCount c n then 1 else 0 := by
  by_cases h0 : cubicRootCount c n = 0
  · have hF : cubicFrob c n = S3.c3 := by unfold cubicFrob; rw [if_pos h0]
    rw [hF, h0]; unfold S3.rootInd; simp
  · by_cases h3 : cubicRootCount c n = 3
    · have hF : cubicFrob c n = 1 := by unfold cubicFrob; rw [if_neg h0, if_pos h3]
      have h1 : ¬ ((1 : S3) = S3.c3 ∨ (1 : S3) = S3.c3⁻¹) := by decide
      rw [hF, h3]; unfold S3.rootInd; rw [if_neg h1]; norm_num
    · have hF : cubicFrob c n = S3.t := by unfold cubicFrob; rw [if_neg h0, if_neg h3]
      have ht : ¬ (S3.t = S3.c3 ∨ S3.t = S3.c3⁻¹) := by decide
      rw [hF]; unfold S3.rootInd; rw [if_neg ht, if_pos (Nat.pos_of_ne_zero h0)]

lemma splitInd_frob (c : Fin 3 → ℤ) (n : ℕ) :
    S3.splitInd (cubicFrob c n) = if cubicRootCount c n = 3 then 1 else 0 := by
  have hc : ¬ (S3.c3 = 1) := by decide
  have ht : ¬ (S3.t = 1) := by decide
  unfold cubicFrob S3.splitInd
  by_cases h0 : cubicRootCount c n = 0
  · simp [h0, hc]
  · by_cases h3 : cubicRootCount c n = 3
    · simp [h3]
    · simp [h0, h3, ht]

/-! ### Coset averages at quadratic characters -/

section

variable {c : Fin 3 → ℤ} {q : ℕ} [Fact q.Prime] {hq : q ≠ 2} {S : Finset ℕ} {hS : q ∈ S}

lemma cosetAvg_rootInd_qsgn {x : ZMod q} (hx : x ≠ 0) :
    (cubicDatum c q hq S hS).cosetAvg S3.rootInd (qsgn q x) =
      ((if x ^ (q / 2) = 1 then 1 else 3 : ℕ) : ℂ) / 3 := by
  rw [qsgn_eq q hq hx]
  split_ifs
  · rw [cosetAvg_rootInd_one]; norm_num
  · rw [cosetAvg_rootInd_neg_one]; norm_num

lemma cosetAvg_splitInd_qsgn {x : ZMod q} (hx : x ≠ 0) :
    (cubicDatum c q hq S hS).cosetAvg S3.splitInd (qsgn q x) =
      ((if x ^ (q / 2) = 1 then 1 else 0 : ℕ) : ℂ) / 3 := by
  rw [qsgn_eq q hq hx]
  split_ifs
  · rw [cosetAvg_splitInd_one]; norm_num
  · rw [cosetAvg_splitInd_neg_one]; norm_num

end

lemma sum_thirds {α : Type*} (V : Finset α) (u v : α → ℕ) :
    ∑ x ∈ V, ((u x : ℂ) / 3) * ((v x : ℂ) / 3) = ((∑ x ∈ V, u x * v x : ℕ) : ℂ) / 9 := by
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl (fun x _ => ?_)
  push_cast; ring

/-! ### The entangled integrals -/

lemma twin_integral_E11 :
    ∫ g, ∏ i, (![S3.rootInd, S3.rootInd] : Fin 2 → S3 → ℂ) i (g i) ∂(E11.entangled (pairLP 1 2)) =
      ((35 / 81 : ℝ) : ℂ) := by
  rw [cubic_integral_pair]
  simp only [Int.cast_one, one_mul, Int.cast_ofNat]
  rw [sum_congr rfl (g := fun x => ((if x ^ (11 / 2) = 1 then 1 else 3 : ℕ) : ℂ) / 3 *
      (((if (x + 2) ^ (11 / 2) = 1 then 1 else 3 : ℕ) : ℂ) / 3)) (fun x hx => by
        have hx' := (mem_filter.mp hx).2
        rw [cosetAvg_rootInd_qsgn hx'.1, cosetAvg_rootInd_qsgn hx'.2])]
  rw [sum_thirds]
  have hs : (∑ x ∈ (univ : Finset (ZMod 11)).filter (fun x => x ≠ 0 ∧ x + 2 ≠ 0),
      (if x ^ (11 / 2) = 1 then 1 else 3) * (if (x + 2) ^ (11 / 2) = 1 then 1 else 3) : ℕ) = 35 := by
    decide
  have hc : ((univ : Finset (ZMod 11)).filter (fun x => x ≠ 0 ∧ x + 2 ≠ 0)).card = 9 := by decide
  rw [hs, hc]
  push_cast; norm_num

lemma twin_integral_H23 :
    ∫ g, ∏ i, (![S3.splitInd, S3.splitInd] : Fin 2 → S3 → ℂ) i (g i) ∂(H23.entangled (pairLP 1 2)) =
      ((5 / 189 : ℝ) : ℂ) := by
  rw [cubic_integral_pair]
  simp only [Int.cast_one, one_mul, Int.cast_ofNat]
  rw [sum_congr rfl (g := fun x => ((if x ^ (23 / 2) = 1 then 1 else 0 : ℕ) : ℂ) / 3 *
      (((if (x + 2) ^ (23 / 2) = 1 then 1 else 0 : ℕ) : ℂ) / 3)) (fun x hx => by
        have hx' := (mem_filter.mp hx).2
        rw [cosetAvg_splitInd_qsgn hx'.1, cosetAvg_splitInd_qsgn hx'.2])]
  rw [sum_thirds]
  have hs : (∑ x ∈ (univ : Finset (ZMod 23)).filter (fun x => x ≠ 0 ∧ x + 2 ≠ 0),
      (if x ^ (23 / 2) = 1 then 1 else 0) * (if (x + 2) ^ (23 / 2) = 1 then 1 else 0) : ℕ) = 5 := by
    decide
  have hc : ((univ : Finset (ZMod 23)).filter (fun x => x ≠ 0 ∧ x + 2 ≠ 0)).card = 21 := by decide
  rw [hs, hc]
  push_cast; norm_num

/-- The Goldbach constant for 11a1: `1/3`, `41/81` or `11/27` according as `11 ∣ N`, `N` is a
non-zero square modulo `11`, or a non-square. -/
noncomputable def goldbachConst11 (N : ℕ) : ℝ :=
  if (N : ZMod 11) = 0 then 1 / 3 else if IsSquare (N : ZMod 11) then 41 / 81 else 11 / 27

lemma goldbach_integral_E11 (N : ℕ) :
    ∫ g, ∏ i, (![S3.rootInd, S3.rootInd] : Fin 2 → S3 → ℂ) i (g i)
      ∂(E11.entangled (pairLP (-1) N)) = (goldbachConst11 N : ℂ) := by
  rw [cubic_integral_pair]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_natCast]
  rw [sum_congr rfl (g := fun x => ((if x ^ (11 / 2) = 1 then 1 else 3 : ℕ) : ℂ) / 3 *
      (((if (-x + (N : ZMod 11)) ^ (11 / 2) = 1 then 1 else 3 : ℕ) : ℂ) / 3)) (fun x hx => by
        have hx' := (mem_filter.mp hx).2
        rw [cosetAvg_rootInd_qsgn hx'.1, cosetAvg_rootInd_qsgn hx'.2])]
  rw [sum_thirds]
  unfold goldbachConst11
  generalize (N : ZMod 11) = r
  have hs : ∀ r : ZMod 11, (∑ x ∈ (univ : Finset (ZMod 11)).filter (fun x => x ≠ 0 ∧ -x + r ≠ 0),
      (if x ^ (11 / 2) = 1 then 1 else 3) * (if (-x + r) ^ (11 / 2) = 1 then 1 else 3) : ℕ) =
        if r = 0 then 30 else if IsSquare r then 41 else 33 := by decide
  have hc : ∀ r : ZMod 11, ((univ : Finset (ZMod 11)).filter (fun x => x ≠ 0 ∧ -x + r ≠ 0)).card =
      if r = 0 then 10 else 9 := by decide
  rw [hs r, hc r]
  split_ifs <;> push_cast <;> norm_num

/-- The Goldbach constant for `x² + 23y²`: `0`, `5/189` or `2/63` according as `23 ∣ N`, `N` is a
non-zero square modulo `23`, or a non-square. (For `23 ∣ N` the value `0` is elementary: `-1` is
not a square modulo `23`.) -/
noncomputable def goldbachConst23 (N : ℕ) : ℝ :=
  if (N : ZMod 23) = 0 then 0 else if IsSquare (N : ZMod 23) then 5 / 189 else 2 / 63

lemma goldbach_integral_H23 (N : ℕ) :
    ∫ g, ∏ i, (![S3.splitInd, S3.splitInd] : Fin 2 → S3 → ℂ) i (g i)
      ∂(H23.entangled (pairLP (-1) N)) = (goldbachConst23 N : ℂ) := by
  rw [cubic_integral_pair]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_natCast]
  rw [sum_congr rfl (g := fun x => ((if x ^ (23 / 2) = 1 then 1 else 0 : ℕ) : ℂ) / 3 *
      (((if (-x + (N : ZMod 23)) ^ (23 / 2) = 1 then 1 else 0 : ℕ) : ℂ) / 3)) (fun x hx => by
        have hx' := (mem_filter.mp hx).2
        rw [cosetAvg_splitInd_qsgn hx'.1, cosetAvg_splitInd_qsgn hx'.2])]
  rw [sum_thirds]
  unfold goldbachConst23
  generalize (N : ZMod 23) = r
  have hs : ∀ r : ZMod 23, (∑ x ∈ (univ : Finset (ZMod 23)).filter (fun x => x ≠ 0 ∧ -x + r ≠ 0),
      (if x ^ (23 / 2) = 1 then 1 else 0) * (if (-x + r) ^ (23 / 2) = 1 then 1 else 0) : ℕ) =
        if r = 0 then 0 else if IsSquare r then 5 else 6 := by decide
  have hc : ∀ r : ZMod 23, ((univ : Finset (ZMod 23)).filter (fun x => x ≠ 0 ∧ -x + r ≠ 0)).card =
      if r = 0 then 22 else 21 := by decide
  rw [hs r, hc r]
  split_ifs <;> push_cast <;> norm_num

/-! ### The predictions -/

/-- **BRH ⇒ the twin-prime law for 11a1.** Among twin primes `p, p + 2 ∉ {2, 11}`, weighted by
`log p log(p + 2)`, the proportion for which `x³ - x² + x + 1` has a root modulo both `p` and
`p + 2` (equivalently: `a_p` and `a_{p+2}` of 11a1 are both even) tends to `35/81`. -/
theorem BRH_implies_twin_root_law_11a1 (X : BRHContext) (hX : BRHConjecture X) (hD : E11 ∈ X.data) :
    Tendsto (fun x : ℕ =>
        twinSumWith (fun n => n ∉ ({2, 11} : Finset ℕ) ∧ 0 < cubicRootCount c11 n)
            (fun n => n ∉ ({2, 11} : Finset ℕ) ∧ 0 < cubicRootCount c11 n) x /
          twinSumWith (· ∉ ({2, 11} : Finset ℕ)) (· ∉ ({2, 11} : Finset ℕ)) x)
      atTop (𝓝 (35 / 81)) :=
  twin_law_of_AHH (hX.1 E11 hD).2.2.1 (rootInd_frob c11) (rootInd_frob c11) S3.rootInd_class
    S3.rootInd_class twin_integral_E11 (by rw [abs_of_pos (by norm_num)]; norm_num)

/-- **BRH ⇒ the twin-prime law for `x² + 23y²`.** Among twin primes `p, p + 2 ≠ 23`, weighted by
`log p log(p + 2)`, the proportion for which `x³ - x - 1` splits completely modulo both `p` and
`p + 2` (equivalently: both are of the form `x² + 23y²`; equivalently `τ(p) ≡ τ(p + 2) ≡ 2 mod 23`)
tends to `5/189`. -/
theorem BRH_implies_twin_split_law_23 (X : BRHContext) (hX : BRHConjecture X) (hD : H23 ∈ X.data) :
    Tendsto (fun x : ℕ =>
        twinSumWith (fun n => n ∉ ({23} : Finset ℕ) ∧ cubicRootCount c23 n = 3)
            (fun n => n ∉ ({23} : Finset ℕ) ∧ cubicRootCount c23 n = 3) x /
          twinSumWith (· ∉ ({23} : Finset ℕ)) (· ∉ ({23} : Finset ℕ)) x)
      atTop (𝓝 (5 / 189)) :=
  twin_law_of_AHH (hX.1 H23 hD).2.2.1 (splitInd_frob c23) (splitInd_frob c23) S3.splitInd_class
    S3.splitInd_class twin_integral_H23 (by rw [abs_of_pos (by norm_num)]; norm_num)

/-- **BRH ⇒ the Goldbach law for 11a1.** For every `η > 0` and all large
even `N`, the `log p log q`-weighted proportion of representations `N = p + q` (`p, q ∉ {2, 11}`)
for which `x³ - x² + x + 1` has a root modulo both `p` and `q` is within `η` of `1/3`, `41/81` or
`11/27`, according as `11 ∣ N`, `(N/11) = 1` or `(N/11) = -1`. -/
theorem BRH_implies_goldbach_root_law_11a1 (X : BRHContext) (hX : BRHConjecture X)
    (hD : E11 ∈ X.data) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      |goldbachSumWith (fun n => n ∉ ({2, 11} : Finset ℕ) ∧ 0 < cubicRootCount c11 n)
            (fun n => n ∉ ({2, 11} : Finset ℕ) ∧ 0 < cubicRootCount c11 n) N /
          goldbachSumWith (· ∉ ({2, 11} : Finset ℕ)) (· ∉ ({2, 11} : Finset ℕ)) N -
        goldbachConst11 N| ≤ η :=
  goldbach_law_of_AHH (hX.1 E11 hD).2.2.1 (rootInd_frob c11) (rootInd_frob c11) S3.rootInd_class
    S3.rootInd_class goldbach_integral_E11 (fun N => by
      unfold goldbachConst11
      split_ifs <;> rw [abs_of_pos (by norm_num)] <;> norm_num)

/-- **BRH ⇒ the Goldbach law for `x² + 23y²`.** For every `η > 0` and all large even `N`, the
`log p log q`-weighted proportion of representations `N = p + q` (`p, q ≠ 23`) with both `p` and
`q` split completely in the splitting field of `x³ - x - 1` (equivalently, both of the form
`x² + 23y²`) is within `η` of `0`, `5/189` or `2/63`, according as `23 ∣ N`, `(N/23) = 1` or
`(N/23) = -1`. -/
theorem BRH_implies_goldbach_split_law_23 (X : BRHContext) (hX : BRHConjecture X)
    (hD : H23 ∈ X.data) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      |goldbachSumWith (fun n => n ∉ ({23} : Finset ℕ) ∧ cubicRootCount c23 n = 3)
            (fun n => n ∉ ({23} : Finset ℕ) ∧ cubicRootCount c23 n = 3) N /
          goldbachSumWith (· ∉ ({23} : Finset ℕ)) (· ∉ ({23} : Finset ℕ)) N -
        goldbachConst23 N| ≤ η :=
  goldbach_law_of_AHH (hX.1 H23 hD).2.2.1 (splitInd_frob c23) (splitInd_frob c23) S3.splitInd_class
    S3.splitInd_class goldbach_integral_H23 (fun N => by
      unfold goldbachConst23
      split_ifs <;> norm_num [abs_of_pos])

end BRH
