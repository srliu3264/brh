module

public import BRH.Predictions.S3Datum
public import BRH.Deductions.Additive

/-!
# Frobenius laws along twin primes and Goldbach pairs

From AHH for a cubic datum (`cubicDatum c q S`), the proportion of twin primes `(p, p + 2)`, or of
Goldbach pairs `p + q = N`, whose Frobenius classes satisfy given conditions converges to an
explicit average over `n mod q` (`twin_law_of_AHH`, `goldbach_law_of_AHH`):

`∫ f₁ ⊗ f₂ dμ = (∑_{x mod q, x ≠ 0, εx + h ≠ 0} 𝔼[f₁ | (x/q)] 𝔼[f₂ | ((εx+h)/q)]) / #{…}`

(`cubic_integral_pair`), where `𝔼[f | ±1]` is the average of `f` over the coset of `A₃` with that
sign. The explicit constants are computed in `BRH.Predictions.Constants`.
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

/-! ### The quadratic character on values -/

/-- The quadratic character of `x ∈ ℤ/q` as a sign (with `0 ↦ -1`; only used at units). -/
noncomputable def qsgn (q : ℕ) [Fact q.Prime] (x : ZMod q) : ℤˣ :=
  if quadraticChar (ZMod q) x = 1 then 1 else -1

lemma qsgn_coe (q : ℕ) [Fact q.Prime] (u : (ZMod q)ˣ) : qsgn q (u : ZMod q) = quadUnitChar q u := by
  unfold qsgn
  have hu : (u : ZMod q) ≠ 0 := u.ne_zero
  rcases quadraticChar_dichotomy hu with h | h
  · simp only [h, ↓reduceIte]; exact Units.ext (by simp [quadUnitChar, h])
  · have h' : ¬ (-1 : ℤ) = 1 := by decide
    simp only [h, h', ↓reduceIte]; exact Units.ext (by simp [quadUnitChar, h])

/-- Euler's criterion for the sign: `(x/q) = 1 ↔ x^{(q-1)/2} = 1` for `x ≠ 0`. -/
lemma qsgn_eq (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) {x : ZMod q} (hx : x ≠ 0) :
    qsgn q x = if x ^ (q / 2) = 1 then 1 else -1 := by
  have hc : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  have hp := quadraticChar_eq_pow_of_char_ne_two' hc x
  rw [ZMod.card] at hp
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)⟩
  have hne : ((-1 : ℤ) : ZMod q) ≠ 1 := by
    rw [Int.cast_neg, Int.cast_one]
    exact ZMod.neg_one_ne_one
  unfold qsgn
  rcases quadraticChar_dichotomy hx with h | h
  · have h2 : x ^ (q / 2) = 1 := by rw [← hp, h, Int.cast_one]
    simp only [h, h2, ↓reduceIte]
  · have h1 : ¬ (-1 : ℤ) = 1 := by decide
    have h2 : ¬ x ^ (q / 2) = 1 := by rw [← hp, h]; exact hne
    simp only [h, h1, h2, ↓reduceIte]

/-! ### The entangled integral for pair patterns -/

lemma pairLP_evalMod0 (ε h : ℤ) (m : ℕ) (n : Fin 1 → ZMod m) : (pairLP ε h).evalMod m 0 n = n 0 := by
  simp [pairLP, LinearPattern.evalMod]

lemma pairLP_evalMod1 (ε h : ℤ) (m : ℕ) (n : Fin 1 → ZMod m) :
    (pairLP ε h).evalMod m 1 n = (ε : ZMod m) * n 0 + h := by
  simp [pairLP, LinearPattern.evalMod]

section cubic

variable (c : Fin 3 → ℤ) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (S : Finset ℕ) (hS : q ∈ S)

/-- **The entangled integral of a cubic datum on a pair pattern.** -/
lemma cubic_integral_pair (ε h : ℤ) (f₁ f₂ : S3 → ℂ) :
    ∫ g, ∏ i, (![f₁, f₂] : Fin 2 → S3 → ℂ) i (g i) ∂((cubicDatum c q hq S hS).entangled (pairLP ε h)) =
      (∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ (ε : ZMod q) * x + h ≠ 0),
          (cubicDatum c q hq S hS).cosetAvg f₁ (qsgn q x) *
            (cubicDatum c q hq S hS).cosetAvg f₂ (qsgn q ((ε : ZMod q) * x + h))) /
        (((univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ (ε : ZMod q) * x + h ≠ 0)).card : ℂ) := by
  set D := cubicDatum c q hq S hS
  rw [D.integral_entangled_finite]
  simp_rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [D.sum_shadowLaw_mul (pairLP ε h) (fun a => D.cosetAvg f₁ (a 0) * D.cosetAvg f₂ (a 1))]
  have hG := sum_hlProb_mul_one (pairLP ε h) q
    (fun v => D.cosetAvg f₁ (qsgn q (v 0)) * D.cosetAvg f₂ (qsgn q (v 1)))
  simp only [qsgn_coe] at hG
  refine hG.trans ?_
  simp only [pairLP_evalMod0, pairLP_evalMod1]
  have hunit : ∀ y : ZMod q, IsUnit y ↔ y ≠ 0 := fun y => isUnit_iff_ne_zero
  congr 1
  · refine sum_nbij' (fun n => n 0) (fun x _ => x) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, pairLP_evalMod0,
        pairLP_evalMod1, hunit] at hn ⊢
      exact hn
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, pairLP_evalMod0,
        pairLP_evalMod1, hunit] at hx ⊢
      exact hx
    · intro n _; funext i; rw [Subsingleton.elim i 0]
    · intro x _; rfl
    · intro n _; rfl
  · congr 1
    refine card_nbij' (fun n => n 0) (fun x _ => x) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.forall_fin_two, pairLP_evalMod0,
        pairLP_evalMod1, hunit] at hn ⊢
      exact hn
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.forall_fin_two, pairLP_evalMod0,
        pairLP_evalMod1, hunit] at hx ⊢
      exact hx
    · intro n _; funext i; rw [Subsingleton.elim i 0]
    · intro x _; rfl

end cubic

/-! ### Decorated sums of pair patterns as sums over primes -/

lemma decoratedSum_pair (D : FrobeniusDatum) (ε h : ℤ) (f₁ f₂ : D.G → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    D.decoratedSum (pairLP ε h) (seg x) ![f₁, f₂] =
      ∑ m ∈ range (⌊x⌋₊ + 1),
        if m ∉ D.S ∧ (ε * m + h).toNat ∉ D.S then
          (vartheta m : ℂ) * f₁ (D.Φ m) * ((vartheta (ε * m + h) : ℂ) * f₂ (D.Φ (ε * m + h).toNat))
        else 0 := by
  unfold FrobeniusDatum.decoratedSum
  rw [latticeSum_seg hx]
  refine sum_congr rfl (fun m _ => ?_)
  simp only [Fin.forall_fin_two, Fin.prod_univ_two, pairLP_eval0, pairLP_eval1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Int.toNat_natCast]

/-- AHH for a pair pattern `(n, εn + h)` on `[0, x]`, uniformly in `|h| ≤ C x`. -/
lemma AHH_pair (D : FrobeniusDatum) (hD : D.AHH) (ε : ℤ) (f : Fin 2 → D.G → ℂ)
    (hfc : ∀ i, Continuous (f i)) (hcl : ∀ i, IsClassFunction (f i)) {C : ℝ} (hC : 0 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ h : ℤ, |(h : ℝ)| ≤ C * x → (pairLP ε h).NonDegenerate →
      ‖D.decoratedSum (pairLP ε h) (seg x) f - D.mainTerm (pairLP ε h) (seg x) f‖ ≤ η * x := by
  obtain ⟨X₀, hX⟩ := hD 1 2 ![fun _ => 1, fun _ => ε] C f hfc hcl η hη
  refine ⟨max X₀ 0, fun x hx h hh hnd => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hb : ∀ i, |((![0, h] : Fin 2 → ℤ) i : ℝ)| ≤ C * x := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero, abs_zero]; positivity
    · simpa using hh
  have := hX x (le_trans (le_max_left _ _) hx) ![0, h] hb hnd (seg x) (seg_convex x) seg_subset_box
  rw [pow_one] at this
  exact this

/-! ### From two approximations to a ratio -/

lemma ratio_close {A B s x I η : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hη : η ≤ 1 / 2) (hI : |I| ≤ 1)
    (hA : |A - s * x * I| ≤ η * x) (hB : |B - s * x| ≤ η * x) : |A / B - I| ≤ 4 * η := by
  have hB0 : x / 2 ≤ B := by
    have := (abs_le.mp hB).1
    nlinarith
  have hBpos : 0 < B := by linarith
  have hη0 : 0 ≤ η := by
    by_contra hneg
    push_neg at hneg
    have := abs_nonneg (A - s * x * I)
    nlinarith
  have key : A / B - I = (A - I * B) / B := by field_simp
  rw [key, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
  have h1 : |A - I * B| ≤ |A - s * x * I| + |I| * |s * x - B| := by
    calc |A - I * B| = |(A - s * x * I) + I * (s * x - B)| := by ring_nf
      _ ≤ |A - s * x * I| + |I * (s * x - B)| := abs_add_le _ _
      _ = |A - s * x * I| + |I| * |s * x - B| := by rw [abs_mul]
  have h2 : |I| * |s * x - B| ≤ η * x := by
    rw [abs_sub_comm]
    calc |I| * |B - s * x| ≤ 1 * (η * x) := mul_le_mul hI hB (abs_nonneg _) zero_le_one
      _ = η * x := one_mul _
  nlinarith [mul_le_mul_of_nonneg_left hB0 hη0]


/-! ### Sums over twin primes and Goldbach pairs with Frobenius conditions -/

/-- `∑_{n ≤ x} ϑ(n) ϑ(n + 2) 𝟙[P(n) ∧ Q(n + 2)]`: twin primes, weighted by `log p log (p + 2)`,
with conditions on both members. -/
noncomputable def twinSumWith (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (x : ℕ) : ℝ :=
  ∑ n ∈ range (x + 1), if P n ∧ Q (n + 2) then vartheta n * vartheta (n + 2) else 0

/-- `∑_{n ≤ N} ϑ(n) ϑ(N - n) 𝟙[P(n) ∧ Q(N - n)]`: Goldbach pairs `p + q = N`, weighted by
`log p log q`, with conditions on both members. -/
noncomputable def goldbachSumWith (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), if P n ∧ Q (N - n) then vartheta n * vartheta ((N : ℤ) - n) else 0

lemma FrobeniusDatum.cosetAvg_one (D : FrobeniusDatum) [Fintype D.G] (a : D.A) :
    D.cosetAvg (fun _ => 1) a = 1 := by
  unfold FrobeniusDatum.cosetAvg
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (D.card_fibre_pos a).ne')

section cubic

variable {c : Fin 3 → ℤ} {q : ℕ} [Fact q.Prime] {hq : q ≠ 2} {S : Finset ℕ} {hS : q ∈ S}

lemma card_pair_residues_pos (hq : q ≠ 2) (ε h : ℤ) (hε : ε = 1 ∨ ε = -1) :
    0 < ((univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ (ε : ZMod q) * x + h ≠ 0)).card := by
  have h3 : 3 ≤ q := three_le_of_prime_ne_two (Fact.out) hq
  have := card_avoid q ε h hε
  rw [← Fintype.card_subtype, this]
  split_ifs <;> omega

lemma cubic_integral_one (ε h : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∫ g, ∏ i, (![fun _ => (1 : ℂ), fun _ => 1] : Fin 2 → S3 → ℂ) i (g i)
      ∂((cubicDatum c q hq S hS).entangled (pairLP ε h)) = 1 := by
  rw [cubic_integral_pair]
  simp_rw [FrobeniusDatum.cosetAvg_one, mul_one, sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (card_pair_residues_pos hq ε h hε).ne')

lemma decoratedSum_cubic_pair (ε h : ℤ) {f₁ f₂ : S3 → ℂ} {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : ∀ n, f₁ (cubicFrob c n) = if P₁ n then 1 else 0)
    (h₂ : ∀ n, f₂ (cubicFrob c n) = if P₂ n then 1 else 0) {x : ℝ} (hx : 0 ≤ x) :
    (cubicDatum c q hq S hS).decoratedSum (pairLP ε h) (seg x) ![f₁, f₂] =
      ((∑ m ∈ range (⌊x⌋₊ + 1),
        if (m ∉ S ∧ P₁ m) ∧ ((ε * m + h).toNat ∉ S ∧ P₂ (ε * m + h).toNat) then
          vartheta m * vartheta (ε * m + h) else 0 : ℝ) : ℂ) := by
  rw [decoratedSum_pair _ _ _ _ _ hx]
  push_cast
  refine sum_congr rfl (fun m _ => ?_)
  show (if m ∉ S ∧ (ε * m + h).toNat ∉ S then (vartheta m : ℂ) * f₁ (cubicFrob c m) *
      ((vartheta (ε * m + h) : ℂ) * f₂ (cubicFrob c (ε * m + h).toNat)) else 0) = _
  rw [h₁, h₂]
  by_cases hA : m ∉ S <;> by_cases hB : (ε * m + h).toNat ∉ S <;> by_cases hP : P₁ m <;>
    by_cases hQ : P₂ (ε * m + h).toNat <;> simp [hA, hB, hP, hQ]

/-- **The Frobenius law along twin primes, from AHH.** If `f₁, f₂` are the indicators of
conditions `P₁, P₂` on the Frobenius classes, the `log p log(p+2)`-weighted proportion of twin
primes `p, p + 2 ∉ S` with `P₁(p)` and `P₂(p + 2)` converges to the entangled integral. -/
theorem twin_law_of_AHH (hD : (cubicDatum c q hq S hS).AHH) {f₁ f₂ : S3 → ℂ} {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : ∀ n, f₁ (cubicFrob c n) = if P₁ n then 1 else 0)
    (h₂ : ∀ n, f₂ (cubicFrob c n) = if P₂ n then 1 else 0)
    (hc₁ : IsClassFunction f₁) (hc₂ : IsClassFunction f₂) {L : ℝ}
    (hL : ∫ g, ∏ i, (![f₁, f₂] : Fin 2 → S3 → ℂ) i (g i)
      ∂((cubicDatum c q hq S hS).entangled (pairLP 1 2)) = (L : ℂ)) (hL1 : |L| ≤ 1) :
    Tendsto (fun x : ℕ => twinSumWith (fun n => n ∉ S ∧ P₁ n) (fun n => n ∉ S ∧ P₂ n) x /
      twinSumWith (· ∉ S) (· ∉ S) x) atTop (𝓝 L) := by
  set D := cubicDatum c q hq S hS
  have hnd := pairLP_nondegenerate 1 2 (Or.inl rfl) (by norm_num)
  have hS1 := (singularSeries_pairLP 1 2 (Or.inl rfl) (by decide) (by norm_num)).2
  -- the two decorated sums as real sums
  have hsum : ∀ (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] (x : ℕ),
      (∑ m ∈ range (⌊(x : ℝ)⌋₊ + 1),
        if (m ∉ S ∧ P₁ m) ∧ ((1 * (m : ℤ) + 2).toNat ∉ S ∧ P₂ (1 * (m : ℤ) + 2).toNat) then
          vartheta m * vartheta (1 * m + 2) else 0 : ℝ) =
        twinSumWith (fun n => n ∉ S ∧ P₁ n) (fun n => n ∉ S ∧ P₂ n) x := by
    intro P₁ P₂ _ _ x
    rw [Nat.floor_natCast]
    unfold twinSumWith
    refine sum_congr rfl (fun m _ => ?_)
    have e : (1 * (m : ℤ) + 2).toNat = m + 2 := by omega
    rw [e]
    push_cast
    ring_nf
  have h1 : ∀ n, (fun _ => (1 : ℂ)) (cubicFrob c n) = if True then 1 else 0 := fun _ => by simp
  have hcl1 : IsClassFunction (fun _ : S3 => (1 : ℂ)) := fun _ _ => rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := min (ε / 8) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hη8 : η ≤ ε / 8 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := AHH_pair D hD 1 ![f₁, f₂]
    (fun i => continuous_of_discreteTopology) (fun i => by fin_cases i <;> assumption)
    (zero_le_one) hη
  obtain ⟨X₂, hX₂⟩ := AHH_pair D hD 1 ![fun _ => 1, fun _ => 1]
    (fun i => continuous_of_discreteTopology) (fun i => by fin_cases i <;> exact hcl1)
    (zero_le_one) hη
  refine ⟨⌈max (max X₁ X₂) 2⌉₊, fun x hx => ?_⟩
  have hxr : max (max X₁ X₂) 2 ≤ (x : ℝ) := (Nat.ceil_le.mp hx)
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hxr
  have hx0 : (0 : ℝ) < x := by linarith
  have hb : |((2 : ℤ) : ℝ)| ≤ 1 * x := by
    rw [Int.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]; exact hx2
  have eA := hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxr) 2 hb hnd
  have eB := hX₂ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxr) 2 hb hnd
  rw [decoratedSum_cubic_pair 1 2 h₁ h₂ hx0.le, hsum] at eA
  rw [decoratedSum_cubic_pair 1 2 h1 h1 hx0.le] at eB
  rw [hsum (fun _ => True) (fun _ => True)] at eB
  unfold FrobeniusDatum.mainTerm at eA eB
  rw [hL, volume_Kplus_hl (by norm_num) hx0.le] at eA
  rw [cubic_integral_one 1 2 (Or.inl rfl), volume_Kplus_hl (by norm_num) hx0.le] at eB
  rw [← Complex.ofReal_mul, norm_real_sub] at eA
  rw [mul_one, norm_real_sub] at eB
  have key := ratio_close hS1 hx0 hη2 hL1 eA eB
  rw [Real.dist_eq]
  have e1 : twinSumWith (fun n => n ∉ S ∧ True) (fun n => n ∉ S ∧ True) x =
      twinSumWith (· ∉ S) (· ∉ S) x := by simp [twinSumWith]
  rw [e1] at key
  linarith

/-- **The Frobenius law along Goldbach pairs, from AHH.** The `log p log q`-weighted proportion
of representations `N = p + q` (`p, q ∉ S`) with `P₁(p)` and `P₂(q)` is within any `η > 0` of the
entangled integral `L(N)` of the Goldbach pattern `(n, N - n)`, for all large even `N`. -/
theorem goldbach_law_of_AHH (hD : (cubicDatum c q hq S hS).AHH) {f₁ f₂ : S3 → ℂ}
    {P₁ P₂ : ℕ → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : ∀ n, f₁ (cubicFrob c n) = if P₁ n then 1 else 0)
    (h₂ : ∀ n, f₂ (cubicFrob c n) = if P₂ n then 1 else 0)
    (hc₁ : IsClassFunction f₁) (hc₂ : IsClassFunction f₂) {L : ℕ → ℝ}
    (hL : ∀ N : ℕ, ∫ g, ∏ i, (![f₁, f₂] : Fin 2 → S3 → ℂ) i (g i)
      ∂((cubicDatum c q hq S hS).entangled (pairLP (-1) N)) = (L N : ℂ)) (hL1 : ∀ N, |L N| ≤ 1) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      |goldbachSumWith (fun n => n ∉ S ∧ P₁ n) (fun n => n ∉ S ∧ P₂ n) N /
        goldbachSumWith (· ∉ S) (· ∉ S) N - L N| ≤ η := by
  set D := cubicDatum c q hq S hS
  have hsum : ∀ (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] (N : ℕ),
      (∑ m ∈ range (⌊((N : ℤ) : ℝ)⌋₊ + 1),
        if (m ∉ S ∧ P₁ m) ∧ ((-1 * (m : ℤ) + N).toNat ∉ S ∧ P₂ (-1 * (m : ℤ) + N).toNat) then
          vartheta m * vartheta (-1 * m + N) else 0 : ℝ) =
        goldbachSumWith (fun n => n ∉ S ∧ P₁ n) (fun n => n ∉ S ∧ P₂ n) N := by
    intro P₁ P₂ _ _ N
    rw [Int.cast_natCast, Nat.floor_natCast]
    unfold goldbachSumWith
    refine sum_congr rfl (fun m hm => ?_)
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e : (-1 * (m : ℤ) + N).toNat = N - m := by omega
    have e2 : (-1 * (m : ℤ) + N) = (N : ℤ) - m := by ring
    rw [e, e2]
  have h1 : ∀ n, (fun _ => (1 : ℂ)) (cubicFrob c n) = if True then 1 else 0 := fun _ => by simp
  have hcl1 : IsClassFunction (fun _ : S3 => (1 : ℂ)) := fun _ _ => rfl
  intro ε hε
  set η := min (ε / 4) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hη4 : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := AHH_pair D hD (-1) ![f₁, f₂]
    (fun i => continuous_of_discreteTopology) (fun i => by fin_cases i <;> assumption)
    (zero_le_one) hη
  obtain ⟨X₂, hX₂⟩ := AHH_pair D hD (-1) ![fun _ => 1, fun _ => 1]
    (fun i => continuous_of_discreteTopology) (fun i => by fin_cases i <;> exact hcl1)
    (zero_le_one) hη
  refine ⟨⌈max (max X₁ X₂) 2⌉₊, fun N hN hev => ?_⟩
  have hxr : max (max X₁ X₂) 2 ≤ (N : ℝ) := (Nat.ceil_le.mp hN)
  have hx2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hxr
  have hx0 : (0 : ℝ) < N := by linarith
  have hN0 : (N : ℤ) ≠ 0 := by
    have : (0 : ℝ) < ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hx0
    exact_mod_cast this.ne'
  have hNev : Even (N : ℤ) := by exact_mod_cast hev
  have hnd := pairLP_nondegenerate (-1) N (Or.inr rfl) hN0
  have hS1 := (singularSeries_pairLP (-1) N (Or.inr rfl) hNev hN0).2
  have hb : |(((N : ℤ)) : ℝ)| ≤ 1 * ((N : ℤ) : ℝ) := by
    rw [one_mul]; exact le_of_eq (abs_of_nonneg (by rw [Int.cast_natCast]; exact hx0.le))
  have hxr' : max (max X₁ X₂) 2 ≤ ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hxr
  have hx0' : (0 : ℝ) ≤ ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hx0.le
  have eA := hX₁ ((N : ℤ) : ℝ) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxr') N hb hnd
  have eB := hX₂ ((N : ℤ) : ℝ) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxr') N hb hnd
  rw [decoratedSum_cubic_pair (-1) N h₁ h₂ hx0', hsum] at eA
  rw [decoratedSum_cubic_pair (-1) N h1 h1 hx0', hsum (fun _ => True) (fun _ => True)] at eB
  unfold FrobeniusDatum.mainTerm at eA eB
  rw [hL, volume_Kplus_goldbach (by positivity)] at eA
  rw [cubic_integral_one (-1) N (Or.inr rfl), volume_Kplus_goldbach (by positivity)] at eB
  rw [← Complex.ofReal_mul, norm_real_sub] at eA
  rw [mul_one, norm_real_sub] at eB
  rw [Int.cast_natCast] at eA eB
  have key := ratio_close hS1 hx0 hη2 (hL1 N) eA eB
  have e1 : goldbachSumWith (fun n => n ∉ S ∧ True) (fun n => n ∉ S ∧ True) N =
      goldbachSumWith (· ∉ S) (· ∉ S) N := by simp [goldbachSumWith]
  rw [e1] at key
  linarith

end cubic

end BRH
