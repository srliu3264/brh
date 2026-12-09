module

public import BRH.Deductions.Additive

/-!
# Dickson's conjecture and the prime `k`-tuples conjecture from Hardy–Littlewood

For distinct linear forms `aᵢ n + bᵢ` (`aᵢ ≥ 1`) with no fixed prime divisor:

* the forms are pairwise non-proportional (`dickson_cross_ne`): a proportional pair would have a
  fixed prime divisor, by comparing prime factorizations of the leading coefficients;
* at every prime `ℓ` at most `k` residues are roots of some form, so the local factor of the
  singular series is at least `(1 - k/ℓ)(1 - 1/ℓ)^{-k} ≥ 1 - k²/ℓ²` for `ℓ ≥ k`, and it is positive
  for every `ℓ` by admissibility;
* for `ℓ` prime to all `aᵢ` and to all `aᵢ bⱼ - aⱼ bᵢ` there are exactly `k` such roots, and the
  local factor is at most `1` (Bernoulli's inequality).

Hence the partial products are eventually non-increasing and bounded below by a positive constant
(Weierstrass' product inequality on the tail), so the singular series converges to a positive limit
(`singularSeries_dicksonLP`). The Hardy–Littlewood conjecture then gives infinitely many `n` with
all `aᵢ n + bᵢ` prime (`dickson_of_HL`), and the prime `k`-tuples conjecture follows
(`primeTuples_of_dickson`).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

variable {k : ℕ}

/-- The pattern of linear forms `aᵢ n + bᵢ` in one variable. -/
def dicksonLP (a b : Fin k → ℤ) : LinearPattern 1 k := ⟨fun i _ => a i, b⟩

lemma dicksonLP_eval (a b : Fin k → ℤ) (i : Fin k) (n : Fin 1 → ℤ) :
    (dicksonLP a b).eval i n = a i * n 0 + b i := by
  simp [dicksonLP, LinearPattern.eval]

lemma dicksonLP_evalReal (a b : Fin k → ℤ) (i : Fin k) (t : Fin 1 → ℝ) :
    (dicksonLP a b).evalReal i t = a i * t 0 + b i := by
  simp [dicksonLP, LinearPattern.evalReal]

/-! ### Non-degeneracy -/

/-- Distinct admissible forms with positive leading coefficients are pairwise non-proportional. -/
lemma dickson_cross_ne {a b : Fin k → ℤ} (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective (fun i => (a i, b i)))
    (hadm : ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ∀ i, ¬ (ℓ : ℤ) ∣ a i * n + b i)
    {i j : Fin k} (hij : i ≠ j) : a i * b j - a j * b i ≠ 0 := by
  intro hcross
  have hAi : (a i).natAbs ≠ 0 := by have := ha i; omega
  have hAj : (a j).natAbs ≠ 0 := by have := ha j; omega
  have hA : (a i).natAbs = (a j).natAbs := by
    refine Nat.eq_of_factorization_eq hAi hAj (fun p => ?_)
    by_cases hp : p.Prime
    · obtain ⟨n, hn⟩ := hadm p hp
      have hkey : a i * (a j * n + b j) = a j * (a i * n + b i) := by linear_combination hcross
      have hkey' : (a i).natAbs * (a j * n + b j).natAbs =
          (a j).natAbs * (a i * n + b i).natAbs := by
        rw [← Int.natAbs_mul, ← Int.natAbs_mul, hkey]
      have hnd : ∀ l, ¬ p ∣ (a l * n + b l).natAbs := fun l hd => hn l (Int.natCast_dvd.mpr hd)
      have hF : ∀ l, (a l * n + b l).natAbs ≠ 0 := fun l h0 => hnd l (h0 ▸ dvd_zero p)
      have hf := congrArg (fun t => t.factorization p) hkey'
      simp only [Nat.factorization_mul hAi (hF j), Nat.factorization_mul hAj (hF i),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hnd i),
        Nat.factorization_eq_zero_of_not_dvd (hnd j), add_zero] at hf
      exact hf
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have haij : a i = a j := by have := ha i; have := ha j; omega
  have hbij : b i = b j := by
    have h1 : a i * b j = a i * b i := by rw [haij] at hcross ⊢; linear_combination hcross
    exact (mul_left_cancel₀ (ha i).ne' h1).symm
  exact hij (hinj (Prod.ext haij hbij))

lemma dicksonLP_nondegenerate {a b : Fin k → ℤ} (ha : ∀ i, 0 < a i)
    (hcross : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0) : (dicksonLP a b).NonDegenerate := by
  refine ⟨fun i h => (ha i).ne' (by simpa [dicksonLP] using congr_fun h 0), fun i j hij => ?_⟩
  rintro ⟨q, hq, hb⟩
  have h0 := hq 0
  simp only [dicksonLP] at h0 hb
  apply hcross i j hij
  have : ((a i * b j - a j * b i : ℤ) : ℚ) = 0 := by push_cast; rw [h0, hb]; ring
  exact_mod_cast this

/-! ### Local densities -/

section Local

variable {a b : Fin k → ℤ} (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The number of residues `x mod ℓ` at which no form vanishes. -/
noncomputable def goodCount (a b : Fin k → ℤ) (ℓ : ℕ) [Fact ℓ.Prime] : ℕ :=
  Fintype.card {x : ZMod ℓ // ∀ i, (a i : ZMod ℓ) * x + b i ≠ 0}

lemma localDensity_dicksonLP :
    (dicksonLP a b).localDensity ℓ = (goodCount a b ℓ : ℝ) / ℓ := by
  unfold LinearPattern.localDensity goodCount
  have e : {n : Fin 1 → ZMod ℓ // ∀ i, (dicksonLP a b).evalMod ℓ i n ≠ 0} ≃
      {x : ZMod ℓ // ∀ i, (a i : ZMod ℓ) * x + b i ≠ 0} :=
    Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) (ZMod ℓ)) (fun n => by
      simp [dicksonLP, LinearPattern.evalMod])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, pow_one]

lemma card_bad_add (a b : Fin k → ℤ) :
    goodCount a b ℓ + ((univ : Finset (ZMod ℓ)).filter
      (fun x => ¬ ∀ i, (a i : ZMod ℓ) * x + b i ≠ 0)).card = ℓ := by
  unfold goodCount
  rw [Fintype.card_subtype, card_filter_add_card_filter_not, card_univ, ZMod.card]

/-- Under admissibility, each form has at most one root modulo `ℓ`. -/
lemma card_roots_le_one (i : Fin k) {x₀ : ZMod ℓ} (hx₀ : (a i : ZMod ℓ) * x₀ + b i ≠ 0) :
    ((univ : Finset (ZMod ℓ)).filter (fun x => (a i : ZMod ℓ) * x + b i = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
  simp only [mem_filter, mem_univ, true_and] at hx hy
  by_contra hxy
  have ha0 : (a i : ZMod ℓ) = 0 := by
    have : (a i : ZMod ℓ) * (x - y) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)
  have hb0 : (b i : ZMod ℓ) = 0 := by rw [ha0, zero_mul, zero_add] at hx; exact hx
  exact hx₀ (by rw [ha0, hb0]; ring)

/-- Under admissibility at `ℓ`, at least `ℓ - k` residues are good, and at least one is. -/
lemma goodCount_ge {x₀ : ZMod ℓ} (hx₀ : ∀ i, (a i : ZMod ℓ) * x₀ + b i ≠ 0) :
    ℓ ≤ goodCount a b ℓ + k ∧ 1 ≤ goodCount a b ℓ := by
  have hsplit := card_bad_add ℓ a b
  have hbad : ((univ : Finset (ZMod ℓ)).filter
      (fun x => ¬ ∀ i, (a i : ZMod ℓ) * x + b i ≠ 0)).card ≤ k := by
    calc _ ≤ (univ.biUnion (fun i : Fin k =>
          (univ : Finset (ZMod ℓ)).filter (fun x => (a i : ZMod ℓ) * x + b i = 0))).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, mem_univ, true_and, not_forall, not_not] at hx
          obtain ⟨i, hi⟩ := hx
          exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [hi]⟩
      _ ≤ ∑ i : Fin k, ((univ : Finset (ZMod ℓ)).filter
          (fun x => (a i : ZMod ℓ) * x + b i = 0)).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := sum_le_sum (fun i _ => card_roots_le_one ℓ i (hx₀ i))
      _ = k := by simp
  refine ⟨by omega, ?_⟩
  unfold goodCount
  exact Fintype.card_pos_iff.mpr ⟨⟨x₀, hx₀⟩⟩

/-- For `ℓ` prime to all `aᵢ` and to all `aᵢ bⱼ - aⱼ bᵢ`, exactly `k` residues are bad. -/
lemma goodCount_le (ha : ∀ i, (a i : ZMod ℓ) ≠ 0)
    (hd : ∀ i j, i ≠ j → ((a i * b j - a j * b i : ℤ) : ZMod ℓ) ≠ 0) :
    goodCount a b ℓ + k ≤ ℓ := by
  have hsplit := card_bad_add ℓ a b
  let r : Fin k → ZMod ℓ := fun i => -(b i : ZMod ℓ) * (a i : ZMod ℓ)⁻¹
  have hr : ∀ i, (a i : ZMod ℓ) * r i + b i = 0 := by
    intro i
    simp only [r]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (ha i)]
    ring
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    apply hd i j hne
    push_cast
    linear_combination (-(a j : ZMod ℓ)) * hr i + (a i : ZMod ℓ) * hr j +
      ((a i : ZMod ℓ) * a j) * hij
  have hbad : k ≤ ((univ : Finset (ZMod ℓ)).filter
      (fun x => ¬ ∀ i, (a i : ZMod ℓ) * x + b i ≠ 0)).card := by
    calc k = (univ.image r).card := by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card (fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          simp only [mem_filter, mem_univ, true_and, not_forall, not_not]
          exact ⟨i, hr i⟩)
  omega

end Local

/-! ### Bounds for the local factors -/

/-- `(1 - k²x²)(1 - x)^k ≤ 1 - kx` for `0 ≤ x ≤ 1` and `kx ≤ 1`. -/
lemma factor_lower_aux (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hkx : (k : ℝ) * x ≤ 1) :
    (1 - (k : ℝ) ^ 2 * x ^ 2) * (1 - x) ^ k ≤ 1 - k * x := by
  have h1 : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 + k * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have h3 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  have h4 : (1 - x) ^ k * (1 + k * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 h3) h1
  nlinarith [mul_nonneg (sub_nonneg.mpr hkx) (sub_nonneg.mpr h4)]

section Factors

variable {a b : Fin k → ℤ}

lemma singularFactor_dicksonLP (ℓ : ℕ) [Fact ℓ.Prime] :
    (dicksonLP a b).singularFactor ℓ = (goodCount a b ℓ : ℝ) / ℓ / (1 - 1 / (ℓ : ℝ)) ^ k := by
  unfold LinearPattern.singularFactor
  rw [localDensity_dicksonLP]

lemma one_sub_inv_pos {ℓ : ℕ} (hℓ : ℓ.Prime) : 0 < 1 - 1 / (ℓ : ℝ) := by
  have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

lemma singularFactor_pos (hadm : ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ∀ i, ¬ (ℓ : ℤ) ∣ a i * n + b i)
    {ℓ : ℕ} (hℓ : ℓ.Prime) : 0 < (dicksonLP a b).singularFactor ℓ ∧
      (k ≤ ℓ → 1 - (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 ≤ (dicksonLP a b).singularFactor ℓ) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨n, hn⟩ := hadm ℓ hℓ
  have hx₀ : ∀ i, (a i : ZMod ℓ) * (n : ZMod ℓ) + b i ≠ 0 := by
    intro i h
    apply hn i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  obtain ⟨hge, hpos⟩ := goodCount_ge ℓ hx₀
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hden : 0 < (1 - 1 / (ℓ : ℝ)) ^ k := pow_pos (one_sub_inv_pos hℓ) k
  rw [singularFactor_dicksonLP]
  refine ⟨div_pos (div_pos (by exact_mod_cast hpos) (by linarith)) hden, fun hkℓ => ?_⟩
  rw [le_div_iff₀ hden]
  have hx : (1 : ℝ) / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hkx : (k : ℝ) * (1 / ℓ) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]
    exact_mod_cast hkℓ
  have haux := factor_lower_aux k (by positivity) hx hkx
  have hG : 1 - (k : ℝ) * (1 / ℓ) ≤ (goodCount a b ℓ : ℝ) / ℓ := by
    rw [le_div_iff₀ (by linarith)]
    have : (ℓ : ℝ) ≤ goodCount a b ℓ + k := by exact_mod_cast hge
    have e : (1 - (k : ℝ) * (1 / ℓ)) * ℓ = ℓ - k := by field_simp
    linarith
  have e2 : (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 = (k : ℝ) ^ 2 * (1 / ℓ) ^ 2 := by ring
  rw [e2]
  linarith

lemma singularFactor_le_one {ℓ : ℕ} (hℓ : ℓ.Prime) (ha : ∀ i, (a i : ZMod ℓ) ≠ 0)
    (hd : ∀ i j, i ≠ j → ((a i * b j - a j * b i : ℤ) : ZMod ℓ) ≠ 0) :
    (dicksonLP a b).singularFactor ℓ ≤ 1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hle := goodCount_le ℓ ha hd
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hden : 0 < (1 - 1 / (ℓ : ℝ)) ^ k := pow_pos (one_sub_inv_pos hℓ) k
  rw [singularFactor_dicksonLP, div_le_one hden]
  have hbern : 1 + (k : ℝ) * (-(1 / ℓ)) ≤ (1 + -(1 / (ℓ : ℝ))) ^ k :=
    one_add_mul_le_pow (by
      have : (1 : ℝ) / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) k
  have hG : (goodCount a b ℓ : ℝ) / ℓ ≤ 1 - (k : ℝ) * (1 / ℓ) := by
    rw [div_le_iff₀ (by linarith)]
    have : (goodCount a b ℓ : ℝ) + k ≤ ℓ := by exact_mod_cast hle
    have e : (1 - (k : ℝ) * (1 / ℓ)) * ℓ = ℓ - k := by field_simp
    linarith
  have e3 : (1 + -(1 / (ℓ : ℝ))) = 1 - 1 / ℓ := by ring
  rw [e3] at hbern
  linarith

end Factors

/-! ### The singular series -/

lemma mem_primesUpTo {ℓ y : ℕ} : ℓ ∈ LinearPattern.primesUpTo y ↔ ℓ ≤ y ∧ ℓ.Prime := by
  unfold LinearPattern.primesUpTo
  rw [mem_filter, mem_range, Nat.lt_succ_iff]

lemma sum_Ioc_inv_sq_le (L y : ℕ) (hL : 1 ≤ L) :
    ∑ j ∈ Ioc L y, 1 / (j : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  have key : ∀ t : ℕ, ∑ j ∈ Ioc L (L + t), 1 / (j : ℝ) ^ 2 ≤
      1 / (L : ℝ) - 1 / ((L + t : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show L + (t + 1) = (L + t) + 1 by omega, Finset.sum_Ioc_succ_top (by omega)]
      have hLt : (1 : ℝ) ≤ ((L + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + t)
      have hstep : 1 / (((L + t + 1 : ℕ) : ℝ)) ^ 2 ≤
          1 / ((L + t : ℕ) : ℝ) - 1 / ((L + t + 1 : ℕ) : ℝ) := by
        have e : (((L + t + 1 : ℕ) : ℝ)) = ((L + t : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [e, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_or_gt y L with hy | hy
  · rw [Finset.Ioc_eq_empty_of_le hy, sum_empty]
    positivity
  · have h := key (y - L)
    rw [show L + (y - L) = y by omega] at h
    have : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
    linarith

/-- **The singular series of an admissible family of distinct forms `aᵢ n + bᵢ`, `aᵢ ≥ 1`,
converges to a positive number.** -/
theorem singularSeries_dicksonLP {a b : Fin k → ℤ} (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective (fun i => (a i, b i)))
    (hadm : ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ∀ i, ¬ (ℓ : ℤ) ∣ a i * n + b i) :
    Tendsto (dicksonLP a b).partialSingular atTop (𝓝 (dicksonLP a b).singularSeries) ∧
      0 < (dicksonLP a b).singularSeries := by
  set u := (dicksonLP a b).partialSingular with hu
  have hcross := fun i j (hij : i ≠ j) => dickson_cross_ne ha hinj hadm hij
  -- positivity of the partial products
  have hupos : ∀ y, 0 < u y := fun y =>
    prod_pos (fun ℓ hℓ => (singularFactor_pos hadm (mem_filter.mp hℓ).2).1)
  -- local factors are at most `1` beyond `B`
  set B : ℕ := ∑ i, (a i).natAbs + ∑ i, ∑ j, (a i * b j - a j * b i).natAbs
  have hB : ∀ ℓ : ℕ, ℓ.Prime → B < ℓ → (dicksonLP a b).singularFactor ℓ ≤ 1 := by
    intro ℓ hℓ hBℓ
    refine singularFactor_le_one hℓ (fun i hai => ?_) (fun i j hij hdij => ?_)
    · have hdvd : (ℓ : ℤ) ∣ a i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hai
      have h1 : ℓ ≤ (a i).natAbs := Nat.le_of_dvd (by have := ha i; omega)
        (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
      have h2 : (a i).natAbs ≤ ∑ i, (a i).natAbs :=
        single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    · have hdvd : (ℓ : ℤ) ∣ a i * b j - a j * b i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdij
      have hne := hcross i j hij
      have h1 : ℓ ≤ (a i * b j - a j * b i).natAbs := Nat.le_of_dvd (by omega)
        (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
      have h2 : (a i * b j - a j * b i).natAbs ≤ ∑ j, (a i * b j - a j * b i).natAbs :=
        single_le_sum (f := fun j => (a i * b j - a j * b i).natAbs) (fun _ _ => Nat.zero_le _)
          (mem_univ j)
      have h3 : ∑ j, (a i * b j - a j * b i).natAbs ≤
          ∑ i, ∑ j, (a i * b j - a j * b i).natAbs :=
        single_le_sum (f := fun i => ∑ j, (a i * b j - a j * b i).natAbs)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
  -- eventually non-increasing
  have hstep : ∀ y, B ≤ y → u (y + 1) ≤ u y := by
    intro y hy
    show (dicksonLP a b).partialSingular (y + 1) ≤ (dicksonLP a b).partialSingular y
    unfold LinearPattern.partialSingular LinearPattern.primesUpTo
    rw [Finset.range_add_one, filter_insert]
    split_ifs with hp
    · have hnot : y + 1 ∉ (range (y + 1)).filter Nat.Prime := by simp
      rw [prod_insert hnot]
      have h1 := hB (y + 1) hp (by omega)
      have h0 := hupos y
      unfold u LinearPattern.partialSingular LinearPattern.primesUpTo at h0
      nlinarith
    · exact le_rfl
  -- lower bound on the tail
  set L : ℕ := 2 * k ^ 2 + k + 1
  have hlow : ∀ y, L ≤ y → u L / 2 ≤ u y := by
    intro y hy
    have hsub : LinearPattern.primesUpTo L ⊆ LinearPattern.primesUpTo y := by
      intro ℓ hℓ
      rw [mem_primesUpTo] at hℓ ⊢
      exact ⟨by omega, hℓ.2⟩
    have hsplit := prod_sdiff (f := (dicksonLP a b).singularFactor) hsub
    have htail_mem : ∀ ℓ ∈ LinearPattern.primesUpTo y \ LinearPattern.primesUpTo L,
        ℓ.Prime ∧ L < ℓ ∧ ℓ ≤ y := by
      intro ℓ hℓ
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hℓ
      rw [mem_primesUpTo] at h1 h2
      exact ⟨h1.2, by by_contra h; exact h2 ⟨by omega, h1.2⟩, h1.1⟩
    set T := LinearPattern.primesUpTo y \ LinearPattern.primesUpTo L
    have hkℓ : ∀ ℓ ∈ T, (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 ≤ 1 := by
      intro ℓ hℓ
      have h := (htail_mem ℓ hℓ).2.1
      have : (k : ℝ) < ℓ := by exact_mod_cast (show k < ℓ by omega)
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (htail_mem ℓ hℓ).1.pos
      rw [div_le_one (by positivity)]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hprod1 : ∏ ℓ ∈ T, (1 - (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2) ≤
        ∏ ℓ ∈ T, (dicksonLP a b).singularFactor ℓ := by
      apply Finset.prod_le_prod₀
      · intro ℓ hℓ; linarith [hkℓ ℓ hℓ]
      · intro ℓ hℓ
        have hm := htail_mem ℓ hℓ
        exact (singularFactor_pos hadm hm.1).2 (by omega)
    have hw := one_sub_sum_le_prod T (fun ℓ => (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2)
      (fun ℓ _ => by positivity) hkℓ
    have hsum : ∑ ℓ ∈ T, (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 ≤ 1 / 2 := by
      have hT : T ⊆ Ioc L y := fun ℓ hℓ => by
        have hm := htail_mem ℓ hℓ
        exact mem_Ioc.mpr ⟨hm.2.1, hm.2.2⟩
      calc ∑ ℓ ∈ T, (k : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 = (k : ℝ) ^ 2 * ∑ ℓ ∈ T, 1 / (ℓ : ℝ) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
        _ ≤ (k : ℝ) ^ 2 * ∑ j ∈ Ioc L y, 1 / (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hT
              (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ (k : ℝ) ^ 2 * (1 / L) :=
            mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le L y (by omega)) (by positivity)
        _ ≤ 1 / 2 := by
            have hLR : (L : ℝ) = 2 * (k : ℝ) ^ 2 + k + 1 := by push_cast [L]; ring
            rw [hLR, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have htail : 1 / 2 ≤ ∏ ℓ ∈ T, (dicksonLP a b).singularFactor ℓ := by linarith
    have huL := hupos L
    show (dicksonLP a b).partialSingular L / 2 ≤ (dicksonLP a b).partialSingular y
    unfold LinearPattern.partialSingular
    rw [← hsplit]
    unfold u LinearPattern.partialSingular at huL
    nlinarith
  -- convergence
  set Y := max B L
  have hanti : Antitone (fun n => u (n + Y)) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have := hstep (n + Y) (by omega)
    simpa [Nat.add_right_comm] using this
  have hbdd : BddBelow (Set.range (fun n => u (n + Y))) :=
    ⟨u L / 2, by rintro _ ⟨n, rfl⟩; exact hlow (n + Y) (by omega)⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hlim' : Tendsto u atTop (𝓝 (⨅ n, u (n + Y))) := (tendsto_add_atTop_iff_nat Y).mp hlim
  have heq : (dicksonLP a b).singularSeries = ⨅ n, u (n + Y) := hlim'.limUnder_eq
  refine ⟨heq ▸ hlim', ?_⟩
  rw [heq]
  have hpos : 0 < u L / 2 := by have := hupos L; linarith
  exact lt_of_lt_of_le hpos (le_ciInf (fun n => hlow (n + Y) (by omega)))

/-! ### Dickson's conjecture -/

lemma volume_Kplus_dickson_ge {a b : Fin k → ℤ} (ha : ∀ i, 0 < a i) {x : ℝ} :
    x - ∑ i, |(b i : ℝ)| ≤ (volume ((dicksonLP a b).Kplus (seg x))).toReal := by
  set Bb := ∑ i, |(b i : ℝ)|
  have hBb : 0 ≤ Bb := sum_nonneg (fun i _ => abs_nonneg _)
  have hsub : {t : Fin 1 → ℝ | t 0 ∈ Set.Ioc Bb x} ⊆ (dicksonLP a b).Kplus (seg x) := by
    intro t ht
    simp only [Set.mem_setOf_eq, Set.mem_Ioc] at ht
    refine ⟨⟨by linarith, ht.2⟩, fun i => ?_⟩
    rw [dicksonLP_evalReal]
    have hai : (1 : ℝ) ≤ a i := by exact_mod_cast (ha i)
    have hbi : |(b i : ℝ)| ≤ Bb :=
      single_le_sum (f := fun i => |(b i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h1 := neg_abs_le (b i : ℝ)
    nlinarith [mul_nonneg (sub_nonneg.mpr hai) (le_of_lt (lt_of_le_of_lt hBb ht.1))]
  have hfin : volume ((dicksonLP a b).Kplus (seg x)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun t ht => ht.1))
    show volume {t : Fin 1 → ℝ | t 0 ∈ Set.Icc 0 x} ≠ ⊤
    rw [volume_seg_preimage _ measurableSet_Icc, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  calc x - Bb ≤ (volume {t : Fin 1 → ℝ | t 0 ∈ Set.Ioc Bb x}).toReal := by
        rw [volume_seg_preimage _ measurableSet_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono hfin (measure_mono hsub)

lemma patternSum_dicksonLP {a b : Fin k → ℤ} {x : ℝ} (hx : 0 ≤ x) :
    patternSum (dicksonLP a b) (seg x) =
      ((∑ m ∈ range (⌊x⌋₊ + 1), ∏ i, vartheta (a i * m + b i) : ℝ) : ℂ) := by
  unfold patternSum
  rw [latticeSum_seg hx]
  push_cast
  refine sum_congr rfl (fun m _ => ?_)
  simp only [dicksonLP_eval]

/-- **The Hardy–Littlewood conjecture implies Dickson's conjecture.** -/
theorem dickson_of_HL (hHL : HardyLittlewoodConjecture) : DicksonConjecture := by
  intro k a b ha hinj hadm N
  by_contra hcon
  push_neg at hcon
  obtain ⟨_, hS⟩ := singularSeries_dicksonLP ha hinj hadm
  set S := (dicksonLP a b).singularSeries
  set Bb : ℝ := ∑ i, |(b i : ℝ)|
  have hBb : 0 ≤ Bb := sum_nonneg (fun i _ => abs_nonneg _)
  obtain ⟨X₀, hX⟩ := hHL 1 k (dicksonLP a b).a (Bb + 1) (S / 2) (by linarith)
  set Bc := ∑ m ∈ range (N + 1), ∏ i, vartheta (a i * m + b i)
  have htail : ∀ m : ℕ, N < m → ∏ i, vartheta (a i * m + b i) = 0 := by
    intro m hm
    obtain ⟨i, hi⟩ := hcon m hm
    apply prod_eq_zero (mem_univ i)
    by_contra hne
    have hpos := vartheta_pos (lt_of_le_of_ne (vartheta_nonneg _) (Ne.symm hne))
    exact hi hpos.1 hpos.2
  set x : ℝ := max (max X₀ 1) (max ((N : ℝ) + 1) ((2 * Bc + S) / S + 2 * Bb))
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx0 : 0 ≤ x := by linarith
  have hxN : (N : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxS : (2 * Bc + S) / S + 2 * Bb ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb : ∀ i, |(b i : ℝ)| ≤ (Bb + 1) * x := by
    intro i
    have hbi : |(b i : ℝ)| ≤ Bb :=
      single_le_sum (f := fun i => |(b i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
    nlinarith
  have hcross := fun i j (hij : i ≠ j) => dickson_cross_ne ha hinj hadm hij
  have hmain := hX x (le_trans (le_max_left _ _) (le_max_left _ _)) b hb
    (dicksonLP_nondegenerate ha hcross) (seg x) (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk (dicksonLP a b).a b = dicksonLP a b := rfl
  rw [hmk, patternSum_dicksonLP hx0, norm_real_sub, pow_one] at hmain
  have hsumeq : ∑ m ∈ range (⌊x⌋₊ + 1), ∏ i, vartheta (a i * m + b i) = Bc := by
    have hN : N + 1 ≤ ⌊x⌋₊ + 1 := by
      have : (N : ℝ) ≤ x := by linarith
      have := Nat.le_floor this
      omega
    rw [← sum_range_add_sum_Ico _ hN]
    have : ∑ m ∈ Ico (N + 1) (⌊x⌋₊ + 1), ∏ i, vartheta (a i * m + b i) = 0 :=
      sum_eq_zero (fun m hm => htail m (by simp at hm; omega))
    rw [this, add_zero]
  rw [hsumeq] at hmain
  have hvol := volume_Kplus_dickson_ge (b := b) ha (x := x)
  have h1 : S * (x - Bb) ≤ S * (volume ((dicksonLP a b).Kplus (seg x))).toReal :=
    mul_le_mul_of_nonneg_left hvol hS.le
  have h2 : 2 * Bc + S + 2 * S * Bb ≤ S * x := by
    have := mul_le_mul_of_nonneg_left hxS hS.le
    rw [mul_add, mul_div_cancel₀ _ hS.ne'] at this
    linarith
  have h3 := (abs_le.mp hmain).1
  nlinarith

/-- **Dickson's conjecture implies the prime `k`-tuples conjecture.** -/
theorem primeTuples_of_dickson (hD : DicksonConjecture) : PrimeTuplesConjecture := by
  intro k h hinj hadm N
  obtain ⟨n, hn, hall⟩ := hD k (fun _ => 1) (fun i => (h i : ℤ)) (fun _ => one_pos)
    (fun i j hij => hinj (by simpa using congrArg Prod.snd hij))
    (fun ℓ hℓ => by
      obtain ⟨n, hn⟩ := hadm ℓ hℓ
      refine ⟨n, fun i hd => hn i ?_⟩
      have : ((ℓ : ℕ) : ℤ) ∣ ((n + h i : ℕ) : ℤ) := by push_cast; simpa using hd
      exact_mod_cast this)
    N
  refine ⟨n, hn, fun i => ?_⟩
  have h2 := (hall i).2
  have e : ((1 : ℤ) * n + (h i : ℤ)).natAbs = n + h i := by omega
  rwa [e] at h2

end BRH
