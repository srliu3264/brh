module

public import BRH.Deductions.Trivial

/-!
# Singular series of the patterns `(n, n + h)` and `(n, N - n)`

For `ε = ±1` and an even `c ≠ 0`, the pattern `(n, εn + c)` has local factor `2` at `ℓ = 2`,
`ℓ/(ℓ-1)` at odd `ℓ ∣ c`, and `1 - 1/(ℓ-1)²` at odd `ℓ ∤ c`. Hence its singular series converges
and is at least `1`, uniformly in `c`. This covers twin primes, Polignac and Goldbach.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace BRH

/-- The pattern `(n, εn + c)` of rank `1` and length `2`. -/
def pairLP (ε c : ℤ) : LinearPattern 1 2 := ⟨![fun _ => 1, fun _ => ε], ![0, c]⟩

lemma pairLP_eval0 (ε c : ℤ) (n : Fin 1 → ℤ) : (pairLP ε c).eval 0 n = n 0 := by
  simp [pairLP, LinearPattern.eval]

lemma pairLP_eval1 (ε c : ℤ) (n : Fin 1 → ℤ) : (pairLP ε c).eval 1 n = ε * n 0 + c := by
  simp [pairLP, LinearPattern.eval]

lemma pairLP_evalReal0 (ε c : ℤ) (t : Fin 1 → ℝ) : (pairLP ε c).evalReal 0 t = t 0 := by
  simp [pairLP, LinearPattern.evalReal]

lemma pairLP_evalReal1 (ε c : ℤ) (t : Fin 1 → ℝ) :
    (pairLP ε c).evalReal 1 t = ε * t 0 + c := by
  simp [pairLP, LinearPattern.evalReal]

lemma pairLP_nondegenerate (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : c ≠ 0) :
    (pairLP ε c).NonDegenerate := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · intro h; have := congr_fun h 0; simp [pairLP] at this
    · intro h; have := congr_fun h 0; rcases hε with rfl | rfl <;> simp [pairLP] at this
  · rintro ⟨q, hq, hb⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp [pairLP] at hq hb; exact hc (by exact_mod_cast hb)
    · have h0 := hq 0
      simp [pairLP] at h0 hb
      rcases hb with hb | hb
      · subst hb; simp at h0
      · exact hc (by exact_mod_cast hb)
    · exact hij rfl

/-- Counting residues: `#{m mod ℓ : m ≠ 0, εm + c ≠ 0} = ℓ - 1` if `ℓ ∣ c`, else `ℓ - 2`. -/
lemma card_avoid (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Fintype.card {m : ZMod ℓ // m ≠ 0 ∧ (ε : ZMod ℓ) * m + c ≠ 0} =
      if (ℓ : ℤ) ∣ c then ℓ - 1 else ℓ - 2 := by
  have hεε : (ε : ZMod ℓ) * ε = 1 := by rcases hε with rfl | rfl <;> push_cast <;> ring
  have key : ∀ m : ZMod ℓ, (ε : ZMod ℓ) * m + c = 0 ↔ m = -(ε * c) := by
    intro m; constructor
    · intro h
      calc m = (ε * ε) * m := by rw [hεε, one_mul]
        _ = ε * (ε * m + c) - ε * c := by ring
        _ = -(ε * c) := by rw [h]; ring
    · rintro rfl
      calc (ε : ZMod ℓ) * -(ε * c) + c = -((ε * ε) * c) + c := by ring
        _ = 0 := by rw [hεε]; ring
  rw [Fintype.card_subtype]
  have hfilt : (univ.filter fun m : ZMod ℓ => m ≠ 0 ∧ (ε : ZMod ℓ) * m + c ≠ 0) =
      univ \ {0, -((ε : ZMod ℓ) * c)} := by
    ext m; simp [key]
  rw [hfilt, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  split_ifs with hdvd
  · have hc0 : ((c : ℤ) : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ).mpr hdvd
    rw [hc0, mul_zero, neg_zero, pair_eq_singleton, card_singleton]
  · have hc0 : ((c : ℤ) : ZMod ℓ) ≠ 0 := fun h =>
      hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ).mp h)
    have hne : (0 : ZMod ℓ) ≠ -((ε : ZMod ℓ) * c) := by
      intro h
      have h' : (ε : ZMod ℓ) * c = 0 := by
        have := congrArg Neg.neg h; simpa using this.symm
      have : (c : ZMod ℓ) = 0 := by
        calc (c : ZMod ℓ) = (ε * ε) * c := by rw [hεε, one_mul]
          _ = ε * (ε * c) := by ring
          _ = 0 := by rw [h', mul_zero]
      exact hc0 this
    rw [card_pair hne]

lemma localDensity_pairLP (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (pairLP ε c).localDensity ℓ = ((if (ℓ : ℤ) ∣ c then ℓ - 1 else ℓ - 2 : ℕ) : ℝ) / ℓ := by
  unfold LinearPattern.localDensity
  have e : {n : Fin 1 → ZMod ℓ // ∀ i, (pairLP ε c).evalMod ℓ i n ≠ 0} ≃
      {m : ZMod ℓ // m ≠ 0 ∧ (ε : ZMod ℓ) * m + c ≠ 0} :=
    Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) (ZMod ℓ)) (fun n => by
      simp [pairLP, LinearPattern.evalMod, Fin.forall_fin_two])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_avoid ℓ ε c hε, pow_one]

lemma three_le_of_prime_ne_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ 2) : 3 ≤ ℓ := by
  have := hℓ.two_le
  rcases Nat.lt_or_ge ℓ 3 with h | h
  · interval_cases ℓ; exact absurd rfl hne
  · exact h

lemma singularFactor_pairLP_eq (ℓ : ℕ) (hℓ : ℓ.Prime) (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (pairLP ε c).singularFactor ℓ =
      ((if (ℓ : ℤ) ∣ c then (ℓ : ℝ) - 1 else (ℓ : ℝ) - 2) / ℓ) / (1 - 1 / (ℓ : ℝ)) ^ 2 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := hℓ.two_le
  unfold LinearPattern.singularFactor
  rw [localDensity_pairLP ℓ ε c hε]
  split_ifs
  · rw [Nat.cast_sub (by omega)]; push_cast; ring
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma singularFactor_pairLP_two (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : Even c) :
    (pairLP ε c).singularFactor 2 = 2 := by
  rw [singularFactor_pairLP_eq 2 Nat.prime_two ε c hε]
  have : ((2 : ℕ) : ℤ) ∣ c := by exact_mod_cast even_iff_two_dvd.mp hc
  rw [if_pos this]; norm_num

lemma singularFactor_pairLP_odd (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ 2) (ε c : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    1 - 1 / ((ℓ : ℝ) - 1) ^ 2 ≤ (pairLP ε c).singularFactor ℓ ∧
      (¬ (ℓ : ℤ) ∣ c → (pairLP ε c).singularFactor ℓ ≤ 1) := by
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_prime_ne_two hℓ hne
  have hL0 : (ℓ : ℝ) ≠ 0 := by linarith
  have hL1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have hnn : 0 ≤ 1 / ((ℓ : ℝ) - 1) ^ 2 := by positivity
  have e2 : ((ℓ : ℝ) - 2) / ℓ / (1 - 1 / (ℓ : ℝ)) ^ 2 = 1 - 1 / ((ℓ : ℝ) - 1) ^ 2 := by
    field_simp; ring
  have e1 : ((ℓ : ℝ) - 1) / ℓ / (1 - 1 / (ℓ : ℝ)) ^ 2 = ℓ / ((ℓ : ℝ) - 1) := by
    field_simp
  have hge : (1 : ℝ) ≤ ℓ / ((ℓ : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [singularFactor_pairLP_eq ℓ hℓ ε c hε]
  refine ⟨?_, fun hnd => ?_⟩
  · split_ifs
    · rw [e1]; linarith
    · rw [e2]
  · rw [if_neg hnd, e2]; linarith

/-- Weierstrass: `∏ (1 - tᵢ) ≥ 1 - ∑ tᵢ` for `tᵢ ∈ [0, 1]`. -/
lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∀ i ∈ s, t i ≤ 1) : 1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have ta0 := h0 a (mem_insert_self a s)
    have ta1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, t i := sum_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
    nlinarith

lemma sum_Icc_inv_sq_le (J : ℕ) : ∑ j ∈ Icc 1 J, 1 / (j : ℝ) ^ 2 ≤ 2 - 1 / (max J 1 : ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · norm_num
    · have hmax : (max J 1 : ℝ) = J := by
        rw [max_eq_left]; exact_mod_cast hJ
      have hmax' : (max (J + 1) 1 : ℝ) = J + 1 := by
        rw [max_eq_left]; linarith
      rw [hmax] at ih
      push_cast; rw [hmax']
      have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have key : 1 / ((J : ℝ) + 1) ^ 2 ≤ 1 / (J : ℝ) - 1 / ((J : ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

lemma odd_primes_subset_image (y : ℕ) :
    (LinearPattern.primesUpTo y).erase 2 ⊆ (Icc 1 y).image (fun j : ℕ => 2 * j + 1) := by
  intro ℓ hℓ
  have hne : ℓ ≠ 2 := (mem_erase.mp hℓ).1
  have hmem := (mem_erase.mp hℓ).2
  unfold LinearPattern.primesUpTo at hmem
  have hly : ℓ < y + 1 := mem_range.mp (mem_filter.mp hmem).1
  have hp : ℓ.Prime := (mem_filter.mp hmem).2
  rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
  · exact absurd h hne
  · refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨?_, by omega⟩, hj.symm⟩
    have := hp.two_le; omega

lemma sum_inv_sq_odd_le (y : ℕ) :
    ∑ ℓ ∈ (Icc 1 y).image (fun j : ℕ => 2 * j + 1), 1 / ((ℓ : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
  rw [sum_image (fun a _ b _ h => by omega)]
  have e : ∀ j ∈ Icc 1 y, 1 / (((2 * j + 1 : ℕ) : ℝ) - 1) ^ 2 = (1 / 4) * (1 / (j : ℝ) ^ 2) := by
    intro j _; push_cast; ring
  rw [sum_congr rfl e, ← mul_sum]
  have h1 := sum_Icc_inv_sq_le y
  have hpos : 0 < 1 / (max y 1 : ℝ) := by positivity
  have h2 : ∑ j ∈ Icc 1 y, 1 / (j : ℝ) ^ 2 ≤ 2 := by linarith
  linarith

lemma sum_odd_primes_inv_sq_le (y : ℕ) :
    ∑ ℓ ∈ (LinearPattern.primesUpTo y).erase 2, 1 / ((ℓ : ℝ) - 1) ^ 2 ≤ 1 / 2 :=
  le_trans (sum_le_sum_of_subset_of_nonneg (odd_primes_subset_image y)
    (fun _ _ _ => by positivity)) (sum_inv_sq_odd_le y)

/-- The partial products of the singular series of `(n, εn + c)`, `c` even, are at least `1`. -/
lemma one_le_partialSingular_pairLP (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : Even c) (y : ℕ) :
    1 ≤ (pairLP ε c).partialSingular y := by
  unfold LinearPattern.partialSingular
  set P := LinearPattern.primesUpTo y
  by_cases h2 : 2 ∈ P
  · rw [← mul_prod_erase P _ h2, singularFactor_pairLP_two ε c hε hc]
    have hge : ∏ ℓ ∈ P.erase 2, (1 - 1 / ((ℓ : ℝ) - 1) ^ 2) ≤
        ∏ ℓ ∈ P.erase 2, (pairLP ε c).singularFactor ℓ := by
      apply Finset.prod_le_prod₀
      · intro ℓ hℓ
        have hp : ℓ.Prime := (mem_filter.mp (mem_erase.mp hℓ).2).2
        have hne := (mem_erase.mp hℓ).1
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_prime_ne_two hp hne
        have : 1 / ((ℓ : ℝ) - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · intro ℓ hℓ
        have hp : ℓ.Prime := (mem_filter.mp (mem_erase.mp hℓ).2).2
        exact (singularFactor_pairLP_odd ℓ hp (mem_erase.mp hℓ).1 ε c hε).1
    have hw := one_sub_sum_le_prod (P.erase 2) (fun ℓ => 1 / ((ℓ : ℝ) - 1) ^ 2)
      (fun ℓ _ => by positivity)
      (fun ℓ hℓ => by
        have hp : ℓ.Prime := (mem_filter.mp (mem_erase.mp hℓ).2).2
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast three_le_of_prime_ne_two hp (mem_erase.mp hℓ).1
        rw [div_le_one (by nlinarith)]; nlinarith)
    have hsum := sum_odd_primes_inv_sq_le y
    nlinarith
  · have hP : P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ℓ hℓ
      have hp : ℓ.Prime := (mem_filter.mp hℓ).2
      have hly : ℓ < y + 1 := mem_range.mp (mem_filter.mp hℓ).1
      exact h2 (mem_filter.mpr ⟨mem_range.mpr (by have := hp.two_le; omega), Nat.prime_two⟩)
    rw [hP, prod_empty]

/-- The singular series of `(n, εn + c)`, `c` even and nonzero, converges, and is at least `1`. -/
lemma singularSeries_pairLP (ε c : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : Even c) (hc0 : c ≠ 0) :
    Tendsto (pairLP ε c).partialSingular atTop (𝓝 (pairLP ε c).singularSeries) ∧
      1 ≤ (pairLP ε c).singularSeries := by
  set u := (pairLP ε c).partialSingular
  set Y := c.natAbs
  have hstep : ∀ y, Y ≤ y → u (y + 1) ≤ u y := by
    intro y hy
    show (pairLP ε c).partialSingular (y + 1) ≤ (pairLP ε c).partialSingular y
    unfold LinearPattern.partialSingular LinearPattern.primesUpTo
    rw [Finset.range_add_one, filter_insert]
    split_ifs with hp
    · have hnot : y + 1 ∉ (range (y + 1)).filter Nat.Prime := by simp
      rw [prod_insert hnot]
      have hc2 : 2 ≤ Y := by
        obtain ⟨r, hr⟩ := hc
        have : r ≠ 0 := by rintro rfl; simp at hr; exact hc0 hr
        have := Int.natAbs_pos.mpr this
        show 2 ≤ c.natAbs
        omega
      have hne : y + 1 ≠ 2 := by omega
      have hnd : ¬ ((y + 1 : ℕ) : ℤ) ∣ c := by
        intro hd
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natAbs_dvd_natAbs.mpr hd)
        simp at this; omega
      have h1 := (singularFactor_pairLP_odd (y + 1) hp hne ε c hε).2 hnd
      have h0 : 0 ≤ ∏ ℓ ∈ (range (y + 1)).filter Nat.Prime, (pairLP ε c).singularFactor ℓ := by
        have := one_le_partialSingular_pairLP ε c hε hc y
        unfold LinearPattern.partialSingular LinearPattern.primesUpTo at this
        linarith
      nlinarith
    · exact le_rfl
  have hanti : Antitone (fun n => u (n + Y)) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have := hstep (n + Y) (by omega)
    simpa [Nat.add_right_comm] using this
  have hbdd : BddBelow (Set.range (fun n => u (n + Y))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact one_le_partialSingular_pairLP ε c hε hc (n + Y)⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hlim' : Tendsto u atTop (𝓝 (⨅ n, u (n + Y))) :=
    (tendsto_add_atTop_iff_nat Y).mp hlim
  have heq : (pairLP ε c).singularSeries = ⨅ n, u (n + Y) := hlim'.limUnder_eq
  refine ⟨heq ▸ hlim', ?_⟩
  rw [heq]
  exact le_ciInf (fun n => one_le_partialSingular_pairLP ε c hε hc (n + Y))

end BRH
