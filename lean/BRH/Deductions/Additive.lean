module

public import BRH.Deductions.Singular

/-!
# Prime pairs, twin primes and Goldbach from Hardy–Littlewood

One-dimensional patterns on the segment `[0, x]`: lattice sums, volumes of `K₊`, and the
deductions of prime pairs `(p, p + h)` and the twin prime conjecture, and of
`HardyLittlewoodConjecture → GoldbachForLargeEven`.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

/-- The segment `{t : t₀ ∈ [0, x]}` in `ℝ¹`. -/
def seg (x : ℝ) : Set (Fin 1 → ℝ) := {t | t 0 ∈ Set.Icc 0 x}

lemma seg_convex (x : ℝ) : Convex ℝ (seg x) := by
  intro s hs t ht a b ha hb hab
  simp only [seg, Set.mem_setOf_eq, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

lemma seg_subset_box {x : ℝ} : seg x ⊆ box 1 x := by
  intro t ht i _
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp only [seg, Set.mem_setOf_eq, Set.mem_Icc] at ht
  exact ⟨by linarith [ht.1, ht.2], ht.2⟩

lemma latticeSum_seg {x : ℝ} (hx : 0 ≤ x) (F : (Fin 1 → ℤ) → ℂ) :
    latticeSum (seg x) F = ∑ m ∈ range (⌊x⌋₊ + 1), F (fun _ => (m : ℤ)) := by
  unfold latticeSum
  have hS : {n : Fin 1 → ℤ | (fun j => (n j : ℝ)) ∈ seg x} =
      ↑((range (⌊x⌋₊ + 1)).image (fun m : ℕ => fun _ : Fin 1 => (m : ℤ))) := by
    ext n
    simp only [seg, Set.mem_setOf_eq, Set.mem_Icc, coe_image, coe_range, Set.mem_image,
      Set.mem_Iio]
    constructor
    · rintro ⟨h0, h1⟩
      have h0' : 0 ≤ n 0 := by exact_mod_cast h0
      refine ⟨(n 0).toNat, ?_, ?_⟩
      · have : ((n 0).toNat : ℝ) ≤ x := by
          rw [show (((n 0).toNat : ℕ) : ℝ) = ((n 0 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h0']
          exact h1
        have := Nat.le_floor this; omega
      · funext i; rw [Subsingleton.elim i 0]; exact Int.toNat_of_nonneg h0'
    · rintro ⟨m, hm, rfl⟩
      refine ⟨by positivity, ?_⟩
      have : m ≤ ⌊x⌋₊ := by omega
      simpa using (Nat.le_floor_iff hx).mp this
  rw [hS, finsum_mem_coe_finset, sum_image]
  intro a _ b _ hab
  simpa using congr_fun hab 0

lemma volume_seg_preimage (I : Set ℝ) (hI : MeasurableSet I) :
    volume {t : Fin 1 → ℝ | t 0 ∈ I} = volume I := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hI.nullMeasurableSet
  exact h

lemma vartheta_pos {k : ℤ} (h : 0 < vartheta k) : 0 < k ∧ k.natAbs.Prime := by
  unfold vartheta at h
  split_ifs at h with hk
  · exact hk
  · exact absurd h (lt_irrefl 0)

/-- `K₊` for `(n, n + h)` on `[0, x]`, `h > 0`, is `(0, x]`, of volume `x`. -/
lemma volume_Kplus_hl {h : ℤ} (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) :
    (volume ((pairLP 1 h).Kplus (seg x))).toReal = x := by
  have hset : (pairLP 1 h).Kplus (seg x) = {t : Fin 1 → ℝ | t 0 ∈ Set.Ioc 0 x} := by
    ext t
    simp only [LinearPattern.Kplus, seg, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc,
      Fin.forall_fin_two, pairLP_evalReal0, pairLP_evalReal1]
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; refine ⟨⟨h1.le, h2⟩, h1, ?_⟩; push_cast; linarith
  rw [hset, volume_seg_preimage _ measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hx]

/-- `K₊` for `(n, N - n)` on `[0, N]` is `(0, N)`, of volume `N`. -/
lemma volume_Kplus_goldbach {N : ℤ} (hN : 0 ≤ N) :
    (volume ((pairLP (-1) N).Kplus (seg N))).toReal = N := by
  have hset : (pairLP (-1) N).Kplus (seg N) = {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 (N : ℝ)} := by
    ext t
    simp only [LinearPattern.Kplus, seg, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioo,
      Fin.forall_fin_two, pairLP_evalReal0, pairLP_evalReal1]
    push_cast
    constructor
    · rintro ⟨_, h3, h4⟩; exact ⟨h3, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2.le⟩, h1, by linarith⟩
  rw [hset, volume_seg_preimage _ measurableSet_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by exact_mod_cast hN)]

lemma patternSum_pairLP {ε c : ℤ} {x : ℝ} (hx : 0 ≤ x) :
    patternSum (pairLP ε c) (seg x) =
      ((∑ m ∈ range (⌊x⌋₊ + 1), vartheta m * vartheta (ε * m + c) : ℝ) : ℂ) := by
  unfold patternSum
  rw [latticeSum_seg hx]
  push_cast
  refine sum_congr rfl (fun m _ => ?_)
  rw [Fin.prod_univ_two, pairLP_eval0, pairLP_eval1]

lemma norm_real_sub {a b : ℝ} : ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Hardy–Littlewood gives infinitely many prime pairs `(p, p + h)` for every even `h > 0`.**
(De Polignac's conjecture, with consecutive primes, is `polignac_of_HL`.) -/
theorem primePairs_of_HL (hHL : HardyLittlewoodConjecture) :
    ∀ h : ℕ, 0 < h → Even h → ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + h).Prime := by
  intro h hh0 hhe N
  by_contra hcon
  push_neg at hcon
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh0
  have hev : Even (h : ℤ) := by exact_mod_cast hhe
  obtain ⟨_, hS1⟩ := singularSeries_pairLP 1 h (Or.inl rfl) hev hhZ.ne'
  obtain ⟨X₀, hX⟩ := hHL 1 2 (pairLP 1 h).a (h : ℝ) (1 / 2) (by norm_num)
  set B := ∑ m ∈ range (N + 1), vartheta m * vartheta (1 * m + h)
  have htail : ∀ m : ℕ, N < m → vartheta m * vartheta (1 * m + h) = 0 := by
    intro m hm
    by_contra hne
    have hpos : 0 < vartheta m * vartheta (1 * m + h) :=
      lt_of_le_of_ne (mul_nonneg (vartheta_nonneg _) (vartheta_nonneg _)) (Ne.symm hne)
    have h1 : 0 < vartheta m := by
      rcases (vartheta_nonneg (m : ℤ)).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    have h2 : 0 < vartheta (1 * m + h) := by
      rcases (vartheta_nonneg (1 * (m : ℤ) + h)).lt_or_eq with h2 | h2
      · exact h2
      · rw [← h2, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    have hp1 := (vartheta_pos h1).2
    have hp2 := (vartheta_pos h2).2
    simp only [Int.natAbs_natCast] at hp1
    have : (1 * (m : ℤ) + h).natAbs = m + h := by omega
    rw [this] at hp2
    exact hcon m hm hp1 hp2
  set x : ℝ := max (max X₀ 1) (max ((N : ℝ) + 1) (2 * B + 2))
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx0 : 0 ≤ x := by linarith
  have hxN : (N : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxB : 2 * B + 2 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb : ∀ i, |((pairLP 1 h).b i : ℝ)| ≤ (h : ℝ) * x := by
    intro i; fin_cases i
    · simp [pairLP]; positivity
    · simp only [pairLP]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [show (0 : ℝ) ≤ h by positivity]
  have hmain := hX x (le_trans (le_max_left _ _) (le_max_left _ _)) (pairLP 1 h).b hb
    (pairLP_nondegenerate 1 h (Or.inl rfl) hhZ.ne') (seg x) (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk (pairLP 1 h).a (pairLP 1 h).b = pairLP 1 h := rfl
  rw [hmk, patternSum_pairLP hx0, volume_Kplus_hl hhZ hx0, norm_real_sub, pow_one] at hmain
  have hsumeq : ∑ m ∈ range (⌊x⌋₊ + 1), vartheta m * vartheta (1 * m + h) = B := by
    have hN : N + 1 ≤ ⌊x⌋₊ + 1 := by
      have : (N : ℝ) ≤ x := by linarith
      have := Nat.le_floor this; omega
    rw [← sum_range_add_sum_Ico _ hN]
    have : ∑ m ∈ Ico (N + 1) (⌊x⌋₊ + 1), vartheta m * vartheta (1 * m + h) = 0 :=
      sum_eq_zero (fun m hm => htail m (by simp at hm; omega))
    rw [this, add_zero]
  rw [hsumeq] at hmain
  have := (abs_le.mp hmain).1
  nlinarith

/-- **Hardy–Littlewood implies the twin prime conjecture.** -/
theorem twinPrime_of_HL (hHL : HardyLittlewoodConjecture) : TwinPrimeConjecture :=
  fun N => primePairs_of_HL hHL 2 (by norm_num) (by norm_num) N

/-- **Hardy–Littlewood implies Goldbach for all sufficiently large even numbers.** -/
theorem goldbach_of_HL (hHL : HardyLittlewoodConjecture) : GoldbachForLargeEven := by
  obtain ⟨X₀, hX⟩ := hHL 1 2 (pairLP (-1) 0).a 1 (1 / 2) (by norm_num)
  refine ⟨⌈max X₀ 1⌉₊ + 4, fun n hn hev => ?_⟩
  have hnR : max X₀ 1 + 3 ≤ (n : ℝ) := by
    have := Nat.le_ceil (max X₀ 1)
    have : ((⌈max X₀ 1⌉₊ + 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith [le_max_right X₀ 1]
  have hnZ : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by exact_mod_cast (by linarith : (0:ℝ) < n))
  have hevZ : Even (n : ℤ) := by exact_mod_cast hev
  obtain ⟨_, hS1⟩ := singularSeries_pairLP (-1) n (Or.inr rfl) hevZ hnZ.ne'
  have ha : (pairLP (-1) 0).a = (pairLP (-1) (n : ℤ)).a := rfl
  have hb : ∀ i, |((pairLP (-1) (n : ℤ)).b i : ℝ)| ≤ 1 * (n : ℝ) := by
    intro i; fin_cases i
    · simp [pairLP]
    · simp only [pairLP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity), one_mul]
  have hmain := hX n (by linarith [le_max_left X₀ 1]) (pairLP (-1) (n : ℤ)).b hb
    (by rw [ha]; exact pairLP_nondegenerate (-1) n (Or.inr rfl) hnZ.ne')
    (seg n) (seg_convex _) seg_subset_box
  rw [ha] at hmain
  have hmk : LinearPattern.mk (pairLP (-1) (n : ℤ)).a (pairLP (-1) (n : ℤ)).b =
      pairLP (-1) (n : ℤ) := rfl
  have hvol := volume_Kplus_goldbach (N := (n : ℤ)) hnZ.le
  push_cast at hvol
  rw [hmk, patternSum_pairLP (by positivity), hvol, norm_real_sub, pow_one] at hmain
  set S := ∑ m ∈ range (⌊(n : ℝ)⌋₊ + 1), vartheta m * vartheta (-1 * m + n)
  have hSpos : 0 < S := by
    have := (abs_le.mp hmain).1
    nlinarith
  obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ range (⌊(n : ℝ)⌋₊ + 1),
      0 < vartheta m * vartheta (-1 * m + n) := by
    by_contra hall
    push_neg at hall
    have : S ≤ 0 := sum_nonpos hall
    linarith
  have h1 : 0 < vartheta m := by
    rcases (vartheta_nonneg (m : ℤ)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hmpos; exact absurd hmpos (lt_irrefl 0)
  have h2 : 0 < vartheta (-1 * m + n) := by
    rcases (vartheta_nonneg (-1 * (m : ℤ) + n)).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, mul_zero] at hmpos; exact absurd hmpos (lt_irrefl 0)
  obtain ⟨hm0, hpm⟩ := vartheta_pos h1
  obtain ⟨hq0, hpq⟩ := vartheta_pos h2
  refine ⟨m, n - m, by simpa using hpm, ?_, ?_⟩
  · have : (-1 * (m : ℤ) + n).natAbs = n - m := by omega
    rwa [this] at hpq
  · omega

end BRH
