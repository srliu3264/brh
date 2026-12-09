module

public import BRH.Deductions.Dickson

/-!
# De Polignac's conjecture from Hardy–Littlewood

Let `h > 0` be even.

* The Hardy–Littlewood asymptotic for `(n, n + h)` gives `∑_{m ≤ x} ϑ(m) ϑ(m + h) ≥ x / 2` for
  large `x`, since the singular series is at least `1` (`pair_sum_ge`).
* For each `0 < j < h`, the asymptotic for the triple `(n, n + j, n + h)` bounds
  `∑_{m ≤ x} ϑ(m) ϑ(m + j) ϑ(m + h)` by `K x` (`triple_sum_le`). Its singular series enters only as a
  constant.

If from some point on every pair of primes `(p, p + h)` had a prime `p + j` in between, then
beyond a threshold `M` each such pair would carry a factor `ϑ(p + j) ≥ log M`. The pair sum would
then be at most `O(1) + x · ∑_j K_j / log M`, which is less than `x / 2` once `M` is large. Hence
infinitely many pairs of consecutive primes differ by `h` (`polignac_of_HL`).
-/

@[expose] public section

open Finset Filter MeasureTheory

namespace BRH

lemma volume_Kplus_seg_le {k : ℕ} (Ψ : LinearPattern 1 k) {x : ℝ} (hx : 0 ≤ x) :
    (volume (Ψ.Kplus (seg x))).toReal ≤ x := by
  have hseg : volume (seg x) = ENNReal.ofReal x := by
    show volume {t : Fin 1 → ℝ | t 0 ∈ Set.Icc 0 x} = _
    rw [volume_seg_preimage _ measurableSet_Icc, Real.volume_Icc, sub_zero]
  calc (volume (Ψ.Kplus (seg x))).toReal ≤ (volume (seg x)).toReal :=
        ENNReal.toReal_mono (by rw [hseg]; exact ENNReal.ofReal_ne_top)
          (measure_mono fun t ht => ht.1)
    _ = x := by rw [hseg, ENNReal.toReal_ofReal hx]

/-- Hardy–Littlewood bounds the triple sums `∑_{m ≤ x} ϑ(m) ϑ(m + j) ϑ(m + h)` by `O(x)`. -/
lemma triple_sum_le (hHL : HardyLittlewoodConjecture) {j h : ℕ} (hj : 0 < j) (hjh : j < h) :
    ∃ X K : ℝ, 0 ≤ X ∧ 0 ≤ K ∧ ∀ x ≥ X, ∑ m ∈ range (⌊x⌋₊ + 1),
      vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) ≤ K * x := by
  set b : Fin 3 → ℤ := ![0, (j : ℤ), (h : ℤ)] with hb_def
  set a : Fin 3 → ℤ := fun _ => 1 with ha_def
  have hcross : ∀ i i', i ≠ i' → a i * b i' - a i' * b i ≠ 0 := by
    intro i i' hii'
    fin_cases i <;> fin_cases i' <;> simp_all [a, b] <;> omega
  obtain ⟨X₀, hX⟩ := hHL 1 3 (dicksonLP a b).a (h : ℝ) 1 one_pos
  refine ⟨max X₀ 1, |(dicksonLP a b).singularSeries| + 1,
    le_trans zero_le_one (le_max_right _ _), by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hjR : (j : ℝ) ≤ h := by exact_mod_cast hjh.le
  have hhR : (0 : ℝ) ≤ h := by positivity
  have hb : ∀ i, |(b i : ℝ)| ≤ (h : ℝ) * x := by
    intro i
    fin_cases i
    · simp [b]; positivity
    · simp [b]; nlinarith
    · simp [b]; nlinarith
  have hmain := hX x (le_trans (le_max_left _ _) hx) b hb
    (dicksonLP_nondegenerate (fun _ => one_pos) hcross) (seg x) (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk (dicksonLP a b).a b = dicksonLP a b := rfl
  rw [hmk, patternSum_dicksonLP hx0, norm_real_sub, pow_one] at hmain
  have hsum : ∑ m ∈ range (⌊x⌋₊ + 1),
      vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) =
      ∑ m ∈ range (⌊x⌋₊ + 1), ∏ i, vartheta (a i * m + b i) := by
    refine sum_congr rfl (fun m _ => ?_)
    simp [Fin.prod_univ_three, a, b]
  rw [hsum]
  have hvol := volume_Kplus_seg_le (dicksonLP a b) hx0
  have hvol0 : 0 ≤ (volume ((dicksonLP a b).Kplus (seg x))).toReal := ENNReal.toReal_nonneg
  have h1 := (abs_le.mp hmain).2
  have h2 : (dicksonLP a b).singularSeries * (volume ((dicksonLP a b).Kplus (seg x))).toReal ≤
      |(dicksonLP a b).singularSeries| * x :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hvol0)
      (mul_le_mul_of_nonneg_left hvol (abs_nonneg _))
  nlinarith

/-- Hardy–Littlewood gives `∑_{m ≤ x} ϑ(m) ϑ(m + h) ≥ x / 2` for large `x`, `h > 0` even. -/
lemma pair_sum_ge (hHL : HardyLittlewoodConjecture) {h : ℕ} (hh0 : 0 < h) (hhe : Even h) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ x ≥ X,
      x / 2 ≤ ∑ m ∈ range (⌊x⌋₊ + 1), vartheta (m : ℤ) * vartheta ((m : ℤ) + h) := by
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh0
  have hev : Even (h : ℤ) := by exact_mod_cast hhe
  obtain ⟨_, hS1⟩ := singularSeries_pairLP 1 h (Or.inl rfl) hev hhZ.ne'
  obtain ⟨X₀, hX⟩ := hHL 1 2 (pairLP 1 h).a (h : ℝ) (1 / 2) (by norm_num)
  refine ⟨max X₀ 1, le_trans zero_le_one (le_max_right _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hb : ∀ i, |((pairLP 1 h).b i : ℝ)| ≤ (h : ℝ) * x := by
    intro i; fin_cases i
    · simp [pairLP]; positivity
    · simp only [pairLP]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [show (0 : ℝ) ≤ h by positivity]
  have hmain := hX x (le_trans (le_max_left _ _) hx) (pairLP 1 h).b hb
    (pairLP_nondegenerate 1 h (Or.inl rfl) hhZ.ne') (seg x) (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk (pairLP 1 h).a (pairLP 1 h).b = pairLP 1 h := rfl
  rw [hmk, patternSum_pairLP hx0, volume_Kplus_hl hhZ hx0, norm_real_sub, pow_one] at hmain
  have hsum : ∑ m ∈ range (⌊x⌋₊ + 1), vartheta (m : ℤ) * vartheta ((m : ℤ) + h) =
      ∑ m ∈ range (⌊x⌋₊ + 1), vartheta (m : ℤ) * vartheta (1 * (m : ℤ) + h) := by
    simp
  rw [hsum]
  have := (abs_le.mp hmain).1
  nlinarith

/-- Finitely many bounds `T j x ≤ K_j x` (for `x ≥ X_j`) hold with common constants. -/
lemma uniform_bounds (s : Finset ℕ) (T : ℕ → ℝ → ℝ)
    (h : ∀ j ∈ s, ∃ X K : ℝ, 0 ≤ X ∧ 0 ≤ K ∧ ∀ x ≥ X, T j x ≤ K * x) :
    ∃ X K : ℝ, 0 ≤ X ∧ 0 ≤ K ∧ ∀ j ∈ s, ∀ x ≥ X, T j x ≤ K * x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert a s ha ih =>
    obtain ⟨Xa, Ka, hXa, hKa, ha'⟩ := h a (mem_insert_self a s)
    obtain ⟨Xs, Ks, hXs, hKs, hs'⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨max Xa Xs, max Ka Ks, le_max_of_le_left hXa, le_max_of_le_left hKa,
      fun j hj x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (le_max_of_le_left hXa) hx
    rcases mem_insert.mp hj with rfl | hj
    · calc T j x ≤ Ka * x := ha' x (le_trans (le_max_left _ _) hx)
        _ ≤ max Ka Ks * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · calc T j x ≤ Ks * x := hs' j hj x (le_trans (le_max_right _ _) hx)
        _ ≤ max Ka Ks * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

/-- **The Hardy–Littlewood conjecture implies de Polignac's conjecture**: every positive even
number is the difference of two consecutive primes infinitely often. -/
theorem polignac_of_HL (hHL : HardyLittlewoodConjecture) : PolignacConjecture := by
  intro h hh0 hhe N
  by_contra hcon
  push_neg at hcon
  set T : ℕ → ℝ → ℝ := fun j x => ∑ m ∈ range (⌊x⌋₊ + 1),
    vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) with hT
  obtain ⟨XT, KT, hXT, hKT, hTb⟩ := uniform_bounds (Ioo 0 h) T (fun j hj => by
    obtain ⟨hj0, hjh⟩ := mem_Ioo.mp hj
    exact triple_sum_le hHL hj0 hjh)
  obtain ⟨XP, hXP, hP⟩ := pair_sum_ge hHL hh0 hhe
  set K : ℝ := (h : ℝ) * KT + 1 with hK
  have hKpos : 0 < K := by positivity
  set M : ℕ := max N ⌈Real.exp (4 * K)⌉₊ with hM
  have hlogM : ∀ q : ℕ, M < q → 4 * K ≤ Real.log q := by
    intro q hq
    have h1 : Real.exp (4 * K) ≤ q := by
      have e1 := Nat.le_ceil (Real.exp (4 * K))
      have e2 : (⌈Real.exp (4 * K)⌉₊ : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
      have e3 : (M : ℝ) < q := by exact_mod_cast hq
      linarith
    calc 4 * K = Real.log (Real.exp (4 * K)) := (Real.log_exp _).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos _) h1
  -- beyond `M`, every pair `(m, m + h)` of primes has a prime `m + j` in between
  have hpt : ∀ m : ℕ, M < m → vartheta (m : ℤ) * vartheta ((m : ℤ) + h) ≤
      (1 / (4 * K)) * ∑ j ∈ Ioo 0 h,
        vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) := by
    intro m hm
    have hnn : ∀ j ∈ Ioo 0 h,
        0 ≤ vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) :=
      fun j _ => mul_nonneg (mul_nonneg (vartheta_nonneg _) (vartheta_nonneg _)) (vartheta_nonneg _)
    by_cases h0 : vartheta (m : ℤ) * vartheta ((m : ℤ) + h) = 0
    · rw [h0]; exact mul_nonneg (by positivity) (sum_nonneg hnn)
    have hm1 : 0 < vartheta (m : ℤ) :=
      lt_of_le_of_ne (vartheta_nonneg _) (fun e => h0 (by rw [← e, zero_mul]))
    have hm2 : 0 < vartheta ((m : ℤ) + h) :=
      lt_of_le_of_ne (vartheta_nonneg _) (fun e => h0 (by rw [← e, mul_zero]))
    have hpm : m.Prime := by simpa using (vartheta_pos hm1).2
    have hph : (m + h).Prime := by
      have hp2 := (vartheta_pos hm2).2
      have e : ((m : ℤ) + (h : ℤ)).natAbs = m + h := by omega
      rwa [e] at hp2
    obtain ⟨q, hq1, hq2, hq⟩ := hcon m (lt_of_le_of_lt (le_max_left _ _) hm) hpm hph
    have hj₀mem : q - m ∈ Ioo 0 h := mem_Ioo.mpr ⟨by omega, by omega⟩
    have hqj : (m : ℤ) + ((q - m : ℕ) : ℤ) = (q : ℤ) := by omega
    have hϑq : vartheta ((m : ℤ) + ((q - m : ℕ) : ℤ)) = Real.log q := by
      rw [hqj]
      unfold vartheta
      rw [if_pos ⟨by exact_mod_cast hq.pos, by simpa using hq⟩]
      simp
    have hbig : 4 * K ≤ vartheta ((m : ℤ) + ((q - m : ℕ) : ℤ)) := by
      rw [hϑq]; exact hlogM q (by omega)
    have hsingle := single_le_sum hnn hj₀mem
    have hprod : vartheta (m : ℤ) * vartheta ((m : ℤ) + h) * (4 * K) ≤
        vartheta (m : ℤ) * vartheta ((m : ℤ) + ((q - m : ℕ) : ℤ)) * vartheta ((m : ℤ) + h) := by
      nlinarith [mul_le_mul_of_nonneg_left hbig (le_of_lt (mul_pos hm1 hm2))]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  -- the contradiction at a large `x`
  set C₀ : ℝ := ∑ m ∈ range (M + 1), vartheta (m : ℤ) * vartheta ((m : ℤ) + h) with hC₀
  set x : ℝ := max (max XT XP) (max ((M : ℝ) + 1) (4 * |C₀| + 1)) with hx_def
  have hxT : XT ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxP : XP ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxM : (M : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxC : 4 * |C₀| + 1 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0 : 0 ≤ x := le_trans hXT hxT
  have hlow := hP x hxP
  have hMx : M + 1 ≤ ⌊x⌋₊ + 1 := by
    have e : (M : ℝ) ≤ x := by linarith
    have := Nat.le_floor e
    omega
  have hsplit := (sum_range_add_sum_Ico
    (fun m : ℕ => vartheta (m : ℤ) * vartheta ((m : ℤ) + h)) hMx).symm
  have hupper : ∑ m ∈ Ico (M + 1) (⌊x⌋₊ + 1), vartheta (m : ℤ) * vartheta ((m : ℤ) + h) ≤
      (1 / (4 * K)) * ∑ j ∈ Ioo 0 h, T j x := by
    calc ∑ m ∈ Ico (M + 1) (⌊x⌋₊ + 1), vartheta (m : ℤ) * vartheta ((m : ℤ) + h)
        ≤ ∑ m ∈ Ico (M + 1) (⌊x⌋₊ + 1), (1 / (4 * K)) * ∑ j ∈ Ioo 0 h,
            vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) :=
          sum_le_sum (fun m hm => hpt m (by simp at hm; omega))
      _ = (1 / (4 * K)) * ∑ j ∈ Ioo 0 h, ∑ m ∈ Ico (M + 1) (⌊x⌋₊ + 1),
            vartheta (m : ℤ) * vartheta ((m : ℤ) + j) * vartheta ((m : ℤ) + h) := by
          rw [← mul_sum, sum_comm]
      _ ≤ (1 / (4 * K)) * ∑ j ∈ Ioo 0 h, T j x := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
          refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ =>
            mul_nonneg (mul_nonneg (vartheta_nonneg _) (vartheta_nonneg _)) (vartheta_nonneg _))
          simp only [mem_Ico, mem_range] at hm ⊢
          omega
  have hsumT : ∑ j ∈ Ioo 0 h, T j x ≤ K * x := by
    have hcard : ((Ioo 0 h).card : ℝ) ≤ h := by
      have : (Ioo 0 h).card ≤ h := by simp
      exact_mod_cast this
    calc ∑ j ∈ Ioo 0 h, T j x ≤ ∑ _j ∈ Ioo 0 h, KT * x :=
          sum_le_sum fun j hj => hTb j hj x hxT
      _ = (Ioo 0 h).card * (KT * x) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ h * (KT * x) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hKT hx0)
      _ ≤ K * x := by rw [hK]; nlinarith
  have hfinal : (1 / (4 * K)) * ∑ j ∈ Ioo 0 h, T j x ≤ x / 4 := by
    calc (1 / (4 * K)) * ∑ j ∈ Ioo 0 h, T j x ≤ (1 / (4 * K)) * (K * x) :=
          mul_le_mul_of_nonneg_left hsumT (by positivity)
      _ = x / 4 := by field_simp
  have hC : C₀ ≤ |C₀| := le_abs_self C₀
  linarith

end BRH
