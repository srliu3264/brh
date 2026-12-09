module

public import Mathlib

/-!
# Mellin continuation of Dirichlet series with small partial sums

If the partial sums of `f : ℕ → ℂ` are `O(n^r)` with `0 ≤ r`, then
`s ∫_1^∞ (∑_{k ≤ t} f k) t^{-(s+1)} dt` is holomorphic on `Re s > r`, and it equals the
`L`-series of `f` where the latter converges (`LSeries_eq_mcont`).

`ne_zero_of_deriv_eq_mul` is the zero-detection argument used for `ζ` and for Dirichlet
`L`-functions: if `L' = L F` near a point where `L ≠ 0`, with `L` and `F` holomorphic on a connected
open set `U`, then `L` has no zeros in `U` (at a zero, the order of `L'` would be both one less
than and at least the order of `L`).
-/

@[expose] public section

open Complex Filter Asymptotics MeasureTheory
open scoped Topology

namespace BRH

noncomputable section

/-- Partial sums `∑_{1 ≤ k ≤ t} f k`. -/
def psum (f : ℕ → ℂ) (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k

/-- The Mellin continuation `s ∫_1^∞ (∑_{k ≤ t} f k) t^{-(s+1)} dt`. -/
def mcont (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), psum f t * (t : ℂ) ^ (-(s + 1))

/-- The partial sums, cut off below `1`. -/
def mgfun (f : ℕ → ℂ) : ℝ → ℂ := Set.indicator (Set.Ioi 1) (psum f)

variable (f : ℕ → ℂ) {r : ℝ}

lemma psum_isBigO (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ r) :
    psum f =O[atTop] fun t : ℝ => t ^ r :=
  (hO.comp_tendsto tendsto_nat_floor_atTop).trans
    (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))

lemma psum_measurable : Measurable (psum f) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k)).comp Nat.measurable_floor

lemma norm_psum_le {t : ℝ} {N : ℕ} (ht : ⌊t⌋₊ ≤ N) :
    ‖psum f t‖ ≤ ∑ k ∈ Finset.Icc 1 N, ‖f k‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl ht) (fun _ _ _ => norm_nonneg _))

lemma mgfun_locallyIntegrable : LocallyIntegrable (mgfun f) := by
  intro x
  refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 1 (⌊|x|⌋₊ + 1), ‖f k‖)
    measure_Ioo_lt_top.ne ?_ ?_
  · exact (((psum_measurable f).indicator measurableSet_Ioi).aestronglyMeasurable)
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun t ht => ?_))
    unfold mgfun
    by_cases h1 : t ∈ Set.Ioi 1
    · rw [Set.indicator_of_mem h1]
      apply norm_psum_le
      have : t ≤ |x| + 1 := by linarith [ht.2, le_abs_self x]
      calc ⌊t⌋₊ ≤ ⌊|x| + 1⌋₊ := Nat.floor_le_floor this
        _ = ⌊|x|⌋₊ + 1 := by rw [Nat.floor_add_one (abs_nonneg x)]
    · rw [Set.indicator_of_notMem h1, norm_zero]
      exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma integral_eq_mellin (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), psum f t * (t : ℂ) ^ (-(s + 1)) = mellin (mgfun f) (-s) := by
  unfold mellin mgfun
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  have : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • Set.indicator (Set.Ioi 1) (psum f) t) =
      Set.indicator (Set.Ioi 1) (fun t => psum f t * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  rw [this, setIntegral_indicator measurableSet_Ioi, hsub]

/-- The continuation is holomorphic on `Re s > r`. -/
lemma differentiableAt_mcont (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ r)
    {s : ℂ} (hs : r < s.re) : DifferentiableAt ℂ (mcont f) s := by
  have hG : mgfun f =O[atTop] fun t : ℝ => t ^ (-(-r)) := by
    rw [neg_neg]
    refine EventuallyEq.trans_isBigO ?_ (psum_isBigO f hr hO)
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact Set.indicator_of_mem ht _
  have h0 : mgfun f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-s.re - 1)) := by
    refine EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact Set.indicator_of_notMem (fun h => by linarith [ht.2, Set.mem_Ioi.mp h]) _
  have hm : DifferentiableAt ℂ (mellin (mgfun f)) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow ((mgfun_locallyIntegrable f).locallyIntegrableOn _) hG
      (by simp; linarith) h0 (by simp)
  have hF : mcont f = fun s => s * mellin (mgfun f) (-s) :=
    funext (fun s => by rw [mcont, integral_eq_mellin])
  rw [hF]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma mcont_analyticOn (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ r) :
    AnalyticOnNhd ℂ (mcont f) {s : ℂ | r < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_mcont f hr hO hs).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

/-- Where the `L`-series converges, it equals the continuation. -/
lemma LSeries_eq_mcont (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ r)
    {s : ℂ} (hs : r < s.re) (hS : LSeriesSummable f s) : LSeries f s = mcont f s :=
  LSeries_eq_mul_integral f hr hs hS hO

end

/-- **Zeros and logarithmic derivatives.** Let `L, F` be holomorphic on a connected open set `U`,
with `L' = L F` near a point `z₀ ∈ U` where `L(z₀) ≠ 0`. Then `L` has no zeros in `U`. -/
theorem ne_zero_of_deriv_eq_mul {L F : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hL0 : L z₀ ≠ 0)
    (hL : AnalyticOnNhd ℂ L U) (hF : AnalyticOnNhd ℂ F U)
    (hd : deriv L =ᶠ[𝓝 z₀] fun s => L s * F s) {ρ : ℂ} (hρ : ρ ∈ U) : L ρ ≠ 0 := by
  have heqOn : Set.EqOn (deriv L) (fun s => L s * F s) U :=
    hL.deriv.eqOn_of_preconnected_of_eventuallyEq (hL.mul hF) hUc hz₀ hd
  intro hz
  have han : AnalyticAt ℂ L ρ := hL ρ hρ
  have hnz : ¬ (L =ᶠ[𝓝 ρ] 0) := fun hloc =>
    hL0 (hL.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hρ hloc hz₀)
  have htop : analyticOrderAt L ρ ≠ ⊤ := by rwa [Ne, analyticOrderAt_eq_top]
  have hd' : analyticOrderAt (deriv L) ρ + 1 = analyticOrderAt L ρ := by
    have := han.analyticOrderAt_deriv_add_one
    simpa [hz] using this
  have heq : deriv L =ᶠ[𝓝 ρ] fun s => L s * F s :=
    Filter.eventually_of_mem (hUo.mem_nhds hρ) (fun s hs => heqOn hs)
  have hmul : analyticOrderAt (deriv L) ρ = analyticOrderAt L ρ + analyticOrderAt F ρ := by
    rw [analyticOrderAt_congr heq]
    exact analyticOrderAt_mul han (hF ρ hρ)
  rw [hmul] at hd'
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at hd'
  by_cases hm : analyticOrderAt F ρ = ⊤
  · rw [hm] at hd'; simp at hd'
  · obtain ⟨m, hm'⟩ := ENat.ne_top_iff_exists.mp hm
    rw [← hm'] at hd'
    norm_cast at hd'
    omega

end BRH
