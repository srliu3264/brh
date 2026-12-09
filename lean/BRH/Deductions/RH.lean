module

public import BRH.Deductions.Additive
public import BRH.Deductions.Mellin

/-!
# The Riemann Hypothesis from the square-root form of BRH

Analytic part: if `θ(x) - x = O(x^{1/2+ε})` for every `ε > 0`, then RH (Proposition 3.1 of the
paper: the one-point case of the prime side with square-root error is GRH). The bound on the
partial sums of `Λ(n) - 1` continues `-ζ'/ζ - ζ` analytically to `Re s > 1/2` through a Mellin
transform (`BRH.Deductions.Mellin`); on a slit half-plane, `ne_zero_of_deriv_eq_mul` excludes zeros
there; the functional equation excludes non-trivial zeros with `Re s < 1/2`.
-/

@[expose] public section

open Complex Filter Asymptotics MeasureTheory
open scoped Topology

namespace BRH

noncomputable section

/-- `Λ(n) - 1`. -/
def lam1 : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) - 1

lemma lam1_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable lam1 s :=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)

lemma LSeries_lam1 {s : ℂ} (hs : 1 < s.re) :
    LSeries lam1 s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have h1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have : lam1 = (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) - 1 := rfl
  rw [this, LSeries_sub h1 h2, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_one_eq_riemannZeta hs]

/-! ### The zero-free region `Re s > r` -/

/-- The slit half-plane `{Re s > σ} ∖ [1, ∞)`, as a union of three convex pieces. -/
def Ureg (σ : ℝ) : Set ℂ :=
  ({s | σ < s.re ∧ 0 < s.im} ∪ {s | σ < s.re ∧ s.re < 1}) ∪ {s | σ < s.re ∧ s.im < 0}

lemma Ureg_open (σ : ℝ) : IsOpen (Ureg σ) := by
  unfold Ureg
  simp only [Set.setOf_and]
  refine (((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const continuous_im)).union
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const))).union
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const))

lemma Ureg_preconnected {σ : ℝ} (hσ : σ < 1) : IsPreconnected (Ureg σ) := by
  have cA : Convex ℝ {s : ℂ | σ < s.re ∧ 0 < s.im} := by
    rw [Set.setOf_and]; exact (convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)
  have cC : Convex ℝ {s : ℂ | σ < s.re ∧ s.re < 1} := by
    rw [Set.setOf_and]; exact (convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 1)
  have cB : Convex ℝ {s : ℂ | σ < s.re ∧ s.im < 0} := by
    rw [Set.setOf_and]; exact (convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)
  have hAC := cA.isPreconnected.union (⟨(σ + 1) / 2, 1⟩ : ℂ)
    (show σ < (σ + 1) / 2 ∧ (0 : ℝ) < 1 by constructor <;> linarith)
    (show σ < (σ + 1) / 2 ∧ (σ + 1) / 2 < 1 by constructor <;> linarith) cC.isPreconnected
  exact hAC.union (⟨(σ + 1) / 2, -1⟩ : ℂ)
    (Or.inr (show σ < (σ + 1) / 2 ∧ (σ + 1) / 2 < 1 by constructor <;> linarith))
    (show σ < (σ + 1) / 2 ∧ (-1 : ℝ) < 0 by constructor <;> linarith) cB.isPreconnected

lemma Ureg_subset_compl (σ : ℝ) : Ureg σ ⊆ {1}ᶜ := by
  rintro s ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) rfl <;> simp at h

lemma Ureg_subset_re (σ : ℝ) : Ureg σ ⊆ {s : ℂ | σ < s.re} := by
  rintro s ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

lemma base_mem_Ureg {σ : ℝ} (hσ : σ < 1) : (⟨2, 1⟩ : ℂ) ∈ Ureg σ :=
  Or.inl (Or.inl (show σ < 2 ∧ (0 : ℝ) < 1 by constructor <;> linarith))

lemma zeta_analyticOn : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
  differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton

variable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
  (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, lam1 k) =O[atTop] fun n => (n : ℝ) ^ r)
include hr hr1 hO

/-- `ζ' = ζ · (-(F + ζ))` on `Re s > 1`, where `F` is the continuation of `∑ (Λ(n) - 1) n^{-s}`. -/
lemma deriv_zeta_eventually :
    deriv riemannZeta =ᶠ[𝓝 (⟨2, 1⟩ : ℂ)] fun s => riemannZeta s * -(mcont lam1 s + riemannZeta s) := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (⟨2, 1⟩ : ℂ).re by norm_num)] with s hs
  have hs' : (1 : ℝ) < s.re := hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs'.le
  have h1 := LSeries_lam1 hs'
  rw [LSeries_eq_mcont lam1 hr hO (by linarith) (lam1_summable hs')] at h1
  rw [h1]
  field_simp
  ring

/-- **No zeros of `ζ` with `Re s > r`.** -/
lemma zeta_ne_zero_of_lt_re {ρ : ℂ} (hρ : r < ρ.re) : riemannZeta ρ ≠ 0 := by
  by_cases hρ1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re hρ1
  push_neg at hρ1
  have hU1 := Ureg_subset_compl r
  exact ne_zero_of_deriv_eq_mul (Ureg_open r) (Ureg_preconnected hr1) (base_mem_Ureg hr1)
    (riemannZeta_ne_zero_of_one_le_re (show (1 : ℝ) ≤ (⟨2, 1⟩ : ℂ).re by norm_num))
    (zeta_analyticOn.mono hU1)
    ((((mcont_analyticOn lam1 hr hO).mono (Ureg_subset_re r)).add (zeta_analyticOn.mono hU1)).neg)
    (deriv_zeta_eventually hr hr1 hO) (Or.inl (Or.inr ⟨hρ, hρ1⟩))

end

/-! ### From the zero-free half-plane to RH, and from `θ` to `ψ` -/

/-- **No zeros with `Re s > 1/2` implies the Riemann Hypothesis**, via the functional equation. -/
theorem RH_of_noZeros (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      rintro rfl; rw [riemannZeta_zero] at hs; norm_num at hs
    set w := 1 - s with hw
    have hwre : 1 / 2 < w.re := by simp [hw]; linarith
    have hw1 : w ≠ 1 := fun h1 => hs0 (by linear_combination -h1)
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg re hn
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hfe := riemannZeta_one_sub hwn hw1
    have h1w : 1 - w = s := by rw [hw]; ring
    rw [h1w, hs] at hfe
    have hζw := h w hwre
    have hΓ := Complex.Gamma_ne_zero_of_re_pos (show 0 < w.re by linarith)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      apply (cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h0; have := congrArg re h0; simp at this; linarith)).mpr
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
      have := hfe.symm
      simp only [mul_eq_zero, two_ne_zero, hpow, hΓ, hζw, false_or, or_false] at this
      exact this
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hwk : w = 2 * k + 1 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      exact mul_left_cancel₀ hpi this
    have hre : w.re = 2 * k + 1 := by rw [hwk]; simp
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) < 2 * k + 1 := by linarith
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast (show (-1 : ℤ) < k by exact_mod_cast this)
    have hk1 : k ≠ 0 := by
      rintro rfl; apply hw1; rw [hwk]; simp
    apply htriv
    refine ⟨(k - 1).toNat, ?_⟩
    have hkk : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hs' : s = 1 - w := by rw [hw]; ring
    rw [hs', hwk]
    have : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hkk
    rw [this]; ring
  · exact h s hgt hs

lemma sum_lam1_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, lam1 k = ((Chebyshev.psi n - n : ℝ) : ℂ) := by
  have hψ : Chebyshev.psi n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le 1) le_rfl) ?_).symm
    intro k hk hk'
    have : k = 0 := by simp at hk hk'; omega
    rw [this, ArithmeticFunction.map_zero]
  unfold lam1
  rw [Finset.sum_sub_distrib, hψ]
  simp

lemma psi_sub_isBigO {r : ℝ} (hr : 1 / 2 < r)
    (hθ : (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ r) :
    (fun x => Chebyshev.psi x - x) =O[atTop] fun x => x ^ r := by
  have hs : (fun x => √x * Real.log x) =O[atTop] fun x => x ^ r := by
    have hl : Real.log =o[atTop] fun x => x ^ (r - 1 / 2) := isLittleO_log_rpow_atTop (by linarith)
    have hsq : (fun x : ℝ => √x) =O[atTop] fun x => x ^ (1 / 2 : ℝ) :=
      (EventuallyEq.isBigO (Eventually.of_forall (fun x => Real.sqrt_eq_rpow x)))
    refine (hsq.mul hl.isBigO).trans (EventuallyEq.isBigO ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]; ring_nf
  have hb : (fun x => Chebyshev.psi x - Chebyshev.theta x) =O[atTop] fun x => √x * Real.log x := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
    have h2 : 0 ≤ √x * Real.log x := mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2]
    linarith
  exact ((hb.trans hs).add hθ).congr_left (fun x => by ring)

lemma sum_lam1_isBigO {r : ℝ} (hr : 1 / 2 < r)
    (hθ : (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ r) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, lam1 k) =O[atTop] fun n => (n : ℝ) ^ r := by
  have h := (psi_sub_isBigO hr hθ).comp_tendsto tendsto_natCast_atTop_atTop
  refine IsBigO.of_norm_left ?_
  simp only [sum_lam1_eq, Complex.norm_real]
  exact h.norm_left

/-- **The analytic core: `θ(x) = x + O(x^{1/2+ε})` for every `ε > 0` implies RH.** -/
theorem RH_of_theta_bound
    (hθ : ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  apply RH_of_noZeros
  intro s hs
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  push_neg at hs1
  have hε : 0 < (s.re - 1 / 2) / 2 := by linarith
  exact zeta_ne_zero_of_lt_re (r := 1 / 2 + (s.re - 1 / 2) / 2) (by linarith) (by linarith)
    (sum_lam1_isBigO (by linarith) (hθ _ hε)) (by linarith)

end BRH
