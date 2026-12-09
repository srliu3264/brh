module

public import Mathlib

/-!
# The bookkeeping behind Conjecture 4.3

Conjecture 4.3 of the paper (cohomological AHH over `𝔽_q[T]`) has two parts: (i) the Frobenius
eigenvalues of high weight contribute the main term `M` up to an error `K‖Φ‖∞ q^{(1-c/2)n}`, and
(ii) a weighted Betti bound for the remaining eigenvalues. The claimed consequence is AHH over `𝔽_q[T]` for
`q > C^{2/c}`. This file checks the elementary part of that deduction, with the cohomological
inputs as hypotheses: by the Lefschetz trace formula a decorated pattern sum is
`∑ᵢ mᵢ αᵢ`, a sum over Frobenius eigenvalues `αᵢ` with complex multiplicities `mᵢ` (integers times
the coefficients of `Φ`); Deligne's
theorem bounds `‖αᵢ‖` by `q^{wᵢ/2}`.

An earlier version of the paper bounded the low-weight part by an unweighted Betti bound and
forgot the multiplicities `‖mᵢ‖`; stated as below, with the weighted bound `∑ ‖mᵢ‖ ≤ B`, the
deduction is correct.
-/

@[expose] public section

open Finset Filter Topology

namespace BRH

/-- **Lefschetz bookkeeping.** If the high-weight eigenvalues give `M` up to `ε`, and the
low-weight eigenvalues have absolute values at most `Q` and total multiplicity (sum of `‖mᵢ‖`) at most
`B`, then
the whole trace is within `ε + B * Q` of `M`. -/
theorem lefschetz_error_bound {ι : Type*} [DecidableEq ι] (s H : Finset ι) (hH : H ⊆ s) (m : ι → ℂ) (α : ι → ℂ)
    (M : ℂ) (ε B Q : ℝ)
    (hhigh : ‖(∑ i ∈ H, m i * α i) - M‖ ≤ ε)
    (hlow : ∀ i ∈ s \ H, ‖α i‖ ≤ Q) (hQ : 0 ≤ Q)
    (hmult : ∑ i ∈ s \ H, ‖m i‖ ≤ B) :
    ‖(∑ i ∈ s, m i * α i) - M‖ ≤ ε + B * Q := by
  have hsplit : ∑ i ∈ s, m i * α i =
      ∑ i ∈ H, m i * α i + ∑ i ∈ s \ H, m i * α i := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hH]
  have hlowsum : ‖∑ i ∈ s \ H, m i * α i‖ ≤ B * Q := by
    calc ‖∑ i ∈ s \ H, m i * α i‖ ≤ ∑ i ∈ s \ H, ‖m i * α i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s \ H, ‖m i‖ * Q := by
          refine sum_le_sum (fun i hi => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hlow i hi) (norm_nonneg _)
      _ = (∑ i ∈ s \ H, ‖m i‖) * Q := by rw [sum_mul]
      _ ≤ B * Q := mul_le_mul_of_nonneg_right hmult hQ
  rw [hsplit, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hhigh hlowsum)

/-- **The error bound of Conjecture 4.3.** With `M = q^n · μ` (`μ ≠ 0` the main-term density),
an error at most `K q^{-cn/2} q^n` on the high weights (`K` includes `‖Φ‖∞`), eigenvalues of
absolute value at most `q^{(2-c)n/2}` and total multiplicity at most `C^n Φ` on the low weights,
the normalized error is at most `(K/‖μ‖) q^{-cn/2} + Φ (C q^{-c/2})^n / ‖μ‖`; it tends to `0` as
`n → ∞` when `q > C^{2/c}` (`cohomological_AHH_threshold`). -/
theorem cohomological_AHH_error {ι : Type*} [DecidableEq ι] (s H : Finset ι) (hH : H ⊆ s) (m : ι → ℂ) (α : ι → ℂ)
    (q c C K Φ : ℝ) (n : ℕ) (μ : ℂ) (hq : 1 < q) (hμ : μ ≠ 0)
    (hhigh : ‖(∑ i ∈ H, m i * α i) - (q : ℂ) ^ n * μ‖ ≤ K * q ^ (-(c * n / 2)) * q ^ n)
    (hlow : ∀ i ∈ s \ H, ‖α i‖ ≤ q ^ ((2 - c) * n / 2))
    (hmult : ∑ i ∈ s \ H, ‖m i‖ ≤ C ^ n * Φ) :
    ‖(∑ i ∈ s, m i * α i) / ((q : ℂ) ^ n * μ) - 1‖ ≤
      K / ‖μ‖ * q ^ (-(c * n / 2)) + C ^ n * Φ * q ^ (-(c * n / 2)) / ‖μ‖ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  have hden : (q : ℂ) ^ n * μ ≠ 0 := mul_ne_zero hqn hμ
  have hnorm : ‖(q : ℂ) ^ n * μ‖ = q ^ (n : ℝ) * ‖μ‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, Real.rpow_natCast]
  have hb := lefschetz_error_bound s H hH m α ((q : ℂ) ^ n * μ) _ _ _ hhigh hlow
    (Real.rpow_nonneg hq0.le _) hmult
  have key : (∑ i ∈ s, m i * α i) / ((q : ℂ) ^ n * μ) - 1 =
      ((∑ i ∈ s, m i * α i) - (q : ℂ) ^ n * μ) / ((q : ℂ) ^ n * μ) := by
    field_simp
  rw [key, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden)]
  have hsplit : q ^ ((2 - c) * n / 2) = q ^ (-(c * n / 2)) * q ^ (n : ℝ) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hμpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  calc ‖(∑ i ∈ s, m i * α i) - (q : ℂ) ^ n * μ‖
      ≤ K * q ^ (-(c * n / 2)) * q ^ n + C ^ n * Φ * q ^ ((2 - c) * n / 2) := hb
    _ = (K / ‖μ‖ * q ^ (-(c * n / 2)) + C ^ n * Φ * q ^ (-(c * n / 2)) / ‖μ‖) * ‖(q : ℂ) ^ n * μ‖ := by
        rw [hnorm, hsplit, Real.rpow_natCast]; field_simp

/-- **The threshold `q > C^{2/c}`.** The error bound of `cohomological_AHH_error` tends to `0`. -/
theorem cohomological_AHH_threshold (q c C K Φ : ℝ) (μ : ℂ) (hq : 1 < q) (hc : 0 < c)
    (hC : 0 ≤ C) (hqC : C ^ (2 / c) < q) :
    Tendsto (fun n : ℕ => K * q ^ (-(c * n / 2)) + C ^ n * Φ * q ^ (-(c * n / 2)) / ‖μ‖)
      atTop (𝓝 0) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  set r : ℝ := q ^ (-(c / 2)) with hr
  have h1 : ∀ n : ℕ, q ^ (-(c * n / 2)) = r ^ n := by
    intro n; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hCq : C < q ^ (c / 2) := by
    have hCe : (C ^ (2 / c)) ^ (c / 2) = C := by
      rw [← Real.rpow_mul hC]; field_simp; exact Real.rpow_one C
    rw [← hCe]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hC _) hqC (by linarith)
  have hs1 : C * r < 1 := by
    have hpos : 0 < q ^ (c / 2) := Real.rpow_pos_of_pos hq0 _
    rw [hr, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one hpos]
    exact hCq
  have hs0 : 0 ≤ C * r := mul_nonneg hC hr0
  have hfun : (fun n : ℕ => K * q ^ (-(c * n / 2)) + C ^ n * Φ * q ^ (-(c * n / 2)) / ‖μ‖) =
      fun n : ℕ => K * r ^ n + (Φ / ‖μ‖) * (C * r) ^ n := by
    funext n; rw [h1 n, mul_pow]; ring
  rw [hfun]
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul (Φ / ‖μ‖))
  simpa using this

/-- **Conjecture 4.3 implies AHH over `𝔽_q[T]` for `q > C^{2/c}`** (bookkeeping only). For each
`n`, the decorated pattern sum is a Lefschetz trace `∑ᵢ mᵢ αᵢ` over Frobenius eigenvalues.
Assume part (i) (high weights give `qⁿ μ` up to `K q^{(1-c/2)n}`), Deligne's bound on the low
weights, and part (ii) (their total multiplicity is at most `Cⁿ Φ`, a consequence of the weighted
Betti bound). Then the normalized sums tend to `1`. -/
theorem cohomological_AHH_implies_AHH {ι : ℕ → Type*} [∀ n, DecidableEq (ι n)]
    (s H : ∀ n, Finset (ι n)) (hH : ∀ n, H n ⊆ s n) (m : ∀ n, ι n → ℂ) (α : ∀ n, ι n → ℂ)
    (q c C K Φ : ℝ) (μ : ℂ) (hq : 1 < q) (hc : 0 < c) (hC : 0 ≤ C) (hqC : C ^ (2 / c) < q)
    (hμ : μ ≠ 0)
    (hhigh : ∀ n : ℕ, ‖(∑ i ∈ H n, m n i * α n i) - (q : ℂ) ^ n * μ‖ ≤
      K * q ^ (-(c * n / 2)) * q ^ n)
    (hlow : ∀ n : ℕ, ∀ i ∈ s n \ H n, ‖α n i‖ ≤ q ^ ((2 - c) * n / 2))
    (hmult : ∀ n : ℕ, ∑ i ∈ s n \ H n, ‖m n i‖ ≤ C ^ n * Φ) :
    Tendsto (fun n : ℕ => (∑ i ∈ s n, m n i * α n i) / ((q : ℂ) ^ n * μ)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => cohomological_AHH_error (s n) (H n) (hH n) (m n) (α n) q c C K Φ n μ hq hμ
      (hhigh n) (hlow n) (hmult n))
    (cohomological_AHH_threshold q c C (K / ‖μ‖) Φ μ hq hc hC hqC)

end BRH
