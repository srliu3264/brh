module

public import BRH.Deductions.Cyclotomic

/-!
# The Generalized Riemann Hypothesis for Dirichlet `L`-functions

From square-root bounds `θ(x, χ) = O(x^{1/2+ε})` for the non-trivial characters (supplied by the
square-root form of BRH for the cyclotomic data, `thetaChi_isBigO_of_AHHStrong`) and RH (supplied
by the trivial datum):

1. the partial sums of `χ(n) Λ(n)` are `O(n^r)` for every `r > 1/2` (prime powers contribute
   `ψ(x) - θ(x) = O(√x log x)`);
2. the Mellin continuation of `-L'/L(s, χ)` is holomorphic on `Re s > 1/2`; since `L(s, χ)` is
   entire for `χ ≠ 1`, `ne_zero_of_deriv_eq_mul` on the half-plane excludes zeros there;
3. a zero of an imprimitive `L(s, χ)` with `Re s > 0` is a zero of the primitive `L(s, χ*)`, since
   the extra Euler factors `1 - χ*(p) p^{-s}` do not vanish;
4. for primitive `χ*`, the functional equation sends a zero with `Re s < 1/2` to a zero of
   `L(1 - s, χ̄*)` with `Re (1 - s) > 1/2`, which step 2 excludes;
5. for the trivial character, `L(s, 1) = ζ(s) ∏_{p ∣ N} (1 - p^{-s})` and RH apply.
-/

@[expose] public section

open Complex Filter Asymptotics Finset
open scoped Topology

namespace BRH

noncomputable section

lemma sqrt_mul_log_isBigO_rpow {r : ℝ} (hr : 1 / 2 < r) :
    (fun x : ℝ => √x * Real.log x) =O[atTop] fun x => x ^ r := by
  have hl : Real.log =o[atTop] fun x => x ^ (r - 1 / 2) := isLittleO_log_rpow_atTop (by linarith)
  have hsq : (fun x : ℝ => √x) =O[atTop] fun x => x ^ (1 / 2 : ℝ) :=
    (EventuallyEq.isBigO (Eventually.of_forall (fun x => Real.sqrt_eq_rpow x)))
  refine (hsq.mul hl.isBigO).trans (EventuallyEq.isBigO ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx]
  ring_nf

variable {N : ℕ}

/-- The twisted von Mangoldt function `χ(n) Λ(n)`. -/
def chiLam (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma norm_partial_sub_thetaChi (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, chiLam χ k - thetaChi χ n‖ ≤ Chebyshev.psi n - Chebyshev.theta n := by
  have hfilt : (range (⌊(n : ℝ)⌋₊ + 1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc, Nat.floor_natCast]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
  have htheta : thetaChi χ n = ∑ k ∈ (Icc 1 n).filter Nat.Prime, chiLam χ k := by
    unfold thetaChi chiLam
    rw [hfilt]
    refine sum_congr rfl (fun p hp => ?_)
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [htheta, ← sum_filter_add_sum_filter_not (Icc 1 n) Nat.Prime, add_sub_cancel_left]
  have hpsi : Chebyshev.psi n - Chebyshev.theta n =
      ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    congr 1
  rw [hpsi]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => ?_))
  unfold chiLam
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (DirichletCharacter.norm_le_one χ _)

/-- Square-root bounds for `θ(x, χ)` give the same bounds for the partial sums of `χ(n) Λ(n)`. -/
lemma partial_chiLam_isBigO (χ : DirichletCharacter ℂ N) {r : ℝ} (hr : 1 / 2 < r)
    (hθ : (fun x : ℝ => thetaChi χ x) =O[atTop] fun x => x ^ r) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, chiLam χ k) =O[atTop] fun n => (n : ℝ) ^ r := by
  have h1 : (fun n : ℕ => ∑ k ∈ Icc 1 n, chiLam χ k - thetaChi χ n) =O[atTop]
      fun n => (n : ℝ) ^ r := by
    have hb : (fun n : ℕ => ∑ k ∈ Icc 1 n, chiLam χ k - thetaChi χ n) =O[atTop]
        fun n : ℕ => √(n : ℝ) * Real.log n := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have := (norm_partial_sub_thetaChi χ n).trans (Chebyshev.psi_sub_theta_le hn')
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn'))]
      linarith
    exact hb.trans ((sqrt_mul_log_isBigO_rpow hr).comp_tendsto tendsto_natCast_atTop_atTop)
  have h2 := hθ.comp_tendsto tendsto_natCast_atTop_atTop
  exact (h1.add h2).congr_left (fun n => sub_add_cancel _ _)

/-- **Zero-free half-plane.** If `χ ≠ 1` and the partial sums of `χ(n) Λ(n)` are `O(n^r)` with
`0 ≤ r < 1`, then `L(s, χ) ≠ 0` for `Re s > r`. -/
theorem LFunction_ne_zero_of_partial_isBigO [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, chiLam χ k) =O[atTop] fun n => (n : ℝ) ^ r)
    {s : ℂ} (hs : r < s.re) : DirichletCharacter.LFunction χ s ≠ 0 := by
  have hUo : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {s : ℂ | r < s.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ {s : ℂ | r < s.re} := by
    show r < (2 : ℂ).re
    norm_num
    linarith
  refine ne_zero_of_deriv_eq_mul hUo (convex_halfSpace_re_gt r).isPreconnected h2
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)) hL
    (mcont_analyticOn (chiLam χ) hr hO).neg ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  have hz' : (1 : ℝ) < z.re := hz
  have hLz := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz'.le
  have h1 : LSeries (chiLam χ) z =
      -deriv (LSeries (fun n : ℕ => χ n)) z / LSeries (fun n : ℕ => χ n) z :=
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz'
  have h3 : LSeries (chiLam χ) z = mcont (chiLam χ) z :=
    LSeries_eq_mcont (chiLam χ) hr hO (by linarith)
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz')
  rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz',
    ← DirichletCharacter.LFunction_eq_LSeries χ hz', h3] at h1
  rw [Pi.neg_apply, h1]
  field_simp

/-- Square-root bounds for `θ(x, χ)` for every non-trivial Dirichlet character `χ`. -/
def TwistedThetaBound : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => thetaChi χ x) =O[atTop] fun x => x ^ (1 / 2 + ε)

theorem LFunction_ne_zero_of_twistedThetaBound (hθ : TwistedThetaBound) [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
  push_neg at hs1
  have hε : 0 < (s.re - 1 / 2) / 2 := by linarith
  exact LFunction_ne_zero_of_partial_isBigO hχ (r := 1 / 2 + (s.re - 1 / 2) / 2)
    (by linarith) (by linarith) (partial_chiLam_isBigO χ (by linarith) (hθ N χ hχ _ hε))
    (by linarith)

/-- An Euler factor `1 - c p^{-s}` with `‖c‖ ≤ 1` does not vanish for `Re s > 0`. -/
lemma one_sub_mul_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : c * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hlt : (p : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp; linarith)
  have h2 : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos hp.pos]
    calc ‖c‖ * (p : ℝ) ^ (-s).re ≤ 1 * (p : ℝ) ^ (-s).re :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ < 1 := by rw [one_mul]; exact hlt
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

lemma gammaFactor_ne_zero (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

/-- **GRH for a primitive non-trivial character**, via the functional equation. -/
lemma re_eq_half_of_primitive (hθ : TwistedThetaBound) [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) {s : ℂ} (hs0 : 0 < s.re)
    (hz : DirichletCharacter.LFunction ψ s = 0) : s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0' : s ≠ 0 := fun h => by rw [h, zero_re] at hs0; exact lt_irrefl 0 hs0
    have hcomp : DirichletCharacter.completedLFunction ψ s = 0 := by
      have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inl hs0')
      rw [hz] at this
      exact (div_eq_zero_iff.mp this.symm).resolve_right (gammaFactor_ne_zero ψ hs0)
    have hprim' : ψ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprim
    have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim' s
    rw [inv_inv, hcomp, mul_zero] at hfe
    have h1s : 1 - s ≠ 0 := by
      intro h
      have := congrArg re h
      simp at this
      linarith
    have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inl h1s)
    rw [hfe, zero_div] at hL
    exact LFunction_ne_zero_of_twistedThetaBound hθ (inv_ne_one.mpr hψ)
      (by simp; linarith) hL
  · exact heq
  · exact absurd hz (LFunction_ne_zero_of_twistedThetaBound hθ hψ hgt)

/-- **RH and square-root bounds for `θ(x, χ)` imply GRH for all Dirichlet `L`-functions.** -/
theorem GRH_of_RH_and_twistedThetaBound (hRH : RiemannHypothesis) (hθ : TwistedThetaBound) :
    GRHDirichlet := by
  intro N _ χ s hs0 hs1 hz
  have hs1' : s ≠ 1 := fun h => by rw [h, one_re] at hs1; exact lt_irrefl 1 hs1
  by_cases hχ : χ = 1
  · subst hχ
    have htriv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1'
    rw [htriv] at hz
    have hprod : ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr (fun p hp => ?_)
      have := one_sub_mul_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp) hs0
        (c := 1) (by rw [norm_one])
      rwa [one_mul] at this
    have hζ : riemannZeta s = 0 := (mul_eq_zero.mp hz).resolve_left hprod
    refine hRH s hζ ?_ hs1'
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
    linarith
  · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hψ1 : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply hχ
      have := χ.changeLevel_primitiveCharacter
      rw [h, map_one] at this
      exact this.symm
    have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
      χ.primitiveCharacter (s := s) (Or.inl hψ1)
    rw [χ.changeLevel_primitiveCharacter] at hcl
    rw [hcl] at hz
    have hprod : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun p hp => one_sub_mul_cpow_ne_zero
        (Nat.prime_of_mem_primeFactors hp) hs0 (DirichletCharacter.norm_le_one _ _))
    exact re_eq_half_of_primitive hθ χ.primitiveCharacter_isPrimitive hψ1 hs0
      ((mul_eq_zero.mp hz).resolve_right hprod)

end

end BRH
