module

public import BRH.Deductions.RH

/-!
# From the square-root form of BRH to the bound on `θ`

The one-point pattern `ψ(n) = n` with the trivial datum and the trivial representation:
the decorated sum over `[0, x]` is Chebyshev's `θ(x)`, the main term is `x`, so the square-root
form of AHH gives `θ(x) = x + O(x^{1/2+ε})`.
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

/-- The trivial one-dimensional unitary representation. -/
def trivRep (G : Type) [Group G] [TopologicalSpace G] : UnitaryRep G where
  r := 1
  ρ := 1
  cont := continuous_const

lemma trivRep_character {G : Type} [Group G] [TopologicalSpace G] (g : G) :
    (trivRep G).character g = 1 := by
  show Matrix.trace ((((1 : G →* Matrix.unitaryGroup (Fin 1) ℂ) g : Matrix.unitaryGroup (Fin 1) ℂ)) :
    Matrix (Fin 1) (Fin 1) ℂ) = 1
  rw [MonoidHom.one_apply, OneMemClass.coe_one, Matrix.trace_one]
  simp

/-- The one-form pattern `ψ(n) = n`. -/
def onePattern : LinearPattern 1 1 := ⟨fun _ _ => 1, fun _ => 0⟩

lemma onePattern_eval (n : Fin 1 → ℤ) (i : Fin 1) : onePattern.eval i n = n 0 := by
  simp [onePattern, LinearPattern.eval]

lemma onePattern_nondeg : onePattern.NonDegenerate :=
  ⟨fun i h => by have := congr_fun h 0; simp [onePattern] at this,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

lemma onePattern_singularFactor (ℓ : ℕ) (hℓ : ℓ.Prime) : onePattern.singularFactor ℓ = 1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := hℓ.two_le
  have e : {n : Fin 1 → ZMod ℓ // ∀ i, onePattern.evalMod ℓ i n ≠ 0} ≃ {m : ZMod ℓ // m ≠ 0} :=
    Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) (ZMod ℓ)) (fun n => by
      simp [onePattern, LinearPattern.evalMod])
  have hcard : Nat.card {m : ZMod ℓ // m ≠ 0} = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
  unfold LinearPattern.singularFactor LinearPattern.localDensity
  rw [Nat.card_congr e, hcard, Nat.cast_sub (by omega), pow_one, pow_one, Nat.cast_one]
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
  have hL0 : (ℓ : ℝ) ≠ 0 := by linarith
  have hL1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 1 / ℓ = ((ℓ : ℝ) - 1) / ℓ by field_simp]
  exact div_self (div_ne_zero hL1 hL0)

lemma onePattern_singularSeries : onePattern.singularSeries = 1 := by
  have hp : onePattern.partialSingular = fun _ => 1 := by
    funext y
    exact prod_eq_one (fun ℓ hℓ => onePattern_singularFactor ℓ (mem_filter.mp hℓ).2)
  unfold LinearPattern.singularSeries
  rw [hp]
  exact tendsto_const_nhds.limUnder_eq

lemma volume_Kplus_one {x : ℝ} (hx : 0 ≤ x) : (volume (onePattern.Kplus (seg x))).toReal = x := by
  have hset : onePattern.Kplus (seg x) = {t : Fin 1 → ℝ | t 0 ∈ Set.Ioc 0 x} := by
    ext t
    simp only [LinearPattern.Kplus, seg, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc,
      LinearPattern.evalReal, onePattern]
    simp only [Fin.sum_univ_one, Int.cast_one, one_mul, Int.cast_zero, add_zero, Fin.forall_fin_one]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1⟩
  rw [hset, volume_seg_preimage _ measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hx]

lemma sum_vartheta_eq_theta (N : ℕ) :
    ∑ m ∈ range (N + 1), vartheta (m : ℤ) = Chebyshev.theta N := by
  have hv : ∀ m : ℕ, vartheta (m : ℤ) = if m.Prime then Real.log m else 0 := by
    intro m
    unfold vartheta
    by_cases hm : m.Prime
    · rw [if_pos ⟨by exact_mod_cast hm.pos, by simpa using hm⟩, if_pos hm]; rfl
    · rw [if_neg (fun h => hm (by simpa using h.2)), if_neg hm]
  simp_rw [hv]
  rw [← sum_filter]
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  congr 1
  ext m
  simp only [mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩

lemma decoratedSum_one {x : ℝ} (hx : 0 ≤ x) :
    trivialDatum.decoratedSum onePattern (seg x) (fun _ => (trivRep _).character) =
      ((Chebyshev.theta x : ℝ) : ℂ) := by
  unfold FrobeniusDatum.decoratedSum
  rw [latticeSum_seg hx]
  have hS : ∀ (n : Fin 1 → ℤ) (i : Fin 1), (onePattern.eval i n).toNat ∉ trivialDatum.S :=
    fun _ _ => Finset.notMem_empty _
  simp only [hS, implies_true, ite_true, trivRep_character, mul_one, Fin.prod_univ_one,
    onePattern_eval]
  have := sum_vartheta_eq_theta ⌊x⌋₊
  rw [show Chebyshev.theta x = Chebyshev.theta ⌊x⌋₊ by
    unfold Chebyshev.theta; rw [Nat.floor_natCast]]
  rw [← this]
  push_cast
  rfl

lemma mainTerm_one {x : ℝ} (hx : 0 ≤ x) :
    trivialDatum.mainTerm onePattern (seg x) (fun _ => (trivRep _).character) = (x : ℂ) := by
  unfold FrobeniusDatum.mainTerm
  rw [onePattern_singularSeries, volume_Kplus_one hx, one_mul]
  simp only [trivRep_character, Finset.prod_const_one, integral_const, probReal_univ, one_smul,
    mul_one]

/-- **The square-root form of BRH for the trivial datum gives `θ(x) = x + O(x^{1/2+ε})`.** -/
theorem theta_bound_of_AHHStrong (h : trivialDatum.AHHStrong) :
    ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨X₀, M, hX⟩ := h 1 onePattern.a 0 (fun _ => trivRep _) ε hε
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (max X₀ 0)] with x hx
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hb : ∀ i, |(onePattern.b i : ℝ)| ≤ 0 * x := by intro i; simp [onePattern]
  have := hX x (le_trans (le_max_left _ _) hx) onePattern.b hb onePattern_nondeg (seg x)
    (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk onePattern.a onePattern.b = onePattern := rfl
  rw [hmk, decoratedSum_one hx0, mainTerm_one hx0, norm_real_sub] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 (1 / 2 + ε) : (0 : ℝ) ≤ x ^ (1 / 2 + ε))]
  exact this

end BRH
