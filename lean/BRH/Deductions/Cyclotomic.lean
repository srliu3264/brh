module

public import BRH.Deductions.Bridge

/-!
# The cyclotomic data

For the cyclotomic datum of level `m`, the coset Haar measures are point masses and the entangled
Haar measure is the Hardy–Littlewood law of the residues modulo `m`:
`∫ ∏ fᵢ(gᵢ) dμ_Ψ = ∑_a ν_Ψ(a) ∏ fᵢ(aᵢ)` (`integral_entangled_cyclo`). Hence:

* AHH for `cycloDatum m`, tested on indicator functions of points, is the Hardy–Littlewood
  conjecture in arithmetic progressions modulo `m` (`hardyLittlewoodAP_of_AHH_cyclo`);
* its square-root form, tested on a non-trivial Dirichlet character `χ` (a one-dimensional unitary
  representation), gives `∑_{p ≤ x} χ(p) log p = O(x^{1/2+ε})` (`thetaChi_isBigO_of_AHHStrong`),
  because the entangled integral of `χ` is `φ(m)⁻¹ ∑_u χ(u) = 0`.
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

lemma LinearPattern.hlProb_nonneg {d k : ℕ} (Ψ : LinearPattern d k) (M : ℕ) (c : Fin k → ZMod M) :
    0 ≤ Ψ.hlProb M c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable {m : ℕ} [NeZero m]

lemma cyclo_val_Φ {p : ℕ} (h : Nat.Coprime p m) :
    (((cycloDatum m).Φ p : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
  show ((if h : Nat.Coprime p m then ZMod.unitOfCoprime p h else 1 : (ZMod m)ˣ) : ZMod m) = _
  rw [dif_pos h, ZMod.coe_unitOfCoprime]

/-! ### Haar measures and the entangled measure -/

lemma cyclo_haar_singleton (a : (ZMod m)ˣ) :
    (cycloDatum m).haar {a} ≠ 0 ∧ (cycloDatum m).haar {a} ≠ ⊤ := by
  unfold FrobeniusDatum.haar
  exact ⟨(isOpen_discrete {a}).measure_ne_zero _ (Set.singleton_nonempty a),
    (measure_lt_top _ _).ne⟩

/-- The coset Haar measures of the cyclotomic datum are point masses. -/
lemma cyclo_cosetHaar (a : (ZMod m)ˣ) : (cycloDatum m).cosetHaar a = Measure.dirac a := by
  unfold FrobeniusDatum.cosetHaar ProbabilityTheory.cond
  have hpre : (cycloDatum m).α ⁻¹' {a} = {a} := Set.ext fun _ => Iff.rfl
  rw [hpre, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel (cyclo_haar_singleton a).1 (cyclo_haar_singleton a).2, one_smul]

/-- The shadow law of the cyclotomic datum is the Hardy–Littlewood law modulo `m`. -/
lemma cyclo_shadowLaw {d k : ℕ} (Ψ : LinearPattern d k) (a : Fin k → (ZMod m)ˣ) :
    (cycloDatum m).shadowLaw Ψ a = Ψ.hlProb m (fun i => (a i : ZMod m)) := by
  unfold FrobeniusDatum.shadowLaw
  have hset : {c : Fin k → (ZMod m)ˣ | ∀ i, (cycloDatum m).κ (c i) = a i} = {a} := by
    ext c
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [hset, finsum_mem_singleton]

/-- **The entangled measure of a cyclotomic datum**: integrals of products are averages against the
Hardy–Littlewood law of the residues modulo `m`. -/
lemma integral_entangled_cyclo {d k : ℕ} (Ψ : LinearPattern d k) (f : Fin k → (ZMod m)ˣ → ℂ) :
    ∫ g, ∏ i, f i (g i) ∂((cycloDatum m).entangled Ψ) =
      ∑ a : Fin k → (ZMod m)ˣ, (Ψ.hlProb m (fun i => (a i : ZMod m)) : ℂ) * ∏ i, f i (a i) := by
  unfold FrobeniusDatum.entangled
  simp_rw [cyclo_cosetHaar]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_smul_measure, cyclo_shadowLaw, integral_fintype_prod_eq_prod]
    simp_rw [integral_dirac]
    rw [ENNReal.toReal_ofReal (LinearPattern.hlProb_nonneg _ _ _), Complex.real_smul]
  · intro a _
    exact Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top

/-! ### Hardy–Littlewood in arithmetic progressions -/

/-- The indicator function of a point of `(ℤ/m)ˣ`. -/
def ptInd (c : (ZMod m)ˣ) (g : (ZMod m)ˣ) : ℂ := if g = c then 1 else 0

lemma ptInd_class (c : (ZMod m)ˣ) : IsClassFunction (ptInd c) :=
  fun g h => by rw [mul_inv_cancel_comm]

lemma cyclo_term_eq {d k : ℕ} (Ψ : LinearPattern d k) (c : Fin k → (ZMod m)ˣ) (n : Fin d → ℤ) :
    (if ∀ i, (Ψ.eval i n).toNat ∉ (cycloDatum m).S then
        ∏ i, (vartheta (Ψ.eval i n) : ℂ) * ptInd (c i) ((cycloDatum m).Φ (Ψ.eval i n).toNat)
      else 0) =
      (if ∀ i, ((Ψ.eval i n : ℤ) : ZMod m) = (c i : ZMod m) then
        ∏ i, (vartheta (Ψ.eval i n) : ℂ) else 0) := by
  by_cases hz : ∃ i, vartheta (Ψ.eval i n) = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : ∏ i, (vartheta (Ψ.eval i n) : ℂ) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hi, Complex.ofReal_zero])
    have h1 : ∏ i, (vartheta (Ψ.eval i n) : ℂ) * ptInd (c i) ((cycloDatum m).Φ (Ψ.eval i n).toNat)
        = 0 := prod_eq_zero (mem_univ i) (by rw [hi, Complex.ofReal_zero, zero_mul])
    rw [h0, h1, ite_self, ite_self]
  push_neg at hz
  have hpos : ∀ i, 0 < Ψ.eval i n ∧ (Ψ.eval i n).natAbs.Prime := fun i =>
    vartheta_pos (lt_of_le_of_ne (vartheta_nonneg _) (hz i).symm)
  have hcast : ∀ i, (((Ψ.eval i n).toNat : ℕ) : ℤ) = Ψ.eval i n :=
    fun i => Int.toNat_of_nonneg (hpos i).1.le
  have hprime : ∀ i, ((Ψ.eval i n).toNat).Prime := by
    intro i
    have h := (hpos i).2
    have : (Ψ.eval i n).natAbs = (Ψ.eval i n).toNat := by have := (hpos i).1; omega
    rwa [this] at h
  have hzm : ∀ i, ((Ψ.eval i n : ℤ) : ZMod m) = (((Ψ.eval i n).toNat : ℕ) : ZMod m) := by
    intro i
    conv_lhs => rw [← hcast i]
    exact Int.cast_natCast _
  by_cases hS : ∀ i, (Ψ.eval i n).toNat ∉ (cycloDatum m).S
  · rw [if_pos hS]
    have hcop : ∀ i, Nat.Coprime (Ψ.eval i n).toNat m := fun i =>
      (Nat.Prime.coprime_iff_not_dvd (hprime i)).mpr
        (fun hd => hS i (Nat.mem_primeFactors.mpr ⟨hprime i, hd, NeZero.ne m⟩))
    have hind : ∀ i, ptInd (c i) ((cycloDatum m).Φ (Ψ.eval i n).toNat) =
        if ((Ψ.eval i n : ℤ) : ZMod m) = (c i : ZMod m) then 1 else 0 := by
      intro i
      unfold ptInd
      have hiff : ((cycloDatum m).Φ (Ψ.eval i n).toNat = c i) ↔
          (((Ψ.eval i n : ℤ) : ZMod m) = (c i : ZMod m)) := by
        rw [hzm i, ← cyclo_val_Φ (hcop i)]
        exact Units.val_inj.symm
      by_cases h1 : ((Ψ.eval i n : ℤ) : ZMod m) = (c i : ZMod m)
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]
    simp_rw [hind]
    by_cases hall : ∀ i, ((Ψ.eval i n : ℤ) : ZMod m) = (c i : ZMod m)
    · rw [if_pos hall]
      exact prod_congr rfl (fun i _ => by rw [if_pos (hall i), mul_one])
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      exact prod_eq_zero (mem_univ i) (by rw [if_neg hi, mul_zero])
  · rw [if_neg hS]
    push_neg at hS
    obtain ⟨i, hi⟩ := hS
    rw [if_neg]
    intro hall
    have hdvd : (Ψ.eval i n).toNat ∣ m := Nat.dvd_of_mem_primeFactors hi
    have hunit : IsUnit (((Ψ.eval i n).toNat : ℕ) : ZMod m) := by
      rw [← hzm i, hall i]
      exact (c i).isUnit
    rw [ZMod.isUnit_iff_coprime] at hunit
    exact (hprime i).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hunit hdvd)

lemma cyclo_decoratedSum_ptInd {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ))
    (c : Fin k → (ZMod m)ˣ) :
    (cycloDatum m).decoratedSum Ψ K (fun i => ptInd (c i)) =
      patternSumAP Ψ K m (fun i => (c i : ZMod m)) := by
  unfold FrobeniusDatum.decoratedSum patternSumAP
  congr 1
  funext n
  exact cyclo_term_eq Ψ c n

lemma cyclo_mainTerm_ptInd {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ))
    (c : Fin k → (ZMod m)ˣ) :
    (cycloDatum m).mainTerm Ψ K (fun i => ptInd (c i)) =
      ((Ψ.singularSeries * Ψ.hlProb m (fun i => (c i : ZMod m)) *
        (volume (Ψ.Kplus K)).toReal : ℝ) : ℂ) := by
  unfold FrobeniusDatum.mainTerm
  rw [integral_entangled_cyclo, Finset.sum_eq_single c]
  · have h1 : ∏ i, ptInd (c i) (c i) = 1 :=
      prod_eq_one (fun i _ => by unfold ptInd; rw [if_pos rfl])
    rw [h1, mul_one]
    push_cast
    ring
  · intro b _ hb
    have : ∃ i, b i ≠ c i := by
      by_contra hcon
      push_neg at hcon
      exact hb (funext hcon)
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (by unfold ptInd; rw [if_neg hi]), mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- **AHH for the cyclotomic data is the Hardy–Littlewood conjecture in arithmetic
progressions.** -/
theorem hardyLittlewoodAP_of_AHH_cyclo (h : ∀ (m : ℕ) [NeZero m], (cycloDatum m).AHH) :
    HardyLittlewoodAP := by
  intro d k a C m _ c ε hε
  obtain ⟨X₀, hX⟩ := h m d k a C (fun i => ptInd (c i)) (fun _ => continuous_of_discreteTopology)
    (fun i => ptInd_class (c i)) ε hε
  refine ⟨X₀, fun x hx b hb hnd K hK hKb => ?_⟩
  have := hX x hx b hb hnd K hK hKb
  rwa [cyclo_decoratedSum_ptInd, cyclo_mainTerm_ptInd] at this

/-! ### Dirichlet characters and the twisted Chebyshev function -/

lemma diag_mem_unitary (z : ℂ) (hz : ‖z‖ = 1) :
    Matrix.diagonal (fun _ : Fin 1 => z) ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have h1 : (fun i : Fin 1 => z * (star fun _ : Fin 1 => z) i) = fun _ => 1 := funext fun _ => h
  rw [h1, Matrix.diagonal_one]

/-- The one-dimensional unitary representation of `(ℤ/m)ˣ` defined by a Dirichlet character. -/
noncomputable def charRep (χ : DirichletCharacter ℂ m) : UnitaryRep (cycloDatum m).G where
  r := 1
  ρ :=
    { toFun := fun u => ⟨Matrix.diagonal (fun _ => χ (u : ZMod m)),
        diag_mem_unitary _ (DirichletCharacter.unit_norm_eq_one χ u)⟩
      map_one' := Subtype.ext (by
        show Matrix.diagonal (fun _ => χ ((1 : (ZMod m)ˣ) : ZMod m)) = 1
        rw [Units.val_one, map_one, Matrix.diagonal_one])
      map_mul' := fun u v => Subtype.ext (by
        show Matrix.diagonal (fun _ => χ ((u * v : (ZMod m)ˣ) : ZMod m)) =
          Matrix.diagonal (fun _ => χ (u : ZMod m)) * Matrix.diagonal (fun _ => χ (v : ZMod m))
        rw [Matrix.diagonal_mul_diagonal, Units.val_mul, map_mul]) }
  cont := continuous_of_discreteTopology

lemma charRep_character (χ : DirichletCharacter ℂ m) (u : (ZMod m)ˣ) :
    (charRep χ).character u = χ (u : ZMod m) := by
  show Matrix.trace (Matrix.diagonal (fun _ : Fin 1 => χ (u : ZMod m))) = _
  rw [Matrix.trace_diagonal, Fin.sum_univ_one]

/-- `∑_u χ(u) = 0` for a non-trivial Dirichlet character. -/
lemma sum_units_char_eq_zero (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∑ u : (ZMod m)ˣ, χ (u : ZMod m) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp hχ
  have h : ∑ u : (ZMod m)ˣ, χ (u : ZMod m) = χ b * ∑ u : (ZMod m)ˣ, χ (u : ZMod m) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft b) (fun u => χ ((b * u : (ZMod m)ˣ) : ZMod m))
      (fun u => χ (u : ZMod m)) (fun u => rfl)).symm.trans ?_
    exact Finset.sum_congr rfl (fun u _ => by rw [Units.val_mul, map_mul])
  have h2 : (1 - χ b) * ∑ u : (ZMod m)ˣ, χ (u : ZMod m) = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm hb
  · exact h3

lemma onePattern_evalMod (M : ℕ) (n : Fin 1 → ZMod M) (i : Fin 1) :
    onePattern.evalMod M i n = n 0 := by
  simp [onePattern, LinearPattern.evalMod]

omit [NeZero m] in
lemma onePattern_hlProb (u : (ZMod m)ˣ) :
    onePattern.hlProb m (fun _ => (u : ZMod m)) =
      1 / (Nat.card {n : Fin 1 → ZMod m // ∀ i, IsUnit (onePattern.evalMod m i n)} : ℝ) := by
  unfold LinearPattern.hlProb
  congr 1
  have : Nat.card {n : Fin 1 → ZMod m //
      ∀ i, IsUnit (onePattern.evalMod m i n) ∧ onePattern.evalMod m i n = (u : ZMod m)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (funext fun i => ?_)⟩, ⟨⟨fun _ => (u : ZMod m), fun i => ?_⟩⟩⟩
    · have hx := (x.2 0).2
      have hy := (y.2 0).2
      rw [onePattern_evalMod] at hx hy
      rw [Subsingleton.elim i 0, hx, hy]
    · rw [onePattern_evalMod]
      exact ⟨u.isUnit, rfl⟩
  rw [this, Nat.cast_one]

lemma cyclo_integral_char (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∫ g, ∏ i : Fin 1, (fun (_ : Fin 1) => (charRep χ).character) i (g i)
      ∂((cycloDatum m).entangled onePattern) = 0 := by
  rw [integral_entangled_cyclo]
  set D := (Nat.card {n : Fin 1 → ZMod m // ∀ i, IsUnit (onePattern.evalMod m i n)} : ℝ)
  have hterm : ∀ a : Fin 1 → (ZMod m)ˣ,
      (onePattern.hlProb m (fun i => (a i : ZMod m)) : ℂ) *
        ∏ i : Fin 1, (fun (_ : Fin 1) => (charRep χ).character) i (a i) =
      ((1 / D : ℝ) : ℂ) * χ (a 0 : ZMod m) := by
    intro a
    have ha : (fun i : Fin 1 => (a i : ZMod m)) = fun _ => (a 0 : ZMod m) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [ha, onePattern_hlProb, Fin.prod_univ_one]
    dsimp only
    rw [charRep_character]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
  have hs : ∑ a : Fin 1 → (ZMod m)ˣ, χ (a 0 : ZMod m) = ∑ u : (ZMod m)ˣ, χ (u : ZMod m) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod m)ˣ) _ _ (fun a => rfl)
  rw [hs, sum_units_char_eq_zero χ hχ, mul_zero]

lemma cyclo_decoratedSum_char (χ : DirichletCharacter ℂ m) {x : ℝ} (hx : 0 ≤ x) :
    (cycloDatum m).decoratedSum onePattern (seg x) (fun _ => (charRep χ).character) =
      thetaChi χ x := by
  unfold FrobeniusDatum.decoratedSum thetaChi
  rw [latticeSum_seg hx, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [onePattern_eval, Fin.prod_univ_one, Fin.forall_fin_one, Int.toNat_natCast]
  by_cases hp : j.Prime
  · rw [if_pos hp]
    have hv : vartheta (j : ℤ) = Real.log j := by
      unfold vartheta
      rw [if_pos ⟨by exact_mod_cast hp.pos, by simpa using hp⟩]
      rfl
    by_cases hS : j ∈ (cycloDatum m).S
    · rw [if_neg (not_not.mpr hS)]
      have hdvd : j ∣ m := Nat.dvd_of_mem_primeFactors hS
      have hnu : ¬ IsUnit ((j : ℕ) : ZMod m) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hdvd)
      rw [MulChar.map_nonunit χ hnu, zero_mul]
    · rw [if_pos hS, hv]
      have hcop : Nat.Coprime j m := (Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => hS (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne m⟩))
      rw [charRep_character, cyclo_val_Φ hcop, mul_comm]
  · rw [if_neg hp]
    have hv : vartheta (j : ℤ) = 0 := by
      unfold vartheta
      rw [if_neg (fun h => hp (by simpa using h.2))]
    rw [hv, Complex.ofReal_zero, zero_mul, ite_self]

lemma cyclo_mainTerm_char (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {x : ℝ} :
    (cycloDatum m).mainTerm onePattern (seg x) (fun _ => (charRep χ).character) = 0 := by
  unfold FrobeniusDatum.mainTerm
  rw [cyclo_integral_char χ hχ, mul_zero]

/-- **The square-root form of BRH for the cyclotomic datum of level `m` gives
`θ(x, χ) = O(x^{1/2+ε})` for every non-trivial Dirichlet character `χ` modulo `m`.** -/
theorem thetaChi_isBigO_of_AHHStrong (h : (cycloDatum m).AHHStrong) (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => thetaChi χ x) =O[atTop] fun x => x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨X₀, M, hX⟩ := h 1 onePattern.a 0 (fun _ => charRep χ) ε hε
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (max X₀ 0)] with x hx
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hb : ∀ i, |(onePattern.b i : ℝ)| ≤ 0 * x := by intro i; simp [onePattern]
  have := hX x (le_trans (le_max_left _ _) hx) onePattern.b hb onePattern_nondeg (seg x)
    (seg_convex x) seg_subset_box
  have hmk : LinearPattern.mk onePattern.a onePattern.b = onePattern := rfl
  rw [hmk, cyclo_decoratedSum_char χ hx0, cyclo_mainTerm_char χ hχ, sub_zero] at this
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact this

end BRH
