module

public import BRH.Deductions.Cyclotomic

/-!
# Finite Frobenius data

For a Frobenius datum whose group `G` is finite and discrete (an Artin datum), the normalized Haar
measure is the uniform probability measure, the coset Haar measure `Haar_a` is uniform on the
fibre `α⁻¹(a)`, and the entangled measure is the finite mixture `∑_a ν̄_Ψ(a) ⊗ᵢ Unif(α⁻¹(aᵢ))`
(`integral_entangled_finite`). Regrouping the shadow law by the residues modulo `m`
(`sum_shadowLaw_mul`) and, for one-parameter patterns, by the values `n mod m`
(`sum_hlProb_mul_one`), the entangled integral of a product of class functions becomes an explicit
finite average over `n mod m` (`integral_entangled_onePattern`).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology ENNReal

namespace BRH

namespace FrobeniusDatum

variable (D : FrobeniusDatum)

/-- The average `𝔼[f | α = a]` of `f` over the fibre `α⁻¹(a)` of a finite datum. -/
noncomputable def cosetAvg [Fintype D.G] (f : D.G → ℂ) (a : D.A) : ℂ :=
  (∑ g ∈ univ.filter (fun g => D.α g = a), f g) / ((univ.filter (fun g => D.α g = a)).card : ℂ)

instance haar_isHaarMeasure : D.haar.IsHaarMeasure := by unfold haar; infer_instance

instance cosetHaar_isFiniteMeasure (a : D.A) : IsFiniteMeasure (D.cosetHaar a) := by
  unfold cosetHaar; infer_instance

lemma shadowLaw_nonneg {d k : ℕ} (Ψ : LinearPattern d k) (a : Fin k → D.A) :
    0 ≤ D.shadowLaw Ψ a :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => LinearPattern.hlProb_nonneg _ _ _

lemma haar_univ : D.haar Set.univ = 1 := by
  have h := Measure.haarMeasure_self (G := D.G) (K₀ := ⊤)
  simpa [haar] using h

lemma haar_singleton_one (g : D.G) : D.haar {g} = D.haar {1} := by
  have h := measure_preimage_mul D.haar g⁻¹ {1}
  have hs : (fun x => g⁻¹ * x) ⁻¹' ({1} : Set D.G) = {g} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, inv_mul_eq_one]
    exact eq_comm
  rwa [hs] at h

variable [Fintype D.G] [DiscreteTopology D.G]

/-- The Haar measure of a finite datum is uniform. -/
lemma haar_singleton (g : D.G) : D.haar {g} = (Fintype.card D.G : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ x ∈ (univ : Finset D.G), D.haar {x} = 1 := by
    rw [sum_measure_singleton, coe_univ, D.haar_univ]
  simp_rw [D.haar_singleton_one] at hsum
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [D.haar_singleton_one g]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

lemma haar_fibre (a : D.A) :
    D.haar (D.α ⁻¹' {a}) =
      ((univ.filter (fun g => D.α g = a)).card : ℝ≥0∞) * (Fintype.card D.G : ℝ≥0∞)⁻¹ := by
  have hs : D.α ⁻¹' {a} = ↑(univ.filter (fun g => D.α g = a)) := by ext; simp
  rw [hs, ← sum_measure_singleton]
  simp_rw [D.haar_singleton]
  rw [sum_const, nsmul_eq_mul]

omit [DiscreteTopology D.G] in
lemma card_fibre_pos (a : D.A) : 0 < (univ.filter (fun g => D.α g = a)).card := by
  obtain ⟨g, hg⟩ := D.α_surj a
  exact card_pos.mpr ⟨g, by simp [hg]⟩

/-- The coset Haar measure of a finite datum is uniform on the fibre. -/
lemma cosetHaar_singleton (a : D.A) (g : D.G) :
    D.cosetHaar a {g} =
      if D.α g = a then ((univ.filter (fun x => D.α x = a)).card : ℝ≥0∞)⁻¹ else 0 := by
  unfold cosetHaar
  rw [ProbabilityTheory.cond_apply (isOpen_discrete _).measurableSet, D.haar_fibre]
  have hG0 : (Fintype.card D.G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : D.G)⟩).ne'
  have hc0 : ((univ.filter (fun x => D.α x = a)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (D.card_fibre_pos a).ne'
  split_ifs with hg
  · have hi : D.α ⁻¹' {a} ∩ {g} = {g} := Set.inter_eq_right.mpr (by simpa using hg)
    rw [hi, D.haar_singleton, ENNReal.mul_inv (Or.inl hc0) (Or.inl (by simp)), inv_inv,
      mul_assoc, ENNReal.mul_inv_cancel hG0 (by simp), mul_one]
  · have hi : D.α ⁻¹' {a} ∩ {g} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl; exact hg hx
    rw [hi, measure_empty, mul_zero]

lemma integral_cosetHaar (f : D.G → ℂ) (a : D.A) :
    ∫ g, f g ∂(D.cosetHaar a) = D.cosetAvg f a := by
  rw [integral_fintype Integrable.of_finite]
  unfold cosetAvg
  simp_rw [Measure.real, D.cosetHaar_singleton]
  rw [sum_div, sum_filter]
  refine sum_congr rfl (fun g _ => ?_)
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, div_eq_inv_mul]
    push_cast; ring
  · simp

/-- **The entangled measure of a finite datum.** -/
lemma integral_entangled_finite {d k : ℕ} (Ψ : LinearPattern d k) (f : Fin k → D.G → ℂ) :
    ∫ g, ∏ i, f i (g i) ∂(D.entangled Ψ) =
      ∑ a : Fin k → D.A, (D.shadowLaw Ψ a : ℂ) * ∏ i, D.cosetAvg (f i) (a i) := by
  unfold entangled
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl (fun a _ => ?_)
    rw [integral_smul_measure, integral_fintype_prod_eq_prod]
    simp_rw [integral_cosetHaar]
    rw [ENNReal.toReal_ofReal (D.shadowLaw_nonneg _ _), Complex.real_smul]
  · intro a _
    exact Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top

end FrobeniusDatum

/-! ### Regrouping the shadow law -/

lemma FrobeniusDatum.sum_shadowLaw_mul (D : FrobeniusDatum) [NeZero D.m] {d k : ℕ}
    (Ψ : LinearPattern d k) (F : (Fin k → D.A) → ℂ) :
    ∑ a, (D.shadowLaw Ψ a : ℂ) * F a =
      ∑ c : Fin k → (ZMod D.m)ˣ,
        (Ψ.hlProb D.m (fun i => (c i : ZMod D.m)) : ℂ) * F (fun i => D.κ (c i)) := by
  unfold FrobeniusDatum.shadowLaw
  have hset : ∀ a : Fin k → D.A, {c : Fin k → (ZMod D.m)ˣ | ∀ i, D.κ (c i) = a i} =
      ↑(univ.filter (fun c : Fin k → (ZMod D.m)ˣ => (fun i => D.κ (c i)) = a)) := by
    intro a; ext c; simp [funext_iff]
  simp_rw [hset, finsum_mem_coe_finset]
  push_cast
  simp_rw [sum_mul]
  rw [← sum_fiberwise univ (fun c : Fin k → (ZMod D.m)ˣ => (fun i => D.κ (c i)))
    (fun c => (Ψ.hlProb D.m (fun i => (c i : ZMod D.m)) : ℂ) * F (fun i => D.κ (c i)))]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun c hc => ?_))
  rw [(mem_filter.mp hc).2]

/-- For a one-parameter pattern, averaging against the Hardy–Littlewood law modulo `m` is
averaging over the admissible residues `n mod m`. -/
lemma sum_hlProb_mul_one {k : ℕ} (Ψ : LinearPattern 1 k) (m : ℕ) [NeZero m]
    (G : (Fin k → ZMod m) → ℂ) :
    ∑ c : Fin k → (ZMod m)ˣ, (Ψ.hlProb m (fun i => (c i : ZMod m)) : ℂ) * G (fun i => (c i : ZMod m)) =
      (∑ n ∈ univ.filter (fun n : Fin 1 → ZMod m => ∀ i, IsUnit (Ψ.evalMod m i n)),
          G (fun i => Ψ.evalMod m i n)) /
        ((univ.filter (fun n : Fin 1 → ZMod m => ∀ i, IsUnit (Ψ.evalMod m i n))).card : ℂ) := by
  classical
  set U := univ.filter (fun n : Fin 1 → ZMod m => ∀ i, IsUnit (Ψ.evalMod m i n))
  -- the unit vector of values at `n ∈ U`
  let φ : (Fin 1 → ZMod m) → (Fin k → (ZMod m)ˣ) := fun n i =>
    if h : IsUnit (Ψ.evalMod m i n) then h.unit else 1
  have hφ : ∀ n ∈ U, ∀ i, ((φ n i : (ZMod m)ˣ) : ZMod m) = Ψ.evalMod m i n := by
    intro n hn i
    have h := (mem_filter.mp hn).2 i
    simp only [φ, h, ↓reduceDIte, IsUnit.unit_spec]
  have hcard : ∀ c : Fin k → (ZMod m)ˣ,
      Nat.card {n : Fin 1 → ZMod m // ∀ i, IsUnit (Ψ.evalMod m i n) ∧ Ψ.evalMod m i n = (c i : ZMod m)} =
        (U.filter (fun n => φ n = c)).card := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext n
    simp only [mem_filter, mem_univ, true_and, U]
    constructor
    · intro h
      refine ⟨fun i => (h i).1, funext fun i => Units.ext ?_⟩
      rw [hφ n (mem_filter.mpr ⟨mem_univ _, fun i => (h i).1⟩) i, (h i).2]
    · rintro ⟨hu, rfl⟩ i
      exact ⟨hu i, (hφ n (mem_filter.mpr ⟨mem_univ _, hu⟩) i).symm⟩
  have hden : Nat.card {n : Fin 1 → ZMod m // ∀ i, IsUnit (Ψ.evalMod m i n)} = U.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold LinearPattern.hlProb
  simp_rw [hcard, hden]
  push_cast
  rw [← sum_fiberwise U φ (fun n => G (fun i => Ψ.evalMod m i n)), sum_div]
  refine sum_congr rfl (fun c _ => ?_)
  rw [sum_congr rfl (g := fun _ => G (fun i => ((c i : (ZMod m)ˣ) : ZMod m))) ?_, sum_const,
    nsmul_eq_mul]
  · ring
  · intro n hn
    have hn' := mem_filter.mp hn
    have hv : (fun i => Ψ.evalMod m i n) = fun i => ((c i : (ZMod m)ˣ) : ZMod m) := by
      funext i; rw [← hφ n hn'.1 i, hn'.2]
    rw [hv]

end BRH
