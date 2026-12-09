module

public import BRH.Statement

/-!
# The trivial datum

For the trivial datum the entangled Haar measure is a probability measure and the decorated sums
with trivial decorations are the plain pattern sums. Hence AHH for the trivial datum is the
Hardy–Littlewood conjecture.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace BRH

lemma vartheta_nonneg (n : ℤ) : 0 ≤ vartheta n := by
  unfold vartheta
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast (show (1 : ℤ) ≤ n by omega))
  · exact le_rfl

instance trivialA_unique : Unique trivialDatum.A := inferInstanceAs (Unique Unit)
instance trivialG_unique : Unique trivialDatum.G := inferInstanceAs (Unique Unit)
instance zmodOne_subsingleton : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
instance zmodOneUnits_unique : Unique (ZMod trivialDatum.m)ˣ where
  default := 1
  uniq _ := Units.ext (Subsingleton.elim (α := ZMod 1) _ _)

lemma hlProb_one {d k : ℕ} (Ψ : LinearPattern d k) (c : Fin k → ZMod 1) : Ψ.hlProb 1 c = 1 := by
  unfold LinearPattern.hlProb
  have h1 : ∀ x : ZMod 1, IsUnit x := fun x => isUnit_of_subsingleton x
  have hA : Nat.card {n : Fin d → ZMod 1 // ∀ i, IsUnit (Ψ.evalMod 1 i n) ∧ Ψ.evalMod 1 i n = c i}
      = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨fun _ => 0, fun i => ⟨h1 _, Subsingleton.elim _ _⟩⟩⟩⟩
  have hB : Nat.card {n : Fin d → ZMod 1 // ∀ i, IsUnit (Ψ.evalMod 1 i n)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨fun _ => 0, fun i => h1 _⟩⟩⟩
  rw [hA, hB]; norm_num

lemma trivial_shadowLaw {d k : ℕ} (Ψ : LinearPattern d k) (a : Fin k → trivialDatum.A) :
    trivialDatum.shadowLaw Ψ a = 1 := by
  unfold FrobeniusDatum.shadowLaw
  have hset : {c : Fin k → (ZMod trivialDatum.m)ˣ | ∀ i, trivialDatum.κ (c i) = a i} =
      Set.univ := Set.eq_univ_of_forall (fun c i => Subsingleton.elim _ _)
  rw [hset, finsum_mem_univ, finsum_unique]
  exact hlProb_one Ψ _

instance trivial_haar_isProb : IsProbabilityMeasure trivialDatum.haar := by
  refine ⟨?_⟩
  unfold FrobeniusDatum.haar
  have : ((⊤ : TopologicalSpace.PositiveCompacts trivialDatum.G) : Set trivialDatum.G) =
      Set.univ := rfl
  rw [← this]
  exact Measure.haarMeasure_self

instance trivial_cosetHaar_isProb (a : trivialDatum.A) :
    IsProbabilityMeasure (trivialDatum.cosetHaar a) := by
  unfold FrobeniusDatum.cosetHaar
  have hpre : (trivialDatum.α ⁻¹' {a}) = Set.univ :=
    Set.eq_univ_of_forall (fun g => Subsingleton.elim _ _)
  rw [hpre, ProbabilityTheory.cond_univ]
  infer_instance

instance trivial_entangled_isProb {d k : ℕ} (Ψ : LinearPattern d k) :
    IsProbabilityMeasure (trivialDatum.entangled Ψ) := by
  refine ⟨?_⟩
  unfold FrobeniusDatum.entangled
  rw [Fintype.sum_unique, trivial_shadowLaw]
  simp only [ENNReal.ofReal_one, one_smul]
  exact measure_univ

lemma trivial_integral_one {d k : ℕ} (Ψ : LinearPattern d k) :
    ∫ g, ∏ i : Fin k, (fun (_ : Fin k) (_ : trivialDatum.G) => (1 : ℂ)) i (g i)
      ∂(trivialDatum.entangled Ψ) = 1 := by
  simp only [Finset.prod_const_one, integral_const, probReal_univ, one_smul]

lemma trivial_decoratedSum {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ)) :
    trivialDatum.decoratedSum Ψ K (fun _ _ => 1) = patternSum Ψ K := by
  unfold FrobeniusDatum.decoratedSum patternSum
  congr 1
  funext n
  have : ∀ i, (Ψ.eval i n).toNat ∉ trivialDatum.S := fun i => Finset.notMem_empty _
  simp [this]

lemma trivial_mainTerm {d k : ℕ} (Ψ : LinearPattern d k) (K : Set (Fin d → ℝ)) :
    trivialDatum.mainTerm Ψ K (fun _ _ => 1) =
      ((Ψ.singularSeries * (volume (Ψ.Kplus K)).toReal : ℝ) : ℂ) := by
  unfold FrobeniusDatum.mainTerm
  rw [trivial_integral_one, mul_one]

/-- **AHH for the trivial datum is the Hardy–Littlewood conjecture.** -/
theorem hardyLittlewood_of_AHH_trivial (h : trivialDatum.AHH) : HardyLittlewoodConjecture := by
  intro d k a C ε hε
  obtain ⟨X₀, hX⟩ := h d k a C (fun _ _ => 1) (fun _ => continuous_const)
    (fun _ _ _ => rfl) ε hε
  refine ⟨X₀, fun x hx b hb hnd K hK hKb => ?_⟩
  have := hX x hx b hb hnd K hK hKb
  rwa [trivial_decoratedSum, trivial_mainTerm] at this

end BRH
