module

public import BRH.Predictions.Constants

/-!
# Structural theorems: non-abelian invisibility and Goldbach reciprocity

* `integral_entangled_eq_zero`, `AHH_invisible` (Proposition 2.16(i) of the paper): if one
  decoration has mean zero on every coset of `ker α` (as the character of an irreducible
  representation that does not factor through the abelian shadow does; this step is not
  formalized), then the entangled integral vanishes, and under AHH the decorated pattern sum is
  `o(x^d)`.
* `BRH_implies_twin_invisible_cubic`: for a cubic `S₃`-datum, the standard character
  `χ(Frob_p) = r(p) - 1` (`r(p)` = number of roots modulo `p`) is invisible: along twin primes,
  `∑ log p log(p+2) χ(Frob_p) χ(Frob_{p+2}) = o(x)`.
* `singularSeries_goldbach_eq`, `hlProb_goldbach_eq` (Theorem 2.18(i), Goldbach reciprocity):
  the Goldbach pattern `(n, N - n)` and the Hardy–Littlewood pattern `(n, n - N)` have the same
  singular series, and their Hardy–Littlewood laws modulo every `m` correspond under
  `(u₁, u₂) ↦ (u₁, -u₂)`.
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

/-! ### Non-abelian invisibility -/

/-- **The entangled integral of an invisible decoration vanishes.** -/
lemma integral_entangled_eq_zero (D : FrobeniusDatum) {d k : ℕ} (Ψ : LinearPattern d k)
    (f : Fin k → D.G → ℂ) (hc : ∀ i, Continuous (f i)) (j : Fin k)
    (hj : ∀ a, ∫ g, f j g ∂(D.cosetHaar a) = 0) :
    ∫ g, ∏ i, f i (g i) ∂(D.entangled Ψ) = 0 := by
  unfold FrobeniusDatum.entangled
  rw [integral_finsetSum_measure]
  · refine sum_eq_zero (fun a _ => ?_)
    rw [integral_smul_measure, integral_fintype_prod_eq_prod,
      prod_eq_zero (mem_univ j) (hj (a j)), smul_zero]
  · intro a _
    refine Integrable.smul_measure (Integrable.fintype_prod (fun i => ?_)) ENNReal.ofReal_ne_top
    exact (hc i).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- **Non-abelian invisibility, the AHH step** (Proposition 2.16(i)): under AHH, a decorated pattern
sum in which one decoration has mean zero on every coset of `ker α` is `o(x^d)`, uniformly as in
AHH. The proposition applies this to characters of irreducible representations that do not factor
through `α`; that these have mean zero on the cosets is the representation-theoretic step of its
proof, which is not formalized here. -/
theorem AHH_invisible (D : FrobeniusDatum) (hD : D.AHH) (d k : ℕ) (a : Fin k → Fin d → ℤ) (C : ℝ)
    (f : Fin k → D.G → ℂ) (hc : ∀ i, Continuous (f i)) (hcl : ∀ i, IsClassFunction (f i))
    (j : Fin k) (hj : ∀ a, ∫ g, f j g ∂(D.cosetHaar a) = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ b : Fin k → ℤ, (∀ i, |(b i : ℝ)| ≤ C * x) →
      (LinearPattern.mk a b).NonDegenerate →
      ∀ K : Set (Fin d → ℝ), Convex ℝ K → K ⊆ box d x →
        ‖D.decoratedSum ⟨a, b⟩ K f‖ ≤ ε * x ^ d := by
  intro ε hε
  obtain ⟨X₀, hX⟩ := hD d k a C f hc hcl ε hε
  refine ⟨X₀, fun x hx b hb hnd K hK hKb => ?_⟩
  have h := hX x hx b hb hnd K hK hKb
  unfold FrobeniusDatum.mainTerm at h
  rwa [integral_entangled_eq_zero D _ f hc j hj, mul_zero, sub_zero] at h

/-! ### The invisible character of a cubic datum -/

namespace S3

/-- The character of the 2-dimensional irreducible representation of `S₃`
(`χ(g) = #fixed points - 1`). -/
def stdChar (g : S3) : ℂ := if g = 1 then 2 else if g = c3 ∨ g = c3⁻¹ then -1 else 0

lemma stdChar_class : IsClassFunction stdChar := by
  have k1 : ∀ g h : S3, g * h * g⁻¹ = 1 ↔ h = 1 := by decide
  have k2 : ∀ g h : S3, (g * h * g⁻¹ = c3 ∨ g * h * g⁻¹ = c3⁻¹) ↔ (h = c3 ∨ h = c3⁻¹) := by decide
  intro g h
  unfold stdChar
  rw [if_congr (k1 g h) rfl rfl, if_congr (k2 g h) rfl rfl]

end S3

lemma stdChar_frob (c : Fin 3 → ℤ) (n : ℕ) :
    S3.stdChar (cubicFrob c n) =
      if cubicRootCount c n = 3 then 2 else if cubicRootCount c n = 0 then -1 else 0 := by
  by_cases h0 : cubicRootCount c n = 0
  · have hF : cubicFrob c n = S3.c3 := by unfold cubicFrob; rw [if_pos h0]
    have h1 : ¬ S3.c3 = 1 := by decide
    rw [hF, h0]; unfold S3.stdChar; simp [h1]
  · by_cases h3 : cubicRootCount c n = 3
    · have hF : cubicFrob c n = 1 := by unfold cubicFrob; rw [if_neg h0, if_pos h3]
      rw [hF, h3]; unfold S3.stdChar; simp
    · have hF : cubicFrob c n = S3.t := by unfold cubicFrob; rw [if_neg h0, if_neg h3]
      have ht : ¬ S3.t = 1 := by decide
      have ht' : ¬ (S3.t = S3.c3 ∨ S3.t = S3.c3⁻¹) := by decide
      rw [hF]; unfold S3.stdChar; rw [if_neg ht, if_neg ht', if_neg h3, if_neg h0]

section

variable {c : Fin 3 → ℤ} {q : ℕ} [Fact q.Prime] {hq : q ≠ 2} {S : Finset ℕ} {hS : q ∈ S}

lemma integral_stdChar_cosetHaar (a : ℤˣ) :
    ∫ g, S3.stdChar g ∂((cubicDatum c q hq S hS).cosetHaar a) = 0 := by
  rw [FrobeniusDatum.integral_cosetHaar]
  unfold FrobeniusDatum.cosetAvg
  rcases Int.units_eq_one_or a with rfl | rfl
  · have h : ∑ g ∈ (univ : Finset S3).filter (fun g => S3.sign g = 1), S3.stdChar g = 0 := by
      have e : (univ : Finset S3).filter (fun g => S3.sign g = 1) = {1, S3.c3, S3.c3⁻¹} := by decide
      have h1 : (1 : S3) ∉ ({S3.c3, S3.c3⁻¹} : Finset S3) := by decide
      have h2 : S3.c3 ∉ ({S3.c3⁻¹} : Finset S3) := by decide
      rw [e, sum_insert h1, sum_insert h2, sum_singleton]
      have n1 : ¬ S3.c3 = 1 := by decide
      have n2 : ¬ S3.c3⁻¹ = 1 := by decide
      unfold S3.stdChar
      simp only [n1, n2, ↓reduceIte, true_or, or_true]
      norm_num
    exact (div_eq_zero_iff.mpr (Or.inl h))
  · have h : ∑ g ∈ (univ : Finset S3).filter (fun g => S3.sign g = -1), S3.stdChar g = 0 := by
      refine sum_eq_zero (fun g hg => ?_)
      have hs : S3.sign g = -1 := (mem_filter.mp hg).2
      have key : ∀ g : S3, S3.sign g = -1 → ¬ g = 1 ∧ ¬ (g = S3.c3 ∨ g = S3.c3⁻¹) := by decide
      unfold S3.stdChar
      rw [if_neg (key g hs).1, if_neg (key g hs).2]
    exact (div_eq_zero_iff.mpr (Or.inl h))

/-- **BRH ⇒ invisibility of the standard character along twin primes.** For a cubic `S₃`-datum in
the context, with `w(3) = 2`, `w(0) = -1` and `w = 0` otherwise (so `w(r(p)) = r(p) - 1` for
`p ∉ S`),
`∑_{n ≤ x, n, n+2 ∉ S} ϑ(n) ϑ(n+2) w(r(n)) w(r(n+2)) = o(x)`. -/
theorem BRH_implies_twin_invisible_cubic (X : BRHContext) (hX : BRHConjecture X)
    (hD : cubicDatum c q hq S hS ∈ X.data) :
    Tendsto (fun x : ℕ => (∑ n ∈ range (x + 1),
        if n ∉ S ∧ n + 2 ∉ S then
          vartheta n * vartheta (n + 2) *
            ((if cubicRootCount c n = 3 then 2 else if cubicRootCount c n = 0 then -1 else 0) *
              (if cubicRootCount c (n + 2) = 3 then 2 else if cubicRootCount c (n + 2) = 0 then -1 else 0))
        else 0 : ℝ) / x) atTop (𝓝 0) := by
  set D := cubicDatum c q hq S hS
  have hAHH := (hX.1 D hD).2.2.1
  have hinv := AHH_invisible D hAHH 1 2 ![fun _ => 1, fun _ => 1] 1 ![S3.stdChar, S3.stdChar]
    (fun i => continuous_of_discreteTopology) (fun i => by fin_cases i <;> exact S3.stdChar_class) 0
    (fun a => integral_stdChar_cosetHaar a)
  have hnd := pairLP_nondegenerate 1 2 (Or.inl rfl) (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := hinv (ε / 2) (by linarith)
  refine ⟨⌈max X₀ 2⌉₊, fun x hx => ?_⟩
  have hxr : max X₀ 2 ≤ (x : ℝ) := Nat.ceil_le.mp hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hxr
  have hx0 : (0 : ℝ) < x := by linarith
  have hb : ∀ i, |((![0, 2] : Fin 2 → ℤ) i : ℝ)| ≤ 1 * x := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero, abs_zero]; positivity
    · show |((2 : ℤ) : ℝ)| ≤ 1 * x
      rw [Int.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]; exact hx2
  have h := hX₀ x (le_trans (le_max_left _ _) hxr) ![0, 2] hb hnd (seg x) (seg_convex x) seg_subset_box
  have e : D.decoratedSum ⟨![fun _ => 1, fun _ => 1], ![0, 2]⟩ (seg x) ![S3.stdChar, S3.stdChar] =
      D.decoratedSum (pairLP 1 2) (seg x) ![S3.stdChar, S3.stdChar] := rfl
  rw [e, decoratedSum_pair _ _ _ _ _ hx0.le, Nat.floor_natCast, pow_one] at h
  have e2 : (∑ m ∈ range (x + 1), if m ∉ D.S ∧ (1 * (m : ℤ) + 2).toNat ∉ D.S then
        (vartheta m : ℂ) * S3.stdChar (D.Φ m) *
        ((vartheta (1 * (m : ℤ) + 2) : ℂ) * S3.stdChar (D.Φ (1 * (m : ℤ) + 2).toNat)) else 0) =
      ((∑ n ∈ range (x + 1), if n ∉ S ∧ n + 2 ∉ S then vartheta n * vartheta (n + 2) *
        ((if cubicRootCount c n = 3 then 2 else if cubicRootCount c n = 0 then -1 else 0) *
          (if cubicRootCount c (n + 2) = 3 then 2 else if cubicRootCount c (n + 2) = 0 then -1 else 0))
        else 0 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl (fun m _ => ?_)
    have e3 : (1 * (m : ℤ) + 2).toNat = m + 2 := by omega
    have e4 : (1 * (m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    show (if m ∉ S ∧ (1 * (m : ℤ) + 2).toNat ∉ S then (vartheta m : ℂ) * S3.stdChar (cubicFrob c m) *
        ((vartheta (1 * (m : ℤ) + 2) : ℂ) * S3.stdChar (cubicFrob c (1 * (m : ℤ) + 2).toNat)) else 0) = _
    rw [stdChar_frob, stdChar_frob, e3, e4]
    split_ifs <;> push_cast <;> ring
  rw [e2, Complex.norm_real, Real.norm_eq_abs] at h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  have hεx := mul_pos hε hx0
  linarith

end

/-! ### Goldbach reciprocity -/

/-- **Goldbach reciprocity for singular series** (Theorem 2.18(i)): `𝔖(G_N) = 𝔖(T_N) = 𝔖(T_{-N})`,
where `G_N = (n, N - n)` and `T_h = (n, n + h)`. -/
theorem singularSeries_goldbach_eq (N : ℤ) :
    (pairLP (-1) N).singularSeries = (pairLP 1 N).singularSeries ∧
      (pairLP (-1) N).singularSeries = (pairLP 1 (-N)).singularSeries := by
  have hfac : ∀ (ε ε' c c' : ℤ), (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      (∀ ℓ : ℕ, ((ℓ : ℤ) ∣ c ↔ (ℓ : ℤ) ∣ c')) →
      (pairLP ε c).singularSeries = (pairLP ε' c').singularSeries := by
    intro ε ε' c c' hε hε' hdiv
    unfold LinearPattern.singularSeries
    congr 1
    funext y
    unfold LinearPattern.partialSingular
    refine prod_congr rfl (fun ℓ hℓ => ?_)
    have hp : ℓ.Prime := (mem_filter.mp hℓ).2
    rw [singularFactor_pairLP_eq ℓ hp ε c hε, singularFactor_pairLP_eq ℓ hp ε' c' hε',
      if_congr (hdiv ℓ) rfl rfl]
  exact ⟨hfac _ _ _ _ (Or.inr rfl) (Or.inl rfl) (fun _ => Iff.rfl),
    hfac _ _ _ _ (Or.inr rfl) (Or.inl rfl) (fun ℓ => (dvd_neg).symm)⟩

/-- **Goldbach reciprocity for Hardy–Littlewood laws** (Theorem 2.18(i)): for every modulus `m`,
`ν_{G_N}(c₁, c₂) = ν_{T_{-N}}(c₁, -c₂)`, i.e. `ν_{G_N} = (id × neg)_* ν_{T_{-N}}`. -/
theorem hlProb_goldbach_eq (N : ℤ) (m : ℕ) (c₁ c₂ : ZMod m) :
    (pairLP (-1) N).hlProb m ![c₁, c₂] = (pairLP 1 (-N)).hlProb m ![c₁, -c₂] := by
  unfold LinearPattern.hlProb
  have hv : ∀ n : Fin 1 → ZMod m, (pairLP 1 (-N)).evalMod m 1 n = -((pairLP (-1) N).evalMod m 1 n) := by
    intro n; rw [pairLP_evalMod1, pairLP_evalMod1]; push_cast; ring
  congr 2
  · refine Nat.card_congr (Equiv.subtypeEquivRight (fun n => ?_))
    simp only [Fin.forall_fin_two, pairLP_evalMod0, hv, Matrix.cons_val_zero, Matrix.cons_val_one,
      IsUnit.neg_iff, neg_inj]
  · refine Nat.card_congr (Equiv.subtypeEquivRight (fun n => ?_))
    simp only [Fin.forall_fin_two, pairLP_evalMod0, hv, IsUnit.neg_iff]

end BRH
