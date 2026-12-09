module

public import BRH.Deductions.GRH
public import BRH.Deductions.Dickson

/-!
# Further consequences of the BRH Conjecture

The advertised theorems (the Riemann Hypothesis, GRH for Dirichlet `L`-functions, Hardy–Littlewood
in arithmetic progressions, Dickson, prime `k`-tuples, Polignac, twin primes, large Goldbach, and
the classical reductions behind them) are stated in `Challenge.lean` and proved in `Solution.lean`.

This file records the remaining consequences, which are not advertised because they are immediate:

* the Hardy–Littlewood conjecture (AHH for the trivial datum, after computing its entangled
  measure); it is also the case `m = 1` of the advertised version in arithmetic progressions;
* instances, i.e. projections of the statement: Bateman–Horn, Montgomery's pair correlation
  conjecture, the Katz–Sarnak `1`-level density for the harmonic families of the context, and
  the Chebotarev–Sato–Tate law for the data of the context;
* conditional: Schinzel's Hypothesis H, given that the Bateman–Horn constants of admissible
  patterns are positive. For linear polynomials this positivity is proved (it is the Dickson case);
  in general it is a theorem whose proof needs the prime ideal theorem for number fields, which is
  not in Mathlib.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace BRH

/-! ### Further conjectures, used only by the theorems in this file -/

/-- Goldbach's conjecture. -/
def GoldbachConjecture : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n

namespace PolyPattern

variable {k : ℕ} (P : PolyPattern k)

/-- Schinzel's admissibility condition. -/
def Admissible : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ∀ i, ¬ ((ℓ : ℤ) ∣ (P.f i).eval n)

end PolyPattern

/-- Schinzel's Hypothesis H. -/
def SchinzelH : Prop :=
  ∀ (k : ℕ) (P : PolyPattern k), P.Valid → P.Admissible →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, 0 < (P.f i).eval (n : ℤ) ∧ ((P.f i).eval (n : ℤ)).natAbs.Prime

/-- Montgomery's pair correlation conjecture for the zeros of `ζ`. -/
def MontgomeryPairCorrelation : Prop := zetaZeros.GUEPairCorrelation

/-- The Chebotarev–Sato–Tate law in progressions for a datum. -/
def ChebotarevSatoTate (D : FrobeniusDatum) : Prop := D.FD2

variable (X : BRHContext)

theorem BRH_implies_HardyLittlewood (h : BRHConjecture X) : HardyLittlewoodConjecture :=
  hardyLittlewood_of_AHH_trivial (h.1 trivialDatum X.trivial_mem).2.2.1

theorem BRH_implies_BatemanHorn (h : BRHConjecture X) : BatemanHorn := h.2.2.1

theorem BRH_implies_MontgomeryPairCorrelation (h : BRHConjecture X) :
    MontgomeryPairCorrelation :=
  h.2.2.2.2.1 trivialDatum X.trivial_mem zetaZeros X.zeta_mem

theorem BRH_implies_KatzSarnak (h : BRHConjecture X) {D : FrobeniusDatum} (hD : D ∈ X.data)
    {F : LFamily} (hF : F ∈ X.harmonic D) : F.KatzSarnak :=
  (h.2.2.2.1 D hD F hF).1

theorem BRH_implies_ChebotarevSatoTate (h : BRHConjecture X) {D : FrobeniusDatum}
    (hD : D ∈ X.data) : ChebotarevSatoTate D :=
  (h.1 D hD).2.1

/-- Bateman–Horn with a positive constant gives infinitely many simultaneous prime values. -/
theorem infinitely_many_prime_values_of_BatemanHorn (hBH : BatemanHorn) {k : ℕ}
    (P : PolyPattern k) (hP : P.Valid) (hpos : 0 < P.constant) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i, 0 < (P.f i).eval (n : ℤ) ∧ ((P.f i).eval (n : ℤ)).natAbs.Prime := by
  by_contra hcon
  push_neg at hcon
  have hterm : ∀ n : ℕ, N < n → ∏ i, vartheta ((P.f i).eval (n : ℤ)) = 0 := by
    intro n hn
    obtain ⟨i, hi⟩ := hcon n hn
    apply prod_eq_zero (mem_univ i)
    unfold vartheta
    rw [if_neg (fun h => hi h.1 h.2)]
  have hconst : ∀ x : ℕ, N ≤ x → P.primeSum x = P.primeSum N := by
    intro x hx
    unfold PolyPattern.primeSum
    refine (sum_subset (Icc_subset_Icc le_rfl hx) (fun n hn hn' => hterm n ?_)).symm
    simp only [mem_Icc, not_and, not_le] at hn hn'
    exact hn' hn.1
  have h2 : Tendsto (fun x : ℕ => P.primeSum x / x) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (P.primeSum N)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with x hx
    rw [hconst x hx]
  have := tendsto_nhds_unique (hBH k P hP) h2
  linarith

/-- **Schinzel's Hypothesis H follows from BRH**, given positivity of the Bateman–Horn constants
of admissible patterns. -/
theorem BRH_implies_SchinzelH_of_positive_constants (h : BRHConjecture X)
    (hpos : ∀ (k : ℕ) (P : PolyPattern k), P.Valid → P.Admissible → 0 < P.constant) : SchinzelH :=
  fun k P hP hadm N =>
    infinitely_many_prime_values_of_BatemanHorn (BRH_implies_BatemanHorn X h) P hP
      (hpos k P hP hadm) N

end BRH
