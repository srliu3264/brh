module

public import BRH.Deductions.GRH
public import BRH.Deductions.Dickson
public import BRH.Deductions.Polignac

/-!
# Solution: proofs of the advertised theorems

Comparator checks that each theorem below has exactly the type of its counterpart in
`Challenge.lean` and depends only on `propext`, `Quot.sound` and `Classical.choice`.

The definitions come from the library module `BRH.Statement`, of which `Challenge.lean` contains
a verbatim copy (kept in sync by `scripts/sync-challenge.py`). The proofs are in
`BRH.Deductions`:

* `Trivial`, `Cyclotomic`: the entangled Haar measures of the trivial and cyclotomic data;
* `Singular`, `Additive`, `Dickson`, `Polignac`: positivity of singular series and the counting
  arguments;
* `Mellin`, `RH`, `Bridge`, `GRH`: analytic continuation and the zero-free half-planes.
-/

@[expose] public section

open Filter Asymptotics

namespace BRH

/-! ### Consequences of the BRH Conjecture -/

theorem BRH_implies_RiemannHypothesis (X : BRHContext) (h : BRHConjecture X) :
    RiemannHypothesis :=
  RH_of_theta_bound (theta_bound_of_AHHStrong (h.1 trivialDatum X.trivial_mem).2.2.2)

theorem BRH_implies_GRH (X : BRHContext) (h : BRHConjecture X) : GRHDirichlet :=
  GRH_of_RH_and_twistedThetaBound (BRH_implies_RiemannHypothesis X h)
    (fun N _ χ hχ => thetaChi_isBigO_of_AHHStrong (h.1 (cycloDatum N) (X.cyclo_mem N)).2.2.2 χ hχ)

theorem BRH_implies_HardyLittlewoodAP (X : BRHContext) (h : BRHConjecture X) :
    HardyLittlewoodAP :=
  hardyLittlewoodAP_of_AHH_cyclo (fun m _ => (h.1 (cycloDatum m) (X.cyclo_mem m)).2.2.1)

theorem BRH_implies_Dickson (X : BRHContext) (h : BRHConjecture X) : DicksonConjecture :=
  dickson_of_HL (hardyLittlewood_of_AHH_trivial (h.1 trivialDatum X.trivial_mem).2.2.1)

theorem BRH_implies_PrimeTuples (X : BRHContext) (h : BRHConjecture X) :
    PrimeTuplesConjecture :=
  primeTuples_of_dickson (BRH_implies_Dickson X h)

theorem BRH_implies_TwinPrime (X : BRHContext) (h : BRHConjecture X) : TwinPrimeConjecture :=
  twinPrime_of_HL (hardyLittlewood_of_AHH_trivial (h.1 trivialDatum X.trivial_mem).2.2.1)

theorem BRH_implies_Polignac (X : BRHContext) (h : BRHConjecture X) : PolignacConjecture :=
  polignac_of_HL (hardyLittlewood_of_AHH_trivial (h.1 trivialDatum X.trivial_mem).2.2.1)

theorem BRH_implies_GoldbachForLargeEven (X : BRHContext) (h : BRHConjecture X) :
    GoldbachForLargeEven :=
  goldbach_of_HL (hardyLittlewood_of_AHH_trivial (h.1 trivialDatum X.trivial_mem).2.2.1)

/-! ### The classical reductions -/

theorem riemannHypothesis_of_theta_isBigO
    (h : ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε)) :
    RiemannHypothesis :=
  RH_of_theta_bound h

theorem grh_of_theta_isBigO
    (h₀ : ∀ ε : ℝ, 0 < ε → (fun x => Chebyshev.theta x - x) =O[atTop] fun x => x ^ (1 / 2 + ε))
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => thetaChi χ x) =O[atTop] fun x => x ^ (1 / 2 + ε)) :
    GRHDirichlet :=
  GRH_of_RH_and_twistedThetaBound (RH_of_theta_bound h₀) h

theorem dickson_of_hardyLittlewood (h : HardyLittlewoodConjecture) : DicksonConjecture :=
  dickson_of_HL h

theorem polignac_of_hardyLittlewood (h : HardyLittlewoodConjecture) : PolignacConjecture :=
  polignac_of_HL h

theorem goldbachForLargeEven_of_hardyLittlewood (h : HardyLittlewoodConjecture) :
    GoldbachForLargeEven :=
  goldbach_of_HL h

end BRH
