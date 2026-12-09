module

public import Solution
public import BRH.Main
public import BRH.Predictions.GoldbachCharacters
public import BRH.Predictions.Lefschetz

/-!
Axiom audit: every advertised theorem (proved in `Solution.lean`) and every further consequence
(in `BRH.Main`), and every prediction and structural theorem (in `BRH.Predictions`), depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

#print axioms BRH.BRH_implies_RiemannHypothesis
#print axioms BRH.BRH_implies_GRH
#print axioms BRH.BRH_implies_HardyLittlewoodAP
#print axioms BRH.BRH_implies_Dickson
#print axioms BRH.BRH_implies_PrimeTuples
#print axioms BRH.BRH_implies_TwinPrime
#print axioms BRH.BRH_implies_Polignac
#print axioms BRH.BRH_implies_GoldbachForLargeEven
#print axioms BRH.riemannHypothesis_of_theta_isBigO
#print axioms BRH.grh_of_theta_isBigO
#print axioms BRH.dickson_of_hardyLittlewood
#print axioms BRH.polignac_of_hardyLittlewood
#print axioms BRH.goldbachForLargeEven_of_hardyLittlewood
#print axioms BRH.BRH_implies_HardyLittlewood
#print axioms BRH.BRH_implies_BatemanHorn
#print axioms BRH.BRH_implies_MontgomeryPairCorrelation
#print axioms BRH.BRH_implies_KatzSarnak
#print axioms BRH.BRH_implies_ChebotarevSatoTate
#print axioms BRH.BRH_implies_SchinzelH_of_positive_constants
#print axioms BRH.BRH_implies_twin_root_law_11a1
#print axioms BRH.BRH_implies_twin_split_law_23
#print axioms BRH.BRH_implies_goldbach_root_law_11a1
#print axioms BRH.BRH_implies_goldbach_split_law_23
#print axioms BRH.BRH_implies_twin_invisible_cubic
#print axioms BRH.twin_law_of_AHH
#print axioms BRH.goldbach_law_of_AHH
#print axioms BRH.AHH_invisible
#print axioms BRH.singularSeries_goldbach_eq
#print axioms BRH.hlProb_goldbach_eq
#print axioms BRH.BRH_implies_goldbach_character_law
#print axioms BRH.BRH_implies_hl_character_law
#print axioms BRH.lefschetz_error_bound
#print axioms BRH.cohomological_AHH_error
#print axioms BRH.cohomological_AHH_threshold
#print axioms BRH.cohomological_AHH_implies_AHH
