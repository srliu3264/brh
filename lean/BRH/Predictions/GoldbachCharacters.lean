module

public import BRH.Predictions.Structure

/-!
# Goldbach statistics of Dirichlet characters (Proposition 2.19)

For Dirichlet characters `η₁, η₂` modulo `m` and even `N ≡ 0 (mod m)`, AHH for the cyclotomic
datum gives

`∑_{p+q=N} log p log q η₁(p) η₂(q) / ∑_{p+q=N} log p log q → η₂(-1) 𝟙[η₁η₂ = 1]`

(`BRH_implies_goldbach_character_law`): Goldbach statistics are Hardy–Littlewood statistics twisted
by the archimedean sign `η₂(-1)`.
-/

@[expose] public section

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace BRH

/-- `∑_{n ≤ N, n, N - n ∤ m} ϑ(n) ϑ(N - n) η₁(n) η₂(N - n)`. -/
noncomputable def goldbachCharSum (m : ℕ) (η₁ η₂ : DirichletCharacter ℂ m) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), if n ∉ m.primeFactors ∧ N - n ∉ m.primeFactors then
    (vartheta n : ℂ) * vartheta ((N : ℤ) - n) * η₁ (n : ZMod m) * η₂ ((N - n : ℕ) : ZMod m) else 0

lemma ratio_close_complex {A I : ℂ} {B s x η : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hη : η ≤ 1 / 2)
    (hI : ‖I‖ ≤ 1) (hA : ‖A - ((s * x : ℝ) : ℂ) * I‖ ≤ η * x) (hB : |B - s * x| ≤ η * x) :
    ‖A / (B : ℂ) - I‖ ≤ 4 * η := by
  have hB0 : x / 2 ≤ B := by
    have := (abs_le.mp hB).1
    nlinarith
  have hBpos : 0 < B := by linarith
  have hη0 : 0 ≤ η := by
    by_contra hneg
    push_neg at hneg
    have := norm_nonneg (A - ((s * x : ℝ) : ℂ) * I)
    nlinarith
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
  have key : A / (B : ℂ) - I = (A - I * B) / B := by field_simp
  rw [key, norm_div, Complex.norm_real, Real.norm_of_nonneg hBpos.le, div_le_iff₀ hBpos]
  have h1 : ‖A - I * B‖ ≤ ‖A - ((s * x : ℝ) : ℂ) * I‖ + ‖I‖ * |s * x - B| := by
    calc ‖A - I * B‖ = ‖(A - ((s * x : ℝ) : ℂ) * I) + I * (((s * x - B : ℝ)) : ℂ)‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖A - ((s * x : ℝ) : ℂ) * I‖ + ‖I * (((s * x - B : ℝ)) : ℂ)‖ := norm_add_le _ _
      _ = ‖A - ((s * x : ℝ) : ℂ) * I‖ + ‖I‖ * |s * x - B| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖I‖ * |s * x - B| ≤ η * x := by
    rw [abs_sub_comm]
    calc ‖I‖ * |B - s * x| ≤ 1 * (η * x) := mul_le_mul hI hB (abs_nonneg _) zero_le_one
      _ = η * x := one_mul _
  nlinarith [mul_le_mul_of_nonneg_left hB0 hη0]

variable {m : ℕ} [NeZero m]

lemma cyclo_char_Φ (η : DirichletCharacter ℂ m) {n : ℕ} (hn : n ∉ m.primeFactors)
    (hv : vartheta n ≠ 0) : η (((cycloDatum m).Φ n : (ZMod m)ˣ) : ZMod m) = η (n : ZMod m) := by
  have hpos : 0 < vartheta n := lt_of_le_of_ne (vartheta_nonneg _) (Ne.symm hv)
  obtain ⟨-, hp⟩ := vartheta_pos hpos
  have hp' : n.Prime := by simpa using hp
  have hcop : Nat.Coprime n m := by
    rw [hp'.coprime_iff_not_dvd]
    intro hd
    exact hn (Nat.mem_primeFactors.mpr ⟨hp', hd, NeZero.ne m⟩)
  rw [cyclo_val_Φ hcop]

/-- The entangled integral of `η₁ ⊗ η₂` for the Goldbach pattern, `m ∣ N`. -/
lemma cyclo_integral_goldbach (η₁ η₂ : DirichletCharacter ℂ m) {N : ℕ} (hN : (m : ℤ) ∣ N) :
    ∫ g, ∏ i, (![fun u : (ZMod m)ˣ => η₁ (u : ZMod m), fun u : (ZMod m)ˣ => η₂ (u : ZMod m)] :
        Fin 2 → (ZMod m)ˣ → ℂ) i (g i) ∂((cycloDatum m).entangled (pairLP (-1) N)) =
      η₂ (-1) * if η₁ * η₂ = 1 then 1 else 0 := by
  rw [integral_entangled_cyclo]
  simp_rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := sum_hlProb_mul_one (pairLP (-1) N) m (fun v => η₁ (v 0) * η₂ (v 1))
  refine h.trans ?_
  have hN0 : ((N : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN
  simp only [pairLP_evalMod0, pairLP_evalMod1, hN0, add_zero, Int.cast_neg, Int.cast_one,
    neg_one_mul, IsUnit.neg_iff, Fin.forall_fin_two, and_self]
  -- transport the sums over `n : Fin 1 → ZMod m` with `n 0` a unit to sums over units
  have hsum : ∑ n ∈ (univ : Finset (Fin 1 → ZMod m)).filter (fun n => IsUnit (n 0)),
      η₁ (n 0) * η₂ (-n 0) = ∑ u : (ZMod m)ˣ, η₁ (u : ZMod m) * η₂ (-(u : ZMod m)) := by
    refine sum_nbij' (fun n => if h : IsUnit (n 0) then h.unit else 1)
      (fun u => fun _ => (u : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro n _; exact mem_univ _
    · intro u _; simp
    · intro n hn
      have h0 := (mem_filter.mp hn).2
      funext i; rw [Subsingleton.elim i 0]; simp [h0]
    · intro u _; simp [u.isUnit]
    · intro n hn
      have h0 := (mem_filter.mp hn).2
      simp [h0]
  have hcard : ((univ : Finset (Fin 1 → ZMod m)).filter (fun n => IsUnit (n 0))).card =
      Fintype.card (ZMod m)ˣ := by
    refine card_nbij' (fun n => if h : IsUnit (n 0) then h.unit else 1)
      (fun u => fun _ => (u : ZMod m)) ?_ ?_ ?_ ?_
    · intro n _; simp
    · intro u _; simp
    · intro n hn
      have h0 : IsUnit (n 0) := by simpa using hn
      funext i; rw [Subsingleton.elim i 0]; simp [h0]
    · intro u _; simp [u.isUnit]
  rw [hsum, hcard]
  have hneg : ∀ u : (ZMod m)ˣ, η₁ (u : ZMod m) * η₂ (-(u : ZMod m)) =
      η₂ (-1) * (η₁ * η₂) (u : ZMod m) := by
    intro u
    rw [MulChar.mul_apply, neg_eq_neg_one_mul (u : ZMod m), map_mul]; ring
  simp_rw [hneg]
  rw [← mul_sum, mul_div_assoc]
  congr 1
  have hc0 : (Fintype.card (ZMod m)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs with h1
  · rw [h1]
    simp_rw [MulChar.one_apply (Units.isUnit _)]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hc0]
  · rw [sum_units_char_eq_zero _ h1, zero_div]

/-- **BRH ⇒ the Goldbach law for Dirichlet characters** (Proposition 2.19): for even
`N ≡ 0 (mod m)`, `∑_{p+q=N} log p log q η₁(p) η₂(q) / ∑_{p+q=N} log p log q` tends to
`η₂(-1) 𝟙[η₁η₂ = 1]`. -/
theorem BRH_implies_goldbach_character_law (X : BRHContext) (hX : BRHConjecture X)
    (η₁ η₂ : DirichletCharacter ℂ m) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → m ∣ N →
      ‖goldbachCharSum m η₁ η₂ N /
          (goldbachSumWith (· ∉ m.primeFactors) (· ∉ m.primeFactors) N : ℂ) -
        η₂ (-1) * (if η₁ * η₂ = 1 then 1 else 0)‖ ≤ ε := by
  set D := cycloDatum m
  have hD := (hX.1 D (X.cyclo_mem m)).2.2.1
  set f₁ : (ZMod m)ˣ → ℂ := fun u => η₁ (u : ZMod m)
  set f₂ : (ZMod m)ˣ → ℂ := fun u => η₂ (u : ZMod m)
  have hcl : ∀ f : (ZMod m)ˣ → ℂ, IsClassFunction f := fun f g h => by
    rw [mul_comm g h, mul_assoc, mul_inv_cancel, mul_one]
  have hI : ‖η₂ (-1) * (if η₁ * η₂ = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖η₂ (-1)‖ ≤ 1 := DirichletCharacter.norm_le_one η₂ _
    have h2 : ‖(if η₁ * η₂ = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
    calc ‖η₂ (-1)‖ * ‖(if η₁ * η₂ = 1 then 1 else 0 : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  intro ε hε
  set η := min (ε / 4) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hη4 : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := AHH_pair D hD (-1) ![f₁, f₂]
    (fun i => continuous_of_discreteTopology) (fun i => hcl _) zero_le_one hη
  obtain ⟨X₂, hX₂⟩ := AHH_pair D hD (-1) ![fun _ => 1, fun _ => 1]
    (fun i => continuous_of_discreteTopology) (fun i => hcl _) zero_le_one hη
  refine ⟨⌈max (max X₁ X₂) 2⌉₊, fun N hN hev hmN => ?_⟩
  have hxr : max (max X₁ X₂) 2 ≤ (N : ℝ) := Nat.ceil_le.mp hN
  have hx0 : (0 : ℝ) < N := by linarith [le_max_right (max X₁ X₂) 2]
  have hN0 : (N : ℤ) ≠ 0 := by
    have : (0 : ℝ) < ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hx0
    exact_mod_cast this.ne'
  have hNev : Even (N : ℤ) := by exact_mod_cast hev
  have hnd := pairLP_nondegenerate (-1) N (Or.inr rfl) hN0
  have hS1 := (singularSeries_pairLP (-1) N (Or.inr rfl) hNev hN0).2
  have hb : |(((N : ℤ)) : ℝ)| ≤ 1 * ((N : ℤ) : ℝ) := by
    rw [one_mul]; exact le_of_eq (abs_of_nonneg (by rw [Int.cast_natCast]; exact hx0.le))
  have hxr' : max (max X₁ X₂) 2 ≤ ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hxr
  have hx0' : (0 : ℝ) ≤ ((N : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact hx0.le
  have eA := hX₁ ((N : ℤ) : ℝ) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxr') N hb hnd
  have eB := hX₂ ((N : ℤ) : ℝ) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxr') N hb hnd
  rw [decoratedSum_pair _ _ _ _ _ hx0'] at eA eB
  rw [Int.cast_natCast, Nat.floor_natCast] at eA eB
  -- the decorated sums
  have eA' : (∑ k ∈ range (N + 1), if k ∉ D.S ∧ (-1 * (k : ℤ) + N).toNat ∉ D.S then
      (vartheta k : ℂ) * f₁ (D.Φ k) * ((vartheta (-1 * (k : ℤ) + N) : ℂ) *
        f₂ (D.Φ (-1 * (k : ℤ) + N).toNat)) else 0) = goldbachCharSum m η₁ η₂ N := by
    unfold goldbachCharSum
    refine sum_congr rfl (fun k hk => ?_)
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e1 : (-1 * (k : ℤ) + N).toNat = N - k := by omega
    have e2 : (-1 * (k : ℤ) + N) = (N : ℤ) - k := by ring
    rw [e1, e2]
    show (if k ∉ m.primeFactors ∧ N - k ∉ m.primeFactors then (vartheta k : ℂ) * f₁ (D.Φ k) *
        ((vartheta ((N : ℤ) - k) : ℂ) * f₂ (D.Φ (N - k))) else 0) = _
    split_ifs with hS
    · by_cases hv1 : vartheta k = 0
      · simp [hv1]
      · by_cases hv2 : vartheta ((N : ℤ) - k) = 0
        · simp [hv2]
        · have hv2' : vartheta ((N - k : ℕ) : ℤ) ≠ 0 := by rwa [Nat.cast_sub hkN]
          simp only [f₁, f₂]
          rw [cyclo_char_Φ η₁ hS.1 hv1, cyclo_char_Φ η₂ hS.2 hv2']
          ring
    · rfl
  have eB' : (∑ k ∈ range (N + 1), if k ∉ D.S ∧ (-1 * (k : ℤ) + N).toNat ∉ D.S then
      (vartheta k : ℂ) * (fun _ => (1 : ℂ)) (D.Φ k) * ((vartheta (-1 * (k : ℤ) + N) : ℂ) *
        (fun _ => (1 : ℂ)) (D.Φ (-1 * (k : ℤ) + N).toNat)) else 0) =
      ((goldbachSumWith (· ∉ m.primeFactors) (· ∉ m.primeFactors) N : ℝ) : ℂ) := by
    unfold goldbachSumWith
    push_cast
    refine sum_congr rfl (fun k hk => ?_)
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e1 : (-1 * (k : ℤ) + N).toNat = N - k := by omega
    have e2 : (-1 * (k : ℤ) + N) = (N : ℤ) - k := by ring
    rw [e1, e2]
    show (if k ∉ m.primeFactors ∧ N - k ∉ m.primeFactors then (vartheta k : ℂ) * 1 *
        ((vartheta ((N : ℤ) - k) : ℂ) * 1) else 0) = _
    split_ifs <;> push_cast <;> ring
  rw [eA'] at eA
  rw [eB'] at eB
  unfold FrobeniusDatum.mainTerm at eA eB
  have hvol : (volume ((pairLP (-1) (N : ℤ)).Kplus (seg (N : ℝ)))).toReal = N := by
    have := volume_Kplus_goldbach (N := (N : ℤ)) (by positivity)
    simpa using this
  rw [cyclo_integral_goldbach η₁ η₂ (Int.natCast_dvd_natCast.mpr hmN), hvol] at eA
  rw [hvol] at eB
  have hone := cyclo_integral_goldbach (1 : DirichletCharacter ℂ m) 1 (Int.natCast_dvd_natCast.mpr hmN)
  have hfun : (fun u : (ZMod m)ˣ => (1 : DirichletCharacter ℂ m) (u : ZMod m)) = fun _ => 1 := by
    funext u; exact MulChar.one_apply u.isUnit
  have h1 : (1 : DirichletCharacter ℂ m) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [hfun, h1, mul_one, if_pos rfl, one_mul] at hone
  have hone' : ∫ g, ∏ i, (![fun _ => (1 : ℂ), fun _ => 1] : Fin 2 → (ZMod m)ˣ → ℂ) i (g i)
      ∂(D.entangled (pairLP (-1) N)) = 1 := hone
  rw [hone', mul_one, norm_real_sub] at eB
  have key := ratio_close_complex hS1 hx0 hη2 hI eA eB
  linarith

/-! ### The Hardy–Littlewood half -/

/-- `∑_{n ≤ x, n, n + h ∤ m} ϑ(n) ϑ(n + h) η₁(n) η₂(n + h)`. -/
noncomputable def hlCharSum (m : ℕ) (η₁ η₂ : DirichletCharacter ℂ m) (h : ℕ) (x : ℕ) : ℂ :=
  ∑ n ∈ range (x + 1), if n ∉ m.primeFactors ∧ n + h ∉ m.primeFactors then
    (vartheta n : ℂ) * vartheta (n + h) * η₁ (n : ZMod m) * η₂ ((n + h : ℕ) : ZMod m) else 0

/-- `∑_{n ≤ x, n, n + h ∤ m} ϑ(n) ϑ(n + h)`. -/
noncomputable def hlSum (m : ℕ) (h : ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ range (x + 1), if n ∉ m.primeFactors ∧ n + h ∉ m.primeFactors then
    vartheta n * vartheta (n + h) else 0

/-- The entangled integral of `η₁ ⊗ η₂` for the pattern `(n, n + h)`, `m ∣ h`. -/
lemma cyclo_integral_hl (η₁ η₂ : DirichletCharacter ℂ m) {h : ℕ} (hh : (m : ℤ) ∣ h) :
    ∫ g, ∏ i, (![fun u : (ZMod m)ˣ => η₁ (u : ZMod m), fun u : (ZMod m)ˣ => η₂ (u : ZMod m)] :
        Fin 2 → (ZMod m)ˣ → ℂ) i (g i) ∂((cycloDatum m).entangled (pairLP 1 h)) =
      if η₁ * η₂ = 1 then 1 else 0 := by
  rw [integral_entangled_cyclo]
  simp_rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs := sum_hlProb_mul_one (pairLP 1 h) m (fun v => η₁ (v 0) * η₂ (v 1))
  refine hs.trans ?_
  have hh0 : ((h : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  simp only [pairLP_evalMod0, pairLP_evalMod1, hh0, add_zero, Int.cast_one, one_mul,
    Fin.forall_fin_two, and_self]
  have hsum : ∑ n ∈ (univ : Finset (Fin 1 → ZMod m)).filter (fun n => IsUnit (n 0)),
      η₁ (n 0) * η₂ (n 0) = ∑ u : (ZMod m)ˣ, (η₁ * η₂) (u : ZMod m) := by
    refine sum_nbij' (fun n => if h : IsUnit (n 0) then h.unit else 1)
      (fun u => fun _ => (u : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro n _; exact mem_univ _
    · intro u _; simp
    · intro n hn
      have h0 := (mem_filter.mp hn).2
      funext i; rw [Subsingleton.elim i 0]; simp [h0]
    · intro u _; simp [u.isUnit]
    · intro n hn
      have h0 := (mem_filter.mp hn).2
      simp [h0, MulChar.mul_apply]
  have hcard : ((univ : Finset (Fin 1 → ZMod m)).filter (fun n => IsUnit (n 0))).card =
      Fintype.card (ZMod m)ˣ := by
    refine card_nbij' (fun n => if h : IsUnit (n 0) then h.unit else 1)
      (fun u => fun _ => (u : ZMod m)) ?_ ?_ ?_ ?_
    · intro n _; simp
    · intro u _; simp
    · intro n hn
      have h0 : IsUnit (n 0) := by simpa using hn
      funext i; rw [Subsingleton.elim i 0]; simp [h0]
    · intro u _; simp [u.isUnit]
  rw [hsum, hcard]
  have hc0 : (Fintype.card (ZMod m)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs with h1
  · rw [h1]
    simp_rw [MulChar.one_apply (Units.isUnit _)]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hc0]
  · rw [sum_units_char_eq_zero _ h1, zero_div]

/-- **BRH ⇒ the Hardy–Littlewood law for Dirichlet characters** (Proposition 2.19, second half):
for fixed even `h > 0` with `m ∣ h`, `∑ log p log(p+h) η₁(p) η₂(p+h) / ∑ log p log(p+h)`, both sums over
the primes `p ≤ x` with `p + h` prime, tends to `𝟙[η₁η₂ = 1]` — the Goldbach law without the
archimedean sign. -/
theorem BRH_implies_hl_character_law (X : BRHContext) (hX : BRHConjecture X)
    (η₁ η₂ : DirichletCharacter ℂ m) {h : ℕ} (hpos : 0 < h) (hev : Even h) (hmh : m ∣ h) :
    Tendsto (fun x : ℕ => hlCharSum m η₁ η₂ h x / (hlSum m h x : ℂ)) atTop
      (𝓝 (if η₁ * η₂ = 1 then 1 else 0)) := by
  set D := cycloDatum m
  have hD := (hX.1 D (X.cyclo_mem m)).2.2.1
  set f₁ : (ZMod m)ˣ → ℂ := fun u => η₁ (u : ZMod m)
  set f₂ : (ZMod m)ˣ → ℂ := fun u => η₂ (u : ZMod m)
  have hcl : ∀ f : (ZMod m)ˣ → ℂ, IsClassFunction f := fun f g k => by
    rw [mul_comm g k, mul_assoc, mul_inv_cancel, mul_one]
  have hI : ‖(if η₁ * η₂ = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hhev : Even (h : ℤ) := by exact_mod_cast hev
  have hnd := pairLP_nondegenerate 1 h (Or.inl rfl) hh0
  have hS1 := (singularSeries_pairLP 1 h (Or.inl rfl) hhev hh0).2
  have hmh' : (m : ℤ) ∣ h := Int.natCast_dvd_natCast.mpr hmh
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := min (ε / 8) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hη8 : η ≤ ε / 8 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := AHH_pair D hD 1 ![f₁, f₂]
    (fun i => continuous_of_discreteTopology) (fun i => hcl _) zero_le_one hη
  obtain ⟨X₂, hX₂⟩ := AHH_pair D hD 1 ![fun _ => 1, fun _ => 1]
    (fun i => continuous_of_discreteTopology) (fun i => hcl _) zero_le_one hη
  refine ⟨⌈max (max X₁ X₂) (h + 1)⌉₊, fun x hx => ?_⟩
  have hxr : max (max X₁ X₂) (h + 1) ≤ (x : ℝ) := Nat.ceil_le.mp hx
  have hxh : (h : ℝ) + 1 ≤ x := le_trans (le_max_right _ _) hxr
  have hx0 : (0 : ℝ) < x := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  have hb : |((h : ℤ) : ℝ)| ≤ 1 * x := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h), one_mul]; linarith
  have eA := hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxr) h hb hnd
  have eB := hX₂ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxr) h hb hnd
  rw [decoratedSum_pair _ _ _ _ _ hx0.le, Nat.floor_natCast] at eA eB
  have eA' : (∑ k ∈ range (x + 1), if k ∉ D.S ∧ (1 * (k : ℤ) + h).toNat ∉ D.S then
      (vartheta k : ℂ) * f₁ (D.Φ k) * ((vartheta (1 * (k : ℤ) + h) : ℂ) *
        f₂ (D.Φ (1 * (k : ℤ) + h).toNat)) else 0) = hlCharSum m η₁ η₂ h x := by
    unfold hlCharSum
    refine sum_congr rfl (fun k _ => ?_)
    have e1 : (1 * (k : ℤ) + h).toNat = k + h := by omega
    have e2 : (1 * (k : ℤ) + h) = ((k + h : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    show (if k ∉ m.primeFactors ∧ k + h ∉ m.primeFactors then (vartheta k : ℂ) * f₁ (D.Φ k) *
        ((vartheta ((k + h : ℕ) : ℤ) : ℂ) * f₂ (D.Φ (k + h))) else 0) = _
    split_ifs with hS
    · by_cases hv1 : vartheta k = 0
      · rw [hv1]; simp
      · by_cases hv2 : vartheta ((k : ℤ) + h) = 0
        · have hv2' : vartheta ((k + h : ℕ) : ℤ) = 0 := by push_cast; exact hv2
          rw [hv2', hv2]; simp
        · have hv2' : vartheta ((k + h : ℕ) : ℤ) ≠ 0 := by push_cast; exact hv2
          simp only [f₁, f₂]
          rw [cyclo_char_Φ η₁ hS.1 hv1, cyclo_char_Φ η₂ hS.2 hv2']
          push_cast; ring
    · rfl
  have eB' : (∑ k ∈ range (x + 1), if k ∉ D.S ∧ (1 * (k : ℤ) + h).toNat ∉ D.S then
      (vartheta k : ℂ) * (fun _ => (1 : ℂ)) (D.Φ k) * ((vartheta (1 * (k : ℤ) + h) : ℂ) *
        (fun _ => (1 : ℂ)) (D.Φ (1 * (k : ℤ) + h).toNat)) else 0) = ((hlSum m h x : ℝ) : ℂ) := by
    unfold hlSum
    push_cast
    refine sum_congr rfl (fun k _ => ?_)
    have e1 : (1 * (k : ℤ) + h).toNat = k + h := by omega
    have e2 : (1 * (k : ℤ) + h) = ((k + h : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    show (if k ∉ m.primeFactors ∧ k + h ∉ m.primeFactors then (vartheta k : ℂ) * 1 *
        ((vartheta ((k + h : ℕ) : ℤ) : ℂ) * 1) else 0) = _
    split_ifs <;> push_cast <;> ring
  rw [eA'] at eA
  rw [eB'] at eB
  unfold FrobeniusDatum.mainTerm at eA eB
  have hvol := volume_Kplus_hl (h := (h : ℤ)) (by exact_mod_cast hpos) hx0.le
  rw [cyclo_integral_hl η₁ η₂ hmh', hvol] at eA
  have hone := cyclo_integral_hl (1 : DirichletCharacter ℂ m) 1 hmh'
  have hfun : (fun u : (ZMod m)ˣ => (1 : DirichletCharacter ℂ m) (u : ZMod m)) = fun _ => 1 := by
    funext u; exact MulChar.one_apply u.isUnit
  rw [hfun, mul_one, if_pos rfl] at hone
  have hone' : ∫ g, ∏ i, (![fun _ => (1 : ℂ), fun _ => 1] : Fin 2 → (ZMod m)ˣ → ℂ) i (g i)
      ∂(D.entangled (pairLP 1 h)) = 1 := hone
  rw [hone', hvol, mul_one, norm_real_sub] at eB
  have key := ratio_close_complex hS1 hx0 hη2 hI eA eB
  rw [dist_eq_norm]
  linarith

end BRH
