/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.PolynomialCoefficients

set_option autoImplicit false
namespace SingularPerturbation.Taylor
open Polynomial
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The order-`j` input is the unnormalized `j`-linear derivative. -/
abbrev ScalarJet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ

/-- Polynomial for one multilinear order, recursing on the first positive-weight slot.
The zero-slot call is the empty partition; no tuples of partitions are materialized. -/
noncomputable def weightedPoly (N : ℕ) (Z : ℕ → V) :
    {j : ℕ} → ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ → ℝ[X]
  | 0, L => C (L fun i => Fin.elim0 i)
  | _j + 1, L => ∑ i ∈ Finset.range N, X ^ (i + 1) * weightedPoly N Z (L.curryLeft (Z (i + 1)))

/-- The formal increment uses only positive powers. -/
noncomputable def jetIncrement (N : ℕ) (Z : ℕ → V) (s : ℝ) : V :=
  ∑ i ∈ Finset.range N, s ^ (i + 1) • Z (i + 1)

theorem eval_weightedPoly (N : ℕ) (Z : ℕ → V) (s : ℝ) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    (weightedPoly N Z L).eval s = L (fun _ => jetIncrement N Z s) := by
  induction j with
  | zero =>
    rw [weightedPoly, eval_C]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ j ih =>
    simp only [weightedPoly, eval_finsetSum, eval_mul, eval_pow, eval_X, ih]
    rw [show (fun _ : Fin (j + 1) => jetIncrement N Z s) =
        Fin.cons (jetIncrement N Z s) (fun _ : Fin j => jetIncrement N Z s) by
      funext i; exact Fin.cases (by rfl) (fun _ => rfl) i, ← ContinuousMultilinearMap.curryLeft_apply]
    simp [jetIncrement, map_sum, map_smul]

private theorem coeff_weightedPoly_succ {j N k : ℕ} (hk : k ≤ N) (Z : ℕ → V)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => V) ℝ) :
    (weightedPoly N Z L).coeff k = ∑ i ∈ Finset.range k,
      (weightedPoly N Z (L.curryLeft (Z (i + 1)))).coeff (k - (i + 1)) := by
  rw [weightedPoly, finsetSum_coeff]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hk)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_X_pow_mul', ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
  · intro i _ hi
    rw [coeff_X_pow_mul', ite_eq_right (by simpa only [Finset.mem_range, Nat.succ_le_iff] using hi)]

/-- `j` positive weights cannot sum to less than `j`. -/
theorem coeff_weightedPoly_eq_zero {j N k : ℕ} (hk : k < j) (Z : ℕ → V)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    (weightedPoly N Z L).coeff k = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rw [weightedPoly, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_X_pow_mul']
    split
    · apply ih
      omega
    · rfl

private theorem coeff_weightedPoly_congr {j N N' k : ℕ} (hN : k ≤ N) (hN' : k ≤ N')
    {Z Z' : ℕ → V} (hZ : ∀ i, 0 < i → i ≤ k → Z i = Z' i)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    (weightedPoly N Z L).coeff k = (weightedPoly N' Z' L).coeff k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [coeff_weightedPoly_succ hN, coeff_weightedPoly_succ hN']
    apply Finset.sum_congr rfl
    intro i hi
    rw [hZ _ (by omega) (Finset.mem_range.mp hi)]
    apply ih (by omega) (by omega)
    exact fun a ha hak => hZ a ha (by omega)

/-- Finite Taylor polynomial after substitution, with independent input and derivative cutoffs. -/
noncomputable def compPolynomial (N m : ℕ) (J : ScalarJet V) (Z : ℕ → V) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), C ((j.factorial : ℝ)⁻¹) * weightedPoly N Z (J j)

/-- The degree-`k` coefficient; slots beyond degree `k` need not be supplied. -/
noncomputable def compCoeff (k : ℕ) (J : ScalarJet V) (Z : ℕ → V) : ℝ :=
  (compPolynomial k k J Z).coeff k

theorem eval_compPolynomial (N m : ℕ) (J : ScalarJet V) (Z : ℕ → V) (s : ℝ) :
    (compPolynomial N m J Z).eval s =
      ∑ j ∈ Finset.range (m + 1), J j (fun _ => jetIncrement N Z s) / (j.factorial : ℝ) := by
  simp [compPolynomial, eval_finsetSum, eval_weightedPoly, div_eq_mul_inv, mul_comm]

/-- Both cutoffs may exceed `k` without altering its coefficient. -/
theorem compCoeff_truncation {N m k : ℕ} (hN : k ≤ N) (hm : k ≤ m) (J : ScalarJet V) (Z : ℕ → V) :
    (compPolynomial N m J Z).coeff k = compCoeff k J Z := by
  simp only [compCoeff, compPolynomial, finsetSum_coeff, coeff_C_mul]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hm))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [coeff_weightedPoly_congr hN le_rfl (fun _ _ _ => rfl)]
  · intro j _ hj
    rw [coeff_weightedPoly_eq_zero (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj), mul_zero]

/-- Only derivative orders and strictly positive increment slots at most `k` are read. -/
theorem compCoeff_dependsOnlyLE {k : ℕ} {J J' : ScalarJet V} {Z Z' : ℕ → V}
    (hJ : ∀ j ≤ k, J j = J' j) (hZ : ∀ i, 0 < i → i ≤ k → Z i = Z' i) :
    compCoeff k J Z = compCoeff k J' Z' := by
  simp only [compCoeff, compPolynomial, finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hJ j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    coeff_weightedPoly_congr le_rfl le_rfl hZ]

private theorem coeff_weightedPoly_congr_below_top {j k : ℕ} (hj : 2 ≤ j)
    {Z Z' : ℕ → V} (hZ : ∀ i, 0 < i → i < k → Z i = Z' i)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    (weightedPoly k Z L).coeff k = (weightedPoly k Z' L).coeff k := by
  cases j with
  | zero => omega
  | succ j =>
    rw [coeff_weightedPoly_succ le_rfl, coeff_weightedPoly_succ le_rfl]
    apply Finset.sum_congr rfl
    intro i hi
    have hik := Finset.mem_range.mp hi
    obtain h | h : i + 1 < k ∨ i + 1 = k := by omega
    · rw [hZ _ (by omega) h]
      apply coeff_weightedPoly_congr (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact fun a ha hak => hZ a ha (by omega)
    · rw [h, Nat.sub_self, coeff_weightedPoly_eq_zero (by omega), coeff_weightedPoly_eq_zero (by omega)]

private theorem coeff_weightedPoly_one {k : ℕ} (hk : 0 < k) (Z : ℕ → V)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ℝ) :
    (weightedPoly k Z L).coeff k = L (fun _ => Z k) := by
  rw [coeff_weightedPoly_succ le_rfl, Finset.sum_eq_single (k - 1)]
  · have h : k - 1 + 1 = k := by omega
    rw [h, Nat.sub_self, weightedPoly, coeff_C_zero, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  · intro i hi hne
    rw [weightedPoly, coeff_C, ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
  · simp [Finset.mem_range, show k - 1 < k by omega]

/-- Adding `w` to the top slot changes the coefficient only by the first derivative on `w`. -/
theorem compCoeff_add_top {k : ℕ} (hk : 0 < k) (J : ScalarJet V) (Z : ℕ → V) (w : V) :
    compCoeff k J (Function.update Z k (Z k + w)) = compCoeff k J Z + J 1 (fun _ => w) := by
  classical
  let Z' := Function.update Z k (Z k + w)
  change compCoeff k J Z' = compCoeff k J Z + _
  simp only [compCoeff, compPolynomial, finsetSum_coeff, coeff_C_mul]
  have h1 : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h1]
  have he : (∑ j ∈ (Finset.range (k + 1)).erase 1,
      (j.factorial : ℝ)⁻¹ * (weightedPoly k Z' (J j)).coeff k) =
      ∑ j ∈ (Finset.range (k + 1)).erase 1, (j.factorial : ℝ)⁻¹ * (weightedPoly k Z (J j)).coeff k := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    by_cases hz : j = 0
    · subst j; rfl
    · rw [coeff_weightedPoly_congr_below_top (by omega)]
      exact fun i _ hi => Function.update_of_ne (by omega : i ≠ k) ..
  rw [he, coeff_weightedPoly_one hk, coeff_weightedPoly_one hk]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Z', Function.update_self, add_assoc]
  congr 1
  have h := (J 1).map_update_add (fun _ => (0 : V)) 0 (Z k) w
  have heq (a : V) : Function.update (fun _ : Fin 1 => (0 : V)) 0 a = fun _ => a := by
    funext i
    fin_cases i
    exact Function.update_self ..
  simpa only [heq] using h

/-- Regression at two: exactly `(2)`, and `(1,1)` with the reciprocal factorial. -/
theorem compCoeff_two (J : ScalarJet V) (Z : ℕ → V) :
    compCoeff 2 J Z = J 1 (fun _ => Z 2) + J 2 (fun _ => Z 1) / 2 := by
  simp only [compCoeff, compPolynomial, finsetSum_coeff, coeff_C_mul]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [coeff_weightedPoly_one (by decide), weightedPoly, coeff_C, ite_eq_right (by decide)]
  rw [coeff_weightedPoly_succ (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [coeff_weightedPoly_succ (by decide), coeff_weightedPoly_eq_zero (by decide : 2 - (1 + 1) < 1)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, one_mul, mul_one, add_zero,
    weightedPoly, ContinuousMultilinearMap.curryLeft_apply]
  rw [show Fin.cons (Z 1) (Fin.cons (Z 1) (fun i => Fin.elim0 i)) = (fun _ : Fin 2 => Z 1) by
    funext i; fin_cases i <;> rfl]
  norm_num [div_eq_mul_inv, mul_comm]

end SingularPerturbation.Taylor
