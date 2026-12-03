/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.TaylorComposition
import SingularPerturbation.Analysis.TaylorOnSegment

set_option autoImplicit false
namespace SingularPerturbation.Taylor
open Polynomial Set
open scoped ContDiff BigOperators

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem degree_weighted (N : ℕ) (Z : ℕ → V) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    (weightedPoly N Z L).natDegree ≤ N * j := by
  induction j with
  | zero => simp [weightedPoly]
  | succ j ih =>
    rw [weightedPoly, Nat.mul_succ]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have hiN : i + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (Nat.add_le_add hiN (ih _)).trans_eq (Nat.add_comm _ _)

private theorem coeff_weighted_bound {N j k : ℕ} {Z : ℕ → V} {d : ℝ} (hd : 0 ≤ d)
    (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ) :
    |(weightedPoly N Z L).coeff k| ≤ ‖L‖ * (N * d) ^ j := by
  induction j generalizing k with
  | zero =>
    simp only [weightedPoly, coeff_C, pow_zero, mul_one]
    split
    · have hp : (∏ i : Fin 0, ‖(Fin.elim0 i : V)‖) = 1 := Finset.prod_eq_one fun i _ => Fin.elim0 i
      simpa only [Real.norm_eq_abs, hp, mul_one] using (L.le_opNorm fun i => Fin.elim0 i)
    · simpa only [abs_zero] using norm_nonneg L
  | succ j ih =>
    rw [weightedPoly, finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range N, ‖L‖ * d * (N * d) ^ j := by
        apply Finset.sum_le_sum
        intro i hi
        rw [coeff_X_pow_mul']
        split
        · refine (ih _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact (L.curryLeft.le_opNorm _).trans (by
            rw [ContinuousMultilinearMap.curryLeft_norm]
            exact mul_le_mul_of_nonneg_left (hZ i hi) (norm_nonneg L))
        · simp only [abs_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]; ring

private theorem increment_bound {N : ℕ} {Z : ℕ → V} {s d : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d) :
    ‖jetIncrement N Z s‖ ≤ N * d * s := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range N, s * d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs _), pow_succ]
      have hi' : s ^ i * s ≤ s := (mul_le_mul_of_nonneg_right (pow_le_one₀ hs hs1) hs).trans_eq (one_mul _)
      exact mul_le_mul hi' (hZ i hi) (norm_nonneg _) hs
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem inv_factorial_le_one (j : ℕ) : (j.factorial : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)

private theorem weighted_coeff_tail {N m k : ℕ} (hk : 0 < k) {J : ScalarJet V}
    {Z : ℕ → V} {M d w : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hJ : ∀ j ≤ m, ‖J j‖ ≤ M) (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d * w) :
    |(compPolynomial N m J Z).coeff k| ≤ (∑ j ∈ Finset.range (m + 1), M * (N * d) ^ j) * w := by
  rw [compPolynomial, finsetSum_coeff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [coeff_C_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_factorial_le_one j)).trans ?_
  cases j with
  | zero =>
    rw [weightedPoly, coeff_C, ite_eq_right (Nat.ne_of_gt hk), abs_zero]
    positivity
  | succ j =>
    have hp : w ^ (j + 1) ≤ w := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hw hw1) hw).trans_eq (one_mul _)
    calc
      _ ≤ ‖J (j + 1)‖ * (N * (d * w)) ^ (j + 1) := coeff_weighted_bound (mul_nonneg hd hw) hZ _
      _ = (‖J (j + 1)‖ * (N * d) ^ (j + 1)) * w ^ (j + 1) := by rw [← mul_assoc, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hJ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (by positivity)) hp (by positivity) (by positivity)

private theorem degree_comp (N m : ℕ) (J : ScalarJet V) (Z : ℕ → V) :
    (compPolynomial N m J Z).natDegree ≤ N * m + m := by
  rw [compPolynomial]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact (degree_weighted N Z _).trans ((Nat.mul_le_mul_left N (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Nat.le_add_right ..))

private theorem formal_tail {N m : ℕ} {J : ScalarJet V} {Z : ℕ → V} {s M d w : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hNm : m ≤ N) (hJ : ∀ j ≤ m, ‖J j‖ ≤ M)
    (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d * w) :
    |(compPolynomial N m J Z).eval s - evalN m (fun k => compCoeff k J Z) s| ≤
      ((N * m : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 1), M * (N * d) ^ j) * (s ^ (m + 1) * w) := by
  let p := compPolynomial N m J Z
  have hc : evalN m p.coeff s = evalN m (fun k => compCoeff k J Z) s :=
    evalN_congr_le (fun _ hk => compCoeff_truncation (hk.trans hNm) hk J Z) s
  rw [eval_split_at p s (N := m) (degree_comp N m J Z) (Nat.le_add_left ..), Nat.add_sub_cancel,
    hc, add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
  · have hb := Finset.abs_sum_le_sum_abs (fun i => s ^ i * p.coeff (m + 1 + i)) (Finset.range (N * m))
    have hsum : (∑ i ∈ Finset.range (N * m), |s ^ i * p.coeff (m + 1 + i)|) ≤
        ((N * m : ℕ) : ℝ) * ((∑ j ∈ Finset.range (m + 1), M * (N * d) ^ j) * w) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range (N * m), (∑ j ∈ Finset.range (m + 1), M * (N * d) ^ j) * w := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs1)).trans
            (weighted_coeff_tail (by omega) hM hd hw hw1 hJ hZ)
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      _ ≤ s ^ (m + 1) * _ := mul_le_mul_of_nonneg_left (hb.trans hsum) (pow_nonneg hs _)
      _ = _ := by ring

/-- Constant in the true segment error; depends only on the two cutoffs and the three caps. -/
noncomputable def segmentErrorConstant (N m : ℕ) (M d e : ℝ) : ℝ :=
  M * (N * d + e) ^ (m + 1) +
    (∑ j ∈ Finset.range (m + 1), M * j * (N * d + e) ^ (j - 1) * e) +
    ((N * m : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 1), M * (N * d) ^ j)

/-- Actual-segment Taylor, replacement of its true increment, and formal truncation.
The weight is shared by the increment slots and the increment remainder. -/
theorem segment_comp_remainder_weighted {K : Set V} {F : V → ℝ} {a b R : V}
    {N m : ℕ} {Z : ℕ → V} {s M d e w : ℝ}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hF : ContDiffOn ℝ (m + 1) F K) (hJ : ∀ j ≤ m + 1, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ j F K z‖ ≤ M)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hNm : m ≤ N)
    (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d * w)
    (hR : ‖R‖ ≤ e * (s ^ (m + 1) * w)) (hΔ : b - a = jetIncrement N Z s + R) :
    |F b - evalN m (fun k => compCoeff k (fun j => iteratedFDerivWithin ℝ j F K a) Z) s| ≤
      segmentErrorConstant N m M d e * (s ^ (m + 1) * w) := by
  let J : ScalarJet V := fun j => iteratedFDerivWithin ℝ j F K a
  let I := jetIncrement N Z s
  let U := (N : ℝ) * d + e
  let q := s ^ (m + 1) * w
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hI : ‖I‖ ≤ N * d * (s * w) := by
    simpa only [show (N : ℝ) * (d * w) * s = N * d * (s * w) by ring] using
      increment_bound hs hs1 hZ
  have hsw : 0 ≤ s * w := mul_nonneg hs hw
  have hsw1 : s * w ≤ 1 := (mul_le_of_le_one_left hw hs1).trans hw1
  have hqs : q ≤ s * w := by
    apply mul_le_mul_of_nonneg_right _ hw
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hs hs1) hs).trans_eq (one_mul _)
  have hΔbd : ‖b - a‖ ≤ U * (s * w) := by
    rw [hΔ]
    exact (norm_add_le ..).trans (by dsimp [U]; rw [add_mul]; exact add_le_add hI (hR.trans (mul_le_mul_of_nonneg_left hqs he)))
  have hmax : max ‖b - a‖ ‖I‖ ≤ U := max_le
    (hΔbd.trans (mul_le_of_le_one_right hU hsw1))
    (hI.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) hsw).trans (mul_le_of_le_one_right hU hsw1)))
  let T := ∑ j ∈ Finset.range (m + 1), J j (fun _ => b - a) / (j.factorial : ℝ)
  let p := compPolynomial N m J Z
  have hT : |F b - T| ≤ (M * U ^ (m + 1)) * q := by
    refine (SingularPerturbation.Taylor.taylor_bound_on_segment (n := m) hK hu ha hb hF (hJ _ le_rfl)).trans ?_
    have hfact : 1 ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    refine (div_le_self (by positivity) hfact).trans ?_
    have hwp : w ^ (m + 1) ≤ w := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hw hw1) hw).trans_eq (one_mul _)
    calc
      _ ≤ M * (U * (s * w)) ^ (m + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔbd _) hM
      _ = (M * U ^ (m + 1)) * (s ^ (m + 1) * w ^ (m + 1)) := by rw [mul_pow, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwp (pow_nonneg hs _)) (by positivity)
  have hchange : |T - p.eval s| ≤
      (∑ j ∈ Finset.range (m + 1), M * j * U ^ (j - 1) * e) * q := by
    dsimp only [T, p]
    rw [eval_compPolynomial, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro j hj
    have hjm : j ≤ m + 1 := (Finset.mem_range.mp hj).le
    have hdiff := (J j).norm_image_sub_le (fun _ => b - a) (fun _ => I)
    have hpi (v : V) : ‖fun _ : Fin j => v‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun _ => le_rfl
    have hmax' : max ‖fun _ : Fin j => b - a‖ ‖fun _ : Fin j => I‖ ≤ U :=
      (max_le_max (hpi _) (hpi _)).trans hmax
    have hR' : ‖(fun _ : Fin j => b - a) - (fun _ : Fin j => I)‖ ≤ e * q := by
      have heq : b - a - I = R := by rw [hΔ]; exact add_sub_cancel_left _ _
      simpa only [Pi.sub_def, heq] using (hpi R).trans hR
    simp only [Fintype.card_fin, Real.norm_eq_abs] at hdiff
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ))]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j)).trans (hdiff.trans ?_)
    rw [mul_assoc (M * (j : ℝ) * U ^ (j - 1)) e q]
    gcongr
    · exact hJ j hjm a ha
  have hp := formal_tail hs hs1 hM hd hw hw1 hNm (fun j hj => hJ j (hj.trans (Nat.le_succ m)) a ha) hZ
  change |F b - evalN m (fun k => compCoeff k J Z) s| ≤ _
  calc
    _ ≤ |F b - T| + |T - p.eval s| + |p.eval s - evalN m (fun k => compCoeff k J Z) s| := by
      exact (abs_sub_le (F b) (p.eval s) _).trans (add_le_add_left (abs_sub_le _ T _) _)
    _ ≤ _ := by
      simp only [segmentErrorConstant, add_mul]
      exact add_le_add (add_le_add hT hchange) hp

/-- Unweighted outer remainder: no decay is required of the slots. -/
theorem segment_comp_remainder_outer {K : Set V} {F : V → ℝ} {a b R : V}
    {N m : ℕ} {Z : ℕ → V} {s M d e : ℝ}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hF : ContDiffOn ℝ (m + 1) F K) (hJ : ∀ j ≤ m + 1, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ j F K z‖ ≤ M)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d) (he : 0 ≤ e) (hNm : m ≤ N)
    (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d)
    (hR : ‖R‖ ≤ e * s ^ (m + 1)) (hΔ : b - a = jetIncrement N Z s + R) :
    |F b - evalN m (fun k => compCoeff k (fun j => iteratedFDerivWithin ℝ j F K a) Z) s| ≤
      segmentErrorConstant N m M d e * s ^ (m + 1) := by
  simpa only [mul_one] using segment_comp_remainder_weighted hK hu ha hb hF hJ hs hs1 hM hd he
    zero_le_one le_rfl hNm (by simpa only [mul_one] using hZ) (by simpa only [mul_one] using hR) hΔ

/-- Exponentially weighted near remainder; `F` is evaluated only at actual points. -/
theorem segment_comp_remainder_exp {K : Set V} {F : V → ℝ} {a b R : V}
    {N m : ℕ} {Z : ℕ → V} {s M d e κ ξ : ℝ}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hF : ContDiffOn ℝ (m + 1) F K) (hJ : ∀ j ≤ m + 1, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ j F K z‖ ≤ M)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d) (he : 0 ≤ e) (hκ : 0 < κ) (hNm : m ≤ N)
    (hZ : ∀ i ∈ Finset.range N, ‖Z (i + 1)‖ ≤ d * Real.exp (-κ * |ξ|))
    (hR : ‖R‖ ≤ e * (s ^ (m + 1) * Real.exp (-κ * |ξ|))) (hΔ : b - a = jetIncrement N Z s + R) :
    |F b - evalN m (fun k => compCoeff k (fun j => iteratedFDerivWithin ℝ j F K a) Z) s| ≤
      segmentErrorConstant N m M d e * (s ^ (m + 1) * Real.exp (-κ * |ξ|)) :=
  segment_comp_remainder_weighted hK hu ha hb hF hJ hs hs1 hM hd he (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))) hNm hZ hR hΔ

end SingularPerturbation.Taylor
