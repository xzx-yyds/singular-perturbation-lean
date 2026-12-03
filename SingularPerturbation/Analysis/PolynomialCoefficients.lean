/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge

set_option autoImplicit false
namespace SingularPerturbation.Taylor
open Polynomial
open scoped BigOperators

section Semiring
variable {R : Type*} [Semiring R]

/-- Evaluate the finite jet through degree `N`, including its constant term. -/
def evalN (N : ℕ) (c : ℕ → R) (s : R) : R :=
  ∑ j ∈ Finset.range (N + 1), s ^ j * c j

/-- Cauchy convolution at a single slot. -/
def mulCoeff (k : ℕ) (c d : ℕ → R) : R :=
  ∑ i ∈ Finset.range (k + 1), c i * d (k - i)

theorem evalN_succ (N : ℕ) (c : ℕ → R) (s : R) :
    evalN (N + 1) c s = evalN N c s + s ^ (N + 1) * c (N + 1) :=
  Finset.sum_range_succ _ _

theorem evalN_congr_le {N : ℕ} {c d : ℕ → R} (h : ∀ j ≤ N, c j = d j) (s : R) :
    evalN N c s = evalN N d s := by
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem mulCoeff_congr_le {k : ℕ} {c d c' d' : ℕ → R}
    (hc : ∀ i ≤ k, c i = c' i) (hd : ∀ j ≤ k, d j = d' j) :
    mulCoeff k c d = mulCoeff k c' d' := by
  exact Finset.sum_congr rfl fun i hi => by
    rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hd (k - i) (Nat.sub_le _ _)]

@[simp] theorem mulCoeff_zero (c d : ℕ → R) : mulCoeff 0 c d = c 0 * d 0 := by
  simp [mulCoeff]

theorem mulCoeff_one (c d : ℕ → R) : mulCoeff 1 c d = c 0 * d 1 + c 1 * d 0 := by
  simp [mulCoeff, Finset.sum_range_succ]

theorem mulCoeff_two (c d : ℕ → R) :
    mulCoeff 2 c d = c 0 * d 2 + c 1 * d 1 + c 2 * d 0 := by
  simp [mulCoeff, Finset.sum_range_succ]
end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- A fixed-degree truncation as an ordinary polynomial. -/
noncomputable def jetPolynomial (N : ℕ) (c : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (c i)

theorem coeff_jetPolynomial (N k : ℕ) (c : ℕ → R) :
    (jetPolynomial N c).coeff k = if k ≤ N then c k else 0 := by
  classical
  rw [jetPolynomial, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem coeff_mul_trunc {N k : ℕ} (hk : k ≤ N) (c d : ℕ → R) :
    (jetPolynomial N c * jetPolynomial N d).coeff k = mulCoeff k c d := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [coeff_jetPolynomial, hi'.trans hk, (Nat.sub_le k i).trans hk]

theorem eval_jetPolynomial (N : ℕ) (c : ℕ → R) (s : R) :
    (jetPolynomial N c).eval s = evalN N c s := by
  simp [jetPolynomial, eval_finsetSum, evalN, mul_comm]

/-- Exact finite tail, factored by the first omitted power. -/
theorem eval_split_at (p : R[X]) (s : R) {N D : ℕ} (hp : p.natDegree ≤ D) (hND : N ≤ D) :
    p.eval s = evalN N p.coeff s + s ^ (N + 1) *
      (∑ i ∈ Finset.range (D - N), s ^ i * p.coeff (N + 1 + i)) := by
  have h := congrArg (fun q : R[X] => q.eval s) (as_sum_range' p (D + 1) (by omega))
  simp only [eval_finsetSum, eval_monomial] at h
  have hsplit : D + 1 = N + 1 + (D - N) := by omega
  rw [h, hsplit, Finset.sum_range_add, evalN, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [show N + 1 + i = i + (N + 1) by omega, pow_add]
    ac_rfl

/-- Exact product remainder: its tail is a finite polynomial of degree at most `N - 1`. -/
theorem evalN_mul_split (N : ℕ) (c d : ℕ → R) (s : R) :
    evalN N c s * evalN N d s = evalN N (fun k => mulCoeff k c d) s + s ^ (N + 1) *
      (∑ i ∈ Finset.range N, s ^ i *
        (jetPolynomial N c * jetPolynomial N d).coeff (N + 1 + i)) := by
  have degree (a : ℕ → R) : (jetPolynomial N a).natDegree ≤ N := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [coeff_jetPolynomial, Nat.not_le.mpr hk]
  have hprod := natDegree_mul_le_of_le (degree c) (degree d)
  have h := eval_split_at (jetPolynomial N c * jetPolynomial N d) s (N := N) hprod (by omega)
  rw [eval_mul, eval_jetPolynomial, eval_jetPolynomial, Nat.add_sub_cancel_left] at h
  rw [h, evalN_congr_le (fun _ hk => coeff_mul_trunc hk c d) s]
end CommSemiring

end SingularPerturbation.Taylor
