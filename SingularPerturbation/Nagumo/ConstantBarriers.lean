/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Nagumo.Monotone

/-! # Two-point problems for `u'' = q(u)` on `[0,1]`: constant barriers -/

namespace TwoPointBVP

open Set

/-- Solution of `v'' = k` with `v(0) = u₀` and `v(1) = u₁`. For computation,
rewrite with `constantSourceSolution_eq`. -/
noncomputable abbrev constantSourceSolution (k u₀ u₁ : ℝ) : ℝ → ℝ :=
  DiplomP2q.bvpSol (fun _ => k) u₀ u₁

/-- Explicit quadratic for checking the two constant-barrier inequalities. -/
theorem constantSourceSolution_eq (k u₀ u₁ x : ℝ) :
    constantSourceSolution k u₀ u₁ x = u₀ + (u₁ - u₀) * x + k * (x * x - x) / 2 :=
  DiplomP2mono.bvpSol_const k u₀ u₁ x

/-- Existence for a continuous antitone reaction. On the lower and upper constants,
the frozen-source Dirichlet solve must send each barrier inwards on the whole interval.
The conclusion concerns existence, not uniqueness. -/
theorem exists_solution_of_constant_barriers {q : ℝ → ℝ} {u₀ u₁ a b M : ℝ}
    (hq : Continuous q) (hanti : Antitone q) (hab : a ≤ b)
    (hbound : ∀ z ∈ Icc a b, |q z| ≤ M)
    (hlower : ∀ x ∈ Icc 0 1, a ≤ constantSourceSolution (q a) u₀ u₁ x)
    (hupper : ∀ x ∈ Icc 0 1, constantSourceSolution (q b) u₀ u₁ x ≤ b) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧ u 1 = u₁ ∧ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (q (u x)) x :=
  DiplomP2mono.nagumo_monotone_end_to_end q hq hanti u₀ u₁ a b M hab hbound hlower hupper

end TwoPointBVP
