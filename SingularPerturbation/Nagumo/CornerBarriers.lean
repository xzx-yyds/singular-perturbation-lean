/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Nagumo.JumpExistence

/-! # Two-point problems for `u'' = q(u)` on `[0,1]`: barriers with one corner -/

namespace TwoPointBVP

open Set

/-- The first and second derivatives of `v` on each side of `t`, including the
one-sided first-derivative traces. No matching condition at `t` is imposed. -/
structure CornerDerivatives (v : ℝ → ℝ) (t : ℝ) where
  leftSlope : ℝ → ℝ
  leftCurvature : ℝ → ℝ
  rightSlope : ℝ → ℝ
  rightCurvature : ℝ → ℝ
  deriv_left : ∀ x ∈ Ioo 0 t, HasDerivAt v (leftSlope x) x
  deriv_leftSlope : ∀ x ∈ Ioo 0 t, HasDerivAt leftSlope (leftCurvature x) x
  deriv_right : ∀ x ∈ Ioo t 1, HasDerivAt v (rightSlope x) x
  deriv_rightSlope : ∀ x ∈ Ioo t 1, HasDerivAt rightSlope (rightCurvature x) x
  continuousOn_leftSlope : ContinuousOn leftSlope (Icc 0 t)
  continuousOn_rightSlope : ContinuousOn rightSlope (Icc t 1)
  trace_left : HasDerivWithinAt v (leftSlope t) (Iio t) t
  trace_right : HasDerivWithinAt v (rightSlope t) (Ioi t) t

/-- An ordered lower barrier may jump upwards in slope at `t`, and an upper barrier
downwards. Only the barriers may have a corner: the equation holds on all of `(0,1)`. -/
theorem exists_solution_of_corner_barriers {q α β : ℝ → ℝ} {u₀ u₁ a b M t : ℝ}
    (A : CornerDerivatives α t) (B : CornerDerivatives β t)
    (hq : Continuous q) (hanti : Antitone q) (ht : t ∈ Ioo 0 1)
    (hα : Continuous α) (hβ : Continuous β) (hab : a ≤ b)
    (hαa : ∀ x ∈ Icc 0 1, a ≤ α x) (hβb : ∀ x ∈ Icc 0 1, β x ≤ b)
    (hbound : ∀ z ∈ Icc a b, |q z| ≤ M) (horder : ∀ x ∈ Icc 0 1, α x ≤ β x)
    (hzero : u₀ ∈ Icc (α 0) (β 0)) (hone : u₁ ∈ Icc (α 1) (β 1))
    (hαL : ∀ x ∈ Ioo 0 t, q (α x) ≤ A.leftCurvature x)
    (hαR : ∀ x ∈ Ioo t 1, q (α x) ≤ A.rightCurvature x)
    (hαjump : A.leftSlope t ≤ A.rightSlope t)
    (hβL : ∀ x ∈ Ioo 0 t, B.leftCurvature x ≤ q (β x))
    (hβR : ∀ x ∈ Ioo t 1, B.rightCurvature x ≤ q (β x))
    (hβjump : B.rightSlope t ≤ B.leftSlope t) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧ u 1 = u₁ ∧ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (q (u x)) x :=
  DiplomJumpNagumo.nagumo_jump_end_to_end q α β hq hanti u₀ u₁ a b M t
    A.leftSlope A.leftCurvature A.rightSlope A.rightCurvature
    B.leftSlope B.leftCurvature B.rightSlope B.rightCurvature hα hβ hab hαa hβb hbound horder
    ht.1 ht.2 hzero.1 hone.1 A.deriv_left A.deriv_leftSlope A.deriv_right A.deriv_rightSlope
    hαL hαR A.continuousOn_leftSlope A.continuousOn_rightSlope A.trace_left A.trace_right hαjump
    hzero.2 hone.2 B.deriv_left B.deriv_leftSlope B.deriv_right B.deriv_rightSlope hβL hβR
    B.continuousOn_leftSlope B.continuousOn_rightSlope B.trace_left B.trace_right hβjump

end TwoPointBVP
