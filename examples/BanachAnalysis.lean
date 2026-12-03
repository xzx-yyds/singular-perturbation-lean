/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ParametricAnalysis

open Set MeasureTheory
open scoped Interval
open SingularPerturbation.Analysis

/-- The integrating-factor solution of `u' = t • u + (1,t)` with initial value `(2,3)`. -/
example : IsIntegralCurveOn
    (LinearODE.linearSolution (fun t : ℝ => t) (fun t => ((1 : ℝ), t)) 0 ((2 : ℝ), (3 : ℝ)))
    (fun t u => t • u + ((1 : ℝ), t)) (Icc (0 : ℝ) 1) := by
  apply LinearODE.isIntegralCurveOn_linearSolution continuous_id.continuousOn
    (continuous_const.prodMk continuous_id).continuousOn
  norm_num

/-- Reversal of the order of the endpoints is allowed, even as the parameter crosses the origin. -/
example : ContDiff ℝ 2 (fun p : ℝ × ℝ => ∫ t in p.1..(-p.1), (t, p.2)) := by
  exact contDiff_movingEndpointIntegral (n := 2)
    (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2)) (a := Prod.fst) (b := fun p => -p.1)
    (by fun_prop) (by fun_prop) (by fun_prop)

/-- The Volterra equation on `[0,2]` with constant identity kernel and constant forcing. -/
example : ∃! u : C(Icc (0 : ℝ) 2, ℝ × ℝ), ∀ t : Icc (0 : ℝ) 2,
    u t = ((1 : ℝ), (2 : ℝ)) + ∫ s in 0..(t : ℝ),
      Volterra.integrand
        (ContinuousMap.const (Volterra.Triangle 0 2) (ContinuousLinearMap.id ℝ (ℝ × ℝ))) u t s :=
  Volterra.existsUnique_integral_eq (hab := by norm_num)
    (g := ContinuousMap.const (Icc (0 : ℝ) 2) ((1 : ℝ), (2 : ℝ)))

/-- Differentiation at the finite endpoint of the tail of `exp(-t)`. -/
example : HasDerivWithinAt (fun y : ℝ => ∫ t in Ioi y, Real.exp (-t)) (-1) (Ici 0) 0 := by
  have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hc : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  simpa only [neg_zero, Real.exp_zero] using
    hasDerivWithinAt_integral_Ioi (x := 0) (by simpa only [neg_one_mul] using h)
      hc.continuousAt.continuousWithinAt

example : (∫ t in Ioi (2 : ℝ), (1 + t)^3 * Real.exp (-(2 : ℝ) * t)) ≤
    (1 + (2 : ℝ))^3 * Real.exp (-(2 : ℝ) * 2) *
      ∫ t in Ioi 0, (1 + t)^3 * Real.exp (-(2 : ℝ) * t) :=
  integral_one_add_pow_mul_exp_neg_mul_Ioi_le (by norm_num) (by norm_num) 3
