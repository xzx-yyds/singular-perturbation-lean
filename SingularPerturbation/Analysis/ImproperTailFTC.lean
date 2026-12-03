/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/


import SingularPerturbation.MathlibBridge

/-! # The fundamental theorem of calculus for half-line integrals -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace SingularPerturbation.Analysis

section IoiFTC

variable {E : Type*} {f f' : ℝ → E} {g g' : ℝ → ℝ} {a l : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The integral over `(x, +∞)` as a function of its lower limit has right derivative `-f x`
when `f` is integrable on `(x, +∞)` and right-continuous at `x`. -/
theorem hasDerivWithinAt_integral_Ioi [CompleteSpace E] {x : ℝ} (hf : IntegrableOn f (Ioi x))
    (hcont : ContinuousWithinAt f (Ici x) x) :
    HasDerivWithinAt (fun y ↦ ∫ t in Ioi y, f t) (-f x) (Ici x) x := by
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf.aestronglyMeasurable
    (self_mem_nhdsWithin (s := Ioi x) (a := x))
  refine ((intervalIntegral.integral_hasDerivWithinAt_left (b := x)
    IntervalIntegrable.refl hm (hcont.mono Ioi_subset_Ici_self)).add_const
      (∫ t in Ioi x, f t)).congr_of_mem ?_ self_mem_Ici
  intro y hy
  exact eq_add_of_sub_eq
    (intervalIntegral.integral_Ioi_sub_Ioi' (hf.mono_set (Ioi_subset_Ioi hy)) hf)

/-- The integral over `(x, +∞)` as a function of its lower limit has derivative `-f x`
when `f` is continuous at `x` and integrable on `(a, +∞)` for some `a < x`. -/
theorem hasDerivAt_integral_Ioi [CompleteSpace E] {x : ℝ} (hax : a < x)
    (hf : IntegrableOn f (Ioi a)) (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Ioi y, f t) (-f x) x := by
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf.aestronglyMeasurable
    (Ioi_mem_nhds hax)
  refine ((intervalIntegral.integral_hasDerivAt_left (b := x) IntervalIntegrable.refl
    hm hcont).add_const (∫ t in Ioi x, f t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy
  exact eq_add_of_sub_eq (intervalIntegral.integral_Ioi_sub_Ioi'
    (hf.mono_set (Ioi_subset_Ioi hy.le)) (hf.mono_set (Ioi_subset_Ioi hax.le)))

end IoiFTC

section IicFTC

variable {E : Type*} {f f' : ℝ → E} {a : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The integral over `(-∞, x]` as a function of its upper limit has left derivative `f x`
when `f` is integrable on `(-∞, x]` and left-continuous at `x`. -/
theorem hasDerivWithinAt_integral_Iic [CompleteSpace E] {x : ℝ} (hf : IntegrableOn f (Iic x))
    (hcont : ContinuousWithinAt f (Iic x) x) :
    HasDerivWithinAt (fun y ↦ ∫ t in Iic y, f t) (f x) (Iic x) x := by
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf.aestronglyMeasurable
    (self_mem_nhdsWithin (s := Iic x) (a := x))
  refine ((intervalIntegral.integral_hasDerivWithinAt_right (a := x)
    IntervalIntegrable.refl hm hcont).add_const (∫ t in Iic x, f t)).congr_of_mem ?_ self_mem_Iic
  intro y hy
  exact eq_add_of_sub_eq
    (intervalIntegral.integral_Iic_sub_Iic hf (hf.mono_set (Iic_subset_Iic.mpr hy)))

/-- The integral over `(-∞, x]` as a function of its upper limit has derivative `f x`
when `f` is continuous at `x` and integrable on `(-∞, a]` for some `x < a`. -/
theorem hasDerivAt_integral_Iic [CompleteSpace E] {x : ℝ} (hxa : x < a)
    (hf : IntegrableOn f (Iic a)) (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Iic y, f t) (f x) x := by
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf.aestronglyMeasurable
    (Iic_mem_nhds hxa)
  refine ((intervalIntegral.integral_hasDerivAt_right (a := x) IntervalIntegrable.refl
    hm hcont).add_const (∫ t in Iic x, f t)).congr_of_eventuallyEq ?_
  filter_upwards [Iic_mem_nhds hxa] with y hy
  exact eq_add_of_sub_eq (intervalIntegral.integral_Iic_sub_Iic
    (hf.mono_set (Iic_subset_Iic.mpr hxa.le)) (hf.mono_set (Iic_subset_Iic.mpr hy)))

end IicFTC

end SingularPerturbation.Analysis
