import SingularPerturbation.Nagumo.CornerBarriers

open Set TwoPointBVP

namespace CornerBarrierExample

private def lower (x : ℝ) : ℝ := x * x - 3
private noncomputable def upper (x : ℝ) : ℝ := 4 - |x - 1/3|

private theorem deriv_lower (x : ℝ) : HasDerivAt lower (x + x) x := by
  change HasDerivAt (fun y : ℝ => y * y - 3) (x + x) x
  simpa using ((hasDerivAt_id x).mul (hasDerivAt_id x)).sub_const 3

private theorem deriv_slope (x : ℝ) : HasDerivAt (fun y : ℝ => y + y) 2 x := by
  change HasDerivAt ((id : ℝ → ℝ) + id) 2 x
  convert (hasDerivAt_id x).add (hasDerivAt_id x) using 1
  norm_num

private noncomputable def lowerData : CornerDerivatives lower (1/3) where
  leftSlope x := x + x
  rightSlope x := x + x
  leftCurvature _ := 2
  rightCurvature _ := 2
  deriv_left x _ := deriv_lower x
  deriv_right x _ := deriv_lower x
  deriv_leftSlope x _ := deriv_slope x
  deriv_rightSlope x _ := deriv_slope x
  continuousOn_leftSlope := (continuous_id.add continuous_id).continuousOn
  continuousOn_rightSlope := (continuous_id.add continuous_id).continuousOn
  trace_left := (deriv_lower _).hasDerivWithinAt
  trace_right := (deriv_lower _).hasDerivWithinAt

private theorem deriv_upper_left {x : ℝ} (hx : x < 1/3) : HasDerivAt upper 1 x := by
  change HasDerivAt (fun y : ℝ => 4 - |y - 1/3|) 1 x
  simpa [Function.comp_def] using (((hasDerivAt_abs_neg (sub_neg.mpr hx)).comp x
    ((hasDerivAt_id x).sub_const (1/3))).const_sub 4)

private theorem deriv_upper_right {x : ℝ} (hx : 1/3 < x) : HasDerivAt upper (-1) x := by
  change HasDerivAt (fun y : ℝ => 4 - |y - 1/3|) (-1) x
  simpa [Function.comp_def] using (((hasDerivAt_abs_pos (sub_pos.mpr hx)).comp x
    ((hasDerivAt_id x).sub_const (1/3))).const_sub 4)

private noncomputable def upperData : CornerDerivatives upper (1/3) where
  leftSlope _ := 1
  rightSlope _ := -1
  leftCurvature _ := 0
  rightCurvature _ := 0
  deriv_left _ hx := deriv_upper_left hx.2
  deriv_right _ hx := deriv_upper_right hx.1
  deriv_leftSlope x _ := hasDerivAt_const x _
  deriv_rightSlope x _ := hasDerivAt_const x _
  continuousOn_leftSlope := continuousOn_const
  continuousOn_rightSlope := continuousOn_const
  trace_left := by
    apply ((hasDerivAt_id (1/3 : ℝ)).add_const (4 - 1/3)).hasDerivWithinAt.congr
    · intro x hx
      change x < (1/3 : ℝ) at hx
      change 4 - |x - 1/3| = x + (4 - 1/3)
      rw [abs_of_neg (sub_neg.mpr hx)]
      ring
    · norm_num [upper]
  trace_right := by
    apply ((hasDerivAt_id (1/3 : ℝ)).const_sub (4 + 1/3)).hasDerivWithinAt.congr
    · intro x hx
      change (1/3 : ℝ) < x at hx
      change 4 - |x - 1/3| = 4 + 1/3 - x
      rw [abs_of_pos (sub_pos.mpr hx)]
      ring
    · norm_num [upper]

/-- The forcing is nonzero, the lower barrier is quadratic, and the upper barrier's
slope drops from `1` to `-1` at `1/3`; no solution is supplied as input. -/
theorem exists_solution :
    ∃ u : ℝ → ℝ, u 0 = 1 ∧ u 1 = 2 ∧ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) 1 x := by
  apply exists_solution_of_corner_barriers (q := fun _ => 1) (a := -3) (b := 4)
    (M := 1) lowerData upperData continuous_const (fun _ _ _ => le_rfl) (by norm_num)
    ((continuous_id.mul continuous_id).sub continuous_const)
    (continuous_const.sub (continuous_id.sub continuous_const).abs) (by norm_num)
  case hαa => intro x _; exact le_sub_iff_add_le.mpr (by nlinarith [sq_nonneg x])
  case hβb => intro x _; exact sub_le_self _ (abs_nonneg _)
  case horder =>
    intro x hx
    have hdist : |x - 1/3| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    change x * x - 3 ≤ 4 - |x - 1/3|
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  all_goals norm_num [lowerData, upperData, lower, upper]

end CornerBarrierExample
