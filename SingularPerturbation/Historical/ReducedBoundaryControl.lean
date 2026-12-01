import SingularPerturbation.MathlibBridge

namespace SingPertPilot.Diploma
noncomputable def observe (left right : ℝ) : ℝ :=
  (left * Real.exp (-1) + 50 * ((right - 4) * Real.exp (-(1 / 50 : ℝ)) + 4)) / 51
noncomputable def control (left target : ℝ) : ℝ :=
  ((51 * target - left * Real.exp (-1)) / 50 - 4) * Real.exp (1 / 50 : ℝ) + 4
theorem observe_control (left target : ℝ) : observe left (control left target) = target := by
  unfold observe control
  rw [Real.exp_neg (1 / 50 : ℝ)]
  field_simp
  ring
theorem control_observe (left right : ℝ) : control left (observe left right) = right := by
  unfold observe control
  rw [Real.exp_neg (1 / 50 : ℝ)]
  field_simp
  ring
theorem observe_eq_iff (left right target : ℝ) :
    observe left right = target ↔ right = control left target := by
  constructor
  · rintro rfl
    exact (control_observe left right).symm
  · rintro rfl
    exact observe_control left target
end SingPertPilot.Diploma
