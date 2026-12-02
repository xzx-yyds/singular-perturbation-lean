import SingularPerturbation.Nagumo.ConstantBarriers

open Set TwoPointBVP

/-- A nonaffine, antitone reaction which switches formula at `u = 2`,
strictly between the prescribed endpoint values. -/
theorem exists_solution_switching_reaction :
    ∃ u : ℝ → ℝ, u 0 = 1 ∧ u 1 = 4 ∧ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (3 - max (u x) 2) x := by
  apply exists_solution_of_constant_barriers (q := fun z => 3 - max z 2)
    (a := 0) (b := 5) (M := 2) (continuous_const.sub (continuous_id.max continuous_const))
    (fun _ _ h => sub_le_sub_left (max_le_max_right _ h) _) (by norm_num)
  · intro z hz
    exact abs_le.mpr ⟨by linarith [max_le hz.2 (by norm_num : (2 : ℝ) ≤ 5)],
      by linarith [le_max_right z (2 : ℝ)]⟩
  · intro x hx
    rw [constantSourceSolution_eq]
    norm_num
    nlinarith [hx.1, sq_nonneg x]
  · intro x hx
    rw [constantSourceSolution_eq]
    norm_num
    nlinarith [hx.2, sq_nonneg x]
