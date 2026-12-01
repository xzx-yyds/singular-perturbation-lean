import SingularPerturbation.FirstOrder.R10Scalar

example : ∃ δ > (0 : ℝ), ∀ _t : ℝ, (-2 : ℝ) ≤ -δ := by
  apply DiplomPhysical.Pullback.ProtoR10.exists_neg_gap (T := 1) (by norm_num) continuous_const
  · intro t; rfl
  · intro t; norm_num
