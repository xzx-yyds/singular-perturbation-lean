import SingularPerturbation.Nagumo.JumpExistence

open Set

namespace NagumoExamples

/-- 常数障碍 `[-1,2]`，反序源项 `q(z)=-z`，两个端值不同。 -/
theorem minusId : ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 1 ∧ ContinuousOn u (Icc 0 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (-u x) x := by
  apply DiplomP2mono.nagumo_monotone_end_to_end (fun z => -z) continuous_id.neg
    (fun _ _ h => neg_le_neg h) 0 1 (-1) 2 2 (by norm_num)
  · intro z hz
    rw [abs_neg, abs_le]
    exact ⟨by linarith [hz.1], hz.2⟩
  · intro x hx
    change -1 ≤ DiplomP2q.bvpSol (fun _ => -(-1 : ℝ)) 0 1 x
    rw [DiplomP2mono.bvpSol_const]
    nlinarith [hx.1, sq_nonneg x]
  · intro x hx
    change DiplomP2q.bvpSol (fun _ => -(2 : ℝ)) 0 1 x ≤ 2
    rw [DiplomP2mono.bvpSol_const]
    nlinarith [sq_nonneg (x - 1)]

private noncomputable def corner (x : ℝ) := |x - 1/2|

private theorem leftSlope {x : ℝ} (h : x < 1/2) : HasDerivAt corner (-1) x := by
  change HasDerivAt (fun z : ℝ => |z - 1/2|) (-1) x
  simpa only [Function.comp_def, id_eq, mul_one] using (hasDerivAt_abs_neg (sub_neg.mpr h)).comp x ((hasDerivAt_id x).sub_const (1/2))

private theorem rightSlope {x : ℝ} (h : 1/2 < x) : HasDerivAt corner 1 x := by
  change HasDerivAt (fun z : ℝ => |z - 1/2|) 1 x
  simpa only [Function.comp_def, id_eq, mul_one] using (hasDerivAt_abs_pos (sub_pos.mpr h)).comp x ((hasDerivAt_id x).sub_const (1/2))

private theorem leftTrace : HasDerivWithinAt corner (-1) (Iio (1/2)) (1/2) := by
  apply (((hasDerivAt_id (1/2 : ℝ)).const_sub (1/2)).hasDerivWithinAt).congr
  · intro x hx
    change x < (1/2 : ℝ) at hx
    change |x - 1/2| = 1/2 - x
    rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
  · norm_num [corner]

private theorem rightTrace : HasDerivWithinAt corner 1 (Ioi (1/2)) (1/2) := by
  apply (((hasDerivAt_id (1/2 : ℝ)).sub_const (1/2)).hasDerivWithinAt).congr
  · intro x hx
    exact abs_of_pos (sub_pos.mpr hx)
  · norm_num [corner]

/-- `q=0`，下障碍 `|x-1/2|-1` 的导数从 -1 跳到 1，上障碍 `2-|x-1/2|` 反向跳。 -/
theorem strictCorners : ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 1 ∧ ContinuousOn u (Icc 0 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) 0 x := by
  have hc : Continuous corner := (continuous_id.sub continuous_const).abs
  have hsmall {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : corner x ≤ 1/2 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2]
  apply DiplomJumpNagumo.nagumo_jump_end_to_end (fun _ => 0) (fun x => corner x - 1)
    (fun x => 2 - corner x) continuous_const (fun _ _ _ => le_rfl) 0 1 (-1) 2 0 (1/2)
    (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) (fun _ => -1) (fun _ => 0)
    (hc.sub continuous_const) (continuous_const.sub hc) (by norm_num)
  case hαa => intro x _; linarith [show 0 ≤ corner x from abs_nonneg _]
  case hβb => intro x _; linarith [show 0 ≤ corner x from abs_nonneg _]
  case hαβ => intro x hx; linarith [hsmall hx]
  case hαL => exact fun x hx => (leftSlope hx.2).sub_const 1
  case hαR => exact fun x hx => (rightSlope hx.1).sub_const 1
  case hαLt => exact leftTrace.sub_const 1
  case hαRt => exact rightTrace.sub_const 1
  case hβL => exact fun x hx => by simpa using (leftSlope hx.2).const_sub 2
  case hβR => exact fun x hx => (rightSlope hx.1).const_sub 2
  case hβLt => simpa using leftTrace.const_sub 2
  case hβRt => exact rightTrace.const_sub 2
  all_goals first | exact fun x _ => hasDerivAt_const x _ | exact continuousOn_const | norm_num [corner]

end NagumoExamples
