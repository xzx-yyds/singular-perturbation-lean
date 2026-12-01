import SingularPerturbation.MathlibBridge

namespace SingPertPilot.DampedDirichlet
open Set
abbrev Interval := Icc (0 : ℝ) 1
abbrev Profile := C(Interval, ℝ)
def left : Interval := ⟨0, le_rfl, zero_le_one⟩
def right : Interval := ⟨1, zero_le_one, le_rfl⟩
def zeroEnds : Set Profile := {f | f left = 0 ∧ f right = 0}
theorem closed_zeroEnds : IsClosed zeroEnds := by
  apply IsClosed.inter (s₁ := {f : Profile | f left = 0}) (s₂ := {f : Profile | f right = 0})
  · apply isClosed_eq _ continuous_const
    exact continuous_eval_const left
  · apply isClosed_eq _ continuous_const
    exact continuous_eval_const right
instance : CompleteSpace zeroEnds := closed_zeroEnds.completeSpace_coe
instance : Nonempty zeroEnds := ⟨⟨0,rfl,rfl⟩⟩
end SingPertPilot.DampedDirichlet
