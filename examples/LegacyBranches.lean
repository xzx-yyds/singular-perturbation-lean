import SingularPerturbation.Branches.UniformLVEstimate
import SingularPerturbation.Historical.ReducedBoundaryControl
import SingularPerturbation.Historical.DampedLayer

example : DiplomRepair.UniformLVFourthEstimate (fun _ _ => 1) (fun _ _ => 0)
    (fun ε _ _ => ε^4) 1 0 2 1 1 :=
  DiplomRepair.uniform_fourth_constant_model 1 0 2 1

example : SingPertPilot.Diploma.observe 2 (SingPertPilot.Diploma.control 2 7) = 7 :=
  SingPertPilot.Diploma.observe_control 2 7

example (ε b μ L t : ℝ) : SingPertPilot.RDA.mode ε b μ L L t = Real.exp ((-μ)*t) :=
  SingPertPilot.RDA.right_trace ε b μ L t
