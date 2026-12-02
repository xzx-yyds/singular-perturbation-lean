import SingularPerturbation.Nagumo.ConstantBarriers
import SingularPerturbation.Nagumo.CornerBarriers

/-- Compatibility check: a frozen constant gives exactly the historical Dirichlet
iterate, by reduction alone (not by uniqueness or an extra analytic hypothesis). -/
example (q : ℝ → ℝ) (a u₀ u₁ : ℝ) :
    TwoPointBVP.constantSourceSolution (q a) u₀ u₁ =
      DiplomP2iter.Tbvp q u₀ u₁ (fun _ => a) := rfl

#print axioms TwoPointBVP.constantSourceSolution_eq
#print axioms TwoPointBVP.exists_solution_of_constant_barriers
#print axioms TwoPointBVP.exists_solution_of_corner_barriers
