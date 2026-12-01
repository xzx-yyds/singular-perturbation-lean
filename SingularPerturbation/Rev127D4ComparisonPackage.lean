import SingularPerturbation.Rev127D4Closure

set_option autoImplicit false

namespace Rev126ReviewPlanD4

theorem d4_complete : D4Target where
  ib_weak := ib_weak_proof
  periodic_damped := periodic_damped_proof
  periodic_weighted := periodic_weighted_proof
  ib_nonlinear_weak := ib_nonlinear_weak_proof
  ib_barrier_enclosure := ib_barrier_enclosure_proof
  periodic_barrier_enclosure := periodic_barrier_enclosure_proof
  strict_budget_signs := strict_budget_signs_proof

end Rev126ReviewPlanD4
