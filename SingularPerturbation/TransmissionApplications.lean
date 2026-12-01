import SingularPerturbation.Rev129D3Existence

set_option autoImplicit false
namespace Rev129PeriodicTransmission
open DiplomPhysical Rev126ReviewPlanD4
theorem d2_d3_d4_confluence :
    D2Target ∧ D3Target ∧ Rev126ReviewPlanD4.D4Target :=
  ⟨d2_complete, d3_complete, Rev126ReviewPlanD4.d4_complete⟩
theorem d3_exists_trapped_of_barriers {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (hgrad : BarrierGradientBound P α β) :
    ∃ u : Field, PeriodicSolution P ε u ∧ Trapped α u β :=
  d2_d3_d4_confluence.2.1.periodic_exists_trapped P E ε α β hs hb hgrad
end Rev129PeriodicTransmission
