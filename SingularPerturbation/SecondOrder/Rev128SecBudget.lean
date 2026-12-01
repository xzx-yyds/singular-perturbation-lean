import SingularPerturbation.SecondOrder.NextBlockTarget_SecondOrderBarrier

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem strict_budget_of_residual {P : EquationData} {ε c C : ℝ} {α β : Field}
    (hc : 0 < c) (hC : 0 ≤ C) (hsmall : C * ε ≤ c / 2)
    (Rαm Rαp Rβm Rβp : Field)
    (left : ∀ z ∈ leftOpen P.x0,
      c ≤ Rαm z.1 z.2 ∧ c ≤ Rβm z.1 z.2 ∧
      |physicalResidual P.Am P.fm ε α z.1 z.2 - ε ^ 2 * Rαm z.1 z.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Am P.fm ε β z.1 z.2 + ε ^ 2 * Rβm z.1 z.2| ≤ C * ε ^ 3)
    (right : ∀ z ∈ rightOpen P.x0,
      c ≤ Rαp z.1 z.2 ∧ c ≤ Rβp z.1 z.2 ∧
      |physicalResidual P.Ap P.fp ε α z.1 z.2 - ε ^ 2 * Rαp z.1 z.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Ap P.fp ε β z.1 z.2 + ε ^ 2 * Rβp z.1 z.2| ≤ C * ε ^ 3) :
    Rev126ReviewPlanD4.StrictResidualBudget P ε α β :=
  ⟨c, hc, C, hC, Rαm, Rαp, Rβm, Rβp, hsmall, left, right⟩
theorem operator_signs_of_residual {P : EquationData} {ε c C : ℝ} {α β : Field}
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) (hsmall : C * ε ≤ c / 2)
    (Rαm Rαp Rβm Rβp : Field)
    (left : ∀ z ∈ leftOpen P.x0,
      c ≤ Rαm z.1 z.2 ∧ c ≤ Rβm z.1 z.2 ∧
      |physicalResidual P.Am P.fm ε α z.1 z.2 - ε ^ 2 * Rαm z.1 z.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Am P.fm ε β z.1 z.2 + ε ^ 2 * Rβm z.1 z.2| ≤ C * ε ^ 3)
    (right : ∀ z ∈ rightOpen P.x0,
      c ≤ Rαp z.1 z.2 ∧ c ≤ Rβp z.1 z.2 ∧
      |physicalResidual P.Ap P.fp ε α z.1 z.2 - ε ^ 2 * Rαp z.1 z.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Ap P.fp ε β z.1 z.2 + ε ^ 2 * Rβp z.1 z.2| ≤ C * ε ^ 3) :
    (∀ z ∈ leftOpen P.x0,
      0 < physicalResidual P.Am P.fm ε α z.1 z.2 ∧
        physicalResidual P.Am P.fm ε β z.1 z.2 < 0) ∧
      ∀ z ∈ rightOpen P.x0,
        0 < physicalResidual P.Ap P.fp ε α z.1 z.2 ∧
          physicalResidual P.Ap P.fp ε β z.1 z.2 < 0 :=
  Rev126ReviewPlanD4.strict_budget_signs_proof P ε α β hε
    (strict_budget_of_residual hc hC hsmall Rαm Rαp Rβm Rβp left right)
end Rev128SecondOrderBarrier
