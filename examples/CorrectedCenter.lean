import SingularPerturbation.FirstOrder.Rev126CorrCenterPackage

set_option autoImplicit false
open DiplomPhysical DiplomPhysical.Pullback.FirstMatch

namespace CorrectedCenterExamples

theorem corrected_target {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    Rev125ReviewPlan.CorrectedCenterTarget P φm φp p₀ Qm Qp E :=
  DiplomPhysical.Pullback.Rev126CorrCenter.corrected_center_uniform_package i q hsm

end CorrectedCenterExamples
