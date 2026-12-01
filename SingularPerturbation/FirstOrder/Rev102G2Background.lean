import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev95G2Residual
import SingularPerturbation.FirstOrder.Rev97OuterHessian

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev102G2Background
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
def UxiRightExpand (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) : Prop :=
  Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    = deriv (fun z => Qp z t) ξ
      + s * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
              + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
      + s ^ 2 * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
def UxixiRightExpand (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) : Prop :=
  Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    = deriv (fun z => deriv (fun w => Qp w t) z) ξ
      + s * deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ
      + s ^ 2 * deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
      + s ^ 3 * deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
end DiplomPhysical.Pullback.Rev102G2Background
