import SingularPerturbation.FirstOrder.R37FullUn2
import SingularPerturbation.FirstOrder.Rev34QpLayerGap

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev36
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Un2_aeq_layer_right (_i : Inputs P φm φp p₀ E)
    {ε x t : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (P.x0 t) 1) :
    (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      =ᶠ[𝓝 x]
    (fun y => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0
        ((y - P.x0 t) / ε) t ε) := by
  filter_upwards [Ioi_mem_nhds hx.1] with y hy
  have hnot : ¬ (y < P.x0 t) := not_lt.mpr (le_of_lt hy)
  rw [Diplom.Un2, ite_eq_right hnot, Diplom.PaperUint_apply _ _ _ _ (ne_of_gt hε)]
theorem phys_Ux_right_layer (i : Inputs P φm φp p₀ E)
    {ε x t : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (P.x0 t) 1) :
    deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
      = deriv (fun y => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0
          ((y - P.x0 t) / ε) t ε) x :=
  Filter.EventuallyEq.deriv_eq (Un2_aeq_layer_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i hε hx)
end DiplomPhysical.Pullback.Rev36
