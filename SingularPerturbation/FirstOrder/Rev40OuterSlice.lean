import SingularPerturbation.FirstOrder.Rev39SpatialIds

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
namespace DiplomPhysical.Pullback.Rev40
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outer_slice_hasDerivAt (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => φp y t)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (1, 0)) x := by
  have hC := DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hN : rightClosed P.x0 ∈ 𝓝 (x, t) :=
    DiplomPhysical.Pullback.SideJets.right_nhds i.hx.continuous ⟨hx.1, hx.2⟩
  have hD : HasFDerivAt (Function.uncurry φp)
      (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (x, t) :=
    ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  exact hD.comp_hasDerivAt_of_eq x
    (DiplomPhysical.Pullback.Rev37.curve_outer (x := x) (t := t)) rfl
end DiplomPhysical.Pullback.Rev40
