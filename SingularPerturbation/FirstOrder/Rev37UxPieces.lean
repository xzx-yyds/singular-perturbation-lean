import SingularPerturbation.FirstOrder.Rev36PhysUx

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
namespace DiplomPhysical.Pullback.Rev37
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem curve_outer {x t : ℝ} :
    HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
  (hasDerivAt_id x).prodMk (hasDerivAt_const (x := x) (c := t))
theorem curve_reg {x t : ℝ} (_hb : P.x0 t - 1 ≠ 0) :
    HasDerivAt (fun y : ℝ => ((y - 1) / (P.x0 t - 1), t))
      ((1 / (P.x0 t - 1)), (0 : ℝ)) x :=
  ((hasDerivAt_id x).sub_const 1 |>.div_const (P.x0 t - 1)).prodMk
    (hasDerivAt_const (x := x) (c := t))
theorem curve_layer {x t ε : ℝ} :
    HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
  ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
theorem outer_partial_eq_deriv (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (1, 0)
      = deriv (fun y => φp y t) x := by
  have hC := DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hN : rightClosed P.x0 ∈ 𝓝 (x, t) :=
    DiplomPhysical.Pullback.SideJets.right_nhds i.hx.continuous ⟨hx.1, hx.2⟩
  have hD : HasFDerivAt (Function.uncurry φp)
      (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (x, t) :=
    ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hcomp : HasDerivAt (fun y => φp y t)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (1, 0)) x :=
    hD.comp_hasDerivAt_of_eq x (curve_outer (x := x) (t := t)) rfl
  exact hcomp.deriv.symm
end DiplomPhysical.Pullback.Rev37
