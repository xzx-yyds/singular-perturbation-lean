import SingularPerturbation.FirstOrder.Rev41FourTerm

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
namespace DiplomPhysical.Pullback.Rev42
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Un2_four_term (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε x t : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (1, 0)
        + deriv (fun u => Qp u t) ((x - P.x0 t) / ε) * (1 / ε)
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip
                ((x - 1) / (P.x0 t - 1), t)) (1, 0) / (P.x0 t - 1)
            + DiplomPhysical.Pullback.HalfLineResponse.outwardV
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t * (1 / ε))) x := by

  have hG : (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      =ᶠ[𝓝 x]
      (fun y => φp y t + Qp ((y - P.x0 t) / ε) t
        + ε * (regP P φp E y t
            + DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t)) := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    exact DiplomPhysical.Pullback.ProtoR36.Un2_eq_branch_right (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) hε (x := y) (t := t) hy
  exact (DiplomPhysical.Pullback.Rev41.four_term_fun (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hx).congr_of_eventuallyEq hG
end DiplomPhysical.Pullback.Rev42
