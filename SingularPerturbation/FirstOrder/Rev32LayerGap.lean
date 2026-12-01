import SingularPerturbation.FirstOrder.R17Integral
import SingularPerturbation.FirstOrder.R56MovingRight
import SingularPerturbation.FirstOrder.R57Q0MovingPrep
import SingularPerturbation.FirstOrder.Rev29RegGap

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
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev32
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outwardY_layer_gap (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    deriv (fun τ => DiplomPhysical.Pullback.HalfLineResponse.outwardY
          (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
          (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
          (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ τ) t
        - deriv (fun τ => DiplomPhysical.Pullback.HalfLineResponse.outwardY
          (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
          (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
          (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
          ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ) t
      = deriv P.x0 t / ε
        * DiplomPhysical.Pullback.HalfLineResponse.outwardV
            (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
            (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
            (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t := by

  have hξeq : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
    field_simp
    ring

  have hmove := DiplomPhysical.Pullback.ProtoR56.movingLayer_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε
    (x := P.x0 t + ε * ξ) (t := t) hx

  rw [hξeq] at hmove
  rw [hmove.deriv]
  ring
end DiplomPhysical.Pullback.Rev32
