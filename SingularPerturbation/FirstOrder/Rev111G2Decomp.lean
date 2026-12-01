import SingularPerturbation.FirstOrder.Rev110YSecondScalar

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
namespace DiplomPhysical.Pullback.Rev111G2Decomp
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem G2_decomp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : 0 < ξ) (hX : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = - (P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
            - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ)
          * deriv (fun z => Qp z t) ξ
        + s * (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
              * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
            + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => φp x t) (P.x0 t + s * ξ)
            - P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s
            + (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
                - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                    (P.x0 t + s * ξ) t s)
              * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
        + s ^ 2 * (deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
            - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
            + deriv P.x0 t * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
                + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
            - Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        + s ^ 3 * (deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
            + deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)) := by
  have hQp2 : deriv (fun z => deriv (fun w => Qp w t) z) ξ
      = DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ * deriv (fun z => Qp z t) ξ := by
    linarith [DiplomPhysical.Pullback.Rev95G2Residual.Qp_layer (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ]
  rw [DiplomPhysical.Pullback.Rev95G2Residual.G2_eq_split]
  unfold DiplomPhysical.Pullback.Rev95G2Residual.coeffRem
  have hV : DiplomPhysical.Pullback.Rev95G2Residual.V P φm φp Qm Qp E ξ t s
      = Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s := by
    unfold DiplomPhysical.Pullback.Rev95G2Residual.V
    rfl
  rw [hV]
  have hcoeff :
      Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
            * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
            - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ)
          * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
          * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s := by
    ring
  rw [hcoeff]
  refine (DiplomPhysical.Pullback.Rev110YSecondScalar.scalar_decomp
    (Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (P.x0 t + s * ξ) t s)
    (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ)
    (DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ)
    (deriv (fun z => Qp z t) ξ)
    (deriv (fun z => deriv (fun w => Qp w t) z) ξ)
    (deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
    (deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ)
    (deriv (fun x => φp x t) (P.x0 t + s * ξ))
    (deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ))
    (deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ))
    (deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ))
    (deriv P.x0 t)
    (Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (P.x0 t + s * ξ) t s)
    (DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)
    (P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0)
    s hQp2
    (DiplomPhysical.Pullback.Rev110YSecondScalar.Y_second_actual (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q t hξ)
    (DiplomPhysical.Pullback.Rev104UxiExpand.UxiRightExpand_true (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ s hs hξ hX)
    (DiplomPhysical.Pullback.Rev107UxixiExpand.UxixiRightExpand_true (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ s hs hξ hX))
end DiplomPhysical.Pullback.Rev111G2Decomp
