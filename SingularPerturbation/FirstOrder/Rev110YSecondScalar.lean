import SingularPerturbation.FirstOrder.Rev109Q1HpA1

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
namespace DiplomPhysical.Pullback.Rev110YSecondScalar
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Y_second_actual (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ
      = DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
          * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
        + (DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ - deriv P.x0 t)
            * deriv (fun z => Qp z t) ξ
        + DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
            * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 := by
  rw [DiplomPhysical.Pullback.Rev109Q1HpA1.Q1_second (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ,
    DiplomPhysical.Pullback.Rev109Q1HpA1.Hp_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i t ξ,
    DiplomPhysical.Pullback.Rev109Q1HpA1.a1_eq (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (E := E) t ξ]
  set A0 := DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
  set Yp := deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
  set qp := deriv (fun z => Qp z t) ξ
  set Au := derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi) (φp (P.x0 t) t + Qp ξ t)
  set Ax := derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0) (Icc (P.x0 t) 1) (P.x0 t)
  set Ae := derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0
  set d := DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
  set R := regP P φp E (P.x0 t) t
  set x0t := deriv P.x0 t
  set Y := QlayP P φm φp Qm Qp E 1 ξ t
  set f0 := P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
  have hA0 : P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 = A0 := rfl
  rw [hA0]
  ring
theorem scalar_decomp (Uxixi Uxi As A0 a1 qp qpp Yp Ypp phix phixx rhox rhoxx x0t Ut2 fs d f0 s : ℝ)
    (hq : qpp = A0 * qp)
    (hY : Ypp = A0 * Yp + (a1 - x0t) * qp + A0 * d + f0)
    (hUxi : Uxi = qp + s * (phix + Yp) + s ^ 2 * rhox)
    (hUxixi : Uxixi = qpp + s * Ypp + s ^ 2 * phixx + s ^ 3 * rhoxx) :
    Uxixi - As * Uxi + s * x0t * Uxi - s ^ 2 * Ut2 - s * fs
      = - (As - A0 - s * a1) * qp
        + s * (A0 * d + f0 - As * phix - fs + (A0 - As) * Yp)
        + s ^ 2 * (phixx - As * rhox + x0t * (phix + Yp) - Ut2)
        + s ^ 3 * (rhoxx + x0t * rhox) := by
  rw [hUxi, hUxixi, hq, hY]
  ring
end DiplomPhysical.Pullback.Rev110YSecondScalar
