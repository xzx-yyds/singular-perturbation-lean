import SingularPerturbation.FirstOrder.Rev43TimeFixedX

set_option autoImplicit false
set_option maxHeartbeats 16000000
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
namespace DiplomPhysical.Pullback.Rev44
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem moving_side (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    HasDerivAt
      (fun τ => φp (P.x0 τ + ε * ξ) τ + Qp ξ τ
        + ε * (regP P φp E (P.x0 τ + ε * ξ) τ
            + DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ τ))
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
        + deriv (fun s => Qp ξ s) t
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip
                (1 + ε * ξ / (P.x0 t - 1), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
            + deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t)) t := by

  have hp := DiplomPhysical.Pullback.A1RightTime.outer_path_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hx
  have hq := DiplomPhysical.Pullback.ProtoR57.Q0_fixed_time_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ξ := ξ) hξ.le t
  have hr := DiplomPhysical.Pullback.A1RightTime.strip_path_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hε hξ hx
  have hyEx := DiplomPhysical.Pullback.ProtoR17b.right_response_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (r := ξ) hξ.le t
  have hy : HasDerivAt (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
      (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
      (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t')
      (deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
        (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
        (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
        (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t) t :=
    hyEx.differentiableAt.hasDerivAt

  exact (hp.add hq).add ((hr.add hy).const_mul ε)
end DiplomPhysical.Pullback.Rev44
