import SingularPerturbation.FirstOrder.Rev44MovingSide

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
namespace DiplomPhysical.Pullback.Rev47
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Ut2_sub_Ut (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1)
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
        - deriv (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ) t
      = deriv P.x0 t
        * ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (1, 0)
            + (1 / ε) * deriv (fun u => Qp u t) ξ
            + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                  DiplomPhysical.Pullback.JointVariation.strip
                  ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t)) (1, 0) / (P.x0 t - 1))
            + DiplomPhysical.Pullback.HalfLineResponse.outwardV
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t) := by

  have hξeq : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
    rw [add_sub_cancel_left]
    exact mul_div_cancel_left₀ ξ (ne_of_gt hε)

  have hM := DiplomPhysical.Pullback.Rev44.moving_side (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx
  have hMex : (fun τ => φp (P.x0 τ + ε * ξ) τ + Qp ξ τ
      + ε * (regP P φp E (P.x0 τ + ε * ξ) τ
          + DiplomPhysical.Pullback.HalfLineResponse.outwardY
              (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
              (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
              (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ τ))
      = (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) := by
    funext τ
    exact (DiplomPhysical.Pullback.A1RightBase.UintFun_actual_expand_right (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q τ ε).symm
  have hUt2 : deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
      = (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
        + deriv (fun s => Qp ξ s) t
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
            + deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t) := by
    rw [← hMex]
    exact hM.deriv

  have hF := DiplomPhysical.Pullback.Rev43.Un2_time_fixed_x (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx hx0 hb

  rw [hUt2, hF.deriv]
  simp only [hξeq]

  have hQp := DiplomPhysical.Pullback.Rev34.Qp_layer_gap (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (t := t) hε hξ
  have hQp' : deriv (fun τ => Qp ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ) t
      = deriv (fun τ => Qp ξ τ) t - (deriv P.x0 t / ε) * deriv (fun u => Qp u t) ξ := by
    linarith [hQp]
  rw [hQp']

  have hφ := DiplomPhysical.Pullback.Rev25.clm_pair
    (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t)
  have hφ' : (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (0, 1)
      = (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
        - deriv P.x0 t
          * (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (1, 0) := by
    linarith [hφ]
  rw [hφ']

  have hreg := DiplomPhysical.Pullback.Rev27.clm_pair_same_time
    (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      DiplomPhysical.Pullback.JointVariation.strip ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t))
    (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2)
    (-(P.x0 t + ε * ξ - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2)
  have hreg' :
      (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t))
        (-(P.x0 t + ε * ξ - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
      = (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t))
          (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
        - ((-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2)
            - (-(P.x0 t + ε * ξ - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2))
          * (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
              DiplomPhysical.Pullback.JointVariation.strip ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t))
              (1, 0) := by
    linarith [hreg]
  rw [hreg']

  have hb2 : P.x0 t + ε * ξ - 1 = (P.x0 t - 1) + ε * ξ := by ring
  rw [hb2, DiplomPhysical.Pullback.Rev26.chi_velocity_gap hb]
  field_simp
  ring
end DiplomPhysical.Pullback.Rev47
