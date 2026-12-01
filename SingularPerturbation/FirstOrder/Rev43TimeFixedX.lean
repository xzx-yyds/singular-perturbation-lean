import SingularPerturbation.FirstOrder.Rev42Un2FourTerm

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
namespace DiplomPhysical.Pullback.Rev43
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Un2_time_fixed_x (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (_hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1)
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    HasDerivAt
      (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (0, 1)
        + deriv (fun s => Qp ((P.x0 t + ε * ξ - P.x0 s) / ε) s) t
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip
                ((P.x0 t + ε * ξ - 1) / (P.x0 t - 1), t))
              (-(P.x0 t + ε * ξ - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
            + (deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
                  (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                  (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                  (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
                  ((P.x0 t + ε * ξ - P.x0 t) / ε) t') t
                + DiplomPhysical.Pullback.HalfLineResponse.outwardV
                    (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                    (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                    (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
                    ((P.x0 t + ε * ξ - P.x0 t) / ε) t * (-(deriv P.x0 t) / ε)))) t := by

  have hnb : ∀ᶠ τ in 𝓝 t, P.x0 τ < P.x0 t + ε * ξ :=
    i.h.geometry.interface_continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx.1)

  have hφ := DiplomPhysical.Pullback.Rev28.phi_fixed_value_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (ξ := ξ) (ε := ε) (t := t) hx
  have hQ := DiplomPhysical.Pullback.ProtoR58.movingQ0_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε
    (x := P.x0 t + ε * ξ) (t := t) hx
  have hr := DiplomPhysical.Pullback.Rev30.regP_fixed_deriv (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (x := P.x0 t + ε * ξ) (t := t) hx hx0 hb
  have hY := DiplomPhysical.Pullback.ProtoR56.movingLayer_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε
    (x := P.x0 t + ε * ξ) (t := t) hx
  have hcomb := (hφ.add hQ).add ((hr.add hY).const_mul ε)

  have hG : (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ)
      =ᶠ[𝓝 t]
      (fun τ => φp (P.x0 t + ε * ξ) τ + Qp ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ
        + ε * (regP P φp E (P.x0 t + ε * ξ) τ
            + DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
                ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ)) := by
    filter_upwards [hnb] with τ hτ
    exact DiplomPhysical.Pullback.ProtoR36.Un2_eq_branch_right (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) hε (x := P.x0 t + ε * ξ) (t := τ) hτ
  exact hcomb.congr_of_eventuallyEq hG
end DiplomPhysical.Pullback.Rev43
