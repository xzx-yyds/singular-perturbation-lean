import SingularPerturbation.FirstOrder.Rev18G2Factor
import SingularPerturbation.FirstOrder.Rev52UxixiSq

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
namespace DiplomPhysical.Pullback.Rev55
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem G2_eq_eps_ResidualSide_right (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = ε * Diplom.ResidualSide P.Ap P.fp
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε (P.x0 t + ε * ξ) t := by
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : ((3 : ℕ) : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hb : P.x0 t - 1 ≠ 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith

  refine DiplomPhysical.Pullback.Rev18.G2_eq_eps_ResidualSide (A := P.Ap) (f := P.fp)
    (ubar := ubarP P φp E) (Q := QlayP P φm φp Qm Qp E) (n := 1) (x0 := P.x0)
    (ξ := ξ) (t := t) (ε := ε)
    (U := fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
    (Ux := deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t + ε * ξ))
    (Uxx := deriv (fun x => deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x) (P.x0 t + ε * ξ))
    (Ut := deriv (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ) t)
    ?_ ?_ ?_ rfl rfl rfl ?_
  ·

    exact DiplomPhysical.Pullback.A1RightUxi.UxiR_eq_smul_deriv_Un2 (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t (ξ := ξ) (s := ε) hε hξ hx
  ·

    exact DiplomPhysical.Pullback.Rev52.Uxixi_eq_eps_sq_Uxx_right (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx
  ·

    have hgap := DiplomPhysical.Pullback.Rev49.Ut2_sub_Ut_eq_Ux (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx hx0 hb

    show deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
        = deriv (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ) t
          + deriv P.x0 t
            * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t + ε * ξ)
    exact sub_eq_iff_eq_add'.mp hgap
  ·

    exact (DiplomPhysical.Pullback.A1RightUxi.UintFun_eq_Un2_comp_right (P := P) (φm := φm)
      (φp := φp) (E := E) (s := ε) (ξ' := ξ) (t := t) hε hξ).symm
end DiplomPhysical.Pullback.Rev55
