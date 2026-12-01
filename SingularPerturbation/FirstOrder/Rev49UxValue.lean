import SingularPerturbation.FirstOrder.Rev47Ut2SubUt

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
namespace DiplomPhysical.Pullback.Rev49
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Ut2_sub_Ut_eq_Ux (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1)
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
        - deriv (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ) t
      = deriv P.x0 t
        * Diplom.Ux (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε
            (P.x0 t + ε * ξ) t := by
  rw [DiplomPhysical.Pullback.Rev47.Ut2_sub_Ut (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx hx0 hb]
  congr 1

  have hξeq : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
    rw [add_sub_cancel_left]
    exact mul_div_cancel_left₀ ξ (ne_of_gt hε)

  have hUx := (DiplomPhysical.Pullback.Rev42.Un2_four_term (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε (x := P.x0 t + ε * ξ) (t := t) hx).deriv
  rw [Diplom.Ux, hUx]

  simp only [hξeq]

  field_simp
  ring
end DiplomPhysical.Pullback.Rev49
