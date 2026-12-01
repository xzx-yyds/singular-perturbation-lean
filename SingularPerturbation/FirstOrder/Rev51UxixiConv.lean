import SingularPerturbation.FirstOrder.A1RightUxi
import SingularPerturbation.FirstOrder.Rev49UxValue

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
namespace DiplomPhysical.Pullback.Rev51
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Uxi_eventuallyEq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    (fun z => Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 z t ε)
      =ᶠ[𝓝 ξ]
    (fun z => ε * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
        (P.x0 t + ε * z)) := by

  have h1 : ∀ᶠ z in 𝓝 ξ, 0 < z := eventually_gt_nhds hξ
  have h2 : ∀ᶠ z in 𝓝 ξ, P.x0 t + ε * z ∈ Ioo (P.x0 t) 1 := by
    have hcont : ContinuousAt (fun z : ℝ => P.x0 t + ε * z) ξ :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hmem : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1 := hx
    exact hcont.preimage_mem_nhds (Ioo_mem_nhds hx.1 hx.2)
  filter_upwards [h1, h2] with z hz hmem
  exact DiplomPhysical.Pullback.A1RightUxi.UxiR_eq_smul_deriv_Un2 (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t (ξ := z) (s := ε) hε hz hmem
theorem Uxixi_eq_deriv_affine (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = deriv (fun z => ε * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (P.x0 t + ε * z)) ξ := by
  rw [Diplom.Uxixi]
  exact Filter.EventuallyEq.deriv_eq
    (Uxi_eventuallyEq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hξ hx)
end DiplomPhysical.Pullback.Rev51
