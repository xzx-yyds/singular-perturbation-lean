import SingularPerturbation.FirstOrder.Rev102G2Background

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
namespace DiplomPhysical.Pullback.Rev104UxiExpand
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def regQuotR (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (x t : ℝ) : ℝ :=
  (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
      (rightClosed P.x0) (Function.uncurry φp) (x, t)
    - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
        (rightClosed P.x0) (Function.uncurry φp) (x, t) * regP P φp E x t)
  / RegularData.weightA P.Ap (Function.uncurry φp) (x, t)
theorem regP_hasDerivAt (i : Inputs P φm φp p₀ E) {X t : ℝ}
    (hX : X ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => regP P φp E y t) (regQuotR P φp E X t) X :=
  DiplomPhysical.Pullback.ProtoR37.Un2_x_part_reg_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hX
theorem regQuot_hasDerivAt (i : Inputs P φm φp p₀ E) {X t : ℝ}
    (hX : X ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => regQuotR P φp E y t) (deriv (fun y => regQuotR P φp E y t) X) X := by
  have h := DiplomPhysical.Pullback.A1RightUxixi.physRegRatioRight_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i t hX
  exact h.congr_deriv h.deriv.symm
theorem UxiRightExpand_true (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : 0 < ξ) (hX : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    DiplomPhysical.Pullback.Rev102G2Background.UxiRightExpand i q t ξ s := by
  unfold DiplomPhysical.Pullback.Rev102G2Background.UxiRightExpand
  have hdq := DiplomPhysical.Pullback.A1RightUxi.UxiR_diff_quot_eq (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hs hξ hX
  have hzero := DiplomPhysical.Pullback.A1RightUxi.UxiR_zero (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (E := E) t ξ
  have hφ : deriv (fun x => φp x t) (P.x0 t + s * ξ)
      = -P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 :=
    (i.h.ode_p (P.x0 t + s * ξ, t) hX).deriv
  have hreg : deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
      = (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
            (rightClosed P.x0) (Function.uncurry φp) (P.x0 t + s * ξ, t)
          - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
              (rightClosed P.x0) (Function.uncurry φp) (P.x0 t + s * ξ, t)
              * regP P φp E (P.x0 t + s * ξ) t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t) :=
    (regP_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hX).deriv
  have hQ1 : deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
      = DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ hξ.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Ici ξ).mono (fun y hy => le_trans hξ.le hy))
    have hnh : Ici (0 : ℝ) ∈ 𝓝 ξ := Ici_mem_nhds hξ
    have hderiv : deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
        = DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t := by
      rw [← derivWithin_of_mem_nhds hnh]
      change derivWithin (fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardY
          (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (fun t => physicalLevel P E φm φp Qm Qp t - Vp P E φp t) z t) (Ici 0) ξ
        = DiplomPhysical.Pullback.HalfLineResponse.outwardV
          (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (fun t => physicalLevel P E φm φp Qm Qp t - Vp P E φp t) ξ t
      exact hdw
    exact hderiv
  rw [hzero] at hdq
  rw [← hφ, ← hreg, ← hQ1] at hdq
  field_simp [hs.ne'] at hdq
  ring_nf at hdq ⊢
  linarith [hdq]
end DiplomPhysical.Pullback.Rev104UxiExpand
