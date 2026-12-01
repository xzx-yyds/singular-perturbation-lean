import SingularPerturbation.FirstOrder.Rev104UxiExpand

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
namespace DiplomPhysical.Pullback.Rev107UxixiExpand
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def B (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (t y : ℝ) : ℝ :=
  (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
      (rightClosed P.x0) (Function.uncurry φp) (y, t)
    - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
        (rightClosed P.x0) (Function.uncurry φp) (y, t) * regP P φp E y t)
  / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)
theorem regP_deriv_eq_B (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    deriv (fun y => regP P φp E y t) X = B P φp E t X :=
  (DiplomPhysical.Pullback.ProtoR37.Un2_x_part_reg_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hX).deriv
theorem regP_deriv_eq_B_eventually (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    (fun y => deriv (fun z => regP P φp E z t) y) =ᶠ[𝓝 X] (fun y => B P φp E t y) := by
  filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
  exact regP_deriv_eq_B (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
theorem B_hasDerivAt (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => B P φp E t y) (deriv (fun y => B P φp E t y) X) X := by
  have h := DiplomPhysical.Pullback.A1RightUxixi.physRegRatioRight_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i t hX
  have hfun : (fun y => B P φp E t y)
      = (fun y => (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
            (rightClosed P.x0) (Function.uncurry φp) (y, t)
          - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
              (rightClosed P.x0) (Function.uncurry φp) (y, t) * regP P φp E y t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)) := by
    funext y; rfl
  rw [hfun]
  exact h.congr_deriv h.deriv.symm
set_option maxHeartbeats 16000000 in
theorem UxixiRightExpand_true (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : 0 < ξ) (hX : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    DiplomPhysical.Pullback.Rev102G2Background.UxixiRightExpand i q t ξ s := by
  unfold DiplomPhysical.Pullback.Rev102G2Background.UxixiRightExpand
  have hev : ∀ᶠ ξ' in 𝓝 ξ, 0 < ξ' ∧ P.x0 t + s * ξ' ∈ Ioo (P.x0 t) 1 :=
    DiplomPhysical.Pullback.A1RightUxixi.eventually_strict_side_right P t hξ hX
  have heq : (fun ξ' => Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ' t s)
      =ᶠ[𝓝 ξ] (fun ξ' => deriv (fun z => Qp z t) ξ'
        + s * (deriv (fun x => φp x t) (P.x0 t + s * ξ')
            + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ')
        + s ^ 2 * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ')) := by
    filter_upwards [hev] with ξ' hξ'
    exact DiplomPhysical.Pullback.Rev104UxiExpand.UxiRightExpand_true (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ' s hs hξ'.1 hξ'.2
  rw [show Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun ξ' => Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ' t s) ξ from rfl]
  rw [heq.deriv_eq]
  let R : ℝ → ℝ := fun ξ' => deriv (fun z => Qp z t) ξ'
        + s * (deriv (fun x => φp x t) (P.x0 t + s * ξ')
            + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ')
        + s ^ 2 * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ')
  have hq2 : HasDerivAt (fun ξ' => deriv (fun z => Qp z t) ξ')
      (deriv (fun z => deriv (fun w => Qp w t) z) ξ) ξ :=
    (DiplomPhysical.Pullback.A1RightUxixi.Qp_second_hasDerivAt (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ).differentiableAt.hasDerivAt
  have hφ : HasDerivAt (fun ξ' => deriv (fun x => φp x t) (P.x0 t + s * ξ'))
      (s * deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)) ξ := by
    have heqφ : (fun y => deriv (fun x => φp x t) y) =ᶠ[𝓝 (P.x0 t + s * ξ)]
        (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) := by
      filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
      exact (i.h.ode_p (y, t) hy).deriv
    have hh : HasDerivAt (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t)
        (deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) := by
      have h := DiplomPhysical.Pullback.A1RightSlope.physRatioRight_hasDerivAt (P := P) (φm := φm)
        (φp := φp) (p₀ := p₀) (E := E) i t hX
      simpa only [DiplomPhysical.Pullback.Rev80.hphys] using h.congr_deriv h.deriv.symm
    have htrans : HasDerivAt (fun y => deriv (fun x => φp x t) y)
        (deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) :=
      hh.congr_of_eventuallyEq heqφ
    have hout : HasDerivAt (fun x => deriv (fun y => φp y t) x)
        (deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) :=
      htrans.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using hout.comp ξ (DiplomPhysical.Pullback.A1UxixiLimit.path_hasDerivAt P t s ξ)
  have hQ1 : HasDerivAt (fun ξ' => deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ')
      (deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ) ξ := by
    let Yp : ℝ → ℝ := fun z => QlayP P φm φp Qm Qp E 1 z t
    let Vp : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) z t
    have hYV : ∀ z : ℝ, 0 < z → deriv Yp z = Vp z := by
      intro z hz
      have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t z hz.le).1
      have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Ici z).mono (fun y hy => le_trans hz.le hy))
      have hnh : Ici (0 : ℝ) ∈ 𝓝 z := Ici_mem_nhds hz
      have hfun : Yp = fun w => DiplomPhysical.Pullback.HalfLineResponse.outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) w t := by
        funext w; dsimp only [Yp]; rfl
      rw [hfun, ← derivWithin_of_mem_nhds hnh]
      exact hdw
    have hVderiv : HasDerivAt Vp (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t * Yp ξ
        + layerA P.Ap P.x0 φp Qp ξ t * Vp ξ + Hp P E φp Qp ξ t) ξ := by
      have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ hξ.le).2
      have hdw := hsp.hasDerivAt (Ici_mem_nhds hξ)
      change HasDerivAt (fun w => DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) w t)
        (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t
          * DiplomPhysical.Pullback.HalfLineResponse.outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) ξ t
          + layerA P.Ap P.x0 φp Qp ξ t
          * DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) ξ t
          + Hp P E φp Qp ξ t) ξ
      exact hdw
    have hYeq : (fun z => deriv Yp z) =ᶠ[𝓝 ξ] Vp := by
      filter_upwards [Ioi_mem_nhds hξ] with z hz
      exact hYV z hz
    have hderivY : HasDerivAt (fun ξ' => deriv Yp ξ') (deriv (fun z => deriv Yp z) ξ) ξ :=
      (hVderiv.congr_of_eventuallyEq hYeq).differentiableAt.hasDerivAt
    have hYfun : (fun ξ' => deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ') = (fun ξ' => deriv Yp ξ') := by
      funext ξ'; rfl
    rw [hYfun]
    exact hderivY
  have hreg : HasDerivAt (fun ξ' => deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ'))
      (s * deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)) ξ := by
    have heqB := regP_deriv_eq_B_eventually (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hX
    have hB := B_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hX
    have htrans : HasDerivAt (fun y => deriv (fun z => regP P φp E z t) y)
        (deriv (fun y => B P φp E t y) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) :=
      hB.congr_of_eventuallyEq heqB
    have hout : HasDerivAt (fun x => deriv (fun y => regP P φp E y t) x)
        (deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) :=
      htrans.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using hout.comp ξ (DiplomPhysical.Pullback.A1UxixiLimit.path_hasDerivAt P t s ξ)
  have hsum2 : HasDerivAt (fun ξ' => s * (deriv (fun x => φp x t) (P.x0 t + s * ξ')
        + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ'))
      (s * (s * deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
          + deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ)) ξ :=
    (hφ.add hQ1).const_mul s
  have hsum3 : HasDerivAt (fun ξ' => s ^ 2 * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ'))
      (s ^ 2 * (s * deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ))) ξ :=
    hreg.const_mul (s ^ 2)
  have hR : HasDerivAt R (deriv (fun z => deriv (fun w => Qp w t) z) ξ
      + s * (s * deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
          + deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ)
      + s ^ 2 * (s * deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ))) ξ := by
    dsimp only [R]
    exact (hq2.add hsum2).add hsum3
  rw [hR.deriv]
  ring
end DiplomPhysical.Pullback.Rev107UxixiExpand
