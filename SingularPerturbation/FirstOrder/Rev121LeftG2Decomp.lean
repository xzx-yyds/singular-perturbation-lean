import SingularPerturbation.FirstOrder.Rev120LeftScaleAndExpand

set_option autoImplicit false
set_option maxHeartbeats 16000000
open Set Filter
open scoped Topology ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.Rev120LeftScale
namespace DiplomPhysical.Pullback.Rev121LeftG2Decomp
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def VL (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ξ t s : ℝ) : ℝ :=
  Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
noncomputable def A0L (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
noncomputable def v1L (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E ξ t : ℝ) : ℝ :=
  ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
    + regM P φm E (P.x0 t) t + QlayM P φm φp Qm Qp E 1 ξ t
noncomputable def auL (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  derivWithin (fun u => P.Am u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
    (φm (P.x0 t) t + Qm ξ t)
noncomputable def axL (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  derivWithin (fun z => P.Am (φm (P.x0 t) t + Qm ξ t) z t 0)
    (Icc (-1) (P.x0 t)) (P.x0 t)
noncomputable def aeL (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (E t ξ : ℝ) : ℝ :=
  derivWithin (fun e => P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t e) (Icc 0 E) 0
noncomputable def a1L (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E t ξ : ℝ) : ℝ :=
  auL P φm Qm t ξ * v1L P φm φp Qm Qp E ξ t + axL P φm Qm t ξ * ξ + aeL P φm Qm E t ξ
noncomputable def coeffRemL (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E t ξ s : ℝ) : ℝ :=
  P.Am (VL P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s
    - A0L P φm Qm t ξ - s * a1L P φm φp Qm Qp E t ξ
theorem G2_eq_split_left (t ξ s : ℝ) :
    Diplom.G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = (Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          - A0L P φm Qm t ξ * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        - coeffRemL P φm φp Qm Qp E t ξ s
            * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * a1L P φm φp Qm Qp E t ξ
            * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        + s * deriv P.x0 t * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s ^ 2 * Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * P.fm (VL P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s := by
  unfold Diplom.G2 coeffRemL A0L VL
  ring
theorem Qm_layer (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    deriv (fun z => deriv (fun w => Qm w t) z) ξ
      - A0L P φm Qm t ξ * deriv (fun w => Qm w t) ξ = 0 := by
  have h := (DiplomPhysical.Pullback.A1UxixiLimit.Qm_second_hasDerivAt
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ).deriv
  rw [h]
  unfold A0L
  ring
theorem Q1_second_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ
      = A0L P φm Qm t ξ * deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ
        + derivWithin (fun z => P.Am z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Qm ξ t) * deriv (fun z => Qm z t) ξ
            * QlayM P φm φp Qm Qp E 1 ξ t
        + Hm P E φm Qm ξ t := by
  let Y : ℝ → ℝ := fun z => QlayM P φm φp Qm Qp E 1 z t
  let V : ℝ → ℝ := fun z => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
    (dMinus P φm φp Qm Qp E) z t
  have hYV : ∀ z : ℝ, z < 0 → deriv Y z = V z := by
    intro z hz
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t z hz.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Iic z).mono (fun y hy => le_trans hy hz.le))
    have hnh : Iic (0 : ℝ) ∈ 𝓝 z := Iic_mem_nhds hz
    have hfun : Y = fun w => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) w t := by
      funext w; rfl
    rw [hfun, ← derivWithin_of_mem_nhds hnh]
    exact hdw
  have hVderiv : HasDerivAt V (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ξ t * Y ξ
      + layerA P.Am P.x0 φm Qm ξ t * V ξ + Hm P E φm Qm ξ t) ξ := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ξ hξ.le).2
    have hdw := hsp.hasDerivAt (Iic_mem_nhds hξ)
    change HasDerivAt (fun w => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) w t)
      (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ξ t
        * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
        + layerA P.Am P.x0 φm Qm ξ t
        * leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
        + Hm P E φm Qm ξ t) ξ
    exact hdw
  have hYeq : (fun z => deriv Y z) =ᶠ[𝓝 ξ] V := by
    filter_upwards [Iio_mem_nhds hξ] with z hz
    exact hYV z hz
  have hderivY : deriv (fun z => deriv Y z) ξ = deriv V ξ := hYeq.deriv_eq
  have hVval : deriv V ξ = layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ξ t * Y ξ
      + layerA P.Am P.x0 φm Qm ξ t * V ξ + Hm P E φm Qm ξ t := hVderiv.deriv
  have hfun : (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) = (fun z => deriv Y z) := by
    funext z; rfl
  rw [hfun, hderivY, hVval]
  have hVxi : V ξ = deriv Y ξ := (hYV ξ hξ).symm
  rw [hVxi]
  simp only [Y, layerAx, layerA, A0L]
  ring
theorem Hm_eq (i : Inputs P φm φp p₀ E) (t ξ : ℝ) :
    Hm P E φm Qm ξ t
      = (derivWithin (fun z => P.Am z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Qm ξ t)
          * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
              + regM P φm E (P.x0 t) t)
          + ξ * derivWithin (fun z => P.Am (φm (P.x0 t) t + Qm ξ t) z t 0)
              (Icc (-1) (P.x0 t)) (P.x0 t)
          + derivWithin (fun e => P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t e) (Icc 0 E) 0
          - deriv P.x0 t)
        * deriv (fun z => Qm z t) ξ
        + P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
          * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 := by
  have hn : P.Am (φm (P.x0 t) t) (P.x0 t) t 0 ≠ 0 :=
    (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne'
  have h := DiplomPhysical.Pullback.LayerSourceJet.sideSource_eq (A := P.Am) (f := P.fm)
    (S := Icc (-1) (P.x0 t)) (Y := Icc P.stateLo P.stateHi) (E := E)
    (e := φm (P.x0 t) t) (x := P.x0 t) (t := t) (ξ := ξ)
    (v := regM P φm E (P.x0 t) t) (speed := deriv P.x0 t) (q := Qm ξ t)
    (Φ := deriv (fun z => Qm z t) ξ) hn
  simpa only [Hm, DiplomPhysical.Pullback.WeightedSource.profileSource,
    DiplomPhysical.Pullback.LayerSourceJet.slope, regM] using h
theorem a1L_eq (t ξ : ℝ) :
    a1L P φm φp Qm Qp E t ξ
      = derivWithin (fun z => P.Am z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Qm ξ t)
          * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
              + regM P φm E (P.x0 t) t + QlayM P φm φp Qm Qp E 1 ξ t)
        + derivWithin (fun z => P.Am (φm (P.x0 t) t + Qm ξ t) z t 0)
            (Icc (-1) (P.x0 t)) (P.x0 t) * ξ
        + derivWithin (fun e => P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t e) (Icc 0 E) 0 := by
  unfold a1L auL axL aeL v1L
  ring
theorem Y_second_actual_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ
      = A0L P φm Qm t ξ * deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ
        + (a1L P φm φp Qm Qp E t ξ - deriv P.x0 t) * deriv (fun z => Qm z t) ξ
        + A0L P φm Qm t ξ
            * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 := by
  rw [Q1_second_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q t hξ,
    Hm_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t ξ,
    a1L_eq (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξ]
  have hA0 : P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 = A0L P φm Qm t ξ := rfl
  rw [hA0]
  ring
theorem G2_decomp_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : ξ < 0) (hX : P.x0 t + s * ξ ∈ Ioo (-1) (P.x0 t)) :
    Diplom.G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = - (P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - A0L P φm Qm t ξ
            - s * a1L P φm φp Qm Qp E t ξ)
          * deriv (fun z => Qm z t) ξ
        + s * (A0L P φm Qm t ξ
              * DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
            + P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
            - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => φm x t) (P.x0 t + s * ξ)
            - P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s
            + (A0L P φm Qm t ξ
                - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                    (P.x0 t + s * ξ) t s)
              * deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
        + s ^ 2 * (deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
            - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
            + deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
                + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
            - Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        + s ^ 3 * (deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)
            + deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)) := by
  have hQm2 : deriv (fun z => deriv (fun w => Qm w t) z) ξ
      = A0L P φm Qm t ξ * deriv (fun z => Qm z t) ξ := by
    linarith [Qm_layer i q t hξ]
  rw [G2_eq_split_left]
  unfold coeffRemL
  have hV : VL P φm φp Qm Qp E ξ t s
      = Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s := rfl
  rw [hV]
  have hcoeff :
      Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - A0L P φm Qm t ξ * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - A0L P φm Qm t ξ
            - s * a1L P φm φp Qm Qp E t ξ)
          * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * a1L P φm φp Qm Qp E t ξ
          * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          * Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s := by
    ring
  rw [hcoeff]
  exact DiplomPhysical.Pullback.Rev110YSecondScalar.scalar_decomp
    (Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (P.x0 t + s * ξ) t s)
    (A0L P φm Qm t ξ)
    (a1L P φm φp Qm Qp E t ξ)
    (deriv (fun z => Qm z t) ξ)
    (deriv (fun z => deriv (fun w => Qm w t) z) ξ)
    (deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
    (deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ)
    (deriv (fun x => φm x t) (P.x0 t + s * ξ))
    (deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ))
    (deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ))
    (deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ))
    (deriv P.x0 t)
    (Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (P.x0 t + s * ξ) t s)
    (DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
    (P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0)
    s hQm2
    (Y_second_actual_left i q t hξ)
    (UxiLeftExpand_true i q t ξ s hs hξ hX)
    (UxixiLeftExpand_true i q t ξ s hs hξ hX)
end DiplomPhysical.Pullback.Rev121LeftG2Decomp
