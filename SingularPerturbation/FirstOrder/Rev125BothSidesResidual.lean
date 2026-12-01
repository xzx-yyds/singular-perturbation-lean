import SingularPerturbation.FirstOrder.Rev119RightResidual
import SingularPerturbation.FirstOrder.Rev124LeftBUniform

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
open DiplomPhysical.Pullback.Rev120LeftScale
open DiplomPhysical.Pullback.Rev121LeftG2Decomp
open DiplomPhysical.Pullback.Rev122LeftUt2RegMxx
open DiplomPhysical.Pullback.Rev123LeftTaylor
open DiplomPhysical.Pullback.Rev124LeftBUniform
namespace DiplomPhysical.Pullback.Rev125BothSidesResidual
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Am_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 ≤ s → s ≤ ε →
        |P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s| ≤ C := by
  obtain ⟨C, hC, bC⟩ := ProtoR42.coeff_bound (A := P.Am) (l := P.stateLo) (r := P.stateHi)
    (E := E) (T := P.T) (D := leftClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.leftClosed_isClosed i) (ProtoR42.leftClosed_shift i)
    (ProtoR42.leftClosed_sub_box i) (i.hAm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAm
  obtain ⟨ε₀, hε₀, hε₀E, hseg⟩ := segment_in_box_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨C, hC, ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have hz : ZsL P φm φp Qm Qp E t ξ s ∈ KboxL P E := by
    have h := hseg t ε ξ s hε hεε hξ hX hs hse (1 : ℝ) ⟨by norm_num, le_rfl⟩
    simpa only [ZsL_eq_add, one_smul] using h
  obtain ⟨⟨hy, hxD⟩, hsI⟩ := hz
  have h := bC (P.x0 t + s * ξ) t hxD
    (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) hy s hsI
  simpa only [full, ZsL] using h
theorem QlayM1_deriv_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ k > 0, ∀ t : ℝ, ∀ ξ : ℝ, ξ < 0 →
      |deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ| ≤ C * Real.exp (-k * |ξ|) := by
  obtain ⟨Cd, hCd, kd, hkd, hdec⟩ := (physical_first_order_of_fixed (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).decay
  refine ⟨Cd, hCd, kd, hkd, fun t ξ hξ => ?_⟩
  have hQ1 : deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ
      = DiplomPhysical.Pullback.HalfLineResponse.leftV
          (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ξ hξ.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Iic ξ).mono (fun y hy => le_trans hy hξ.le))
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hξ)]
    change derivWithin (fun z => DiplomPhysical.Pullback.HalfLineResponse.leftY
        (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) z t) (Iic 0) ξ
      = DiplomPhysical.Pullback.HalfLineResponse.leftV
        (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
    exact hdw
  rw [hQ1]
  have h := (hdec t ξ).1 hξ.le
  calc |DiplomPhysical.Pullback.HalfLineResponse.leftV
          (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
      ≤ |DiplomPhysical.Pullback.HalfLineResponse.leftY
            (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
          + |DiplomPhysical.Pullback.HalfLineResponse.leftV
              (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t| :=
        le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ Cd * Real.exp (-kd * |ξ|) := h
theorem Y_conv_group_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |s * ((A0L P φm Qm t ξ
              - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s)
            * deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)| ≤ C * s ^ 2 := by
  obtain ⟨C1, hC1, ε1, hε1, hε1E, hb1⟩ := A0L_AX0L_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨C2, hC2, ε2, hε2, hε2E, hb2⟩ := delta_coeff_bound_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hsm P.Am i.hAm i.pAm
  obtain ⟨CY, hCY, kY, hkY, hYdec⟩ := QlayM1_deriv_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨BY, hBY0, hBY⟩ := Rev96G2SecondOrder.poly_exp_bound hkY
  let C : ℝ := C1 * CY * BY + C2 * CY
  refine ⟨C, by dsimp only [C]; positivity, min ε1 ε2, lt_min hε1 hε2,
    (min_le_left _ _).trans hε1E, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hε1' : ε ≤ ε1 := hεε.trans (min_le_left _ _)
  have hε2' : ε ≤ ε2 := hεε.trans (min_le_right _ _)
  let A0 : ℝ := A0L P φm Qm t ξ
  let AX0 : ℝ := P.Am (φm (P.x0 t + s * ξ) t + Qm ξ t) (P.x0 t + s * ξ) t 0
  let As : ℝ := P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.x0 t + s * ξ) t s
  let Y' : ℝ := deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ
  have h1 : |A0 - AX0| ≤ C1 * (s * |ξ|) := hb1 t ε ξ s hε hε1' hξ hX hs hse
  have h2 : |As - AX0| ≤ C2 * s := hb2 t ε ξ s hε hε2' hξ hX hs hse
  have hdiff : |A0 - As| ≤ C1 * (s * |ξ|) + C2 * s := by
    calc |A0 - As| = |(A0 - AX0) - (As - AX0)| := by ring_nf
      _ ≤ |A0 - AX0| + |As - AX0| := abs_sub _ _
      _ ≤ C1 * (s * |ξ|) + C2 * s := add_le_add h1 h2
  have hY : |Y'| ≤ CY * Real.exp (-kY * |ξ|) := hYdec t ξ hξ
  have hxi_exp : |ξ| * Real.exp (-kY * |ξ|) ≤ BY := by
    have hle : |ξ| ≤ 1 + |ξ| := by linarith
    exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans (hBY |ξ| (abs_nonneg ξ))
  have hexp1 : Real.exp (-kY * |ξ|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hkY, abs_nonneg ξ]
  change |s * ((A0 - As) * Y')| ≤ C * s ^ 2
  rw [abs_mul, abs_mul, abs_of_pos hs]
  have hmul : |A0 - As| * |Y'|
      ≤ (C1 * (s * |ξ|) + C2 * s) * (CY * Real.exp (-kY * |ξ|)) :=
    mul_le_mul hdiff hY (abs_nonneg _) (by positivity)
  calc s * (|A0 - As| * |Y'|)
      ≤ s * ((C1 * (s * |ξ|) + C2 * s) * (CY * Real.exp (-kY * |ξ|))) :=
        mul_le_mul_of_nonneg_left hmul hs.le
    _ = C1 * CY * s ^ 2 * (|ξ| * Real.exp (-kY * |ξ|))
        + C2 * CY * s ^ 2 * Real.exp (-kY * |ξ|) := by ring
    _ ≤ C1 * CY * s ^ 2 * BY + C2 * CY * s ^ 2 * 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hxi_exp (by positivity))
          (mul_le_mul_of_nonneg_left hexp1 (by positivity))
    _ = C * s ^ 2 := by dsimp only [C]; ring
set_option maxHeartbeats 16000000 in
theorem G2_left_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |Diplom.G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s|
          ≤ C * s ^ 2 := by

  obtain ⟨C1, hC1, ε1, hε1, hε1E, hb1⟩ := coeff_remainder_weighted_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨C2, hC2, ε2, hε2, hε2E, hb2⟩ := B_uniform_bound_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨C3, hC3, ε3, hε3, hε3E, hb3⟩ := Y_conv_group_bound_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨Kφxx, hKφxx, hbφxx⟩ := outer_hessian_bound_strict_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Kgap, hKgap, hgap⟩ := outer_slope_gap_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Msl, hMsl, hsl⟩ := slope_m_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨CAm, hCAm, εAm, hεAm, hεAmE, hbAm⟩ := Am_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨Mreg, hMreg, hbreg⟩ := regM_deriv_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Mx0, hMx0, hbx0⟩ := ProtoR33.x0_deriv_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨CY, hCY, kY, hkY, hYdec⟩ := QlayM1_deriv_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨CUt2, hCUt2, hbUt2⟩ := Ut2_uniform_bound_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Cregxx, hCregxx, hbregxx⟩ := regM_xx_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  let εstar : ℝ := min (min ε1 ε2) (min ε3 εAm)
  have hεstar_pos : 0 < εstar := lt_min (lt_min hε1 hε2) (lt_min hε3 hεAm)
  have hεstarE : εstar ≤ E := (min_le_left _ _).trans ((min_le_left _ _).trans hε1E)
  let C4 : ℝ := Kφxx + CAm * Mreg + Mx0 * (Msl + 2 * Kgap + CY) + CUt2
  let C5 : ℝ := E * (Cregxx + Mx0 * Mreg)
  let C : ℝ := C1 + C2 + C3 + C4 + C5 + 1
  have hC4_0 : 0 ≤ C4 := by
    dsimp only [C4]
    nlinarith [hKφxx, hCAm, hMreg, hMx0.le, hMsl, hKgap, hCY.le, hCUt2]
  have hC5_0 : 0 ≤ C5 := by
    dsimp only [C5]
    exact mul_nonneg i.hE.le (add_nonneg hCregxx (mul_nonneg hMx0.le hMreg))
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [hC1, hC2, hC3, hC4_0, hC5_0]
  refine ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hε1' : ε ≤ ε1 := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2' : ε ≤ ε2 := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3' : ε ≤ ε3 := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεAm' : ε ≤ εAm := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsE : s ≤ E := hse.trans (hεε.trans hεstarE)
  have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
  have hXs_lo : -1 < P.x0 t + s * ξ := by linarith
  have hXs_hi : P.x0 t + s * ξ < P.x0 t := by nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hXs_mem : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t) := ⟨hXs_lo, hXs_hi⟩

  rw [G2_decomp_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t ξ s hs hξ hXs_mem]

  let G1 : ℝ := - (P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s
      - A0L P φm Qm t ξ
      - s * a1L P φm φp Qm Qp E t ξ)
    * deriv (fun z => Qm z t) ξ
  let G2b : ℝ := s * (A0L P φm Qm t ξ
        * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
      + P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
      - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => φm x t) (P.x0 t + s * ξ)
      - P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s)
  let G3 : ℝ := s * ((A0L P φm Qm t ξ
        - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s)
      * deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
  let G4 : ℝ := s ^ 2 * (deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
      - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
      + deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
          + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
      - Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
  let G5 : ℝ := s ^ 3 * (deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)
      + deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ))
  have hsplit :
      - (P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          - A0L P φm Qm t ξ - s * a1L P φm φp Qm Qp E t ξ)
        * deriv (fun z => Qm z t) ξ
      + s * (A0L P φm Qm t ξ
            * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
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
          + deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ))
      = G1 + (G2b + G3) + G4 + G5 := by
    dsimp only [G1, G2b, G3, G4, G5]; ring
  rw [hsplit]

  have hG1 : |G1| ≤ C1 * s ^ 2 := by
    dsimp only [G1]
    rw [neg_mul, abs_neg]
    exact hb1 t ε ξ s hε hε1' hξ hX hs.le hse

  have hG2b : |G2b| ≤ C2 * s ^ 2 := hb2 t ε ξ s hε hε2' hξ hX hs hse

  have hG3 : |G3| ≤ C3 * s ^ 2 := hb3 t ε ξ s hε hε3' hξ hX hs hse

  have hG4 : |G4| ≤ C4 * s ^ 2 := by
    dsimp only [G4]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have h4a : |deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)| ≤ Kφxx :=
      hbφxx t ε ξ s hε hξ hX hs hse
    have h4b : |P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)|
        ≤ CAm * Mreg := by
      rw [abs_mul]
      exact mul_le_mul (hbAm t ε ξ s hε hεAm' hξ hX hs.le hse)
        (hbreg t (P.x0 t + s * ξ) hXs_mem) (abs_nonneg _) hCAm
    have hdX_abs : |deriv (fun x => φm x t) (P.x0 t + s * ξ)| ≤ Msl + 2 * Kgap := by
      have hd : |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t| ≤ Msl := hsl t
      have hdg : |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
          - deriv (fun x => φm x t) (P.x0 t + s * ξ)| ≤ Kgap * (s * |ξ|) :=
        hgap t ε ξ s hε hξ hX hs hse
      have hx0 : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
      have hsξ2 : s * |ξ| ≤ 2 := by
        have hpos : s * |ξ| = P.x0 t - (P.x0 t + s * ξ) := by rw [abs_of_neg hξ]; ring
        linarith
      calc |deriv (fun x => φm x t) (P.x0 t + s * ξ)|
          = |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
              - (LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
                  - deriv (fun x => φm x t) (P.x0 t + s * ξ))| := by ring_nf
        _ ≤ |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t|
              + |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
                  - deriv (fun x => φm x t) (P.x0 t + s * ξ)| := abs_sub _ _
        _ ≤ Msl + Kgap * (s * |ξ|) := add_le_add hd hdg
        _ ≤ Msl + 2 * Kgap := by nlinarith [hKgap, mul_le_mul_of_nonneg_left hsξ2 hKgap]
    have hY_abs : |deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ| ≤ CY := by
      have hexp1 : Real.exp (-kY * |ξ|) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hkY, abs_nonneg ξ]
      calc |deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ|
          ≤ CY * Real.exp (-kY * |ξ|) := hYdec t ξ hξ
        _ ≤ CY * 1 := mul_le_mul_of_nonneg_left hexp1 hCY.le
        _ = CY := mul_one CY
    have h4c : |deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
          + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)|
        ≤ Mx0 * (Msl + 2 * Kgap + CY) := by
      rw [abs_mul]
      exact mul_le_mul (hbx0 t)
        ((abs_add_le _ _).trans (add_le_add hdX_abs hY_abs))
        (abs_nonneg _) hMx0.le
    have h4d : |Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s| ≤ CUt2 :=
      hbUt2 t s ξ hs hsE hξ hXs_mem
    have hbr4 : |deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
        - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
        + deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
            + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
        - Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s| ≤ C4 := by
      let a1 := deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
      let a2 := P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
      let a3 := deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
          + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
      let a4 := Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      change |a1 - a2 + a3 - a4| ≤ C4
      have t1 := abs_sub (a1 - a2 + a3) a4
      have t2 := abs_add_le (a1 - a2) a3
      have t3 := abs_sub a1 a2
      dsimp only [C4]
      linarith [t1, t2, t3, h4a, h4b, h4c, h4d]
    calc s ^ 2 * |deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
            - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
            + deriv P.x0 t * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
                + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
            - Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s|
        ≤ s ^ 2 * C4 := mul_le_mul_of_nonneg_left hbr4 (sq_nonneg s)
      _ = C4 * s ^ 2 := by ring

  have hG5 : |G5| ≤ C5 * s ^ 2 := by
    dsimp only [G5]
    rw [abs_mul, show |s ^ 3| = s * s ^ 2 by
      rw [show s ^ 3 = s * s ^ 2 by ring, abs_mul, abs_of_pos hs, abs_of_nonneg (sq_nonneg s)]]
    have h5a : |deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)| ≤ Cregxx :=
      hbregxx t (P.x0 t + s * ξ) hXs_mem
    have h5b : |deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)| ≤ Mx0 * Mreg := by
      rw [abs_mul]
      exact mul_le_mul (hbx0 t) (hbreg t (P.x0 t + s * ξ) hXs_mem) (abs_nonneg _) hMx0.le
    have hbr5 : |deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)
        + deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)|
        ≤ Cregxx + Mx0 * Mreg :=
      (abs_add_le _ _).trans (add_le_add h5a h5b)
    calc s * s ^ 2 * |deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)
            + deriv P.x0 t * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)|
        ≤ s * s ^ 2 * (Cregxx + Mx0 * Mreg) :=
          mul_le_mul_of_nonneg_left hbr5 (mul_nonneg hs.le (sq_nonneg s))
      _ ≤ E * s ^ 2 * (Cregxx + Mx0 * Mreg) := by
          have hnon : 0 ≤ s ^ 2 * (Cregxx + Mx0 * Mreg) :=
            mul_nonneg (sq_nonneg s) (add_nonneg hCregxx (mul_nonneg hMx0.le hMreg))
          nlinarith [mul_le_mul_of_nonneg_right hsE hnon]
      _ = C5 * s ^ 2 := by dsimp only [C5]; ring

  have hsum : |G1 + (G2b + G3) + G4 + G5| ≤ (C1 + C2 + C3 + C4 + C5) * s ^ 2 := by
    have ht1 := abs_add_le (G1 + (G2b + G3) + G4) G5
    have ht2 := abs_add_le (G1 + (G2b + G3)) G4
    have ht3 := abs_add_le G1 (G2b + G3)
    have ht4 := abs_add_le G2b G3
    linarith [ht1, ht2, ht3, ht4, hG1, hG2b, hG3, hG4, hG5]
  calc |G1 + (G2b + G3) + G4 + G5|
      ≤ (C1 + C2 + C3 + C4 + C5) * s ^ 2 := hsum
    _ ≤ C * s ^ 2 := by
        dsimp only [C]
        nlinarith [sq_nonneg s]
theorem left_residual_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, ∀ x ∈ Ioo (-1) (P.x0 t),
        |Diplom.ResidualSide P.Am P.fm
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
          ε x t| ≤ C * ε := by
  obtain ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, hG2⟩ := G2_left_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, ?_⟩
  intro ε hε hεε t x hx
  let ξ : ℝ := (x - P.x0 t) / ε
  have hξ : ξ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hx.2) hε
  have hx_eq : P.x0 t + ε * ξ = x := by
    dsimp only [ξ]
    rw [mul_div_cancel₀ _ hε.ne']
    ring
  have hXlo : -1 < P.x0 t + ε * ξ := by rw [hx_eq]; exact hx.1
  have hXmem : P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t) := by rw [hx_eq]; exact hx
  have hbound := hG2 t ε ξ ε hε hεε hξ hXlo hε le_rfl
  have hscale := G2_eq_eps_ResidualSide_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hXmem
  rw [hscale, hx_eq, abs_mul, abs_of_pos hε] at hbound
  have hbound' : ε * |Diplom.ResidualSide P.Am P.fm
      (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε x t|
      ≤ ε * (C * ε) := by
    calc ε * |Diplom.ResidualSide P.Am P.fm
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε x t|
        ≤ C * ε ^ 2 := hbound
      _ = ε * (C * ε) := by ring
  exact le_of_mul_le_mul_left hbound' hε
theorem left_residual_uniform_bound_lt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ, ∀ x ∈ Ioo (-1) (P.x0 t),
        |Diplom.ResidualSide P.Am P.fm
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
          ε x t| ≤ C * ε := by
  obtain ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, hb⟩ := left_residual_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  exact ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, fun ε hε hεlt t x hx => hb ε hε hεlt.le t x hx⟩
theorem both_sides_residual_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ,
        (∀ x ∈ Ioo (-1) (P.x0 t),
          |Diplom.ResidualSide P.Am P.fm
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
            ε x t| ≤ C * ε) ∧
        (∀ x ∈ Ioo (P.x0 t) 1,
          |Diplom.ResidualSide P.Ap P.fp
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
            ε x t| ≤ C * ε) := by
  obtain ⟨εL, hεL, hεLE, CL, hCL, hL⟩ := left_residual_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εR, hεR, hεRE, CR, hCR, hR⟩ := Rev119RightResidual.right_residual_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨min εL εR, lt_min hεL hεR, (min_le_left _ _).trans hεLE,
    max CL CR, lt_of_lt_of_le hCL (le_max_left _ _), ?_⟩
  intro ε hε hεε t
  exact ⟨
    fun x hx => (hL ε hε (hεε.trans (min_le_left _ _)) t x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le),
    fun x hx => (hR ε hε (hεε.trans (min_le_right _ _)) t x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
  ⟩
theorem both_sides_residual_uniform_bound_lt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ,
        (∀ x ∈ Ioo (-1) (P.x0 t),
          |Diplom.ResidualSide P.Am P.fm
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
            ε x t| ≤ C * ε) ∧
        (∀ x ∈ Ioo (P.x0 t) 1,
          |Diplom.ResidualSide P.Ap P.fp
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
            ε x t| ≤ C * ε) := by
  obtain ⟨ε₀, hε₀, hε₀E, C, hC, hb⟩ := both_sides_residual_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  exact ⟨ε₀, hε₀, hε₀E, C, hC, fun ε hε hεlt t => hb ε hε hεlt.le t⟩
end DiplomPhysical.Pullback.Rev125BothSidesResidual
