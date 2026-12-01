import SingularPerturbation.FirstOrder.Rev111G2Decomp
import SingularPerturbation.FirstOrder.Rev118RegPxx
import SingularPerturbation.FirstOrder.Rev55G2Scale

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
namespace DiplomPhysical.Pullback.Rev119RightResidual
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Ap_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        |P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s| ≤ C := by
  obtain ⟨C, hC, bC⟩ := ProtoR42.coeff_bound (A := P.Ap) (l := P.stateLo) (r := P.stateHi)
    (E := E) (T := P.T) (D := rightClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.rightClosed_isClosed i) (ProtoR42.rightClosed_shift i)
    (ProtoR42.rightClosed_sub_box i) (i.hAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAp
  obtain ⟨ε₀, hε₀, hε₀E, hseg⟩ := Rev93.segment_in_box (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨C, hC, ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have hz : Rev93.Zs P φm φp Qm Qp E t ξ s ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    have := hseg t ε ξ s hε hεε hξ hX hs hse (1 : ℝ) ⟨by norm_num, le_rfl⟩
    simpa only [Rev93.Zs_eq_add, one_smul] using this
  obtain ⟨⟨hy, hxD⟩, hsI⟩ := hz
  have h := bC (P.x0 t + s * ξ) t hxD
    (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) hy s hsI
  simpa only [full, Rev93.Zs] using h
theorem QlayP1_deriv_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ k > 0, ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ →
      |deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ| ≤ C * Real.exp (-k * ξ) := by
  obtain ⟨Cd, hCd, kd, hkd, hdec⟩ := (physical_first_order_of_fixed (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).decay
  refine ⟨Cd, hCd, kd, hkd, fun t ξ hξ => ?_⟩
  have hQ1 : deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
      = DiplomPhysical.Pullback.HalfLineResponse.outwardV
          (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ hξ.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Ici ξ).mono (fun y hy => le_trans hξ.le hy))
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hξ)]
    change derivWithin (fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardY
        (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vp P E φp t) z t) (Ici 0) ξ
      = DiplomPhysical.Pullback.HalfLineResponse.outwardV
        (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vp P E φp t) ξ t
    exact hdw
  rw [hQ1]
  have h := (hdec t ξ).2 hξ.le
  calc |DiplomPhysical.Pullback.HalfLineResponse.outwardV
          (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
      ≤ |DiplomPhysical.Pullback.HalfLineResponse.outwardY
            (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
          + |DiplomPhysical.Pullback.HalfLineResponse.outwardV
              (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t| :=
        le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ Cd * Real.exp (-kd * |ξ|) := h
    _ = Cd * Real.exp (-kd * ξ) := by rw [abs_of_nonneg hξ.le]
theorem Y_conv_group_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε →
        |s * ((DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
              - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s)
            * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)| ≤ C * s ^ 2 := by
  obtain ⟨C115, hC115, ε115, hε115, hε115E, hb115⟩ := Rev115A0AX0.A0_AX0_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨C113, hC113, ε113, hε113, hε113E, hb113⟩ := Rev113DeltaCoeff.delta_coeff_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hsm P.Ap i.hAp i.pAp
  obtain ⟨CY, hCY, kY, hkY, hYdec⟩ := QlayP1_deriv_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨BY, hBY0, hBY⟩ := Rev96G2SecondOrder.poly_exp_bound hkY
  let C : ℝ := C115 * CY * BY + C113 * CY
  refine ⟨C, by dsimp only [C]; positivity, min ε115 ε113, lt_min hε115 hε113,
    (min_le_left _ _).trans hε115E, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hε115' : ε ≤ ε115 := hεε.trans (min_le_left _ _)
  have hε113' : ε ≤ ε113 := hεε.trans (min_le_right _ _)
  let A0 : ℝ := DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
  let AX0 : ℝ := P.Ap (φp (P.x0 t + s * ξ) t + Qp ξ t) (P.x0 t + s * ξ) t 0
  let As : ℝ := P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
    (P.x0 t + s * ξ) t s
  let Y' : ℝ := deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
  have h1 : |A0 - AX0| ≤ C115 * (s * ξ) := by
    simpa only [A0, AX0, DiplomPhysical.Pullback.Rev95G2Residual.A0] using
      hb115 t ε ξ s hε hε115' hξ hX hs hse
  have h2 : |As - AX0| ≤ C113 * s := by
    simpa only [As, AX0, RegularData.full] using
      hb113 t ε ξ s hε hε113' hξ hX hs hse
  have hdiff : |A0 - As| ≤ C115 * (s * ξ) + C113 * s := by
    calc |A0 - As| = |(A0 - AX0) - (As - AX0)| := by ring_nf
      _ ≤ |A0 - AX0| + |As - AX0| := abs_sub _ _
      _ ≤ C115 * (s * ξ) + C113 * s := add_le_add h1 h2
  have hY : |Y'| ≤ CY * Real.exp (-kY * ξ) := hYdec t ξ hξ
  have hxi_exp : ξ * Real.exp (-kY * ξ) ≤ BY := by
    have hle : ξ ≤ 1 + ξ := by linarith
    exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans (hBY ξ hξ.le)
  have hexp1 : Real.exp (-kY * ξ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hkY, hξ]
  change |s * ((A0 - As) * Y')| ≤ C * s ^ 2
  rw [abs_mul, abs_mul, abs_of_pos hs]
  have hmul : |A0 - As| * |Y'|
      ≤ (C115 * (s * ξ) + C113 * s) * (CY * Real.exp (-kY * ξ)) :=
    mul_le_mul hdiff hY (abs_nonneg _) (by positivity)
  calc s * (|A0 - As| * |Y'|)
      ≤ s * ((C115 * (s * ξ) + C113 * s) * (CY * Real.exp (-kY * ξ))) :=
        mul_le_mul_of_nonneg_left hmul hs.le
    _ = C115 * CY * s ^ 2 * (ξ * Real.exp (-kY * ξ))
        + C113 * CY * s ^ 2 * Real.exp (-kY * ξ) := by ring
    _ ≤ C115 * CY * s ^ 2 * BY + C113 * CY * s ^ 2 * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hxi_exp (by positivity))
          (mul_le_mul_of_nonneg_left hexp1 (by positivity))
    _ = C * s ^ 2 := by dsimp only [C]; ring
set_option maxHeartbeats 16000000 in
theorem G2_right_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε →
        |Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s|
          ≤ C * s ^ 2 := by

  obtain ⟨C1, hC1, ε1, hε1, hε1E, hb1⟩ := Rev94CoeffTaylor.coeff_remainder_weighted
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨C2, hC2, ε2, hε2, hε2E, hb2⟩ := Rev114BUniform.B_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨C3, hC3, ε3, hε3, hε3E, hb3⟩ := Y_conv_group_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm

  obtain ⟨K97, hK97, hb97⟩ := Rev97OuterHessian.outer_hessian_bound_strict
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Kgap, hKgap, hgap⟩ := Rev97OuterHessian.outer_slope_gap
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨MGR, hMGR, hGR⟩ := ProtoR39.GR_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨CAp, hCAp, εAp, hεAp, hεApE, hbAp⟩ := Ap_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨M67, hM67, hb67⟩ := Rev67.regP_deriv_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Mx0, hMx0, hbx0⟩ := ProtoR33.x0_deriv_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨CY, hCY, kY, hkY, hYdec⟩ := QlayP1_deriv_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨CUt2, hCUt2, hbUt2⟩ := Rev117Ut2.Ut2_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C118, hC118, hb118⟩ := Rev118RegPxx.regP_xx_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  let εstar : ℝ := min (min ε1 ε2) (min ε3 εAp)
  have hεstar_pos : 0 < εstar :=
    lt_min (lt_min hε1 hε2) (lt_min hε3 hεAp)
  have hεstarE : εstar ≤ E :=
    (min_le_left _ _).trans ((min_le_left _ _).trans hε1E)
  let C4 : ℝ := K97 + CAp * M67 + Mx0 * (MGR + 2 * Kgap + CY) + CUt2
  let C5 : ℝ := E * (C118 + Mx0 * M67)
  let C : ℝ := C1 + C2 + C3 + C4 + C5 + 1
  have hC4_0 : 0 ≤ C4 := by
    dsimp only [C4]
    nlinarith [hK97, hCAp, hM67, hMx0.le, hMGR, hKgap, hCY.le, hCUt2]
  have hC5_0 : 0 ≤ C5 := by
    dsimp only [C5]
    exact mul_nonneg i.hE.le (add_nonneg hC118 (mul_nonneg hMx0.le hM67))
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [hC1, hC2, hC3, hC4_0, hC5_0]
  refine ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hε1' : ε ≤ ε1 := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2' : ε ≤ ε2 := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3' : ε ≤ ε3 := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεAp' : ε ≤ εAp := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsE : s ≤ E := hse.trans (hεε.trans hεstarE)
  have hsξ_le : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
  have hXs_lt1 : P.x0 t + s * ξ < 1 := by linarith
  have hXs_gt : P.x0 t < P.x0 t + s * ξ := by linarith [mul_pos hs hξ]
  have hXs_mem : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1 := ⟨hXs_gt, hXs_lt1⟩

  rw [Rev111G2Decomp.G2_decomp (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t ξ s hs hξ hXs_mem]

  let G1 : ℝ := - (P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s
      - DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
      - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ)
    * deriv (fun z => Qp z t) ξ
  let G2b : ℝ := s * (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
        * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
      + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
      - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => φp x t) (P.x0 t + s * ξ)
      - P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s)
  let G3 : ℝ := s * ((DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
        - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s)
      * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
  let G4 : ℝ := s ^ 2 * (deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
      - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
      + deriv P.x0 t * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
          + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
      - Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
  let G5 : ℝ := s ^ 3 * (deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
      + deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ))
  have hsplit : G1 + (G2b + G3) + G4 + G5
      = - (P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
            - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ)
          * deriv (fun z => Qp z t) ξ
        + s * (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
              * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
            + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => φp x t) (P.x0 t + s * ξ)
            - P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s
            + (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
                - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                    (P.x0 t + s * ξ) t s)
              * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
        + s ^ 2 * (deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
            - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                (P.x0 t + s * ξ) t s * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
            + deriv P.x0 t * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
                + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
            - Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        + s ^ 3 * (deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
            + deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)) := by
    dsimp only [G1, G2b, G3, G4, G5]
    ring
  rw [← hsplit]

  have hG1 : |G1| ≤ C1 * s ^ 2 := by
    dsimp only [G1, DiplomPhysical.Pullback.Rev95G2Residual.A0]
    rw [neg_mul, abs_neg]
    exact hb1 t ε ξ s hε hε1' hξ hX hs.le hse
  have hG2b : |G2b| ≤ C2 * s ^ 2 := by
    dsimp only [G2b, DiplomPhysical.Pullback.Rev95G2Residual.A0]
    exact hb2 t ε ξ s hε hε2' hξ hX hs hse
  have hG3 : |G3| ≤ C3 * s ^ 2 := hb3 t ε ξ s hε hε3' hξ hX hs hse

  have hd_bound : |LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ MGR := by
    have h1 : (1 : ℝ) ∈ ParameterDerivativeContract.spatialInterval := by
      simp only [ParameterDerivativeContract.spatialInterval]
      exact ⟨by norm_num, by norm_num⟩
    have h := hGR 1 h1 t
    rw [show -(ProtoR39.FR P φp 1 t / ProtoR39.AR P φp 1 t)
        = (-(ProtoR39.FR P φp 1 t)) / ProtoR39.AR P φp 1 t by ring] at h
    have hfirst : |-(ProtoR39.FR P φp 1 t) / ProtoR39.AR P φp 1 t| ≤ MGR :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
    rwa [Rev91.slope_eq_FR_AR] at hfirst
  have hdX_abs : |deriv (fun x => φp x t) (P.x0 t + s * ξ)| ≤ MGR + 2 * Kgap := by
    let d : ℝ := LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
    let dX : ℝ := deriv (fun x => φp x t) (P.x0 t + s * ξ)
    have hdX_gap : |d - dX| ≤ Kgap * (s * ξ) := hgap t ε ξ s hε hξ hX hs hse
    have hx0 : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
    have hsξ2 : s * ξ ≤ 2 := by linarith
    calc |dX| = |d - (d - dX)| := by ring_nf
      _ ≤ |d| + |d - dX| := abs_sub _ _
      _ ≤ MGR + Kgap * (s * ξ) := add_le_add hd_bound hdX_gap
      _ ≤ MGR + 2 * Kgap := by nlinarith [hKgap, mul_le_mul_of_nonneg_left hsξ2 hKgap]
  have hY_abs : |deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ| ≤ CY := by
    have hexp1 : Real.exp (-kY * ξ) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hkY, hξ]
    calc |deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ|
        ≤ CY * Real.exp (-kY * ξ) := hYdec t ξ hξ
      _ ≤ CY * 1 := mul_le_mul_of_nonneg_left hexp1 hCY.le
      _ = CY := mul_one CY
  have hG4 : |G4| ≤ C4 * s ^ 2 := by
    dsimp only [G4]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have h4a : |deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)| ≤ K97 :=
      hb97 t ε ξ s hε hξ hX hs hse
    have h4b : |P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)|
        ≤ CAp * M67 := by
      rw [abs_mul]
      exact mul_le_mul (hbAp t ε ξ s hε hεAp' hξ hX hs.le hse)
        (hb67 t (P.x0 t + s * ξ) hXs_mem) (abs_nonneg _) hCAp
    have h4c : |deriv P.x0 t * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
        + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)|
        ≤ Mx0 * (MGR + 2 * Kgap + CY) := by
      rw [abs_mul]
      exact mul_le_mul (hbx0 t)
        ((abs_add_le _ _).trans (add_le_add hdX_abs hY_abs)) (abs_nonneg _) hMx0.le
    have h4d : |Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s| ≤ CUt2 :=
      hbUt2 t s ξ hs hsE hξ hXs_mem
    let p1 := deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)
    let p2 := P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)
    let p3 := deriv P.x0 t * (deriv (fun x => φp x t) (P.x0 t + s * ξ)
        + deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ)
    let p4 := Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    have hbr : |p1 - p2 + p3 - p4| ≤ C4 := by
      have ht1 : |p1 - p2 + p3 - p4| ≤ |p1 - p2 + p3| + |p4| := abs_sub _ _
      have ht2 : |p1 - p2 + p3| ≤ |p1 - p2| + |p3| := abs_add_le _ _
      have ht3 : |p1 - p2| ≤ |p1| + |p2| := abs_sub _ _
      dsimp only [C4]
      linarith [ht1, ht2, ht3, h4a, h4b, h4c, h4d]
    calc s ^ 2 * |p1 - p2 + p3 - p4| ≤ s ^ 2 * C4 :=
          mul_le_mul_of_nonneg_left hbr (sq_nonneg s)
      _ = C4 * s ^ 2 := by ring

  have hG5 : |G5| ≤ C5 * s ^ 2 := by
    dsimp only [G5]
    rw [abs_mul, show |s ^ 3| = s * s ^ 2 by
      rw [show s ^ 3 = s * s ^ 2 by ring, abs_mul, abs_of_pos hs, abs_of_nonneg (sq_nonneg s)]]
    have h5a : |deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)| ≤ C118 :=
      hb118 t (P.x0 t + s * ξ) hXs_mem
    have h5b : |deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)|
        ≤ Mx0 * M67 := by
      rw [abs_mul]
      exact mul_le_mul (hbx0 t) (hb67 t (P.x0 t + s * ξ) hXs_mem) (abs_nonneg _) hMx0.le
    have hbr5 : |deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
        + deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)|
        ≤ C118 + Mx0 * M67 :=
      (abs_add_le _ _).trans (add_le_add h5a h5b)
    calc s * s ^ 2 * |deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)
            + deriv P.x0 t * deriv (fun x => regP P φp E x t) (P.x0 t + s * ξ)|
        ≤ s * s ^ 2 * (C118 + Mx0 * M67) :=
          mul_le_mul_of_nonneg_left hbr5 (mul_nonneg hs.le (sq_nonneg s))
      _ ≤ E * s ^ 2 * (C118 + Mx0 * M67) := by
          have hnon : 0 ≤ s ^ 2 * (C118 + Mx0 * M67) :=
            mul_nonneg (sq_nonneg s) (add_nonneg hC118 (mul_nonneg hMx0.le hM67))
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
theorem right_residual_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, ∀ x ∈ Ioo (P.x0 t) 1,
        |Diplom.ResidualSide P.Ap P.fp
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
          ε x t| ≤ C * ε := by
  obtain ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, hG2⟩ := G2_right_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, ?_⟩
  intro ε hε hεε t x hx
  let ξ : ℝ := (x - P.x0 t) / ε
  have hξ : 0 < ξ := div_pos (sub_pos.mpr hx.1) hε
  have hx_eq : P.x0 t + ε * ξ = x := by
    dsimp only [ξ]
    rw [mul_div_cancel₀ _ hε.ne']
    ring
  have hXlt : P.x0 t + ε * ξ < 1 := by rw [hx_eq]; exact hx.2
  have hXmem : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1 := by rw [hx_eq]; exact hx
  have hbound := hG2 t ε ξ ε hε hεε hξ hXlt hε le_rfl
  have hscale := Rev55.G2_eq_eps_ResidualSide_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hXmem
  rw [hscale, hx_eq, abs_mul, abs_of_pos hε] at hbound
  have hbound' : ε * |Diplom.ResidualSide P.Ap P.fp
      (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε x t|
      ≤ ε * (C * ε) := by
    calc ε * |Diplom.ResidualSide P.Ap P.fp
            (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε x t|
        ≤ C * ε ^ 2 := hbound
      _ = ε * (C * ε) := by ring
  exact le_of_mul_le_mul_left hbound' hε
theorem right_residual_uniform_bound_lt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∃ C > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ, ∀ x ∈ Ioo (P.x0 t) 1,
        |Diplom.ResidualSide P.Ap P.fp
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
          ε x t| ≤ C * ε := by
  obtain ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, hb⟩ := right_residual_uniform_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  exact ⟨εstar, hεstar_pos, hεstarE, C, hC_pos, fun ε hε hεlt t x hx => hb ε hε hεlt.le t x hx⟩
end DiplomPhysical.Pullback.Rev119RightResidual
