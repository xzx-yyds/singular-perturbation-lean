import SingularPerturbation.FirstOrder.R23A2i

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.ProtoR24
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem end_gap (i : Inputs P φm φp p₀ E) :
    ∃ d > 0, ∀ t, P.x0 t + 1 ≥ d ∧ 1 - P.x0 t ≥ d := by
  have hT : 0 < P.T := i.h.geometry.period_pos
  have hc : Continuous P.x0 := i.h.geometry.interface_continuous
  have hp : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic

  have hc₂ : Continuous (fun t : ℝ => (-1:ℝ) - P.x0 t) := continuous_const.sub hc
  have hp₂ : Function.Periodic (fun t : ℝ => (-1:ℝ) - P.x0 t) P.T := fun t => by
    simp only [hp t]
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_neg_gap (T := P.T) hT hc₂ hp₂ (fun t => by
    have := (i.h.geometry.interface_inside t).1; linarith)

  have hc₁ : Continuous (fun t : ℝ => P.x0 t - 1) := hc.sub continuous_const
  have hp₁ : Function.Periodic (fun t : ℝ => P.x0 t - 1) P.T := fun t => by
    simp only [hp t]
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_neg_gap (T := P.T) hT hc₁ hp₁ (fun t => by
    have := (i.h.geometry.interface_inside t).2; linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t => ⟨?_, ?_⟩⟩
  · have := h₂ t; linarith [min_le_right δ₁ δ₂]
  · have := h₁ t; linarith [min_le_left δ₁ δ₂]
theorem regM_boundary (i : Inputs P φm φp p₀ E) (t : ℝ) : regM P φm E (-1) t = 0 := by
  have h := left_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
    (i.hx.of_le (by norm_num)) (i.hum.of_le (by norm_num)) i.hAm i.hfm i.pAm i.pfm
  exact h.1 t
theorem regP_boundary (i : Inputs P φm φp p₀ E) (t : ℝ) : regP P φp E 1 t = 0 := by
  have h := right_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
    (i.hx.of_le (by norm_num)) (i.hup.of_le (by norm_num)) i.hAp i.hfp i.pAp i.pfp
  exact h.1 t
theorem exp_neg_le_sq {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(a / ε)) ≤ (2 / (a * Real.exp 1)) ^ 2 * ε ^ 2 := by
  have hy : (0:ℝ) < a / (2 * ε) := by positivity
  have h1 : (a / (2 * ε)) * Real.exp (-(a / (2 * ε))) ≤ Real.exp (-1) :=
    Real.mul_exp_neg_le_exp_neg_one _
  have hsingle : Real.exp (-(a / (2 * ε))) ≤ 2 * ε / (a * Real.exp 1) := by
    have h2 : Real.exp (-(a / (2 * ε))) ≤ Real.exp (-1) / (a / (2 * ε)) := by
      rw [le_div_iff₀ hy]
      calc Real.exp (-(a / (2 * ε))) * (a / (2 * ε))
          = (a / (2 * ε)) * Real.exp (-(a / (2 * ε))) := by ring
        _ ≤ Real.exp (-1) := h1
    have he : Real.exp (-1) / (a / (2 * ε)) = 2 * ε / (a * Real.exp 1) := by
      rw [Real.exp_neg]
      field_simp
    linarith [h2, he]
  have hsq : Real.exp (-(a / (2 * ε))) ^ 2 ≤ (2 * ε / (a * Real.exp 1)) ^ 2 := by
    have hm : Real.exp (-(a / (2 * ε))) * Real.exp (-(a / (2 * ε)))
        ≤ (2 * ε / (a * Real.exp 1)) * (2 * ε / (a * Real.exp 1)) :=
      mul_self_le_mul_self (Real.exp_pos _).le hsingle
    calc Real.exp (-(a / (2 * ε))) ^ 2
        = Real.exp (-(a / (2 * ε))) * Real.exp (-(a / (2 * ε))) := pow_two _
      _ ≤ (2 * ε / (a * Real.exp 1)) * (2 * ε / (a * Real.exp 1)) := hm
      _ = (2 * ε / (a * Real.exp 1)) ^ 2 := (pow_two _).symm
  have heq : -(a / ε) = -(a / (2 * ε)) + -(a / (2 * ε)) := by
    field_simp
    norm_num
  calc Real.exp (-(a / ε)) = Real.exp (-(a / (2 * ε))) ^ 2 := by
        rw [heq, Real.exp_add]
        ring
    _ ≤ (2 * ε / (a * Real.exp 1)) ^ 2 := hsq
    _ = (2 / (a * Real.exp 1)) ^ 2 * ε ^ 2 := by ring
set_option maxHeartbeats 4000000 in
theorem Un2_end_tails (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ εs > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < εs → ∀ t,
      |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t - P.um t| ≤ C * ε ^ 2 ∧
      |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t - P.up t| ≤ C * ε ^ 2 := by
  obtain ⟨d, hd, hgap⟩ := end_gap (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨κ, hκ, hprof⟩ := physical_profile_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨C1, hC1, k, hk, hdec⟩ := (physical_first_order_of_fixed (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).decay
  set lam : ℝ := min κ k with hlam
  have hlampos : 0 < lam := lt_min hκ hk
  have hlamκ : lam ≤ κ := min_le_left _ _
  have hlamk : lam ≤ k := min_le_right _ _
  have hS : (0:ℝ) ≤ P.stateHi - P.stateLo := by linarith [i.h.geometry.state_order]
  set K : ℝ := (2 / (lam * d * Real.exp 1)) ^ 2 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨1, one_pos, ((P.stateHi - P.stateLo) + C1) * K + 1, ?_, fun ε hε hε1 t => ?_⟩
  · have h2 : 0 ≤ ((P.stateHi - P.stateLo) + C1) * K :=
      mul_nonneg (by linarith) hKpos.le
    linarith
  have hεle : ε ≤ 1 := le_of_lt hε1
  have hlamd : (0:ℝ) < lam * d := mul_pos hlampos hd

  have hexp : Real.exp (-(lam * d / ε)) ≤ K * ε ^ 2 := by
    rw [hK]
    exact exp_neg_le_sq (a := lam * d) hlamd hε

  have hξm_nonpos : (-1 - P.x0 t) / ε ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [(i.h.geometry.interface_inside t).1]) hε.le
  have hdistm : d / ε ≤ -((-1 - P.x0 t) / ε) := by
    rw [show -((-1 - P.x0 t) / ε) = (P.x0 t + 1) / ε by field_simp; ring]
    exact div_le_div_of_nonneg_right (hgap t).1 hε.le

  have hκd : lam * d / ε ≤ κ * d / ε := by
    have h4 : lam * d ≤ κ * d := mul_le_mul_of_nonneg_right hlamκ hd.le
    exact div_le_div_of_nonneg_right h4 hε.le
  have hkd : lam * d / ε ≤ k * d / ε := by
    have h4 : lam * d ≤ k * d := mul_le_mul_of_nonneg_right hlamk hd.le
    exact div_le_div_of_nonneg_right h4 hε.le
  have hQm : |Qm ((-1 - P.x0 t) / ε) t|
      ≤ (P.stateHi - P.stateLo) * Real.exp (-(lam * d / ε)) := by
    have hp := (hprof t (fun ξ => Qm ξ t) (fun ξ => Qp ξ t) (q.L t) (q.R t)).1
      ((-1 - P.x0 t) / ε) hξm_nonpos
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hS)
    apply Real.exp_le_exp.mpr
    have h2 : κ * ((-1 - P.x0 t) / ε) ≤ κ * (-(d / ε)) :=
      mul_le_mul_of_nonneg_left (by linarith [hdistm]) hκ.le
    have h3 : κ * (-(d / ε)) = -(κ * d / ε) := by ring
    rw [h3] at h2
    have h5 : -(κ * d / ε) ≤ -(lam * d / ε) := by linarith [hκd]
    linarith [h2, h5]
  have hYm : |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
      ((-1 - P.x0 t) / ε) t| ≤ C1 * Real.exp (-(lam * d / ε)) := by
    have h := (hdec t ((-1 - P.x0 t) / ε)).1 hξm_nonpos
    have hle : |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
          ((-1 - P.x0 t) / ε) t|
        ≤ |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
              ((-1 - P.x0 t) / ε) t|
          + |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
              ((-1 - P.x0 t) / ε) t| :=
      le_add_of_nonneg_right (abs_nonneg _)
    refine (hle.trans h).trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    apply Real.exp_le_exp.mpr
    have hξabs : d / ε ≤ |(-1 - P.x0 t) / ε| := by
      rw [abs_of_nonpos hξm_nonpos]; exact hdistm
    have h1 : k * d / ε ≤ k * |(-1 - P.x0 t) / ε| := by
      have h6 : k * (d / ε) ≤ k * |(-1 - P.x0 t) / ε| :=
        mul_le_mul_of_nonneg_left hξabs hk.le
      have h7 : k * d / ε = k * (d / ε) := by ring
      rw [h7]; exact h6
    linarith [h1, hkd]
  have hval_m : Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t - P.um t
      = Qm ((-1 - P.x0 t) / ε) t
        + ε * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((-1 - P.x0 t) / ε) t := by
    rw [Diplom.Un2_one_eq_Upiece]
    have hlt : (-1:ℝ) < P.x0 t := (i.h.geometry.interface_inside t).1
    simp only [Diplom.Upiece, hlt, ite_true]
    rw [ProtoR23.PaperUint_one_zero]
    simp only [ubarM, QlayM, Diplom.xi]
    rw [regM_boundary i t, (i.h).boundary_m t]
    ring

  have hξp_nonneg : 0 ≤ (1 - P.x0 t) / ε :=
    div_nonneg (by linarith [(i.h.geometry.interface_inside t).2]) hε.le
  have hdistp : d / ε ≤ (1 - P.x0 t) / ε :=
    div_le_div_of_nonneg_right (hgap t).2 hε.le
  have hQp : |Qp ((1 - P.x0 t) / ε) t|
      ≤ (P.stateHi - P.stateLo) * Real.exp (-(lam * d / ε)) := by
    have hp := (hprof t (fun ξ => Qm ξ t) (fun ξ => Qp ξ t) (q.L t) (q.R t)).2
      ((1 - P.x0 t) / ε) hξp_nonneg
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hS)
    apply Real.exp_le_exp.mpr
    have h1 : lam * d / ε ≤ κ * ((1 - P.x0 t) / ε) := by
      have h2 : κ * d / ε ≤ κ * ((1 - P.x0 t) / ε) := by
        have h3 : κ * (d / ε) ≤ κ * ((1 - P.x0 t) / ε) :=
          mul_le_mul_of_nonneg_left hdistp hκ.le
        have h4 : κ * d / ε = κ * (d / ε) := by ring
        rw [h4]; exact h3
      linarith [hκd, h2]
    linarith [h1]
  have hYp : |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
      ((1 - P.x0 t) / ε) t| ≤ C1 * Real.exp (-(lam * d / ε)) := by
    have h := (hdec t ((1 - P.x0 t) / ε)).2 hξp_nonneg
    have hle : |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
          ((1 - P.x0 t) / ε) t|
        ≤ |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
              ((1 - P.x0 t) / ε) t|
          + |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
              ((1 - P.x0 t) / ε) t| :=
      le_add_of_nonneg_right (abs_nonneg _)
    refine (hle.trans h).trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    apply Real.exp_le_exp.mpr
    have hξabs : d / ε ≤ |(1 - P.x0 t) / ε| := by
      rw [abs_of_nonneg hξp_nonneg]; exact hdistp
    have h1 : lam * d / ε ≤ k * |(1 - P.x0 t) / ε| := by
      have h2 : k * d / ε ≤ k * |(1 - P.x0 t) / ε| := by
        have h3 : k * (d / ε) ≤ k * |(1 - P.x0 t) / ε| :=
          mul_le_mul_of_nonneg_left hξabs hk.le
        have h4 : k * d / ε = k * (d / ε) := by ring
        rw [h4]; exact h3
      linarith [hkd, h2]
    linarith [h1]
  have hval_p : Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t - P.up t
      = Qp ((1 - P.x0 t) / ε) t
        + ε * outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((1 - P.x0 t) / ε) t := by
    rw [Diplom.Un2_one_eq_Upiece]
    have hlt : ¬ ((1:ℝ) < P.x0 t) := by linarith [(i.h.geometry.interface_inside t).2]
    simp only [Diplom.Upiece, hlt, ite_false]
    rw [ProtoR23.PaperUint_one_zero]
    simp only [ubarP, QlayP, Diplom.xi]
    rw [regP_boundary i t, (i.h).boundary_p t]
    ring

  have hcomp : ((P.stateHi - P.stateLo) + C1) * K ≤ ((P.stateHi - P.stateLo) + C1) * K + 1 := by
    linarith
  constructor
  · calc |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t - P.um t|
        = |Qm ((-1 - P.x0 t) / ε) t
            + ε * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ((-1 - P.x0 t) / ε) t| := by rw [hval_m]
      _ ≤ |Qm ((-1 - P.x0 t) / ε) t|
            + |ε * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ((-1 - P.x0 t) / ε) t| := abs_add_le _ _
      _ = |Qm ((-1 - P.x0 t) / ε) t|
            + ε * |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ((-1 - P.x0 t) / ε) t| := by
          rw [abs_mul, abs_of_pos hε]
      _ ≤ (P.stateHi - P.stateLo) * Real.exp (-(lam * d / ε))
            + ε * (C1 * Real.exp (-(lam * d / ε))) :=
          add_le_add hQm (mul_le_mul_of_nonneg_left hYm hε.le)
      _ ≤ ((P.stateHi - P.stateLo) + C1) * Real.exp (-(lam * d / ε)) := by
          have he := Real.exp_pos (-(lam * d / ε))
          have h1 : ε * (C1 * Real.exp (-(lam * d / ε)))
              ≤ C1 * Real.exp (-(lam * d / ε)) := by
            calc ε * (C1 * Real.exp (-(lam * d / ε)))
                = (ε * C1) * Real.exp (-(lam * d / ε)) := by ring
              _ ≤ (1 * C1) * Real.exp (-(lam * d / ε)) := by
                  refine mul_le_mul_of_nonneg_right ?_ he.le
                  nlinarith [hεle]
              _ = C1 * Real.exp (-(lam * d / ε)) := by ring
          nlinarith [h1]
      _ ≤ ((P.stateHi - P.stateLo) + C1) * (K * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = ((P.stateHi - P.stateLo) + C1) * K * ε ^ 2 := by ring
      _ ≤ (((P.stateHi - P.stateLo) + C1) * K + 1) * ε ^ 2 := by
          nlinarith [sq_nonneg ε, hcomp]
  · calc |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t - P.up t|
        = |Qp ((1 - P.x0 t) / ε) t
            + ε * outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
                (dPlus P φm φp Qm Qp E) ((1 - P.x0 t) / ε) t| := by rw [hval_p]
      _ ≤ |Qp ((1 - P.x0 t) / ε) t|
            + |ε * outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
                (dPlus P φm φp Qm Qp E) ((1 - P.x0 t) / ε) t| := abs_add_le _ _
      _ = |Qp ((1 - P.x0 t) / ε) t|
            + ε * |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
                (dPlus P φm φp Qm Qp E) ((1 - P.x0 t) / ε) t| := by
          rw [abs_mul, abs_of_pos hε]
      _ ≤ (P.stateHi - P.stateLo) * Real.exp (-(lam * d / ε))
            + ε * (C1 * Real.exp (-(lam * d / ε))) :=
          add_le_add hQp (mul_le_mul_of_nonneg_left hYp hε.le)
      _ ≤ ((P.stateHi - P.stateLo) + C1) * Real.exp (-(lam * d / ε)) := by
          have he := Real.exp_pos (-(lam * d / ε))
          have h1 : ε * (C1 * Real.exp (-(lam * d / ε)))
              ≤ C1 * Real.exp (-(lam * d / ε)) := by
            calc ε * (C1 * Real.exp (-(lam * d / ε)))
                = (ε * C1) * Real.exp (-(lam * d / ε)) := by ring
              _ ≤ (1 * C1) * Real.exp (-(lam * d / ε)) := by
                  refine mul_le_mul_of_nonneg_right ?_ he.le
                  nlinarith [hεle]
              _ = C1 * Real.exp (-(lam * d / ε)) := by ring
          nlinarith [h1]
      _ ≤ ((P.stateHi - P.stateLo) + C1) * (K * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = ((P.stateHi - P.stateLo) + C1) * K * ε ^ 2 := by ring
      _ ≤ (((P.stateHi - P.stateLo) + C1) * K + 1) * ε ^ 2 := by
          nlinarith [sq_nonneg ε, hcomp]
end DiplomPhysical.Pullback.ProtoR24
