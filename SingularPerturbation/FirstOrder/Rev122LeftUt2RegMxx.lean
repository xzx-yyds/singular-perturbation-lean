import SingularPerturbation.FirstOrder.Rev121LeftG2Decomp
import SingularPerturbation.FirstOrder.Rev15FarNear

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
namespace DiplomPhysical.Pullback.Rev122LeftUt2RegMxx
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem left_fderiv_uniform (i : Inputs P φm φp p₀ E) {F : ℝ × ℝ → ℝ}
    (hT : 0 < P.T)
    (hF : ContDiffOn ℝ 1 F (leftClosed P.x0))
    (hper : ∀ p ∈ leftClosed P.x0, F (p.1, p.2 + P.T) = F p) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ leftClosed P.x0, ‖fderivWithin ℝ F (leftClosed P.x0) p‖ ≤ C := by
  let D := leftClosed P.x0
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le (by norm_num)
  have hu : UniqueDiffOn ℝ D := uniqueDiff_left i.h.geometry hx1
  have hcont : ContinuousOn (fderivWithin ℝ F D) D :=
    hF.continuousOn_fderivWithin hu (by norm_num : (1 : ℕ∞ω) ≤ 1)
  let Cb : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T
  have hCbc : IsClosed Cb := isClosed_Icc.prod isClosed_Icc
  have hCbcpt : IsCompact Cb := isCompact_Icc.prod isCompact_Icc
  have hDc : IsClosed D := ProtoR42.leftClosed_isClosed i
  have hcomp : IsCompact (D ∩ Cb) := hCbcpt.of_isClosed_subset (hDc.inter hCbc) inter_subset_right
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  rintro ⟨x, t⟩ hp
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht' : t - k • P.T ∈ Icc 0 P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hperstep : ∀ q : ℝ × ℝ, (q.1, q.2 + P.T) ∈ D ↔ q ∈ D :=
    fun q => ProtoR42.leftClosed_shift i q
  have hf : ∀ q ∈ D, F (q + ((0 : ℝ), P.T)) = F q := by
    intro q hq
    have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
    rw [hqeq]; exact hper q hq
  have hshift : fderivWithin ℝ F D (x, t - k • P.T) = fderivWithin ℝ F D (x, t) := by
    apply ContinuousLinearMap.ext
    intro v
    have hstep : ∀ u : ℝ, (x, u) ∈ D →
        direction D F v ((x, u + P.T)) = direction D F v ((x, u)) := by
      intro u hu'
      have ha : ∀ q : ℝ × ℝ, q + ((0 : ℝ), P.T) ∈ D ↔ q ∈ D := by
        intro q
        have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
        rw [hqeq]; exact hperstep q
      have h := SideJets.direction_shift ha hf v (x, u) hu'
      simpa only [Prod.mk_add_mk, zero_add, add_zero] using h
    have hred := ProtoR42.shift_iterate (D := D) (T := P.T) (x := x)
      (fun q => ProtoR42.leftClosed_shift i q)
      (g := fun u => direction D F v (x, u)) hstep (-k) t hp
    have he : t + (((-k : ℤ)) : ℝ) * P.T = t - k • P.T := by rw [zsmul_eq_mul]; push_cast; ring
    have hfinal : direction D F v ((x, t - k • P.T)) = direction D F v ((x, t)) := by
      rw [← he]; exact hred.2
    simpa only [direction] using hfinal
  have hD' : (x, t - k • P.T) ∈ D := by
    have hxeq : P.x0 (t - k • P.T) = P.x0 t := by
      have hperx : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
      simpa only [sub_eq_add_neg, zsmul_eq_mul] using hperx.sub_zsmul_eq (x := t) k
    refine ⟨hp.1, ?_⟩
    rw [hxeq]; exact hp.2
  have hp' : (x, t - k • P.T) ∈ D ∩ Cb := by
    refine ⟨hD', ⟨?_, ht'⟩⟩
    exact (ProtoR42.leftClosed_sub_box i hD').1
  have hb := hC0 (x, t - k • P.T) hp'
  rw [← hshift]
  exact hb.trans (le_max_left _ _)
theorem VLeft_eq_regSolM (P : EquationData) (E : ℝ) (φm : ℝ → ℝ → ℝ) :
    VLeft P E φm = fun p : ℝ × ℝ => regSolM P φm E p.1 p.2 := by
  funext p
  exact (DiplomPhysical.Pullback.ProtoR49.regSolM_eq_variation P φm E p.1 p.2).symm
theorem Ut2_uniform_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C, 0 ≤ C ∧ ∀ t ε ξ, 0 < ε → ε ≤ E → ξ < 0 → P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t) →
      |Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε| ≤ C := by
  have hFphi : ContDiffOn ℝ 1 (Function.uncurry φm) (leftClosed P.x0) :=
    (JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ 3)
  obtain ⟨Cphi, hCphi0, hCphi⟩ := left_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i i.h.geometry.period_pos hFphi i.h.periodic_m
  have hVeq := VLeft_eq_regSolM (P := P) (E := E) (φm := φm)
  have hFV : ContDiffOn ℝ 1 (VLeft P E φm) strip := by
    rw [hVeq]
    exact DiplomPhysical.Pullback.A1UxixiLimit.regSolM_contDiffOn_one (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i
  have hVper : ∀ p ∈ strip, VLeft P E φm (p.1, p.2 + P.T) = VLeft P E φm p := by
    intro p hp
    rw [hVeq]
    exact DiplomPhysical.Pullback.ProtoR39.regSolM_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  obtain ⟨Cv, hCv0, hCv⟩ := Rev116Regular.strip_fderiv_uniform (P := P)
    i.h.geometry.period_pos hFV hVper
  obtain ⟨M, hM, hMbound⟩ := DiplomPhysical.Pullback.ProtoR33.x0_deriv_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨c, hc, hcbound⟩ := DiplomPhysical.Pullback.Rev15.x0_shift_min (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Cd, hCd, lamd, hlamd, hdt⟩ := DiplomPhysical.Pullback.TailComparison.physical_dt_decay
    i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R q.pm q.pp i.ph
  obtain ⟨Cq, hCq, lamq, hlamq, hq⟩ := DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  let C : ℝ := Cphi * (M + 1) + Cd + E * (Cv * (2 * M / c ^ 2 + 1)) + E * Cq
  have hC0 : 0 ≤ C := by
    have hdiv : 0 ≤ 2 * M / c ^ 2 := div_nonneg (mul_nonneg (by norm_num) hM.le) (sq_nonneg c)
    have hcoef : 0 ≤ Cv * (2 * M / c ^ 2 + 1) + Cq := by nlinarith [hCv0, hCq, hdiv]
    dsimp only [C]
    nlinarith [hCphi0, hCv0, hCd, hcoef, i.hE.le]
  refine ⟨C, hC0, ?_⟩
  intro t ε ξ hε hεE hξ hX
  have hx0_lt1 : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
  have hneg_ex : -(ε * ξ) ≤ 2 := by linarith [hX.1]
  have habs_ex : |ε * ξ| ≤ 2 := by
    rw [abs_of_neg (mul_neg_of_pos_of_neg hε hξ)]
    exact hneg_ex
  have hx0M : |deriv P.x0 t| ≤ M := hMbound t
  have hc' : c ≤ P.x0 t + 1 := hcbound t
  have hUfun : (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε)
      = (fun τ => φm (P.x0 τ + ε * ξ) τ + Qm ξ τ
          + ε * (regM P φm E (P.x0 τ + ε * ξ) τ
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ξ τ)) := by
    funext τ
    exact DiplomPhysical.Pullback.A1StateWindow.UintFun_actual_expand (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q τ ε
  have hder : deriv (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
      = (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
        + deriv (fun s => Qm ξ s) t
        + ε * ((fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
            + deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ξ t') t) := by
    rw [hUfun]
    exact (moving_side_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hX).deriv
  have hphi_bound : |(fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0)
      (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)| ≤ Cphi * (M + 1) := by
    have hmem : (P.x0 t + ε * ξ, t) ∈ leftClosed P.x0 := ⟨hX.1.le, hX.2.le⟩
    have h := hCphi _ hmem
    have hv : ‖(deriv P.x0 t, (1 : ℝ))‖ ≤ M + 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one]
      exact max_le (hx0M.trans (le_add_of_nonneg_right zero_le_one))
        (le_add_of_nonneg_left hM.le)
    calc |(fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)|
        = ‖(fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)‖
            * ‖(deriv P.x0 t, (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cphi * (M + 1) := mul_le_mul h hv (norm_nonneg _) hCphi0
  have hq0_bound : |deriv (fun s => Qm ξ s) t| ≤ Cd := by
    have h := (hdt t ξ).1 hξ.le
    have he : Real.exp (-lamd * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hlamd, abs_nonneg ξ]
    calc |deriv (fun s => Qm ξ s) t| ≤ Cd * Real.exp (-lamd * |ξ|) := h
      _ ≤ Cd * 1 := mul_le_mul_of_nonneg_left he hCd.le
      _ = Cd := by ring
  have hq1_bound : |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ t') t| ≤ Cq := by
    obtain ⟨d, hd, hb⟩ := (hq t).1 ξ hξ.le
    rw [hd.deriv]
    have he : Real.exp (-lamq * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hlamq, abs_nonneg ξ]
    calc |d| ≤ Cq * Real.exp (-lamq * |ξ|) := hb
      _ ≤ Cq * 1 := mul_le_mul_of_nonneg_left he hCq.le
      _ = Cq := by ring
  have hV_bound : |(fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
      (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)| ≤ Cv * (2 * M / c ^ 2 + 1) := by
    have hden0 : 0 < P.x0 t - (-1) := by linarith [(i.h.geometry.interface_inside t).1]
    have hmem : (1 + ε * ξ / (P.x0 t - (-1)), t) ∈ strip := by
      have hz := (DiplomPhysical.Pullback.ProtoR39.chartL_mem (P := P) (E := E) i hX).1
      have hzeq : 1 + ε * ξ / (P.x0 t - (-1)) = (P.x0 t + ε * ξ - (-1)) / (P.x0 t - (-1)) := by
        field_simp [hden0.ne']
        ring
      refine ⟨?_, trivial⟩
      rw [hzeq]
      exact hz
    have h := hCv _ hmem
    have hv : ‖(-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, (1 : ℝ))‖ ≤ 2 * M / c ^ 2 + 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one]
      have hden : 0 < (P.x0 t - (-1)) ^ 2 := sq_pos_of_pos hden0
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have hnum : |-(ε * ξ) * deriv P.x0 t| ≤ 2 * M := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul habs_ex hx0M (abs_nonneg _) (by norm_num)
      have hden' : c ^ 2 ≤ (P.x0 t - (-1)) ^ 2 := by
        have h1 : 0 ≤ (P.x0 t + 1 - c) * (P.x0 t + 1 + c) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [show (P.x0 t - (-1)) ^ 2 - c ^ 2 = (P.x0 t + 1 - c) * (P.x0 t + 1 + c) by ring]
      have hv1 : |-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2| ≤ 2 * M / c ^ 2 := by
        rw [abs_div, abs_of_pos hden]
        calc |-(ε * ξ) * deriv P.x0 t| / (P.x0 t - (-1)) ^ 2
            ≤ (2 * M) / (P.x0 t - (-1)) ^ 2 := div_le_div_of_nonneg_right hnum hden.le
          _ ≤ (2 * M) / c ^ 2 := div_le_div_of_nonneg_left (by positivity) hc2 hden'
      have hdiv0 : 0 ≤ 2 * M / c ^ 2 := div_nonneg (mul_nonneg (by norm_num) hM.le) hc2.le
      exact max_le (hv1.trans (le_add_of_nonneg_right zero_le_one))
        (le_add_of_nonneg_left hdiv0)
    calc |(fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
          (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)|
        = ‖(fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
            (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t)‖
          * ‖(-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cv * (2 * M / c ^ 2 + 1) := mul_le_mul h hv (norm_nonneg _) hCv0
  rw [show Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = deriv (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t from rfl,
    hder]
  let A : ℝ := (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
  let B : ℝ := deriv (fun s => Qm ξ s) t
  let C' : ℝ := (fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
      (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
  let D : ℝ := deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ t') t
  change |A + B + ε * (C' + D)| ≤ C
  have hA : |A| ≤ Cphi * (M + 1) := by simpa only [A] using hphi_bound
  have hB : |B| ≤ Cd := by simpa only [B] using hq0_bound
  have hC' : |C'| ≤ Cv * (2 * M / c ^ 2 + 1) := by simpa only [C'] using hV_bound
  have hD : |D| ≤ Cq := by simpa only [D] using hq1_bound
  have htri : |A + B + ε * (C' + D)| ≤ |A| + |B| + ε * (|C'| + |D|) := by
    have h1 := abs_add_le (A + B) (ε * (C' + D))
    have h2 := abs_add_le A B
    have h3 := abs_add_le C' D
    have h4 : |ε * (C' + D)| = ε * |C' + D| := by rw [abs_mul, abs_of_pos hε]
    have h5 : ε * |C' + D| ≤ ε * (|C'| + |D|) := mul_le_mul_of_nonneg_left h3 hε.le
    linarith
  calc |A + B + ε * (C' + D)| ≤ |A| + |B| + ε * (|C'| + |D|) := htri
    _ ≤ Cphi * (M + 1) + Cd + ε * (Cv * (2 * M / c ^ 2 + 1) + Cq) := by
        have hvv := mul_le_mul_of_nonneg_left (add_le_add hC' hD) hε.le
        linarith
    _ ≤ Cphi * (M + 1) + Cd + E * (Cv * (2 * M / c ^ 2 + 1) + Cq) := by
        have hcoef : 0 ≤ Cv * (2 * M / c ^ 2 + 1) + Cq := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hεE hcoef]
    _ = C := by dsimp only [C]; ring
theorem regRatioL_periodic (i : Inputs P φm φp p₀ E) :
    ∀ p ∈ strip,
      DiplomPhysical.Pullback.A1UxixiLimit.regRatioL P φm E p.1 (p.2 + P.T)
        = DiplomPhysical.Pullback.A1UxixiLimit.regRatioL P φm E p.1 p.2 := by
  intro p hp
  have hWL : DiplomPhysical.Pullback.ProtoR38.WL P φm E p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR38.WL P φm E p.1 p.2 :=
    (DiplomPhysical.Pullback.ProtoR39.dataL_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1).2 p.2
  have hSL : DiplomPhysical.Pullback.ProtoR38.SL P φm E p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR38.SL P φm E p.1 p.2 :=
    (DiplomPhysical.Pullback.ProtoR39.dataL_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1).1 p.2
  have hAL : DiplomPhysical.Pullback.ProtoR38.AL P φm p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR38.AL P φm p.1 p.2 :=
    DiplomPhysical.Pullback.ProtoR39.AL_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  have hAlpha : DiplomPhysical.Pullback.ProtoR7Phys.alphaL P E φm p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR7Phys.alphaL P E φm p.1 p.2 := by
    have heq : ∀ u : ℝ, DiplomPhysical.Pullback.ProtoR7Phys.alphaL P E φm p.1 u
        = (-(P.x0 u + 1)) * DiplomPhysical.Pullback.ProtoR38.WL P φm E p.1 u
            / DiplomPhysical.Pullback.ProtoR38.AL P φm p.1 u := by
      intro u
      simp only [DiplomPhysical.Pullback.ProtoR7Phys.alphaL,
        DiplomPhysical.Pullback.ProtoR38.WL, DiplomPhysical.Pullback.ProtoR38.AL,
        RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
    rw [heq, heq, i.h.geometry.interface_periodic p.2, hWL, hAL]
  have hBeta : DiplomPhysical.Pullback.ProtoR7Phys.betaL P E φm p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR7Phys.betaL P E φm p.1 p.2 := by
    have heq : ∀ u : ℝ, DiplomPhysical.Pullback.ProtoR7Phys.betaL P E φm p.1 u
        = (P.x0 u + 1) * DiplomPhysical.Pullback.ProtoR38.SL P φm E p.1 u
            / DiplomPhysical.Pullback.ProtoR38.AL P φm p.1 u := by
      intro u
      simp only [DiplomPhysical.Pullback.ProtoR7Phys.betaL,
        DiplomPhysical.Pullback.ProtoR38.SL, DiplomPhysical.Pullback.ProtoR38.AL,
        RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
    rw [heq, heq, i.h.geometry.interface_periodic p.2, hSL, hAL]
  have hSol : regSolM P φm E p.1 (p.2 + P.T) = regSolM P φm E p.1 p.2 :=
    DiplomPhysical.Pullback.ProtoR39.regSolM_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  simp only [DiplomPhysical.Pullback.A1UxixiLimit.regRatioL,
    DiplomPhysical.Pullback.A1UxixiLimit.regJetL, hAlpha, hBeta, hSol,
    i.h.geometry.interface_periodic p.2]
theorem regM_xx_eq_strip_dir (i : Inputs P φm φp p₀ E) (t : ℝ) {X : ℝ}
    (hX : X ∈ Ioo (-1) (P.x0 t)) :
    deriv (fun x => deriv (fun y => regM P φm E y t) x) X
      = direction strip (fun p : ℝ × ℝ => DiplomPhysical.Pullback.A1UxixiLimit.regRatioL P φm E p.1 p.2)
          ((1 : ℝ), (0 : ℝ)) (((X - (-1)) / (P.x0 t - (-1))), t) * (1 / (P.x0 t - (-1))) := by
  have heq : (fun x => deriv (fun y => regM P φm E y t) x)
      =ᶠ[𝓝 X]
      (fun y : ℝ => (RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t) * regM P φm E y t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t)) := by
    filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
    exact (DiplomPhysical.Pullback.ProtoR36.Un2_x_part_reg_left (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i hy).deriv
  rw [heq.deriv_eq]
  exact (DiplomPhysical.Pullback.A1UxixiLimit.physRegRatio_hasDerivAt
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hX).deriv
theorem regM_xx_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ X : ℝ, X ∈ Ioo (-1) (P.x0 t) →
      |deriv (fun x => deriv (fun y => regM P φm E y t) x) X| ≤ C := by
  let F : ℝ × ℝ → ℝ := fun p => DiplomPhysical.Pullback.A1UxixiLimit.regRatioL P φm E p.1 p.2
  obtain ⟨Cr, hCr0, hCr⟩ := Rev116Regular.strip_fderiv_uniform (P := P) (F := F)
    i.h.geometry.period_pos
    (DiplomPhysical.Pullback.A1UxixiLimit.regRatioL_contDiffOn_one (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i)
    (regRatioL_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
  obtain ⟨c, hc, hcbound⟩ := DiplomPhysical.Pullback.Rev15.x0_shift_min (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨Cr / c, div_nonneg hCr0 hc.le, fun t X hX => ?_⟩
  rw [regM_xx_eq_strip_dir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hX]
  let z : ℝ := (X - (-1)) / (P.x0 t - (-1))
  have hz : (z, t) ∈ strip :=
    ⟨(DiplomPhysical.Pullback.ProtoR39.chartL_mem (P := P) (E := E) i hX).1, trivial⟩
  have hvnorm : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
  have hdir : |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)| ≤ Cr := by
    calc |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)|
        = ‖(fderivWithin ℝ F strip (z, t)) ((1 : ℝ), (0 : ℝ))‖ := by
            rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖fderivWithin ℝ F strip (z, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ F strip (z, t)‖ := by rw [hvnorm, mul_one]
      _ ≤ Cr := hCr (z, t) hz
  have hden : 0 < P.x0 t - (-1) := by linarith [(i.h.geometry.interface_inside t).1]
  have hinv_abs : |1 / (P.x0 t - (-1))| = 1 / (P.x0 t + 1) := by
    rw [abs_div, abs_one, abs_of_pos hden]
    ring
  have hinv_le : |1 / (P.x0 t - (-1))| ≤ 1 / c := by
    rw [hinv_abs]
    exact one_div_le_one_div_of_le hc (hcbound t)
  rw [abs_mul]
  calc |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)| * |1 / (P.x0 t - (-1))|
      ≤ Cr * (1 / c) := mul_le_mul hdir hinv_le (abs_nonneg _) hCr0
    _ = Cr / c := by ring
theorem regM_deriv_bound (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ t : ℝ, ∀ y : ℝ, y ∈ Ioo (-1) (P.x0 t) →
      |deriv (fun z => regM P φm E z t) y| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := DiplomPhysical.Pullback.ProtoR39.GL_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, fun t y hy => ?_⟩
  have hder := (DiplomPhysical.Pullback.ProtoR36.Un2_x_part_reg_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i hy).deriv
  rw [hder]
  rw [DiplomPhysical.Pullback.ProtoR39.chartL_regRat (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hy]
  have hz := (DiplomPhysical.Pullback.ProtoR39.chartL_mem (P := P) (E := E) i hy).1
  exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hM _ hz t)
theorem regM_value_gap_left (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ t : ℝ, ∀ X : ℝ, X ∈ Icc (-1) (P.x0 t) →
      |regM P φm E X t - regM P φm E (P.x0 t) t| ≤ M * (P.x0 t - X) := by
  have hVeq := VLeft_eq_regSolM (P := P) (E := E) (φm := φm)
  have hFV : ContDiffOn ℝ 1 (VLeft P E φm) strip := by
    rw [hVeq]
    exact DiplomPhysical.Pullback.A1UxixiLimit.regSolM_contDiffOn_one (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i
  have hVper : ∀ p ∈ strip, VLeft P E φm (p.1, p.2 + P.T) = VLeft P E φm p := by
    intro p hp
    rw [hVeq]
    exact DiplomPhysical.Pullback.ProtoR39.regSolM_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  obtain ⟨Cv, hCv0, hCv⟩ := Rev116Regular.strip_fderiv_uniform (P := P)
    i.h.geometry.period_pos hFV hVper
  obtain ⟨c, hc, hcbound⟩ := DiplomPhysical.Pullback.Rev15.x0_shift_min (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨Cv / c, div_nonneg hCv0 hc.le, fun t X hX => ?_⟩
  have hden : 0 < P.x0 t - (-1) := by linarith [(i.h.geometry.interface_inside t).1]
  have hmaps : MapsTo (fun y : ℝ => ((y - (-1)) / (P.x0 t - (-1)), t)) (Icc (-1) (P.x0 t)) strip := by
    intro y hy
    refine ⟨⟨div_nonneg (by linarith [hy.1]) hden.le, ?_⟩, trivial⟩
    rw [div_le_one hden]; linarith [hy.2]
  have hreg_eq : ∀ y : ℝ, regM P φm E y t = VLeft P E φm ((y - (-1)) / (P.x0 t - (-1)), t) := by
    intro y
    rw [regM_eq_regSolM, DiplomPhysical.Pullback.ProtoR49.regSolM_eq_variation]; rfl
  have hderiv : ∀ y ∈ Icc (-1) (P.x0 t),
      HasDerivWithinAt (fun z => regM P φm E z t)
        ((fderivWithin ℝ (VLeft P E φm) strip ((y - (-1)) / (P.x0 t - (-1)), t))
          (1 / (P.x0 t - (-1)), 0)) (Icc (-1) (P.x0 t)) y := by
    intro y hy
    have hγ : HasDerivWithinAt (fun z : ℝ => ((z - (-1)) / (P.x0 t - (-1)), t))
        (1 / (P.x0 t - (-1)), (0 : ℝ)) (Icc (-1) (P.x0 t)) y :=
      ((((hasDerivAt_id y).sub_const (-1)).div_const (P.x0 t - (-1))).prodMk
        (hasDerivAt_const (x := y) (c := t))).hasDerivWithinAt
    have hF := (hFV.differentiableOn one_ne_zero _ (hmaps hy)).hasFDerivWithinAt
    have hcomp := hF.comp_hasDerivWithinAt (x := y) hγ hmaps
    simpa only [Function.comp_def, ← hreg_eq] using hcomp
  have hbd : ∀ y ∈ Icc (-1) (P.x0 t),
      ‖(fderivWithin ℝ (VLeft P E φm) strip ((y - (-1)) / (P.x0 t - (-1)), t))
        (1 / (P.x0 t - (-1)), 0)‖ ≤ Cv / c := by
    intro y hy
    have h1 := hCv _ (hmaps hy)
    have hinv : |1 / (P.x0 t - (-1))| ≤ 1 / c := by
      rw [abs_div, abs_one, abs_of_pos hden, show P.x0 t - (-1) = P.x0 t + 1 by ring]
      exact one_div_le_one_div_of_le hc (hcbound t)
    have hv : ‖(1 / (P.x0 t - (-1)), (0 : ℝ))‖ ≤ 1 / c := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero]
      exact max_le hinv (by positivity)
    calc ‖(fderivWithin ℝ (VLeft P E φm) strip ((y - (-1)) / (P.x0 t - (-1)), t))
          (1 / (P.x0 t - (-1)), 0)‖
        ≤ ‖fderivWithin ℝ (VLeft P E φm) strip ((y - (-1)) / (P.x0 t - (-1)), t)‖
          * ‖(1 / (P.x0 t - (-1)), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cv * (1 / c) := mul_le_mul h1 hv (norm_nonneg _) hCv0
      _ = Cv / c := by ring
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc (-1) (P.x0 t)) (⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩) hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm X (P.x0 t),
    abs_of_nonneg (sub_nonneg.mpr hX.2)] at hMVT
  exact hMVT
theorem phi_value_gap_left (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ t : ℝ, ∀ X : ℝ, X ∈ Icc (-1) (P.x0 t) →
      |φm X t - φm (P.x0 t) t| ≤ M * (P.x0 t - X) := by
  have hFphi : ContDiffOn ℝ 1 (Function.uncurry φm) (leftClosed P.x0) :=
    (JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ 3)
  obtain ⟨Cphi, hCphi0, hCphi⟩ := left_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i i.h.geometry.period_pos hFphi i.h.periodic_m
  refine ⟨Cphi, hCphi0, fun t X hX => ?_⟩
  have hmaps : MapsTo (fun y : ℝ => (y, t)) (Icc (-1) (P.x0 t)) (leftClosed P.x0) :=
    fun y hy => ⟨hy.1, hy.2⟩
  have hderiv : ∀ y ∈ Icc (-1) (P.x0 t),
      HasDerivWithinAt (fun z => φm z t)
        ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (y, t)) (1, 0))
        (Icc (-1) (P.x0 t)) y := by
    intro y hy
    have hγ : HasDerivWithinAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) (Icc (-1) (P.x0 t)) y :=
      ((hasDerivAt_id y).prodMk (hasDerivAt_const (x := y) (c := t))).hasDerivWithinAt
    have hF := (hFphi.differentiableOn one_ne_zero _ (hmaps hy)).hasFDerivWithinAt
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hF.comp_hasDerivWithinAt (x := y) hγ hmaps
  have hbd : ∀ y ∈ Icc (-1) (P.x0 t),
      ‖(fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (y, t)) (1, 0)‖ ≤ Cphi := by
    intro y hy
    have hv : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
    calc ‖(fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (y, t)) (1, 0)‖
        ≤ ‖fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (y, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (y, t)‖ := by rw [hv, mul_one]
      _ ≤ Cphi := hCphi (y, t) (hmaps hy)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc (-1) (P.x0 t)) (⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩) hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm X (P.x0 t),
    abs_of_nonneg (sub_nonneg.mpr hX.2)] at hMVT
  exact hMVT
noncomputable def hphysL (P : EquationData) (φm : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -P.fm (φm p.1 p.2) p.1 p.2 0 / P.Am (φm p.1 p.2) p.1 p.2 0
theorem hphysL_fderiv_uniform (i : Inputs P φm φp p₀ E) :
    ∃ K, 0 ≤ K ∧ ContDiffOn ℝ 1 (hphysL P φm) (leftClosed P.x0) ∧
      ∀ p ∈ leftClosed P.x0, ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) p‖ ≤ K := by
  have hFphi : ContDiffOn ℝ 1 (Function.uncurry φm) (leftClosed P.x0) :=
    (JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hmap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ((φm p.1 p.2, p), (0 : ℝ))) (leftClosed P.x0) :=
    (hFphi.prodMk contDiffOn_id).prodMk contDiffOn_const
  have hmem : MapsTo (fun p : ℝ × ℝ => ((φm p.1 p.2, p), (0 : ℝ)))
      (leftClosed P.x0) (box P.stateLo P.stateHi E (leftClosed P.x0)) := by
    intro p hp
    exact ⟨⟨i.h.range_m p hp, hp⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hAm1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.Am (φm p.1 p.2) p.1 p.2 0) (leftClosed P.x0) :=
    (i.hAm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp hmap hmem
  have hfm1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.fm (φm p.1 p.2) p.1 p.2 0) (leftClosed P.x0) :=
    (i.hfm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp hmap hmem
  have hh1 : ContDiffOn ℝ 1 (hphysL P φm) (leftClosed P.x0) :=
    hfm1.neg.div hAm1 (fun p hp => (i.h.sign_m p hp).ne')
  have hper : ∀ p ∈ leftClosed P.x0, hphysL P φm (p.1, p.2 + P.T) = hphysL P φm p := by
    intro p hp
    have hpm : φm p.1 (p.2 + P.T) = φm p.1 p.2 := i.h.periodic_m p hp
    have hbm : ((φm p.1 p.2, p.1, p.2), (0 : ℝ)) ∈ box P.stateLo P.stateHi E (leftClosed P.x0) :=
      ⟨⟨i.h.range_m p hp, hp⟩, ⟨le_rfl, i.hE.le⟩⟩
    have hAp : P.Am (φm p.1 p.2) p.1 (p.2 + P.T) 0 = P.Am (φm p.1 p.2) p.1 p.2 0 := i.pAm _ hbm
    have hfp : P.fm (φm p.1 p.2) p.1 (p.2 + P.T) 0 = P.fm (φm p.1 p.2) p.1 p.2 0 := i.pfm _ hbm
    simp only [hphysL, hpm, hAp, hfp]
  obtain ⟨K, hK0, hK⟩ := left_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i i.h.geometry.period_pos hh1 hper
  exact ⟨K, hK0, hh1, hK⟩
theorem outer_hessian_bound_strict_left (i : Inputs P φm φp p₀ E) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
      |deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)| ≤ C := by
  obtain ⟨K, hK0, hh1, hK⟩ := hphysL_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K, hK0, fun t ε ξ s hε hξ hX hs hse => ?_⟩
  let X : ℝ := P.x0 t + s * ξ
  have hX1 : -1 < X := by
    have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    dsimp only [X]; linarith
  have hX2 : X < P.x0 t := by dsimp only [X]; nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hXmem : X ∈ Ioo (-1) (P.x0 t) := ⟨hX1, hX2⟩
  have heq : deriv (fun y => deriv (fun x => φm x t) y) X
      = deriv (fun y => hphysL P φm (y, t)) X := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hX1 hX2] with y hy
    exact (i.h.ode_m (y, t) hy).deriv
  rw [heq]
  have hN : leftClosed P.x0 ∈ 𝓝 (X, t) := leftClosed_mem_nhds i hXmem
  have hD := ((hh1.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hγ : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) X :=
    (hasDerivAt_id X).prodMk (hasDerivAt_const (x := X) (c := t))
  have hder : deriv (fun y : ℝ => hphysL P φm (y, t)) X
      = (fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (X, t)) (1, 0) :=
    (hD.comp_hasDerivAt_of_eq X hγ rfl).deriv
  rw [hder]
  have hv : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
  calc |(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (X, t)) (1, 0)|
      = ‖(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (X, t)) (1, 0)‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (X, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (X, t)‖ := by rw [hv, mul_one]
    _ ≤ K := hK (X, t) ⟨hX1.le, hX2.le⟩
theorem outer_slope_gap_left (i : Inputs P φm φp p₀ E) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
      |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        - deriv (fun x => φm x t) (P.x0 t + s * ξ)|
        ≤ K * (s * |ξ|) := by
  obtain ⟨K, hK0, hh1, hK⟩ := hphysL_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K, hK0, fun t ε ξ s hε hξ hX hs hse => ?_⟩
  let X : ℝ := P.x0 t + s * ξ
  have hX1 : -1 < X := by
    have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    dsimp only [X]; linarith
  have hX2 : X < P.x0 t := by dsimp only [X]; nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hXopen : X ∈ Ioo (-1) (P.x0 t) := ⟨hX1, hX2⟩
  have hder : deriv (fun x => φm x t) X = hphysL P φm (X, t) :=
    (i.h.ode_m (X, t) hXopen).deriv
  have hmaps : MapsTo (fun y : ℝ => (y, t)) (Icc (-1) (P.x0 t)) (leftClosed P.x0) :=
    fun y hy => ⟨hy.1, hy.2⟩
  have hderiv : ∀ y ∈ Icc (-1) (P.x0 t),
      HasDerivWithinAt (fun z => hphysL P φm (z, t))
        ((fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0))
        (Icc (-1) (P.x0 t)) y := by
    intro y hy
    have hγ : HasDerivWithinAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) (Icc (-1) (P.x0 t)) y :=
      ((hasDerivAt_id y).prodMk (hasDerivAt_const (x := y) (c := t))).hasDerivWithinAt
    have hF := (hh1.differentiableOn one_ne_zero _ (hmaps hy)).hasFDerivWithinAt
    simpa only [Function.comp_def] using hF.comp_hasDerivWithinAt (x := y) hγ hmaps
  have hbd : ∀ y ∈ Icc (-1) (P.x0 t),
      ‖(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0)‖ ≤ K := by
    intro y hy
    have hv : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
    calc ‖(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0)‖
        ≤ ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)‖ := by rw [hv, mul_one]
      _ ≤ K := hK (y, t) (hmaps hy)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc (-1) (P.x0 t)) ⟨hX1.le, hX2.le⟩ ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
  have hdist : |P.x0 t - X| = s * |ξ| := by
    dsimp only [X]
    rw [show P.x0 t - (P.x0 t + s * ξ) = -(s * ξ) by ring, abs_neg, abs_mul, abs_of_pos hs]
  rw [hdist] at hMVT
  have hslope : LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t = hphysL P φm (P.x0 t, t) := by
    unfold LayerSourceJet.slope hphysL; ring
  rw [hslope, hder]
  exact hMVT
theorem outer_second_rem_left (i : Inputs P φm φp p₀ E) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 ≤ s → s ≤ ε →
      |φm (P.x0 t + s * ξ) t - φm (P.x0 t) t
        - s * ξ * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t|
        ≤ K * (s * |ξ|) ^ 2 := by
  obtain ⟨K, hK0, hh1, hK⟩ := hphysL_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K, hK0, fun t ε ξ s hε hξ hX hs hse => ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp
  · let a : ℝ := P.x0 t
    let X : ℝ := a + s * ξ
    let d : ℝ := LayerSourceJet.slope P.Am P.fm (φm a t) a t
    have hX1 : -1 < X := by
      have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
      dsimp only [X, a]; linarith
    have hX2 : X < a := by dsimp only [X, a]; nlinarith [mul_neg_of_pos_of_neg hspos hξ]
    let g : ℝ → ℝ := fun y => φm y t - y * d
    have hphi_cont : ContinuousOn (fun y => φm y t) (Icc X a) := by
      have hc := (JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).continuousOn
      have hmaps : MapsTo (fun y : ℝ => (y, t)) (Icc X a) (leftClosed P.x0) :=
        fun y hy => ⟨le_trans hX1.le hy.1, hy.2⟩
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
    have hg_cont : ContinuousOn g (Icc X a) :=
      hphi_cont.sub (continuousOn_id.mul continuousOn_const)
    have hg_deriv : ∀ y ∈ Ioo X a, HasDerivAt g (hphysL P φm (y, t) - d) y := by
      intro y hy
      have hyo : y ∈ Ioo (-1) (P.x0 t) := ⟨lt_trans hX1 hy.1, hy.2⟩
      have h1 := i.h.ode_m (y, t) hyo
      have h2 : HasDerivAt (fun z : ℝ => z * d) d y := by
        simpa only [one_mul] using (hasDerivAt_id' y).mul_const d
      exact h1.sub h2
    obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g (fun y => hphysL P φm (y, t) - d)
      hX2 hg_cont hg_deriv
    have hmaps : MapsTo (fun y : ℝ => (y, t)) (Icc (-1) (P.x0 t)) (leftClosed P.x0) :=
      fun y hy => ⟨hy.1, hy.2⟩
    have hderiv_h : ∀ y ∈ Icc (-1) (P.x0 t),
        HasDerivWithinAt (fun z => hphysL P φm (z, t))
          ((fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0))
          (Icc (-1) (P.x0 t)) y := by
      intro y hy
      have hγ : HasDerivWithinAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) (Icc (-1) (P.x0 t)) y :=
        ((hasDerivAt_id y).prodMk (hasDerivAt_const (x := y) (c := t))).hasDerivWithinAt
      have hF := (hh1.differentiableOn one_ne_zero _ (hmaps hy)).hasFDerivWithinAt
      simpa only [Function.comp_def] using hF.comp_hasDerivWithinAt (x := y) hγ hmaps
    have hbd_h : ∀ y ∈ Icc (-1) (P.x0 t),
        ‖(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0)‖ ≤ K := by
      intro y hy
      have hv : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
        simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
      calc ‖(fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)) (1, 0)‖
          ≤ ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderivWithin ℝ (hphysL P φm) (leftClosed P.x0) (y, t)‖ := by rw [hv, mul_one]
        _ ≤ K := hK (y, t) (hmaps hy)
    have hMVT_h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_h hbd_h
      (convex_Icc (-1) (P.x0 t)) ⟨(lt_trans hX1 hc.1).le, hc.2.le⟩
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMVT_h
    have hd_eq : d = hphysL P φm (a, t) := by unfold d LayerSourceJet.slope hphysL; ring
    have hca : |hphysL P φm (c, t) - d| ≤ K * (a - X) := by
      rw [hd_eq, abs_sub_comm]
      calc |hphysL P φm (a, t) - hphysL P φm (c, t)|
          ≤ K * |a - c| := hMVT_h
        _ = K * (a - c) := by rw [abs_of_pos (sub_pos.mpr hc.2)]
        _ ≤ K * (a - X) := mul_le_mul_of_nonneg_left (by linarith [hc.1]) hK0
    have hgaX : g a - g X = (hphysL P φm (c, t) - d) * (a - X) := by
      have hne : a - X ≠ 0 := (sub_pos.mpr hX2).ne'
      rw [hslope_eq, div_mul_cancel₀ _ hne]
    have hrem_eq : φm X t - φm a t - s * ξ * d = -(g a - g X) := by
      dsimp only [g, X]; ring
    have haX : a - X = s * |ξ| := by
      dsimp only [X]; rw [abs_of_neg hξ]; ring
    change |φm X t - φm a t - s * ξ * d| ≤ K * (s * |ξ|) ^ 2
    rw [hrem_eq, abs_neg, hgaX, abs_mul, abs_of_pos (sub_pos.mpr hX2)]
    calc |hphysL P φm (c, t) - d| * (a - X)
        ≤ (K * (a - X)) * (a - X) := mul_le_mul_of_nonneg_right hca (sub_pos.mpr hX2).le
      _ = K * (s * |ξ|) ^ 2 := by rw [haX]; ring
end DiplomPhysical.Pullback.Rev122LeftUt2RegMxx
