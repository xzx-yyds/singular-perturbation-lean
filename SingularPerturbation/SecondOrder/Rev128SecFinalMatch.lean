import SingularPerturbation.SecondOrder.Rev128SecFinalMatchQ0

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def finalPeriodTube (p₀ : ℝ → ℝ) (r T : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℝ × ℝ => (z.1, p₀ z.1 + z.2)) ''
    (Icc (0 : ℝ) T ×ˢ Icc (-r / 2) (r / 2))
theorem finalPeriodTube_compact {p₀ : ℝ → ℝ} (hp₀ : Continuous p₀) (r T : ℝ) :
    IsCompact (finalPeriodTube p₀ r T) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, p₀ z.1 + z.2)) :=
    continuous_fst.prodMk ((hp₀.comp continuous_fst).add continuous_snd)
  exact (isCompact_Icc.prod isCompact_Icc).image hc
theorem mem_finalPeriodTube {p₀ : ℝ → ℝ} {r T t q : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hq : |q - p₀ t| ≤ r / 2) :
    (t, q) ∈ finalPeriodTube p₀ r T := by
  refine ⟨(t, q - p₀ t), ⟨ht, ?_⟩, ?_⟩
  · change -r / 2 ≤ q - p₀ t ∧ q - p₀ t ≤ r / 2
    simpa only [neg_div] using abs_le.mp hq
  · simp
theorem p2Q1Slope_second_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv 2
      (fun q => p2Q1Slope (instPieces i4 fixed remaining) side w.1 q) w.2)
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  let U := parameterDomain p₀ (c4StagePack i4 fixed).r_com
  let F : Family := fun _ t q => p2Q1Slope (instPieces i4 fixed remaining) side t q
  have hU : IsOpen U := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _
  have hF : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ U) := by
    exact (p2Q1Slope_contDiffOn i4 fixed remaining side).comp contDiffOn_snd
      (fun z hz => hz.2)
  have hP1 := contDiffOn_familyP (J := layerDomain side) (p₀ := p₀)
    (r := (c4StagePack i4 fixed).r_com) (Q := F) (n := 2) (by norm_num)
    hF (uniqueDiffOn_layerProd hU)
  have hP2 := contDiffOn_familyP (J := layerDomain side) (p₀ := p₀)
    (r := (c4StagePack i4 fixed).r_com) (Q := familyP F) (n := 1) (by norm_num)
    hP1 (uniqueDiffOn_layerProd hU)
  have hmem : MapsTo (fun w : ℝ × ℝ => ((0 : ℝ), w)) U (layerDomain side ×ˢ U) := by
    intro w hw
    exact ⟨by cases side <;> simp [layerDomain], hw⟩
  have hcomp := hP2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmem
  simpa only [Function.comp_def, familyP, F, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_zero, id_eq] using hcomp
theorem p2Q1Slope_second_periodic_at
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t q : ℝ}
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side (t + P.T) z) q =
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q := by
  let U := {z : ℝ | |z - p₀ t| < (c4StagePack i4 fixed).r_com}
  have hU : IsOpen U := by
    exact (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
      (c4StagePack i4 fixed).r_com).preimage (continuous_const.prodMk continuous_id)
  have hev1 : deriv (fun z => p2Q1Slope (instPieces i4 fixed remaining) side (t + P.T) z) =ᶠ[𝓝 q]
      deriv (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) := by
    filter_upwards [hU.mem_nhds hq] with z hz
    have hevz : (fun w => p2Q1Slope (instPieces i4 fixed remaining) side (t + P.T) w) =ᶠ[𝓝 z]
        (fun w => p2Q1Slope (instPieces i4 fixed remaining) side t w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact p2Q1Slope_periodic i4 fixed remaining side hw
    exact hevz.deriv_eq
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact hev1.deriv_eq
theorem p2Q1Slope_second_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {q : ℝ} :
    Function.Periodic (fun t => if |q - p₀ t| < (c4StagePack i4 fixed).r_com then
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q else 0) P.T := by
  intro t
  by_cases hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com
  · have hqT : |q - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
      simpa only [i4.toSimple.tr.periodic t] using hq
    simp [hq, hqT]
    exact p2Q1Slope_second_periodic_at i4 fixed remaining side hq
  · have hqT : ¬|q - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
      simpa only [i4.toSimple.tr.periodic t] using hq
    simp [hq, hqT]
theorem exists_p2Q1Slope_second_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t q, |q - p₀ t| ≤ (c4StagePack i4 fixed).r_com / 2 →
      |iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q| ≤ C := by
  let K := finalPeriodTube p₀ (c4StagePack i4 fixed).r_com P.T
  have hK : IsCompact K := finalPeriodTube_compact (contDiff_p0 i4.toSimple).continuous _ _
  have hsub : K ⊆ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    rintro _ ⟨z, ⟨hzT, hz⟩, rfl⟩
    simp only [parameterDomain, Set.mem_ofPred_eq, add_sub_cancel_left]
    have hzabs : |z.2| ≤ (c4StagePack i4 fixed).r_com / 2 := by
      apply abs_le.mpr
      exact ⟨by simpa only [neg_div] using hz.1, hz.2⟩
    exact hzabs.trans_lt (by linarith [(c4StagePack i4 fixed).pos.2.2.1])
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((p2Q1Slope_second_continuousOn i4 fixed remaining side).mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun t q hq => ?_⟩
  have hred := periodic_reduce (p2Q1Slope_second_periodic i4 fixed remaining side (q := q)) t
  have hpper : p₀ (t - ⌊t / P.T⌋ * P.T) = p₀ t := by
    symm
    exact periodic_reduce i4.toSimple.tr.periodic t
  have hq' : |q - p₀ (t - ⌊t / P.T⌋ * P.T)| ≤ (c4StagePack i4 fixed).r_com / 2 := by
    rw [hpper]
    exact hq
  have hq'' : |q - p₀ (t - ⌊t / P.T⌋ * P.T)| < (c4StagePack i4 fixed).r_com :=
    hq'.trans_lt (by linarith [(c4StagePack i4 fixed).pos.2.2.1])
  have hbound := (hC (t - ⌊t / P.T⌋ * P.T, q)
    (mem_finalPeriodTube (rep_mem i4.toSimple t) hq')).trans (le_max_left C 0)
  have htg : (if |q - p₀ t| < (c4StagePack i4 fixed).r_com then
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q else 0) =
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q := by
    have hR : (c4StagePack i4 fixed).r_com / 2 ≤ (c4StagePack i4 fixed).r_com := by
      linarith [(c4StagePack i4 fixed).pos.2.2.1]
    have hR : (c4StagePack i4 fixed).r_com / 2 < (c4StagePack i4 fixed).r_com := by
      linarith [(c4StagePack i4 fixed).pos.2.2.1]
    simp [hq.trans_lt hR]
  have hog : (if |q - p₀ (t - ⌊t / P.T⌋ * P.T)| < (c4StagePack i4 fixed).r_com then
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side
        (t - ⌊t / P.T⌋ * P.T) z) q else 0) =
      iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side
        (t - ⌊t / P.T⌋ * P.T) z) q := by
    simp [hq'']
  calc
    |iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q|
        = |(if |q - p₀ t| < (c4StagePack i4 fixed).r_com then
          iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side t z) q else 0)| := by
            rw [htg]
    _ = |(if |q - p₀ (t - ⌊t / P.T⌋ * P.T)| < (c4StagePack i4 fixed).r_com then
          iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side
            (t - ⌊t / P.T⌋ * P.T) z) q else 0)| := by rw [hred]
    _ = |iteratedDeriv 2 (fun z => p2Q1Slope (instPieces i4 fixed remaining) side
          (t - ⌊t / P.T⌋ * P.T) z) q| := by rw [hog]
    _ ≤ max C 0 := by simpa only [Real.norm_eq_abs] using hbound
theorem p2Q1Slope_quadratic_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t s, 0 < s → s < sm →
      let a := p1 P φm φp Qm Qp E t
      let b := p2cand i4 fixed remaining t
      let h := s * a + s ^ 2 * b
      |p2Q1Slope (instPieces i4 fixed remaining) side t (levelCurve (p₀ t) a b s) -
        p2Q1Slope (instPieces i4 fixed remaining) side t (p₀ t) -
        h * p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t| ≤ C * s ^ 2 := by
  obtain ⟨C, hC, hbC⟩ := exists_p2Q1Slope_second_bound i4 fixed remaining side
  obtain ⟨H, sm, hH, hsm, hsm1, hw⟩ := exists_matching_level_window i4 fixed remaining
  let Cfinal := C * (H + 1) ^ 2 + 1
  have hCf : 0 < Cfinal := by positivity
  refine ⟨Cfinal, sm, hCf, hsm, hsm1, fun t s hs hss => ?_⟩
  dsimp only
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let f := fun q => p2Q1Slope (instPieces i4 fixed remaining) side t q
  let q := levelCurve (p₀ t) a b s
  let h := q - p₀ t
  obtain ⟨hle, hlt⟩ := hw t s hs hss
  have hh : h = s * a + s ^ 2 * b := by simp only [h, q, levelCurve]; ring
  have htube : ∀ y ∈ uIcc (p₀ t) q, |y - p₀ t| ≤ (c4StagePack i4 fixed).r_com / 2 := by
    have hp : p₀ t ∈ uIcc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2) := by
      rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])]
      exact ⟨by linarith [(c4StagePack i4 fixed).pos.2.2.1],
        by linarith [(c4StagePack i4 fixed).pos.2.2.1]⟩
    have hq' : q ∈ uIcc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2) := by
      rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])]
      have hqabs := abs_le.mp hlt.le
      constructor <;> linarith [hqabs.1, hqabs.2]
    intro y hy
    have hy' := uIcc_subset_uIcc (a₁ := p₀ t) (b₁ := q)
      (a₂ := p₀ t - (c4StagePack i4 fixed).r_com / 2)
      (b₂ := p₀ t + (c4StagePack i4 fixed).r_com / 2) hp hq' hy
    rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])] at hy'
    have hyabs : |y - p₀ t| ≤ (c4StagePack i4 fixed).r_com / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    exact hyabs
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous (c4StagePack i4 fixed).r_com
  have hp0 : (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have hpoint := (p2Q1Slope_contDiffOn i4 fixed remaining side).contDiffAt (hU.mem_nhds hp0)
  have hfp : ContDiffAt ℝ 1 f (p₀ t) :=
    (hpoint.of_le (by norm_num)).comp (p₀ t)
      (by fun_prop : ContDiffAt ℝ 1 (fun z : ℝ => (t, z)) (p₀ t))
  have hf : ContDiffOn ℝ 2 f (uIcc (p₀ t) q) := by
    have hf' : ContDiffOn ℝ 2 f {y : ℝ | |y - p₀ t| < (c4StagePack i4 fixed).r_com} :=
      (p2Q1Slope_contDiffOn i4 fixed remaining side).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => hy)
    apply hf'.mono
    intro y hy
    have hy' := htube y hy
    have hR : (c4StagePack i4 fixed).r_com / 2 < (c4StagePack i4 fixed).r_com := by
      linarith [(c4StagePack i4 fixed).pos.2.2.1]
    exact hy'.trans_lt hR
  have hderiv : ∀ y ∈ uIoo (p₀ t) q, |iteratedDeriv 2 f y| ≤ C := by
    intro y hy
    exact hbC t y (htube y (uIoo_subset_uIcc_self hy))
  have hbound := taylor_lagrange_abs_bound (n := 1) hf hderiv
  have hrem : f q - f (p₀ t) - h * p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t =
      f q - taylorWithinEval f 1 (uIcc (p₀ t) q) (p₀ t) q := by
    by_cases hpq : p₀ t = q
    · have htaylor : taylorWithinEval f 1 (uIcc (p₀ t) q) (p₀ t) q = f q := by
        rw [hpq]
        simp
      rw [htaylor]
      have hh0 : h = 0 := sub_eq_zero.mpr hpq.symm
      rw [hh0, hpq]
      ring
    · rw [final_taylorWithinEval_one_eq hpq hfp]
      change f q - f (p₀ t) - h * deriv f (p₀ t) = _
      ring
  norm_num only [Nat.factorial] at hbound
  rw [← hh]
  change |f q - f (p₀ t) - h * p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t| ≤
    Cfinal * s ^ 2
  rw [hrem]
  have hpow : |h| ^ 2 ≤ ((H + 1) * s) ^ 2 := by
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    have hHs : H * s ≤ (H + 1) * s := by nlinarith
    exact hle.trans hHs
  calc
    |f q - taylorWithinEval f 1 (uIcc (p₀ t) q) (p₀ t) q|
        ≤ C * |h| ^ 2 / 2 := hbound
    _ ≤ C * |h| ^ 2 := by
      have hnon : 0 ≤ C * |h| ^ 2 := by positivity
      nlinarith
    _ ≤ C * ((H + 1) * s) ^ 2 := mul_le_mul_of_nonneg_left hpow hC
    _ = C * (H + 1) ^ 2 * s ^ 2 := by ring
    _ ≤ Cfinal * s ^ 2 := by
      have hs2 : 0 < s ^ 2 := by positivity
      dsimp only [Cfinal]
      nlinarith
theorem p2Q2Slope_linear_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t s, 0 < s → s < sm →
      |p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t
          (levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s) -
        p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t (p₀ t)| ≤ C * s := by
  obtain ⟨C₂, κ₂, hC₂, hκ₂, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  obtain ⟨H, sm, hH, hsm, hsm1, hw⟩ := exists_matching_level_window i4 fixed remaining
  let Cfinal := C₂ * (H + 1) + 1
  have hCf : 0 < Cfinal := by positivity
  refine ⟨Cfinal, sm, hCf, hsm, hsm1, fun t s hs hss => ?_⟩
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let f := fun q => p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t q
  let q := levelCurve (p₀ t) a b s
  let h := q - p₀ t
  obtain ⟨hle, hlt⟩ := hw t s hs hss
  have htube : ∀ y ∈ uIcc (p₀ t) q, |y - p₀ t| < (c4StagePack i4 fixed).r_com := by
    have hp : p₀ t ∈ uIcc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2) := by
      rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])]
      exact ⟨by linarith [(c4StagePack i4 fixed).pos.2.2.1],
        by linarith [(c4StagePack i4 fixed).pos.2.2.1]⟩
    have hq' : q ∈ uIcc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2) := by
      rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])]
      have hqabs := abs_le.mp hlt.le
      constructor <;> linarith [hqabs.1, hqabs.2]
    intro y hy
    have hy' := uIcc_subset_uIcc (a₁ := p₀ t) (b₁ := q)
      (a₂ := p₀ t - (c4StagePack i4 fixed).r_com / 2)
      (b₂ := p₀ t + (c4StagePack i4 fixed).r_com / 2) hp hq' hy
    rw [uIcc_of_le (by linarith [(c4StagePack i4 fixed).pos.2.2.1])] at hy'
    have hyabs : |y - p₀ t| ≤ (c4StagePack i4 fixed).r_com / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    exact hyabs.trans_lt (by linarith [(c4StagePack i4 fixed).pos.2.2.1])
  have hf : ContDiffOn ℝ 1 f (uIcc (p₀ t) q) := by
    apply ContDiffOn.mono _ htube
    exact (p2Q2Slope_contDiffOn i4 fixed remaining side).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => hy)
  have hderiv : ∀ y ∈ uIoo (p₀ t) q, |iteratedDeriv 1 f y| ≤ C₂ := by
    intro y hy
    have hyU := htube y (uIoo_subset_uIcc_self hy)
    have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
    have ht := L.family_tail_Q2 side 0 t y h0 hyU 1 0 1 (by norm_num) (by norm_num)
    rw [iteratedDeriv_one]
    change |deriv (fun q => familyXi (layerDomain side)
      ((c4StagePiecesQ2P2 i4 fixed remaining).Q2 side) 0 t q) y| ≤ C₂
    have heq : familyJet (layerDomain side) ((c4StagePiecesQ2P2 i4 fixed remaining).Q2 side)
        1 0 1 0 t y = deriv (fun q => familyXi (layerDomain side)
          ((c4StagePiecesQ2P2 i4 fixed remaining).Q2 side) 0 t q) y := by
      simp only [familyJet, familyXi, iteratedDerivWithin_one, iteratedDeriv_zero, iteratedDeriv_one]
    rw [← heq]
    simpa only [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have hbound := taylor_lagrange_abs_bound (n := 0) hf hderiv
  have hrem : f q - f (p₀ t) = f q - taylorWithinEval f 0 (uIcc (p₀ t) q) (p₀ t) q := by
    simp [taylor_within_apply]
  norm_num only [Nat.factorial] at hbound
  change |f q - f (p₀ t)| ≤ Cfinal * s
  have hpow : |h| ≤ (H + 1) * s := by
    have hHs : H * s ≤ (H + 1) * s := by nlinarith
    exact hle.trans hHs
  calc
    |f q - f (p₀ t)| = |f q - taylorWithinEval f 0 (uIcc (p₀ t) q) (p₀ t) q| := by rw [hrem]
    _ ≤ C₂ * |h| := by simpa only [h, pow_one, div_one] using hbound
    _ ≤ C₂ * ((H + 1) * s) := mul_le_mul_of_nonneg_left hpow hC₂.le
    _ = C₂ * (H + 1) * s := by ring
    _ ≤ Cfinal * s := by
      dsimp only [Cfinal]
      nlinarith
theorem exists_finalOuter2Slope_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t| ≤ B := by
  obtain ⟨B, hB, hb⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num) (v2xTrace_contDiff i4.toSimple side)
    (v2xTrace_periodic i4.toSimple side)
  refine ⟨B, hB, fun t => ?_⟩
  simpa only [v2xTrace, Rev128SecondOrderBarrier.sideDx,
    Rev127ReviewPlanSecondOrder.sideDx, c4StagePiecesQ2P2, piecesWithQ2, instPieces,
    c4StagePieces, StageScales.install] using hb t
theorem p2ExpandedSlope_cubic_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t s, 0 < s → s < sm →
      |p2ExpandedSlope i4 fixed remaining side t s -
        p2CenterPolynomial i4 fixed remaining side t s| ≤ C * s ^ 3 := by
  obtain ⟨C₀, sm₀, hC₀, hsm₀, hsm₀1, h0⟩ := p2Q0Slope_cubic_bound i4 fixed remaining side
  obtain ⟨C₁, sm₁, hC₁, hsm₁, hsm₁1, h1⟩ := p2Q1Slope_quadratic_bound i4 fixed remaining side
  obtain ⟨C₂, sm₂, hC₂, hsm₂, hsm₂1, h2⟩ := p2Q2Slope_linear_bound i4 fixed remaining side
  obtain ⟨B, hB, hb⟩ := exists_finalOuter2Slope_bound i4 fixed remaining side
  let sm := min sm₀ (min sm₁ sm₂)
  obtain ⟨B1, hB1, hb1⟩ := DiplomPhysical.Pullback.ProtoR18.physLevel_abs_bound i4.toInputs fixed
  obtain ⟨B2, hB2, hb2⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num) (p2cand_c1 i4 fixed remaining)
    (p2cand_periodic i4 fixed remaining)
  obtain ⟨BA, hBA, hbA⟩ := abs_bound_of_contDiff_periodic (k := 2)
    i4.toInputs.h.geometry.period_pos (by norm_num) (p2Au_contDiff i4.toSimple side)
    (p2Au_periodic i4.toSimple side)
  obtain ⟨BP, hBP, hbP⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num) (p2Q1Psi_contDiff i4 fixed remaining side)
    (p2Q1Psi_periodic i4 fixed remaining side)
  let K := BA * (B1 * B2 + B2 ^ 2) + BP * B2
  let C := C₀ + C₁ + C₂ + B + K + 1
  have hsm : 0 < sm := lt_min hsm₀ (lt_min hsm₁ hsm₂)
  have hsm1 : sm ≤ 1 := (min_le_left _ _).trans hsm₀1
  have hC : 0 < C := by positivity
  refine ⟨C, sm, hC, hsm, hsm1, fun t s hs hss => ?_⟩
  have hs0 : s < sm₀ := hss.trans_le (min_le_left _ _)
  have hs1 : s < sm₁ := hss.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs2 : s < sm₂ := hss.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h0bound := h0 t s hs hs0
  have h1bound := h1 t s hs hs1
  have h2bound := h2 t s hs hs2
  have hbb := hb t
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let h := s * a + s ^ 2 * b
  let R₀ := p2Q0Slope (instPieces i4 fixed remaining) side t (levelCurve (p₀ t) a b s) -
    p2Q0Slope (instPieces i4 fixed remaining) side t (p₀ t) -
    h * sideA P side (p₀ t) (P.x0 t) t 0 - (h ^ 2 / 2) * p2Au i4.toSimple side t
  let R₁ := p2Q1Slope (instPieces i4 fixed remaining) side t (levelCurve (p₀ t) a b s) -
    p2Q1Slope (instPieces i4 fixed remaining) side t (p₀ t) -
    h * p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t
  let R₂ := p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t (levelCurve (p₀ t) a b s) -
    p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t (p₀ t)
  let V := Rev127ReviewPlanSecondOrder.sideDx P side
    ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t
  let R₃ := ((h ^ 2 - (s * a) ^ 2) / 2) * p2Au i4.toSimple side t +
    s ^ 3 * b * p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t
  have hid : p2ExpandedSlope i4 fixed remaining side t s -
      p2CenterPolynomial i4 fixed remaining side t s =
        R₀ + s * R₁ + s ^ 2 * R₂ + s ^ 3 * V + R₃ := by
    simp only [p2ExpandedSlope, p2CenterPolynomial, R₀, R₁, R₂, R₃, V, h, a, b,
      p2Q2Kappa]
    ring
  have h1s : |s * R₁| ≤ C₁ * s ^ 3 := by
    rw [abs_mul, abs_of_pos hs]
    have hmul := mul_le_mul_of_nonneg_left h1bound hs.le
    calc
      s * |R₁| ≤ s * (C₁ * s ^ 2) := hmul
      _ = C₁ * s ^ 3 := by ring
  have h2s : |s ^ 2 * R₂| ≤ C₂ * s ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left h2bound (by positivity : 0 ≤ s ^ 2)
    calc
      s ^ 2 * |R₂| ≤ s ^ 2 * (C₂ * s) := hmul
      _ = C₂ * s ^ 3 := by ring
  have hVs : |s ^ 3 * V| ≤ B * s ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ s ^ 3)
  have ha : |a| ≤ B1 := by
    simpa only [a, p1, ← DiplomPhysical.Pullback.ProtoR12.physLevel_eq_physicalLevel] using hb1 t
  have hb' : |b| ≤ B2 := hb2 t
  have hAu := hbA t
  have hPsi := hbP t
  have hs1' : s ≤ 1 := hss.le.trans hsm1
  have hR3 : |R₃| ≤ K * s ^ 3 := by
    dsimp only [R₃, h, K]
    exact final_cubic_correction_bound hs hs1' ha hb' hAu hPsi hB1 hB2 hBA hBP
  rw [hid]
  calc
    |R₀ + s * R₁ + s ^ 2 * R₂ + s ^ 3 * V + R₃|
        ≤ |R₀ + s * R₁ + s ^ 2 * R₂ + s ^ 3 * V| + |R₃| := abs_add_le _ _
    _ ≤ (|R₀ + s * R₁ + s ^ 2 * R₂| + |s ^ 3 * V|) + |R₃| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|R₀ + s * R₁| + |s ^ 2 * R₂|) + |s ^ 3 * V|) + |R₃| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (((|R₀| + |s * R₁|) + |s ^ 2 * R₂|) + |s ^ 3 * V|) + |R₃| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ C₀ * s ^ 3 + C₁ * s ^ 3 + C₂ * s ^ 3 + B * s ^ 3 + K * s ^ 3 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add h0bound h1s) h2s) hVs) hR3
    _ = (C₀ + C₁ + C₂ + B + K) * s ^ 3 := by ring
    _ ≤ C * s ^ 3 := by
      have hs3 : 0 < s ^ 3 := by positivity
      dsimp only [C]
      nlinarith
theorem finalPieces_center_matching_cubic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ ∀ t s, 0 < s → s < sm →
      |centerSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .plus s t -
        centerSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus s t| ≤
          C * s ^ 3 := by
  let seed := finalRemaining i4 fixed remaining
  obtain ⟨Cp, smp, hCp, hsmp, hsmp1, hp⟩ := p2ExpandedSlope_cubic_bound i4 fixed seed .plus
  obtain ⟨Cm, smm, hCm, hsmm, hsmm1, hm⟩ := p2ExpandedSlope_cubic_bound i4 fixed seed .minus
  let C := Cp + Cm
  let sm := min smp smm
  refine ⟨C, sm, by positivity, lt_min hsmp hsmm, fun t s hs hss => ?_⟩
  have hsp : s < smp := hss.trans_le (min_le_left _ _)
  have hsm : s < smm := hss.trans_le (min_le_right _ _)
  have hp' := hp t s hs hsp
  have hm' := hm t s hs hsm
  change |centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed seed) .plus s t -
    centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed seed) .minus s t| ≤ C * s ^ 3
  rw [← p2ExpandedSlope_eq_centerSlope i4 fixed seed .plus s t,
    ← p2ExpandedSlope_eq_centerSlope i4 fixed seed .minus s t]
  calc
    |p2ExpandedSlope i4 fixed seed .plus t s - p2ExpandedSlope i4 fixed seed .minus t s|
        = |(p2ExpandedSlope i4 fixed seed .plus t s - p2CenterPolynomial i4 fixed seed .plus t s) -
          (p2ExpandedSlope i4 fixed seed .minus t s - p2CenterPolynomial i4 fixed seed .minus t s)| := by
            have hpoly : p2CenterPolynomial i4 fixed seed .plus t s -
                p2CenterPolynomial i4 fixed seed .minus t s = 0 := by
              have hp0 : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
                simp only [sub_self, abs_zero]
                exact (c4StagePack i4 fixed).pos.2.2.1
              have h0 := p2Q0Slope_H0 i4 fixed seed hp0
              rw [i4.toSimple.tr.root t] at h0
              have h1 := p2_first_order_matching i4 fixed seed t
              have h2 := p2cand_cancellation i4 fixed seed t
              rw [levelDen_eq_sideA i4.toSimple fixed t] at h2
              simp only [p2CenterPolynomial]
              rw [p2OuterSlope_eq_traceS i4.toSimple .plus t,
                p2OuterSlope_eq_traceS i4.toSimple .minus t]
              simp only [R_match2] at h2
              linear_combination h0 + s * h1 + s ^ 2 * h2
            rw [show p2ExpandedSlope i4 fixed seed .plus t s -
                p2ExpandedSlope i4 fixed seed .minus t s =
              (p2ExpandedSlope i4 fixed seed .plus t s -
                p2CenterPolynomial i4 fixed seed .plus t s) -
              (p2ExpandedSlope i4 fixed seed .minus t s -
                p2CenterPolynomial i4 fixed seed .minus t s) +
              (p2CenterPolynomial i4 fixed seed .plus t s -
                p2CenterPolynomial i4 fixed seed .minus t s) from by ring, hpoly]
            ring
    _ ≤ |p2ExpandedSlope i4 fixed seed .plus t s - p2CenterPolynomial i4 fixed seed .plus t s| +
          |p2ExpandedSlope i4 fixed seed .minus t s - p2CenterPolynomial i4 fixed seed .minus t s| :=
            abs_sub _ _
    _ ≤ Cp * s ^ 3 + Cm * s ^ 3 := add_le_add hp' hm'
    _ = C * s ^ 3 := by simp only [C]; ring
end Rev128SecondOrderBarrier
