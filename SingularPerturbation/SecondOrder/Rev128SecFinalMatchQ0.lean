import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecFinalDelta

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem final_taylorWithinEval_two_eq {f : ℝ → ℝ} {p q : ℝ} (h : p ≠ q)
    (hf : ContDiffAt ℝ 2 f p) :
    taylorWithinEval f 2 (uIcc p q) p q =
      f p + (q - p) * deriv f p + ((q - p) ^ 2 / 2) * iteratedDeriv 2 f p := by
  rw [taylor_two_eval]
  have hu : UniqueDiffOn ℝ (uIcc p q) := uniqueDiffOn_uIcc h
  have hp : p ∈ uIcc p q := left_mem_uIcc
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by norm_num)) hp,
    iteratedDerivWithin_eq_iteratedDeriv hu hf hp, iteratedDeriv_one]
theorem final_taylorWithinEval_one_eq {f : ℝ → ℝ} {p q : ℝ} (h : p ≠ q)
    (hf : ContDiffAt ℝ 1 f p) :
    taylorWithinEval f 1 (uIcc p q) p q = f p + (q - p) * deriv f p := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have hu : UniqueDiffOn ℝ (uIcc p q) := uniqueDiffOn_uIcc h
  have hp : p ∈ uIcc p q := left_mem_uIcc
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hf hp, iteratedDeriv_one]
  simp [smul_eq_mul]
theorem finalTube_mem_Ioo
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {t q : ℝ}
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) : q ∈ Ioo P.stateLo P.stateHi := by
  have ht := (instLaws i4 fixed remaining).tube_inside t q hq
  exact ⟨lt_of_le_of_lt (rangeM i4.toSimple t).1 ht.1,
    lt_of_lt_of_le ht.2 (rangeP i4.toSimple t).2⟩
theorem coefPairU_slice_hasDerivAt
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {u t : ℝ}
    (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun q => coefPairU P side (q, t)) (coefPairUU P side (u, t)) u := by
  have huIcc : u ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hu
  have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝 (u, t) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hu.1 hu.2) univ_mem
  have hcd : ContDiffAt ℝ 2 (coefPairU P side) (u, t) :=
    (coefPairU_contDiffOn i side).contDiffAt hmem
  have hF : HasFDerivAt (coefPairU P side) (fderiv ℝ (coefPairU P side) (u, t)) (u, t) :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hcurve : HasDerivAt (fun q : ℝ => (q, t)) ((1 : ℝ), 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
  have hcomp := hF.comp_hasDerivAt (f := fun q : ℝ => (q, t)) (x := u) hcurve
  have hL : fderiv ℝ (coefPairU P side) (u, t) ((1 : ℝ), 0) = coefPairUU P side (u, t) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  rwa [hL] at hcomp
theorem p2Q0Slice_contDiffOn_three
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    ContDiffOn ℝ 3 (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q)
      {q | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  let U := {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}
  have hU : IsOpen U := by
    exact (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
      (c4StagePack i4 fixed).r_com).preimage (continuous_const.prodMk continuous_id)
  have hslice : ContDiffOn ℝ 2 (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q) U :=
    (p2Q0Slope_contDiffOn i4 fixed remaining side).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun q hq => hq)
  change ContDiffOn ℝ ((2 : ℕ∞ω) + 1) (fun q =>
    p2Q0Slope (instPieces i4 fixed remaining) side t q) U
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU).mpr
  refine ⟨hslice.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0), by norm_num, ?_⟩
  have hA : ContDiffOn ℝ 2 (fun q => sideA P side q (P.x0 t) t 0) U := by
    have h := (sideSlice_contDiffOn i4.toSimple side t).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ 3)
    cases side with
    | minus =>
      apply h.mono
      intro q hq
      exact Ioo_subset_Icc_self (finalTube_mem_Ioo i4 fixed remaining hq)
    | plus =>
      apply h.mono
      intro q hq
      exact Ioo_subset_Icc_self (finalTube_mem_Ioo i4 fixed remaining hq)
  exact hA.congr (fun q hq => (p2Q0Slope_hasDerivAt i4 fixed remaining side hq).deriv)
theorem p2Q0Slice_iteratedDeriv_three
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t q : ℝ}
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    iteratedDeriv 3 (fun z => p2Q0Slope (instPieces i4 fixed remaining) side t z) q =
      coefPairUU P side (q, t) := by
  let f := fun z => p2Q0Slope (instPieces i4 fixed remaining) side t z
  let U := {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}
  have hU : IsOpen U := by
    exact (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
      (c4StagePack i4 fixed).r_com).preimage (continuous_const.prodMk continuous_id)
  have hmem : U ∈ 𝓝 q := hU.mem_nhds hq
  have hu : q ∈ Ioo P.stateLo P.stateHi := finalTube_mem_Ioo i4 fixed remaining hq
  have hderiv : deriv f =ᶠ[𝓝 q] fun z => sideA P side z (P.x0 t) t 0 := by
    filter_upwards [hmem] with z hz
    exact (p2Q0Slope_hasDerivAt i4 fixed remaining side hz).deriv
  have hsecond : iteratedDeriv 2 f q = coefPairU P side (q, t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((sideA_hasDerivAt_interior i4.toSimple side hu).congr_of_eventuallyEq hderiv).deriv.trans
      (coefPairU_eq_derivWithin i4.toSimple side (Ioo_subset_Icc_self hu) t).symm
  have hsecond_ev : iteratedDeriv 2 f =ᶠ[𝓝 q] fun z => coefPairU P side (z, t) := by
    filter_upwards [hmem] with z hz
    let fz := fun w => p2Q0Slope (instPieces i4 fixed remaining) side t w
    have hdev : deriv fz =ᶠ[𝓝 z] fun w => sideA P side w (P.x0 t) t 0 := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (p2Q0Slope_hasDerivAt i4 fixed remaining side hw).deriv
    change iteratedDeriv 2 f z = coefPairU P side (z, t)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((sideA_hasDerivAt_interior i4.toSimple side
      (finalTube_mem_Ioo i4 fixed remaining hz)).congr_of_eventuallyEq hdev).deriv.trans
      (coefPairU_eq_derivWithin i4.toSimple side
        (Ioo_subset_Icc_self (finalTube_mem_Ioo i4 fixed remaining hz)) t).symm
  rw [iteratedDeriv_succ]
  exact ((coefPairU_slice_hasDerivAt i4.toSimple side hu).congr_of_eventuallyEq
    hsecond_ev).deriv
theorem exists_matching_level_window
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ H sm : ℝ, 0 ≤ H ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t s, 0 < s → s < sm →
      |levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s - p₀ t| ≤ H * s ∧
      |levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s - p₀ t| <
        (c4StagePack i4 fixed).r_com / 2 := by
  obtain ⟨B1, hB1, hb1⟩ := DiplomPhysical.Pullback.ProtoR18.physLevel_abs_bound i4.toInputs fixed
  obtain ⟨B2, hB2, hb2⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num) (p2cand_c1 i4 fixed remaining)
    (p2cand_periodic i4 fixed remaining)
  let H := B1 + B2
  have hH : 0 ≤ H := add_nonneg hB1 hB2
  let sm := min 1 ((c4StagePack i4 fixed).r_com / (2 * (H + 1)))
  have hr := (c4StagePack i4 fixed).pos.2.2.1
  have hsm : 0 < sm := lt_min one_pos (by positivity)
  refine ⟨H, sm, hH, hsm, min_le_left _ _, fun t s hs hss => ?_⟩
  have hs1 : s < 1 := hss.trans_le (min_le_left _ _)
  have hssr : s < (c4StagePack i4 fixed).r_com / (2 * (H + 1)) :=
    hss.trans_le (min_le_right _ _)
  have ha : |p1 P φm φp Qm Qp E t| ≤ B1 := by
    simpa only [p1, ← DiplomPhysical.Pullback.ProtoR12.physLevel_eq_physicalLevel] using hb1 t
  have hb := hb2 t
  have hinc : |levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s - p₀ t|
      ≤ H * s := by
    have hs2 : s ^ 2 ≤ s := by nlinarith
    calc
      |levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s - p₀ t|
          = |s * p1 P φm φp Qm Qp E t + s ^ 2 * p2cand i4 fixed remaining t| := by
            simp only [levelCurve]
            ring_nf
      _ ≤ |s * p1 P φm φp Qm Qp E t| + |s ^ 2 * p2cand i4 fixed remaining t| := abs_add_le _ _
      _ = s * |p1 P φm φp Qm Qp E t| + s ^ 2 * |p2cand i4 fixed remaining t| := by
          rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : 0 < s ^ 2)]
      _ ≤ s * B1 + s * B2 := by
          have h1 := mul_le_mul_of_nonneg_left ha hs.le
          have h2 := mul_le_mul hs2 hb (abs_nonneg _) hs.le
          linarith
      _ = H * s := by simp only [H]; ring
  refine ⟨hinc, hinc.trans_lt ?_⟩
  have hmul : (H + 1) * s < (H + 1) * ((c4StagePack i4 fixed).r_com / (2 * (H + 1))) :=
    mul_lt_mul_of_pos_left hssr (by positivity)
  have hid : (H + 1) * ((c4StagePack i4 fixed).r_com / (2 * (H + 1))) =
      (c4StagePack i4 fixed).r_com / 2 := by field_simp
  have hHs : H * s ≤ (H + 1) * s := by nlinarith
  rw [hid] at hmul
  exact hHs.trans_lt hmul
theorem exists_coefPairUU_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t q, q ∈ Icc P.stateLo P.stateHi → |coefPairUU P side (q, t)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((coefPairUU_contDiffOn i4.toSimple side).continuousOn.mono
      (fun z hz => ⟨hz.1, mem_univ z.2⟩))
  refine ⟨max C 0, le_max_right _ _, fun t q hq => ?_⟩
  rw [periodic_reduce (f := fun s => coefPairUU P side (q, s))
    (fun s => coefPairUU_periodic i4.toSimple side hq s) t]
  exact (hC (q, t - ⌊t / P.T⌋ * P.T) ⟨hq, rep_mem i4.toSimple t⟩).trans (le_max_left _ _)
theorem p2Q0Slope_cubic_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t s, 0 < s → s < sm →
      let a := p1 P φm φp Qm Qp E t
      let b := p2cand i4 fixed remaining t
      let h := s * a + s ^ 2 * b
      |p2Q0Slope (instPieces i4 fixed remaining) side t (levelCurve (p₀ t) a b s) -
        p2Q0Slope (instPieces i4 fixed remaining) side t (p₀ t) -
        h * sideA P side (p₀ t) (P.x0 t) t 0 -
        (h ^ 2 / 2) * p2Au i4.toSimple side t| ≤ C * s ^ 3 := by
  obtain ⟨C, hC, hbC⟩ := exists_coefPairUU_bound i4 side
  obtain ⟨H, sm, hH, hsm, hsm1, hw⟩ := exists_matching_level_window i4 fixed remaining
  let Cfinal := C * (H + 1) ^ 3 + 1
  have hCf : 0 < Cfinal := by positivity
  refine ⟨Cfinal, sm, hCf, hsm, hsm1, fun t s hs hss => ?_⟩
  dsimp only
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let f := fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q
  let q := levelCurve (p₀ t) a b s
  let h := q - p₀ t
  obtain ⟨hle, hlt⟩ := hw t s hs hss
  have hh : h = s * a + s ^ 2 * b := by simp only [h, q, levelCurve]; ring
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
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous (c4StagePack i4 fixed).r_com
  have hp0 : (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have hpoint := (p2Q0Slope_contDiffOn i4 fixed remaining side).contDiffAt (hU.mem_nhds hp0)
  have hfp : ContDiffAt ℝ 2 f (p₀ t) :=
    hpoint.comp (p₀ t) (by fun_prop : ContDiffAt ℝ 2 (fun z : ℝ => (t, z)) (p₀ t))
  have hf : ContDiffOn ℝ 3 f (uIcc (p₀ t) q) :=
    (p2Q0Slice_contDiffOn_three i4 fixed remaining side t).mono htube
  have hderiv : ∀ y ∈ uIoo (p₀ t) q, |iteratedDeriv 3 f y| ≤ C := by
    intro y hy
    have hyU : |y - p₀ t| < (c4StagePack i4 fixed).r_com :=
      htube y (uIoo_subset_uIcc_self hy)
    rw [p2Q0Slice_iteratedDeriv_three i4 fixed remaining side hyU]
    exact hbC t y (Ioo_subset_Icc_self (finalTube_mem_Ioo i4 fixed remaining hyU))
  have hbound := taylor_lagrange_abs_bound (n := 2) hf hderiv
  have hrem : f q - f (p₀ t) - h * sideA P side (p₀ t) (P.x0 t) t 0 -
      (h ^ 2 / 2) * p2Au i4.toSimple side t = f q - taylorWithinEval f 2 (uIcc (p₀ t) q) (p₀ t) q := by
    by_cases hpq : p₀ t = q
    · have htaylor : taylorWithinEval f 2 (uIcc (p₀ t) q) (p₀ t) q = f q := by
        rw [hpq]
        simp
      rw [htaylor]
      have hh0 : h = 0 := sub_eq_zero.mpr hpq.symm
      rw [hh0, hpq]
      ring
    · rw [final_taylorWithinEval_two_eq hpq hfp]
      have hd1 := (p2Q0Slope_hasDerivAt i4 fixed remaining side
        (show |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com by simpa using (c4StagePack i4 fixed).pos.2.2.1)).deriv
      have hd2 := p2Q0Section_hd2 i4 fixed remaining side t
      have hu : UniqueDiffOn ℝ (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2)) := uniqueDiffOn_Icc (by linarith [(c4StagePack i4 fixed).pos.2.2.1])
      have hp : p₀ t ∈ Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
        (p₀ t + (c4StagePack i4 fixed).r_com / 2) := ⟨by linarith [(c4StagePack i4 fixed).pos.2.2.1],
          by linarith [(c4StagePack i4 fixed).pos.2.2.1]⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hfp hp] at hd2
      change f q - f (p₀ t) - h * sideA P side (p₀ t) (P.x0 t) t 0 -
        (h ^ 2 / 2) * p2Au i4.toSimple side t = _
      rw [hd1, hd2]
      ring
  norm_num only [Nat.factorial] at hbound
  rw [← hh]
  change |f q - f (p₀ t) - h * sideA P side (p₀ t) (P.x0 t) t 0 -
    (h ^ 2 / 2) * p2Au i4.toSimple side t| ≤ Cfinal * s ^ 3
  rw [hrem]
  have hpow : |h| ^ 3 ≤ ((H + 1) * s) ^ 3 := by
    apply pow_le_pow_left₀ (abs_nonneg _) _ 3
    have hHs : H * s ≤ (H + 1) * s := by nlinarith
    exact hle.trans hHs
  calc
    |f q - taylorWithinEval f 2 (uIcc (p₀ t) q) (p₀ t) q|
        ≤ C * |h| ^ 3 / 6 := hbound
    _ ≤ C * |h| ^ 3 := by
      have hnon : 0 ≤ C * |h| ^ 3 := by positivity
      nlinarith
    _ ≤ C * ((H + 1) * s) ^ 3 := mul_le_mul_of_nonneg_left hpow hC
    _ = C * (H + 1) ^ 3 * s ^ 3 := by ring
    _ ≤ Cfinal * s ^ 3 := by
      have hs3 : 0 < s ^ 3 := by positivity
      dsimp only [Cfinal]
      nlinarith
theorem final_cubic_correction_bound {s a b A Psi B1 B2 BA BP : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : |a| ≤ B1) (hb : |b| ≤ B2)
    (hA : |A| ≤ BA) (hPsi : |Psi| ≤ BP) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (_hBA : 0 ≤ BA) (_hBP : 0 ≤ BP) :
    |(((s * a + s ^ 2 * b) ^ 2 - (s * a) ^ 2) / 2) * A + s ^ 3 * b * Psi| ≤
      (BA * (B1 * B2 + B2 ^ 2) + BP * B2) * s ^ 3 := by
  have hs4 : s ^ 4 ≤ s ^ 3 := by
    calc
      s ^ 4 = s ^ 3 * s := by ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = s ^ 3 := by ring
  have hexpand : (s * a + s ^ 2 * b) ^ 2 - (s * a) ^ 2 =
      2 * s ^ 3 * a * b + s ^ 4 * b ^ 2 := by ring
  rw [hexpand]
  have hterm : |(2 * s ^ 3 * a * b + s ^ 4 * b ^ 2) / 2 * A|
      ≤ BA * (B1 * B2 + B2 ^ 2) * s ^ 3 := by
    rw [abs_mul]
    have hc : |(2 * s ^ 3 * a * b + s ^ 4 * b ^ 2) / 2| ≤
        (B1 * B2 + B2 ^ 2) * s ^ 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |2 * s ^ 3 * a * b + s ^ 4 * b ^ 2| ≤
          (2 * B1 * B2 + B2 ^ 2) * s ^ 3 := by
        calc
          |2 * s ^ 3 * a * b + s ^ 4 * b ^ 2|
              ≤ |2 * s ^ 3 * a * b| + |s ^ 4 * b ^ 2| := abs_add_le _ _
          _ = 2 * s ^ 3 * |a| * |b| + s ^ 4 * |b| ^ 2 := by
              simp only [abs_mul, abs_pow, abs_of_pos (pow_pos hs _),
                abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          _ ≤ (2 * B1 * B2 + B2 ^ 2) * s ^ 3 := by
              have ha2 : |a| * |b| ≤ B1 * B2 := mul_le_mul ha hb (abs_nonneg _) hB1
              have hb2' : |b| ^ 2 ≤ B2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
              have hterm1 : 2 * s ^ 3 * |a| * |b| ≤ 2 * s ^ 3 * (B1 * B2) := by
                simpa only [mul_assoc] using
                  mul_le_mul_of_nonneg_left ha2
                    (mul_nonneg (by norm_num) (pow_nonneg hs.le 3))
              have hterm2 : s ^ 4 * |b| ^ 2 ≤ s ^ 3 * B2 ^ 2 := by
                calc
                  s ^ 4 * |b| ^ 2 ≤ s ^ 3 * |b| ^ 2 :=
                    mul_le_mul_of_nonneg_right hs4 (sq_nonneg _)
                  _ ≤ s ^ 3 * B2 ^ 2 :=
                    mul_le_mul_of_nonneg_left hb2' (pow_nonneg hs.le 3)
              nlinarith
      calc
        |2 * s ^ 3 * a * b + s ^ 4 * b ^ 2| / 2
            ≤ ((2 * B1 * B2 + B2 ^ 2) * s ^ 3) / 2 := by gcongr
        _ = (B1 * B2 + B2 ^ 2 / 2) * s ^ 3 := by ring
        _ ≤ (B1 * B2 + B2 ^ 2) * s ^ 3 := by
          nlinarith [sq_nonneg B2, pow_nonneg hs.le 3]
    calc
      |(2 * s ^ 3 * a * b + s ^ 4 * b ^ 2) / 2| * |A|
          ≤ ((B1 * B2 + B2 ^ 2) * s ^ 3) * BA :=
            mul_le_mul hc hA (abs_nonneg _)
              (mul_nonneg (add_nonneg (mul_nonneg hB1 hB2) (sq_nonneg B2))
                (pow_nonneg hs.le 3))
      _ = BA * (B1 * B2 + B2 ^ 2) * s ^ 3 := by ring
  have hterm2 : |s ^ 3 * b * Psi| ≤ BP * B2 * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]
    have hbmul : s ^ 3 * |b| ≤ s ^ 3 * B2 :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le 3)
    calc
      s ^ 3 * |b| * |Psi| ≤ s ^ 3 * B2 * BP :=
        mul_le_mul hbmul hPsi (abs_nonneg _) (mul_nonneg (pow_nonneg hs.le 3) hB2)
      _ = BP * B2 * s ^ 3 := by ring
  calc
    |(2 * s ^ 3 * a * b + s ^ 4 * b ^ 2) / 2 * A + s ^ 3 * b * Psi|
        ≤ |(2 * s ^ 3 * a * b + s ^ 4 * b ^ 2) / 2 * A| + |s ^ 3 * b * Psi| := abs_add_le _ _
    _ ≤ BA * (B1 * B2 + B2 ^ 2) * s ^ 3 + BP * B2 * s ^ 3 := add_le_add hterm hterm2
    _ = (BA * (B1 * B2 + B2 ^ 2) + BP * B2) * s ^ 3 := by ring
end Rev128SecondOrderBarrier
