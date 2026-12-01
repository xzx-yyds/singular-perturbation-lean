import SingularPerturbation.SecondOrder.Rev128SecP2Taylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def c4StagePiecesQ2P2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  piecesWithQ2 (instPieces i4 fixed remaining)
    (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining)) (p2cand i4 fixed remaining) remaining.q1 remaining.delta
noncomputable def p2CenterPolynomial
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t s : ℝ) : ℝ :=
  let D₀ := instPieces i4 fixed remaining
  let D₂ := c4StagePiecesQ2 i4 fixed remaining
  let a := p1 P φm φp Qm Qp E t
  p2Q0Slope D₀ side t (p₀ t) +
    s * (Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
      p2Q1Slope D₀ side t (p₀ t) + a * sideA P side (p₀ t) (P.x0 t) t 0) +
    s ^ 2 * (p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side t +
      p2cand i4 fixed remaining t * sideA P side (p₀ t) (P.x0 t) t 0 +
      (a ^ 2 / 2) * p2Au i4.toSimple side t +
      a * p2Q1Psi (p₀ := p₀) D₀ side t + p2Q2Kappa (p₀ := p₀) D₂ side t)
noncomputable def p2ExpandedSlope
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t s : ℝ) : ℝ :=
  let D₀ := instPieces i4 fixed remaining
  let D₂ := c4StagePiecesQ2 i4 fixed remaining
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let l := levelCurve (p₀ t) a b s
  s * (Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
    s * p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side t +
    s ^ 2 * Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t) +
    p2Q0Slope D₀ side t l + s * p2Q1Slope D₀ side t l + s ^ 2 * p2Q2Slope D₂ side t l
private theorem p2_radius_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    0 < (c4StagePack i4 fixed).r_com := (c4StagePack i4 fixed).pos.2.2.1
private theorem p2_mem_interval {r p : ℝ} (hr : 0 < r) :
    p ∈ Icc (p - r / 2) (p + r / 2) := ⟨by linarith, by linarith⟩
private theorem p2_section_mem
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    {t q : ℝ} (hq : q ∈ Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2)
      (p₀ t + (c4StagePack i4 fixed).r_com / 2)) :
    (t, q) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
  have hr := p2_radius_pos i4 fixed
  simp only [parameterDomain, Set.mem_ofPred_eq]
  exact abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
private theorem p2_interval_nhds
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2) ∈
      𝓝 (p₀ t) := by
  have hr := p2_radius_pos i4 fixed
  exact Icc_mem_nhds (by linarith) (by linarith)
theorem p2Q0Section_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    ContDiffOn ℝ 2 (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q)
      (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2)) := by
  have h := p2Q0Slope_contDiffOn i4 fixed remaining side
  exact h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun q hq => p2_section_mem i4 fixed hq)
theorem p2Q1Section_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    ContDiffOn ℝ 1 (fun q => p2Q1Slope (instPieces i4 fixed remaining) side t q)
      (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2)) := by
  have h : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => p2Q1Slope (instPieces i4 fixed remaining) side w.1 w.2)
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    (p2Q1Slope_contDiffOn i4 fixed remaining side).of_le (by norm_num)
  exact h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun q hq => p2_section_mem i4 fixed hq)
theorem p2Q0Section_hd1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    iteratedDerivWithin 1 (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q)
      (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2)) (p₀ t) =
      sideA P side (p₀ t) (P.x0 t) t 0 := by
  rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (p2_interval_nhds i4 fixed t)]
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact p2_radius_pos i4 fixed
  exact (p2Q0Slope_hasDerivAt i4 fixed remaining side hp).deriv
theorem p2Q0Section_hd2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    iteratedDerivWithin 2 (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q)
      (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2)) (p₀ t) =
      p2Au i4.toSimple side t := by
  have hr := p2_radius_pos i4 fixed
  let f := fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hp0 : (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact hr
  have hpoint := (p2Q0Slope_contDiffOn i4 fixed remaining side).contDiffAt (hU.mem_nhds hp0)
  have hf : ContDiffAt ℝ 2 f (p₀ t) := by
    exact hpoint.comp (p₀ t) (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ => (t, q)) (p₀ t))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : p₀ t - _ < p₀ t + _))
    hf (p2_mem_interval hr)]
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hev : deriv f =ᶠ[𝓝 (p₀ t)] fun q => sideA P side q (P.x0 t) t 0 := by
    filter_upwards [p2_interval_nhds i4 fixed t] with q hq
    exact (p2Q0Slope_hasDerivAt i4 fixed remaining side (p2_section_mem i4 fixed hq)).deriv
  exact hev.deriv_eq.trans (p2Q0Slope_deriv_hasDerivAt i4 fixed remaining side t).deriv
theorem p2Q1Section_hd1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    iteratedDerivWithin 1 (fun q => p2Q1Slope (instPieces i4 fixed remaining) side t q)
      (Icc (p₀ t - (c4StagePack i4 fixed).r_com / 2) (p₀ t + (c4StagePack i4 fixed).r_com / 2)) (p₀ t) =
      p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side t := by
  rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (p2_interval_nhds i4 fixed t)]
  rfl
theorem p2Q2Level_continuousAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    ContinuousAt (fun s => p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t
      (levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s)) 0 := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hp0 : (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact p2_radius_pos i4 fixed
  have hpoint := (p2Q2Slope_contDiffOn i4 fixed remaining side).contDiffAt (hU.mem_nhds hp0)
  have hf : ContDiffAt ℝ 1 (fun q => p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t q) (p₀ t) :=
    hpoint.comp (p₀ t) (by fun_prop : ContDiffAt ℝ 1 (fun q : ℝ => (t, q)) (p₀ t))
  have hc : ContDiffAt ℝ 1 (levelCurve (p₀ t) (p1 P φm φp Qm Qp E t)
      (p2cand i4 fixed remaining t)) 0 := by
    change ContDiffAt ℝ 1 (fun s : ℝ => p₀ t + s * p1 P φm φp Qm Qp E t +
      s ^ 2 * p2cand i4 fixed remaining t) 0
    fun_prop
  have hl0 : levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) 0 = p₀ t := by
    simp [levelCurve]
  rw [← hl0] at hf
  have hcomp := hf.comp 0 hc
  simpa only [Function.comp_def] using hcomp.continuousAt
theorem p2ExpandedSlope_sub_polynomial
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    Tendsto (fun s => (p2ExpandedSlope i4 fixed remaining side t s -
      p2CenterPolynomial i4 fixed remaining side t s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D₀ := instPieces i4 fixed remaining
  let D₂ := c4StagePiecesQ2 i4 fixed remaining
  let a := p1 P φm φp Qm Qp E t
  let b := p2cand i4 fixed remaining t
  let f0 := fun q => p2Q0Slope D₀ side t q
  let f1 := fun q => p2Q1Slope D₀ side t q
  let f2 := fun q => p2Q2Slope D₂ side t q
  have hr := p2_radius_pos i4 fixed
  have h0 := taylor_two_level (f := f0) (p := p₀ t) (a := a) (b := b)
    (d₁ := sideA P side (p₀ t) (P.x0 t) t 0) (d₂ := p2Au i4.toSimple side t)
    (δ := (c4StagePack i4 fixed).r_com / 2) (by linarith)
    (p2Q0Section_contDiffOn i4 fixed remaining side t) (p2Q0Section_hd1 i4 fixed remaining side t)
    (p2Q0Section_hd2 i4 fixed remaining side t)
  have h1 := taylor_one_level (f := f1) (p := p₀ t) (a := a) (b := b)
    (d₁ := p2Q1Psi (p₀ := p₀) D₀ side t) (δ := (c4StagePack i4 fixed).r_com / 2) (by linarith)
    (p2Q1Section_contDiffOn i4 fixed remaining side t) (p2Q1Section_hd1 i4 fixed remaining side t)
  have h1' : Tendsto (fun s => (s * f1 (levelCurve (p₀ t) a b s) - s * f1 (p₀ t) -
      s ^ 2 * (a * p2Q1Psi (p₀ := p₀) D₀ side t)) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp [hs]
  have h2 := sq_mul_sub (p2Q2Level_continuousAt i4 fixed remaining side t)
  have hl0 : levelCurve (p₀ t) a b 0 = p₀ t := by simp [levelCurve]
  rw [hl0] at h2
  have hV : Tendsto (fun s => (s * (s ^ 2 * Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => s * Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t) 0 := by fun_prop
    have hh : Tendsto (fun s : ℝ => s * Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t) (𝓝[>] (0 : ℝ))
        (𝓝 ((fun s : ℝ => s * Rev127ReviewPlanSecondOrder.sideDx P side
          ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t) 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hh0 : Tendsto (fun s : ℝ => s * Rev127ReviewPlanSecondOrder.sideDx P side
      ((c4StagePiecesQ2P2 i4 fixed remaining).outer2 side) (P.x0 t) t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hh
    refine hh0.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp [hs]
  have hsum := ((h0.add h1').add h2).add hV
  rw [add_zero, add_zero, add_zero] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall (fun s => ?_))
  simp only [p2ExpandedSlope, p2CenterPolynomial, f0, f1, D₀, a, b, levelCurve,
    p2Q2Kappa]
  ring
theorem c4StagePiecesQ2P2_level
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (s t : ℝ) :
    level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) 0 s t (p₀ t) =
      levelCurve (p₀ t) (p1 P φm φp Qm Qp E t) (p2cand i4 fixed remaining t) s := by
  simp only [Rev127ReviewPlanSecondOrder.level, c4StagePiecesQ2P2, piecesWithQ2, levelCurve]
  ring
theorem p2ExpandedSlope_eq_centerSlope
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (s t : ℝ) :
    p2ExpandedSlope i4 fixed remaining side t s =
      centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) side s t := by
  simp only [p2ExpandedSlope, centerSlope]
  rw [c4StagePiecesQ2P2_level]
  simp only [c4StagePiecesQ2P2, piecesWithQ2, instPieces, c4StagePieces, StageScales.install,
    c4StagePiecesQ2, p2Q0Slope, p2Q1Slope, p2Q2Slope, p2RegularSlope]
theorem p2Q0Slope_H0
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    p2Q0Slope (instPieces i4 fixed remaining) .plus t p -
      p2Q0Slope (instPieces i4 fixed remaining) .minus t p =
      Diplom.H0 P.Am P.Ap P.x0 φm φp t p := by
  have ht := (instLaws i4 fixed remaining).tube_inside t p hp
  have hu := phase_mem_state i4.toSimple ht.1 ht.2
  rw [show p2Q0Slope (instPieces i4 fixed remaining) .plus t p =
      Diplom.FF (sideCoeff P .plus t) (outer φm φp .plus (P.x0 t) t) p from
    familyXi_zero_plus i4.toSimple ht,
    show p2Q0Slope (instPieces i4 fixed remaining) .minus t p =
      Diplom.FF (sideCoeff P .minus t) (outer φm φp .minus (P.x0 t) t) p from
    familyXi_zero_minus i4.toSimple ht,
    FF_sideCoeff_eq P .plus t (outer_mem_range i4.toSimple .plus t) hu,
    FF_sideCoeff_eq P .minus t (outer_mem_range i4.toSimple .minus t) hu]
  rfl
theorem p2_second_matching
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) :
    Tendsto (fun s => (centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) .plus s t -
      centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) .minus s t) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp := p2ExpandedSlope_sub_polynomial i4 fixed remaining .plus t
  have hm := p2ExpandedSlope_sub_polynomial i4 fixed remaining .minus t
  have h := hp.sub hm
  rw [sub_zero] at h
  have hp0 : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact p2_radius_pos i4 fixed
  have h0 := p2Q0Slope_H0 i4 fixed remaining hp0
  rw [i4.toSimple.tr.root t] at h0
  have h1 := p2_first_order_matching i4 fixed remaining t
  have h2 := p2cand_cancellation i4 fixed remaining t
  refine h.congr' (Filter.Eventually.of_forall (fun s => ?_))
  dsimp only
  rw [← p2ExpandedSlope_eq_centerSlope i4 fixed remaining .plus s t,
    ← p2ExpandedSlope_eq_centerSlope i4 fixed remaining .minus s t]
  have hpoly : p2CenterPolynomial i4 fixed remaining .plus t s -
      p2CenterPolynomial i4 fixed remaining .minus t s = 0 := by
    simp only [p2CenterPolynomial]
    rw [p2OuterSlope_eq_traceS i4.toSimple .plus t, p2OuterSlope_eq_traceS i4.toSimple .minus t]
    rw [levelDen_eq_sideA i4.toSimple fixed t] at h2
    simp only [R_match2] at h2
    linear_combination h0 + s * h1 + s ^ 2 * h2
  linear_combination -hpoly / s ^ 2
end Rev128SecondOrderBarrier
