import SingularPerturbation.SecondOrder.Rev128SecStagePackQ1Bar

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def finalQ0Jump
    (_i4 : SecondBarrierInputsC4 P φm φp p₀ E) (_fixed : Fixed P φm φp p₀ Qm Qp)
    (_remaining : Pieces) (t : ℝ) : ℝ :=
  (-sideA P .plus (φp (P.x0 t) t) (P.x0 t) t 0 * muSide P φm φp E .plus (P.x0 t) t) -
    (-sideA P .minus (φm (P.x0 t) t) (P.x0 t) t 0 * muSide P φm φp E .minus (P.x0 t) t)
private theorem finalQ0Jump_side_continuous
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    Continuous (fun t => -sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 *
      muSide P φm φp E side (P.x0 t) t) := by
  have hcurve := traceBoxCurve_contDiff (p₀ := p₀) i4.toSimple side
  have hA : ContDiff ℝ 3 (fun t => full (sideA P side) (traceBoxCurve P (outer φm φp side) t)) := by
    cases side with
    | minus =>
      exact (i4.hAm4.of_le (by norm_num)).comp_contDiff hcurve
        (fun t => traceBoxCurve_mapsTo_minus i4.toSimple (mem_univ t))
    | plus =>
      exact (i4.hAp4.of_le (by norm_num)).comp_contDiff hcurve
        (fun t => traceBoxCurve_mapsTo_plus i4.toSimple (mem_univ t))
  have hAc : Continuous (fun t => sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0) := by
    simpa only [sideA, full, traceBoxCurve] using hA.continuous
  exact hAc.neg.mul (muTrace_contDiff i4.toSimple side).continuous
private theorem finalQ0Jump_side_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    Function.Periodic (fun t => -sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 *
      muSide P φm φp E side (P.x0 t) t) P.T := by
  intro t
  have hu : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact rangeM i4.toSimple t
    | plus => exact rangeP i4.toSimple t
  dsimp only
  rw [outer_trace_periodic i4.toSimple side t]
  have hm := muTrace_periodic i4.toSimple side t
  change muSide P φm φp E side (P.x0 (t + P.T)) (t + P.T) =
    muSide P φm φp E side (P.x0 t) t at hm
  rw [hm, sideA_periodic i4.toSimple side hu t]
theorem finalQ0Jump_continuous
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Continuous (finalQ0Jump i4 fixed remaining) := by
  exact (finalQ0Jump_side_continuous i4 .plus).sub (finalQ0Jump_side_continuous i4 .minus)
theorem finalQ0Jump_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Function.Periodic (finalQ0Jump i4 fixed remaining) P.T := by
  intro t
  exact congrArg₂ (· - ·) (finalQ0Jump_side_periodic i4 .plus t)
    (finalQ0Jump_side_periodic i4 .minus t)
theorem finalQ0Jump_eq_family
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) :
    finalQ0Jump i4 fixed remaining t =
      familyXi (layerDomain .plus) ((c4StagePiecesQ2P2 i4 fixed remaining).q0 .plus) 0 t (p₀ t) -
        familyXi (layerDomain .minus) ((c4StagePiecesQ2P2 i4 fixed remaining).q0 .minus) 0 t (p₀ t) := by
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact (c4StagePack i4 fixed).pos.2.2.1
  rw [c4StagePack_q0Full_interface_slope i4 fixed remaining .plus hp,
    c4StagePack_q0Full_interface_slope i4 fixed remaining .minus hp]
  rfl
theorem exists_finalQ0Jump_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |finalQ0Jump i4 fixed remaining t| ≤ M :=
  exists_abs_bound i4.toInputs.h.geometry.period_pos
    (finalQ0Jump_continuous i4 fixed remaining) (finalQ0Jump_periodic i4 fixed remaining)
theorem exists_levelDen_upper_neg
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ t, levelDen P φm φp Qm Qp t ≤ -cD := by
  have hcont : Continuous (levelDen P φm φp Qm Qp) :=
    (levelDen_c2 i4.toSimple fixed).continuous
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, i4.toInputs.h.geometry.period_pos.le⟩ hcont.continuousOn
  have hneg : levelDen P φm φp Qm Qp z < 0 := by
    rw [levelDen_eq_deriv_H0 i4.toSimple fixed z]
    exact i4.toSimple.tr.deriv_neg z
  refine ⟨-levelDen P φm φp Qm Qp z, by linarith, fun t => ?_⟩
  rw [neg_neg, periodic_reduce (levelDen_periodic i4.toSimple fixed) t]
  exact hmax (rep_mem i4.toSimple t)
noncomputable def finalQ0Bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ℝ :=
  Classical.choose (exists_finalQ0Jump_bound i4 fixed remaining)
theorem finalQ0Bound_nonneg
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : 0 ≤ finalQ0Bound i4 fixed remaining :=
  (Classical.choose_spec (exists_finalQ0Jump_bound i4 fixed remaining)).1
theorem finalQ0Jump_le_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) : finalQ0Jump i4 fixed remaining t ≤ finalQ0Bound i4 fixed remaining :=
  (le_abs_self _).trans ((Classical.choose_spec (exists_finalQ0Jump_bound i4 fixed remaining)).2 t)
noncomputable def finalTransversalityMargin
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) : ℝ :=
  Classical.choose (exists_levelDen_upper_neg i4 fixed)
theorem finalTransversalityMargin_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    0 < finalTransversalityMargin i4 fixed :=
  (Classical.choose_spec (exists_levelDen_upper_neg i4 fixed)).1
theorem levelDen_le_neg_finalTransversalityMargin
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    levelDen P φm φp Qm Qp t ≤ -finalTransversalityMargin i4 fixed :=
  (Classical.choose_spec (exists_levelDen_upper_neg i4 fixed)).2 t
noncomputable def finalDelta
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ℝ :=
  (finalQ0Bound i4 fixed remaining + 1) / finalTransversalityMargin i4 fixed
noncomputable def finalRemaining
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  { remaining with delta := finalDelta i4 fixed remaining }
noncomputable def finalPieces
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  c4StagePiecesQ1Bar i4 fixed (finalRemaining i4 fixed remaining)
theorem finalDelta_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : 0 < finalDelta i4 fixed remaining := by
  have hM := finalQ0Bound_nonneg i4 fixed remaining
  have hD := finalTransversalityMargin_pos i4 fixed
  exact div_pos (by linarith) hD
@[simp] theorem finalPieces_delta
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : (finalPieces i4 fixed remaining).delta = finalDelta i4 fixed remaining := rfl
theorem finalDelta_jump_dominates
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) :
    finalDelta i4 fixed remaining * levelDen P φm φp Qm Qp t +
      finalQ0Jump i4 fixed remaining t ≤ -1 := by
  have hδ := (finalDelta_pos i4 fixed remaining).le
  have hD := levelDen_le_neg_finalTransversalityMargin i4 fixed t
  have hM := finalQ0Jump_le_bound i4 fixed remaining t
  have hprod : finalDelta i4 fixed remaining * levelDen P φm φp Qm Qp t ≤
      finalDelta i4 fixed remaining * (-finalTransversalityMargin i4 fixed) :=
    mul_le_mul_of_nonneg_left hD hδ
  have hid : finalDelta i4 fixed remaining * finalTransversalityMargin i4 fixed =
      finalQ0Bound i4 fixed remaining + 1 := by
    unfold finalDelta
    field_simp [ne_of_gt (finalTransversalityMargin_pos i4 fixed)]
  nlinarith
theorem finalPieces_levels_in_tube
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ εs : ℝ, 0 < εs ∧ εs ≤ min 1 E ∧ ∀ ε, 0 < ε → ε < εs → ∀ t σ,
      σ ∈ ({-1, 1} : Set ℝ) →
      |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ ε t (p₀ t) - p₀ t| <
        (c4StagePack i4 fixed).r_com := by
  obtain ⟨B1, hB1, hb1⟩ := DiplomPhysical.Pullback.ProtoR18.physLevel_abs_bound
    i4.toInputs fixed
  obtain ⟨B2, hB2, hb2⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num)
    (c4StagePack_p2_c1 i4 fixed (finalRemaining i4 fixed remaining))
    (c4StagePack_p2_periodic i4 fixed (finalRemaining i4 fixed remaining))
  apply levels_in_tube_of_bounds (finalPieces i4 fixed remaining) i4.toInputs.hE
    (c4StagePack i4 fixed).pos.2.2.1
  · intro t
    simpa only [p1, ← DiplomPhysical.Pullback.ProtoR12.physLevel_eq_physicalLevel] using hb1 t
  · exact hb2
theorem familyLaws_of_Q1BarStageLaws
    (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    {D : Pieces} {r C₀ κ₀ d q q' C₂ κ₂ C₃ κ₃ : ℝ}
    (hC₀ : 0 < C₀) (_hκ₀ : 0 < κ₀) (_hC₂ : 0 < C₂) (_hκ₂ : 0 < κ₂)
    (_hC₃ : 0 < C₃) (_hκ₃ : 0 < κ₃)
    (L : Q1BarStageLaws P φm φp Qm Qp p₀ E D r C₀ κ₀ d q q' C₂ κ₂ C₃ κ₃) :
    FamilyLaws P φm φp Qm Qp p₀ E D r (max C₀ (max C₂ C₃))
      (min κ₀ (min κ₂ κ₃)) d := by
  have hC : 0 ≤ max C₀ (max C₂ C₃) := hC₀.le.trans (le_max_left _ _)
  have hC₀le : C₀ ≤ max C₀ (max C₂ C₃) := le_max_left _ _
  have hC₂le : C₂ ≤ max C₀ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃le : C₃ ≤ max C₀ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hκ₀le : min κ₀ (min κ₂ κ₃) ≤ κ₀ := min_le_left _ _
  have hκ₂le : min κ₀ (min κ₂ κ₃) ≤ κ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₃le : min κ₀ (min κ₂ κ₃) ≤ κ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine {
    tube_inside := L.stageLaws.tube_inside
    p1_c2 := L.stageLaws.p1_c2
    p2_c1 := L.p2_c1
    p2_periodic := L.p2_periodic
    second_matching := L.second_matching
    outer2_regular := L.stageLaws.outer2_regular
    outer2_equation := L.stageLaws.outer2_equation hm
    outer2_source_limit := L.stageLaws.outer2_source_limit hm
    outer2_boundary := L.stageLaws.outer2_boundary
    outer_periodic := L.stageLaws.outer_periodic
    mu_regular := L.stageLaws.mu_regular
    family_class := fun side => ⟨L.stageLaws.Q0_family_class side,
      L.stageLaws.Q1_family_class side, L.family_class_Q2 side,
      L.stageLaws.q0_family_class side, L.family_class_q1 side⟩
    Q0_identify := L.stageLaws.Q0_identify
    Q0_boundary := L.stageLaws.Q0_boundary
    Q0_ode := L.stageLaws.Q0_ode
    Q0_parameter_bridge := L.stageLaws.Q0_parameter_bridge
    Phi0_lower := L.stageLaws.Phi0_lower
    Q1_fixed_bridge := L.stageLaws.Q1_fixed_bridge
    family_boundary := fun side t p hp => ⟨L.stageLaws.Q1_boundary side t p hp,
      L.family_boundary_Q2 side t p hp, L.stageLaws.q0_boundary side t p hp,
      L.family_boundary_q1 side t p hp⟩
    Q2_source := L.Q2_source
    Q2_source_limit := L.Q2_source_limit
    lower_scaled_cancellation := L.lower_scaled_cancellation
    q1_source_limit := L.q1_source_limit
    source_c1 := fun side => ⟨L.source_c1_Q2 side, L.source_c1_q1 side⟩
    q1_complete_source := L.q1_complete_source
    parameter_regular := fun side => ⟨L.stageLaws.Q0_parameter_regular side,
      L.stageLaws.Q1_parameter_regular side, L.parameter_regular_Q2 side⟩
    family_tail := ?_
    q0_regular := L.stageLaws.q0_regular
    q0_tail := ?_
    layer_periodic := fun side ξ t p hξ hp => ⟨L.stageLaws.Q0_periodic side ξ t p hξ hp,
      L.stageLaws.Q1_periodic side ξ t p hξ hp, L.layer_periodic_Q2 side ξ t p hξ hp,
      L.stageLaws.q0_periodic side ξ t p hξ hp, L.layer_periodic_q1 side ξ t p hξ hp⟩
    cutoff_regular := L.stageLaws.cutoff_regular
    cutoff_range := L.stageLaws.cutoff_range
    cutoff_near := L.stageLaws.cutoff_near
    cutoff_outer := L.stageLaws.cutoff_outer
    cutoff_outer_near := L.stageLaws.cutoff_outer_near
    cutoff_periodic := L.stageLaws.cutoff_periodic
    cutoff_derivatives := fun side x t hx => (L.stageLaws.cutoff_derivatives side x t hx).trans hC₀le }
  · intro side ξ t p hξ hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c hab
      exact tail_transfer hC₀le hκ₀le hC (L.stageLaws.Q0_tail side ξ t p hξ hp a b c hab)
    · intro a b c hab
      exact tail_transfer hC₀le hκ₀le hC (L.stageLaws.Q1_tail side ξ t p hξ hp a b c hab)
    · intro a b c ha hbc
      exact tail_transfer hC₂le hκ₂le hC (L.family_tail_Q2 side ξ t p hξ hp a b c ha hbc)
    · intro σ hσ a b c ha hbc
      exact tail_transfer hC₃le hκ₃le hC (L.family_tail_q1 side ξ t p hξ hp σ hσ a b c ha hbc)
  · intro side ξ t p hξ hp a b c ha hbc
    exact tail_transfer hC₀le hκ₀le hC (L.stageLaws.q0_tail side ξ t p hξ hp a b c ha hbc)
theorem finalPieces_exists_familyLaws
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ Ctail κ : ℝ, 0 < Ctail ∧ 0 < κ ∧
      FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
        (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com := by
  obtain ⟨C₂, κ₂, C₃, κ₃, hC₂, hκ₂, hC₃, hκ₃, L⟩ :=
    c4StagePack_exists_Q1BarStageLaws i4 fixed (finalRemaining i4 fixed remaining) hm
  have hC₀ := (c4StagePack i4 fixed).pos.2.2.2.2.1
  have hκ₀ := (c4StagePack i4 fixed).pos.2.2.2.2.2.1
  exact ⟨max (c4StagePack i4 fixed).C_com (max C₂ C₃),
    min (c4StagePack i4 fixed).κ_com (min κ₂ κ₃),
    lt_of_lt_of_le hC₀ (le_max_left _ _), lt_min hκ₀ (lt_min hκ₂ hκ₃),
    familyLaws_of_Q1BarStageLaws hm hC₀ hκ₀ hC₂ hκ₂ hC₃ hκ₃ L⟩
end Rev128SecondOrderBarrier
