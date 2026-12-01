import SingularPerturbation.SecondOrder.Rev128SecP2Match

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure Q2P2StageLaws (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (r Ctail κ d q q' C₂ κ₂ : ℝ) : Prop extends Q2StageLaws P φm φp Qm Qp
      p₀ E D r Ctail κ d q q' C₂ κ₂ where
  p2_c1 : ContDiff ℝ 1 D.p2
  p2_periodic : Function.Periodic D.p2 P.T
  second_matching : ∀ t, Tendsto
    (fun s => (centerSlope P φm φp Qm Qp p₀ E D .plus s t -
      centerSlope P φm φp Qm Qp p₀ E D .minus s t) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem c4StagePack_p2_c1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ContDiff ℝ 1 (c4StagePiecesQ2P2 i4 fixed remaining).p2 :=
  p2cand_c1 i4 fixed remaining
theorem c4StagePack_p2_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Function.Periodic (c4StagePiecesQ2P2 i4 fixed remaining).p2 P.T :=
  p2cand_periodic i4 fixed remaining
theorem c4StagePack_second_matching
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ∀ t, Tendsto
      (fun s => (centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) .plus s t -
        centerSlope P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) .minus s t) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  p2_second_matching i4 fixed remaining
theorem c4StagePack_exists_Q2P2StageLaws
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ C₂ κ₂ : ℝ, 0 < C₂ ∧ 0 < κ₂ ∧
      Q2P2StageLaws P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining)
        (c4StagePack i4 fixed).r_com (c4StagePack i4 fixed).C_com
        (c4StagePack i4 fixed).κ_com (c4StagePack i4 fixed).d_com
        (c4StagePack i4 fixed).q (c4StagePack i4 fixed).q' C₂ κ₂ := by
  obtain ⟨C₂, κ₂, hC₂, hκ₂, htail⟩ :=
    c4StagePack_exists_Q2cand_tail_all_piecesWithQ2 i4 fixed remaining
      (p2cand i4 fixed remaining) remaining.q1 remaining.delta
  refine ⟨C₂, κ₂, hC₂, hκ₂, ?_⟩
  have hsrc := installed_source_facts_piecesWithQ2 i4 fixed remaining
    (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining)) (p2cand i4 fixed remaining) remaining.q1 remaining.delta
  refine {
    toQ2StageLaws := {
      stageLaws := c4StagePack_stageLaws_piecesWithQ2 i4 fixed remaining _ _ _ _
      Q2_source_limit := hsrc.1
      Q2_source := c4StagePack_q2cand_equation_piecesWithQ2 i4 fixed remaining _ _ _
      source_c1_Q2 := hsrc.2.2.1
      family_boundary_Q2 := ?_
      layer_periodic_Q2 := ?_
      parameter_regular_Q2 := c4StagePack_q2cand_parameter_regular_piecesWithQ2
        i4 fixed remaining _ _ _
      family_class_Q2 := c4StagePack_q2cand_familyClass_piecesWithQ2 i4 fixed remaining _ _ _
      family_tail_Q2 := htail }
    p2_c1 := c4StagePack_p2_c1 i4 fixed remaining
    p2_periodic := c4StagePack_p2_periodic i4 fixed remaining
    second_matching := c4StagePack_second_matching i4 fixed remaining }
  · intro side t p hp
    exact c4StagePack_q2cand_boundary_piecesWithQ2 i4 fixed remaining
      (p2cand i4 fixed remaining) remaining.q1 remaining.delta side hp
  · intro side ξ t p hξ hp
    have hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
      simpa only [i4.toSimple.tr.periodic t] using hp
    exact c4StagePack_q2cand_periodic_piecesWithQ2 i4 fixed remaining
      (p2cand i4 fixed remaining) remaining.q1 remaining.delta side hξ hp hpT
end Rev128SecondOrderBarrier
