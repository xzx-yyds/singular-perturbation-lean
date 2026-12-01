import SingularPerturbation.SecondOrder.Rev128SecQ2Tail

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure Q2StageLaws (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (r Ctail κ d q q' C₂ κ₂ : ℝ) : Prop where
  stageLaws : StageLaws P φm φp Qm Qp p₀ E D r Ctail κ d q q'
  Q2_source_limit : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p))
  Q2_source : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    layerLinearOp P φm φp D side (D.Q2 side) ξ t p = q2Source P φm φp p₀ E D side ξ t p
  source_c1_Q2 : ∀ side, ContDiffOn ℝ 1
    (fun z : ℝ × (ℝ × ℝ) => q2Source P φm φp p₀ E D side z.1 z.2.1 z.2.2)
    (layerDomain side ×ˢ parameterDomain p₀ r)
  family_boundary_Q2 : ∀ side t p, |p - p₀ t| < r →
    D.Q2 side 0 t p = -D.outer2 side (P.x0 t) t
  layer_periodic_Q2 : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    D.Q2 side ξ (t + P.T) p = D.Q2 side ξ t p
  parameter_regular_Q2 : ∀ side, ContDiffOn ℝ 1
    (fun z : ℝ × (ℝ × ℝ) => D.Q2 side z.1 z.2.1 z.2.2)
    (layerDomain side ×ˢ parameterDomain p₀ r)
  family_class_Q2 : ∀ side, FamilyClass (layerDomain side) p₀ r (D.Q2 side)
  family_tail_Q2 : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.Q2 side) a b c ξ t p| ≤
        C₂ * Real.exp (-κ₂ * |ξ|)
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def c4StagePiecesQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  piecesWithQ2 (instPieces i4 fixed remaining)
    (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining)) remaining.p2 remaining.q1 remaining.delta
@[simp] theorem c4StagePiecesQ2_Q2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    (c4StagePiecesQ2 i4 fixed remaining).Q2 =
      q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) := rfl
theorem c4StagePack_stageLaws_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    StageLaws P φm φp Qm Qp p₀ E
      (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta)
      (c4StagePack i4 fixed).r_com (c4StagePack i4 fixed).C_com
      (c4StagePack i4 fixed).κ_com (c4StagePack i4 fixed).d_com
      (c4StagePack i4 fixed).q (c4StagePack i4 fixed).q' := by
  have base := (c4StagePack i4 fixed).laws remaining
  refine {
    tube_inside := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.tube_inside
    p1_c2 := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.p1_c2
    Q0_identify := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_identify
    Q0_boundary := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_boundary
    Q0_ode := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_ode
    Q0_parameter_bridge := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_parameter_bridge
    Phi0_lower := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Phi0_lower
    Q0_parameter_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_parameter_regular
    Q0_family_class := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_family_class
    Q0_periodic := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_periodic
    outer2_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.outer2_regular
    outer2_boundary := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.outer2_boundary
    outer_periodic := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.outer_periodic
    mu_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.mu_regular
    outer2_equation := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.outer2_equation
    outer2_source_limit := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.outer2_source_limit
    q0_boundary := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.q0_boundary
    q0_periodic := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.q0_periodic
    q0_equations := by
      intro side ξ t p hξ hp
      rw [layerLinearOp_piecesWithQ2, layerLinearOp_piecesWithQ2]
      exact base.q0_equations side ξ t p hξ hp
    q0_family_class := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.q0_family_class
    q0_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.q0_regular
    Q0_tail := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q0_tail
    q0_tail := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.q0_tail
    cutoff_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_regular
    cutoff_range := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_range
    cutoff_near := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_near
    cutoff_outer := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_outer
    cutoff_outer_near := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_outer_near
    cutoff_periodic := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_periodic
    cutoff_derivatives := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.cutoff_derivatives
    Q1_parameter_regular := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_parameter_regular
    Q1_family_class := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_family_class
    Q1_equation := by
      intro side ξ t p hξ hp
      rw [layerLinearOp_piecesWithQ2]
      exact base.Q1_equation side ξ t p hξ hp
    Q1_tail := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_tail
    Q1_boundary := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_boundary
    Q1_periodic := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_periodic
    Q1_fixed_bridge := by simpa only [piecesWithQ2, instPieces, c4StagePieces] using base.Q1_fixed_bridge }
theorem c4StagePack_exists_Q2StageLaws
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ C₂ κ₂ : ℝ, 0 < C₂ ∧ 0 < κ₂ ∧
      Q2StageLaws P φm φp Qm Qp p₀ E (c4StagePiecesQ2 i4 fixed remaining)
        (c4StagePack i4 fixed).r_com (c4StagePack i4 fixed).C_com
        (c4StagePack i4 fixed).κ_com (c4StagePack i4 fixed).d_com
        (c4StagePack i4 fixed).q (c4StagePack i4 fixed).q' C₂ κ₂ := by
  obtain ⟨C₂, κ₂, hC₂, hκ₂, htail⟩ :=
    c4StagePack_exists_Q2cand_tail_all_piecesWithQ2 i4 fixed remaining
      remaining.p2 remaining.q1 remaining.delta
  refine ⟨C₂, κ₂, hC₂, hκ₂, ?_⟩
  have hsrc := installed_source_facts_piecesWithQ2 i4 fixed remaining
    (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining)) remaining.p2 remaining.q1 remaining.delta
  refine {
    stageLaws := c4StagePack_stageLaws_piecesWithQ2 i4 fixed remaining _ _ _ _
    Q2_source_limit := hsrc.1
    Q2_source := c4StagePack_q2cand_equation_piecesWithQ2 i4 fixed remaining
      remaining.p2 remaining.q1 remaining.delta
    source_c1_Q2 := hsrc.2.2.1
    family_boundary_Q2 := ?_
    layer_periodic_Q2 := ?_
    parameter_regular_Q2 := c4StagePack_q2cand_parameter_regular_piecesWithQ2
      i4 fixed remaining remaining.p2 remaining.q1 remaining.delta
    family_class_Q2 := c4StagePack_q2cand_familyClass_piecesWithQ2 i4 fixed remaining
      remaining.p2 remaining.q1 remaining.delta
    family_tail_Q2 := htail }
  · intro side t p hp
    exact c4StagePack_q2cand_boundary_piecesWithQ2 i4 fixed remaining
      remaining.p2 remaining.q1 remaining.delta side hp
  · intro side ξ t p hξ hp
    have hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
      simpa only [i4.toSimple.tr.periodic t] using hp
    exact c4StagePack_q2cand_periodic_piecesWithQ2 i4 fixed remaining
      remaining.p2 remaining.q1 remaining.delta side hξ hp hpT
end Rev128SecondOrderBarrier
