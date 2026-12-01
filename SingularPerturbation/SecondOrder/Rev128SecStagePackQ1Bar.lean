import SingularPerturbation.SecondOrder.Rev128SecQ1BarTail

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure Q1BarStageLaws (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (r Ctail κ d q q' C₂ κ₂ C₃ κ₃ : ℝ) : Prop extends
    Q2P2StageLaws P φm φp Qm Qp p₀ E D r Ctail κ d q q' C₂ κ₂ where
  lower_scaled_cancellation : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) → Tendsto
      (fun s => scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)
  q1_source_limit : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) → Tendsto
      (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-σ * q1Source P φm φp Qm Qp p₀ E D side σ ξ t p))
  source_c1_q1 : ∀ side, ∀ σ ∈ ({-1, 1} : Set ℝ), ContDiffOn ℝ 1
    (fun z : ℝ × (ℝ × ℝ) => q1Source P φm φp Qm Qp p₀ E D side σ z.1 z.2.1 z.2.2)
    (layerDomain side ×ˢ parameterDomain p₀ r)
  q1_complete_source : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) →
    layerLinearOp P φm φp D side (D.q1 side σ) ξ t p =
      q1Source P φm φp Qm Qp p₀ E D side σ ξ t p
  family_boundary_q1 : ∀ side t p, |p - p₀ t| < r →
    ∀ σ ∈ ({-1, 1} : Set ℝ), D.q1 side σ 0 t p = 0
  layer_periodic_q1 : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ σ ∈ ({-1, 1} : Set ℝ), D.q1 side σ ξ (t + P.T) p = D.q1 side σ ξ t p
  family_class_q1 : ∀ side, ∀ σ ∈ ({-1, 1} : Set ℝ),
    FamilyClass (layerDomain side) p₀ r (D.q1 side σ)
  family_tail_q1 : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q1 side σ) a b c ξ t p| ≤ C₃ * Real.exp (-κ₃ * |ξ|)
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def c4StagePiecesQ1Bar
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  { c4StagePiecesQ2P2 i4 fixed remaining with
    q1 := q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) }
@[simp] theorem c4StagePiecesQ1Bar_q1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    (c4StagePiecesQ1Bar i4 fixed remaining).q1 =
      q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) := rfl
private theorem q2P2StageLaws_with_q1
    {D : Pieces} {r Ctail κ d q q' C₂ κ₂ : ℝ}
    (L : Q2P2StageLaws P φm φp Qm Qp p₀ E D r Ctail κ d q q' C₂ κ₂)
    (q1 : Side → ℝ → Family) :
    Q2P2StageLaws P φm φp Qm Qp p₀ E { D with q1 := q1 } r Ctail κ d q q' C₂ κ₂ where
  stageLaws := {
    tube_inside := L.stageLaws.tube_inside
    p1_c2 := L.stageLaws.p1_c2
    Q0_identify := L.stageLaws.Q0_identify
    Q0_boundary := L.stageLaws.Q0_boundary
    Q0_ode := L.stageLaws.Q0_ode
    Q0_parameter_bridge := L.stageLaws.Q0_parameter_bridge
    Phi0_lower := L.stageLaws.Phi0_lower
    Q0_parameter_regular := L.stageLaws.Q0_parameter_regular
    Q0_family_class := L.stageLaws.Q0_family_class
    Q0_periodic := L.stageLaws.Q0_periodic
    outer2_regular := L.stageLaws.outer2_regular
    outer2_boundary := L.stageLaws.outer2_boundary
    outer_periodic := L.stageLaws.outer_periodic
    mu_regular := L.stageLaws.mu_regular
    outer2_equation := L.stageLaws.outer2_equation
    outer2_source_limit := L.stageLaws.outer2_source_limit
    q0_boundary := L.stageLaws.q0_boundary
    q0_periodic := L.stageLaws.q0_periodic
    q0_equations := L.stageLaws.q0_equations
    q0_family_class := L.stageLaws.q0_family_class
    q0_regular := L.stageLaws.q0_regular
    q0_tail := L.stageLaws.q0_tail
    Q0_tail := L.stageLaws.Q0_tail
    Q1_boundary := L.stageLaws.Q1_boundary
    Q1_fixed_bridge := L.stageLaws.Q1_fixed_bridge
    Q1_parameter_regular := L.stageLaws.Q1_parameter_regular
    Q1_family_class := L.stageLaws.Q1_family_class
    Q1_periodic := L.stageLaws.Q1_periodic
    Q1_tail := L.stageLaws.Q1_tail
    cutoff_regular := L.stageLaws.cutoff_regular
    cutoff_range := L.stageLaws.cutoff_range
    cutoff_near := L.stageLaws.cutoff_near
    cutoff_outer := L.stageLaws.cutoff_outer
    cutoff_outer_near := L.stageLaws.cutoff_outer_near
    cutoff_periodic := L.stageLaws.cutoff_periodic
    cutoff_derivatives := L.stageLaws.cutoff_derivatives
    Q1_equation := L.stageLaws.Q1_equation }
  Q2_source_limit := L.Q2_source_limit
  Q2_source := L.Q2_source
  source_c1_Q2 := L.source_c1_Q2
  family_boundary_Q2 := L.family_boundary_Q2
  layer_periodic_Q2 := L.layer_periodic_Q2
  parameter_regular_Q2 := L.parameter_regular_Q2
  family_class_Q2 := L.family_class_Q2
  family_tail_Q2 := L.family_tail_Q2
  p2_c1 := L.p2_c1
  p2_periodic := L.p2_periodic
  second_matching := L.second_matching
theorem c4StagePack_exists_Q1BarStageLaws
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ C₂ κ₂ C₃ κ₃ : ℝ, 0 < C₂ ∧ 0 < κ₂ ∧ 0 < C₃ ∧ 0 < κ₃ ∧
      Q1BarStageLaws P φm φp Qm Qp p₀ E (c4StagePiecesQ1Bar i4 fixed remaining)
        (c4StagePack i4 fixed).r_com (c4StagePack i4 fixed).C_com
        (c4StagePack i4 fixed).κ_com (c4StagePack i4 fixed).d_com
        (c4StagePack i4 fixed).q (c4StagePack i4 fixed).q' C₂ κ₂ C₃ κ₃ := by
  obtain ⟨C₂, κ₂, hC₂, hκ₂, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  obtain ⟨C₃, κ₃, hC₃, hκ₃, htail⟩ := c4StagePack_exists_q1cand_tail_all i4 fixed remaining
  refine ⟨C₂, κ₂, C₃, κ₃, hC₂, hκ₂, hC₃, hκ₃, ?_⟩
  refine {
    toQ2P2StageLaws := q2P2StageLaws_with_q1 L _
    lower_scaled_cancellation := fun side ξ t p σ hξ hp _ =>
      c4StagePack_lower_scaled_cancellation i4 fixed remaining hm side σ hξ hp
    q1_source_limit := fun side ξ t p σ hξ hp hσ =>
      c4StagePack_q1_source_limit i4 fixed remaining hm side σ hξ hp hσ
    source_c1_q1 := fun side σ _ =>
      c4StagePack_q1Source_contDiffOn_one i4 fixed remaining hm side σ
    q1_complete_source := fun side ξ t p σ hξ hp _ =>
      c4StagePack_q1cand_equation i4 fixed remaining hm side σ hξ hp
    family_boundary_q1 := fun side t p _ σ _ =>
      q1cand_boundary (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p
    layer_periodic_q1 := fun side ξ t p hξ hp σ _ =>
      c4StagePack_q1cand_periodic i4 fixed remaining side σ hξ hp
    family_class_q1 := fun side σ hσ =>
      c4StagePack_q1cand_familyClass i4 fixed remaining side hσ
    family_tail_q1 := fun side ξ t p hξ hp σ hσ a b c ha2 hbc =>
      htail side σ hσ ξ t p hξ hp a b c ha2 hbc }
end Rev128SecondOrderBarrier
