import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecStagePack

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure SecondOrderBarrierTargetC4 : Prop where
  construct : ∀ (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ),
    SecondBarrierInputsC4 P φm φp p₀ E →
    Fixed P φm φp p₀ Qm Qp →
    DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp →
    Nonempty (SecondOrderBarrierConstruction P φm φp Qm Qp p₀ E)
noncomputable def c4StagePack {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    StagePack P φm φp Qm Qp p₀ E :=
  stagePack i4.toSimple fixed
noncomputable def c4StagePieces {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Pieces :=
  (c4StagePack i4 fixed).toStageScales.install P φm φp E remaining
def piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) : Pieces where
  outer2 := D.outer2
  Q0 := D.Q0
  Q1 := D.Q1
  Q2 := Q2
  mu := D.mu
  q0 := D.q0
  q1 := q1
  chi := D.chi
  p2 := p2
  delta := delta
@[simp] theorem piecesWithQ2_outer2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    (piecesWithQ2 D Q2 p2 q1 delta).outer2 = D.outer2 := rfl
@[simp] theorem piecesWithQ2_Q0 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    (piecesWithQ2 D Q2 p2 q1 delta).Q0 = D.Q0 := rfl
@[simp] theorem piecesWithQ2_Q1 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    (piecesWithQ2 D Q2 p2 q1 delta).Q1 = D.Q1 := rfl
@[simp] theorem piecesWithQ2_Q2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    (piecesWithQ2 D Q2 p2 q1 delta).Q2 = Q2 := rfl
theorem c4StagePack_gap {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    ∀ t, traceM P φm t + (c4StagePack i4 fixed).q ≤ p₀ t ∧
      p₀ t + (c4StagePack i4 fixed).q' ≤ traceP P φp t :=
  (c4StagePack i4 fixed).gap
theorem c4StagePack_pos {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    0 < (c4StagePack i4 fixed).q ∧ 0 < (c4StagePack i4 fixed).q' ∧
      0 < (c4StagePack i4 fixed).r_com ∧ 0 < (c4StagePack i4 fixed).d_com ∧
      0 < (c4StagePack i4 fixed).C_com ∧ 0 < (c4StagePack i4 fixed).κ_com ∧
      0 < (c4StagePack i4 fixed).cutoffK :=
  (c4StagePack i4 fixed).pos
end Rev128SecondOrderBarrier
