import SingularPerturbation.SecondOrder.Rev128SecQ2Eq

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem q2Src_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) (side : Side) (p z t : ℝ) :
    q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (piecesWithQ2 D Q2 p2 q1 delta) side p z t
      = q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side p z t := by
  simp only [q2Src, q2Source_piecesWithQ2]
theorem c4StagePack_q2cand_boundary
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side 0 t p
      = -outer2Frozen P φm φp E side (P.x0 t) t := by
  have i := SecondBarrierInputsC4.toSimple i4
  have htube := (instLaws i4 fixed remaining).tube_inside
  have hle : min (c4StagePack i4 fixed).r_com
      (min ((c4StagePack i4 fixed).q / 2) ((c4StagePack i4 fixed).q' / 2))
      = (c4StagePack i4 fixed).r_com :=
    min_eq_left (c4StagePack i4 fixed).radius_le
  have hp' : |p - p₀ t| < min (c4StagePack i4 fixed).r_com
      (min ((c4StagePack i4 fixed).q / 2) ((c4StagePack i4 fixed).q' / 2)) := by
    rw [hle]; exact hp
  have hpos := familyXi_Q0cand_pos i (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap htube hp' side (ξ := (0 : ℝ)) (zero_mem_layerDomain side)
  exact q2cand_boundary (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (instPieces i4 fixed remaining) side (ne_of_gt hpos)
theorem c4StagePack_q2cand_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side ξ (t + P.T) p
      = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side ξ t p := by
  have i := SecondBarrierInputsC4.toSimple i4
  refine q2cand_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (instPieces i4 fixed remaining) i side hξ (fun z hz => ?_) ?_
  · exact c4StagePack_q2Source_periodic i4 fixed remaining side z t p hz hp hpT
  · have h' : outer2Frozen P φm φp E side (P.x0 (t + P.T)) (t + P.T)
        = outer2Frozen P φm φp E side (P.x0 t) t :=
      inst_outer2_periodic i4 fixed remaining side t
    simp only [q2Bnd]
    rw [h']
theorem c4StagePack_q2cand_boundary_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ)
    (side : Side) {t p : ℝ} (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta) side 0 t p
      = -outer2Frozen P φm φp E side (P.x0 t) t :=
  c4StagePack_q2cand_boundary i4 fixed remaining side hp
theorem c4StagePack_q2cand_periodic_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ)
    (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta) side ξ (t + P.T) p
      = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta) side ξ t p := by
  have i := SecondBarrierInputsC4.toSimple i4
  refine q2cand_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (piecesWithQ2 (instPieces i4 fixed remaining)
      (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining)) p2 q1 delta) i side hξ (fun z hz => ?_) ?_
  · rw [q2Src_piecesWithQ2]
    exact c4StagePack_q2Source_periodic i4 fixed remaining side z t p hz hp hpT
  · have h' : outer2Frozen P φm φp E side (P.x0 (t + P.T)) (t + P.T)
        = outer2Frozen P φm φp E side (P.x0 t) t :=
      inst_outer2_periodic i4 fixed remaining side t
    simp only [q2Bnd]
    rw [h']
end Rev128SecondOrderBarrier
