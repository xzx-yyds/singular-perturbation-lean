import SingularPerturbation.SecondOrder.Rev128SecStagePackQ2P2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem c4StagePack_q0Full_first
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {x t p : ℝ}
    (hx : x ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun y => (c4StagePiecesQ2P2 i4 fixed remaining).q0 side y t p)
      (layerA P φm φp side x t p * (c4StagePiecesQ2P2 i4 fixed remaining).q0 side x t p +
        (c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t *
          (layerA P φm φp side x t p - layerAbar P φm φp side t)) (layerDomain side) x := by
  let S := c4StagePack i4 fixed
  have ht := (instLaws i4 fixed remaining).tube_inside
  have hphase := ht t p hp
  have hpT : |p - p₀ t| < (q2Tube i4 fixed remaining).rad := by rwa [q2Tube_rad]
  have hpart := q0Part_first i4.toSimple side ht hp hx (fun y hy =>
    (familyXi_Q0cand_pos i4.toSimple (q2Tube i4 fixed remaining).hq
      (q2Tube i4 fixed remaining).hq' (q2Tube i4 fixed remaining).gap ht hpT side hy).ne')
  have hhom : HasDerivWithinAt (fun z => familyP (Q0cand P φm φp side) z t p)
      (layerA P φm φp side x t p * familyP (Q0cand P φm φp side) x t p)
      (layerDomain side) x := by
    cases side with
    | minus => exact pDeriv_Q0_hasDerivWithin_minus i4.toSimple t hphase hx
    | plus => exact pDeriv_Q0_hasDerivWithin_plus i4.toSimple t hphase hx
  have H := (hhom.const_mul (-(c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t)).add hpart
  convert H using 1
  · ext y
    rfl
  · change layerA P φm φp side x t p *
        (q0Hom P φm φp E side x t p + q0Part P φm φp E side x t p) + _ = _
    dsimp [q0Hom, q0cand, c4StagePiecesQ2P2, piecesWithQ2, instPieces,
      c4StagePieces, StageScales.install]
    ring
theorem c4StagePack_q0Full_familyXi
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {x t p : ℝ}
    (hx : x ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    familyXi (layerDomain side) ((c4StagePiecesQ2P2 i4 fixed remaining).q0 side) x t p =
      layerA P φm φp side x t p * (c4StagePiecesQ2P2 i4 fixed remaining).q0 side x t p +
        (c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t *
          (layerA P φm φp side x t p - layerAbar P φm φp side t) :=
  (c4StagePack_q0Full_first i4 fixed remaining side hx hp).derivWithin
    (layerDomain_uniqueDiff side hx)
theorem c4StagePack_q0Full_interface_slope
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    familyXi (layerDomain side) ((c4StagePiecesQ2P2 i4 fixed remaining).q0 side) 0 t p =
      -sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 *
        (c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t := by
  have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  have h := c4StagePack_q0Full_familyXi i4 fixed remaining side h0 hp
  have hq0 : (c4StagePiecesQ2P2 i4 fixed remaining).q0 side 0 t p =
      -(c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t :=
    (instLaws i4 fixed remaining).q0_boundary side t p hp
  rw [hq0] at h
  have hphase := (instLaws i4 fixed remaining).tube_inside t p hp
  have hA0 : layerA P φm φp side 0 t p = sideA P side p (P.x0 t) t 0 := by
    simp only [layerA, outerT, phiA]
    rw [Q0cand_boundary i4.toSimple side t p hphase.1 hphase.2]
    congr 1
    ring
  rw [hA0] at h
  simp only [layerAbar, outerT, phiA] at h
  linear_combination h
end Rev128SecondOrderBarrier
