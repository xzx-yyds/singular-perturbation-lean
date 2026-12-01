import SingularPerturbation.SecondOrder.Rev128SecP2LayerTraces

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def R_match2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ℝ → ℝ :=
  let D₀ := instPieces i4 fixed remaining
  let D₂ := c4StagePiecesQ2 i4 fixed remaining
  fun t =>
    (p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) .plus t -
      p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) .minus t) +
    (1 / 2 : ℝ) * (p1 P φm φp Qm Qp E t) ^ 2 *
      (p2Au i4.toSimple .plus t - p2Au i4.toSimple .minus t) +
    p1 P φm φp Qm Qp E t *
      (p2Q1Psi (p₀ := p₀) D₀ .plus t - p2Q1Psi (p₀ := p₀) D₀ .minus t) +
    (p2Q2Kappa (p₀ := p₀) D₂ .plus t - p2Q2Kappa (p₀ := p₀) D₂ .minus t)
noncomputable def p2cand
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ℝ → ℝ :=
  fun t => -R_match2 i4 fixed remaining t / levelDen P φm φp Qm Qp t
theorem R_match2_contDiff
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ContDiff ℝ 1 (R_match2 i4 fixed remaining) := by
  have hr := (p2RegularSlope_contDiff i4.toSimple .plus).sub (p2RegularSlope_contDiff i4.toSimple .minus)
  have hp1 : ContDiff ℝ 1 (p1 P φm φp Qm Qp E) := (p1_c2 i4.toSimple fixed).of_le (by norm_num)
  have ha : ContDiff ℝ 1 (fun t => p2Au i4.toSimple .plus t - p2Au i4.toSimple .minus t) :=
    ((p2Au_contDiff i4.toSimple .plus).sub (p2Au_contDiff i4.toSimple .minus)).of_le (by norm_num)
  have hψ := (p2Q1Psi_contDiff i4 fixed remaining .plus).sub (p2Q1Psi_contDiff i4 fixed remaining .minus)
  have hk := (p2Q2Kappa_contDiff i4 fixed remaining .plus).sub (p2Q2Kappa_contDiff i4 fixed remaining .minus)
  exact ((hr.add ((contDiff_const.mul (hp1.pow 2)).mul ha)).add (hp1.mul hψ)).add hk
theorem R_match2_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Function.Periodic (R_match2 i4 fixed remaining) P.T := by
  intro t
  have hp1 : p1 P φm φp Qm Qp E (t + P.T) = p1 P φm φp Qm Qp E t :=
    (physical_first_order_of_fixed i4.toInputs fixed).periodic_level t
  simp only [R_match2]
  rw [p2RegularSlope_periodic i4.toSimple .plus t, p2RegularSlope_periodic i4.toSimple .minus t,
    p2Au_periodic i4.toSimple .plus t, p2Au_periodic i4.toSimple .minus t,
    p2Q1Psi_periodic i4 fixed remaining .plus t, p2Q1Psi_periodic i4 fixed remaining .minus t,
    p2Q2Kappa_periodic i4 fixed remaining .plus t, p2Q2Kappa_periodic i4 fixed remaining .minus t, hp1]
theorem p2cand_c1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : ContDiff ℝ 1 (p2cand i4 fixed remaining) := by
  exact (R_match2_contDiff i4 fixed remaining).neg.div
    ((levelDen_c2 i4.toSimple fixed).of_le (by norm_num))
    (fun t => levelDen_ne_zero i4.toSimple fixed t)
theorem p2cand_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Function.Periodic (p2cand i4 fixed remaining) P.T := by
  intro t
  simp only [p2cand, R_match2_periodic i4 fixed remaining t, levelDen_periodic i4.toSimple fixed t]
theorem p2cand_cancellation
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) :
    levelDen P φm φp Qm Qp t * p2cand i4 fixed remaining t + R_match2 i4 fixed remaining t = 0 := by
  have h := levelDen_ne_zero i4.toSimple fixed t
  simp only [p2cand]
  field_simp
  ring
theorem p2Q0Param_hasDerivWithinAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    HasDerivWithinAt (fun y => familyP ((instPieces i4 fixed remaining).Q0 side) y t (p₀ t))
      (sideA P side (p₀ t) (P.x0 t) t 0) (layerDomain side) 0 := by
  let D := instPieces i4 fixed remaining
  let J := layerDomain side
  let Q := D.Q0 side
  let Φ := familyXi J Q 0 t (p₀ t)
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have h0 : (0 : ℝ) ∈ J := by cases side <;> simp [J, layerDomain]
  have hΦ : Φ ≠ 0 := by
    have hd : 0 < (c4StagePack i4 fixed).d_com := (c4StagePack i4 fixed).pos.2.2.2.1
    have hl := (instLaws i4 fixed remaining).Phi0_lower side t (p₀ t) hp
    exact ne_of_gt (hd.trans_le hl)
  have hxx := ((instLaws i4 fixed remaining).Q0_family_class side).has_xixi 0 t (p₀ t) h0 hp
  have hb (y : ℝ) (hy : y ∈ J) := (instLaws i4 fixed remaining).Q0_parameter_bridge side y t (p₀ t) hy hp
  have H := (hxx.div_const Φ).congr (fun y hy => hb y hy) (hb 0 h0)
  have hval : familyXiXi J Q 0 t (p₀ t) / Φ = sideA P side (p₀ t) (P.x0 t) t 0 := by
    rw [(instLaws i4 fixed remaining).Q0_ode side 0 t (p₀ t) h0 hp,
      (instLaws i4 fixed remaining).Q0_boundary side t (p₀ t) hp]
    rw [show outer φm φp side (P.x0 t) t + (p₀ t - outer φm φp side (P.x0 t) t) = p₀ t by ring]
    field_simp [hΦ]
    rfl
  rw [hval] at H
  exact H
theorem p2FixedLayer1_hasDerivWithinAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (t : ℝ) :
    HasDerivWithinAt (fun y => fixedLayer1 P φm φp Qm Qp E side y t)
      (p2Q1Slope (instPieces i4 fixed remaining) side t (p₀ t) +
        p1 P φm φp Qm Qp E t * sideA P side (p₀ t) (P.x0 t) t 0)
      (layerDomain side) 0 := by
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  have h1 := ((instLaws i4 fixed remaining).Q1_family_class side).has_xi 0 t (p₀ t) h0 hp
  have h0p := p2Q0Param_hasDerivWithinAt i4 fixed remaining side t
  have H := h1.add (h0p.const_mul (p1 P φm φp Qm Qp E t))
  have hb (y : ℝ) (hy : y ∈ layerDomain side) :=
    (instLaws i4 fixed remaining).Q1_fixed_bridge side y t hy
  exact H.congr (fun y hy => hb y hy) (hb 0 h0)
theorem p2_first_order_matching
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (t : ℝ) :
    traceS (sideA P .plus) (sideF P .plus) P.x0 (outer φm φp .plus) t +
        (p2Q1Slope (instPieces i4 fixed remaining) .plus t (p₀ t) +
          p1 P φm φp Qm Qp E t * sideA P .plus (p₀ t) (P.x0 t) t 0) =
      traceS (sideA P .minus) (sideF P .minus) P.x0 (outer φm φp .minus) t +
        (p2Q1Slope (instPieces i4 fixed remaining) .minus t (p₀ t) +
          p1 P φm φp Qm Qp E t * sideA P .minus (p₀ t) (P.x0 t) t 0) := by
  have M := physical_first_order_of_fixed i4.toInputs fixed
  have hm := (M.minus.spatial t 0 (by simp)).1
  have hp := (M.plus.spatial t 0 (by simp)).1
  have hmu := uniqueDiffOn_Iic (0 : ℝ) 0 (by simp)
  have hpu := uniqueDiffOn_Ici (0 : ℝ) 0 (by simp)
  have hm' := (p2FixedLayer1_hasDerivWithinAt i4 fixed remaining .minus t).derivWithin hmu
  have hp' := (p2FixedLayer1_hasDerivWithinAt i4 fixed remaining .plus t).derivWithin hpu
  have hmEq := hm.derivWithin hmu
  have hpEq := hp.derivWithin hpu
  have hmv := hmEq.symm.trans hm'
  have hpv := hpEq.symm.trans hp'
  have hd := M.derivatives t
  change traceS P.Am P.fm P.x0 φm t + _ = traceS P.Ap P.fp P.x0 φp t + _ at hd
  rw [hmv, hpv] at hd
  exact hd.symm
end Rev128SecondOrderBarrier
