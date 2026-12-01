import SingularPerturbation.SecondOrder.Rev128SecQ1BarFixedJets

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
private theorem Z2xi_eq
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ ξ t q : ℝ)
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q =
      familyXi (layerDomain side) (D.Q2 side) ξ t q +
        σ * familyXi (layerDomain side) (D.q0 side) ξ t q := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have h2 := (L.family_class_Q2 side).has_xi ξ t q hξ hq
  have hq0 := (L.stageLaws.q0_family_class side).has_xi ξ t q hξ hq
  exact (h2.add (hq0.const_mul σ)).derivWithin (layerDomain_uniqueDiff side hξ)
private theorem q1_base3_mem_boxT
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q ∈ boxT P E side t := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have ht := L.stageLaws.tube_inside t q hq
  have hu0 : outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (by
      change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q ∈ Ioo P.stateLo P.stateHi
      exact Q0cand_amp_mem i ht.1 ht.2 hξ)
  have hX0 := x0_mem_sideInterval (side := side) (i4.toInputs.h.geometry.interface_inside t)
  have hE : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, i4.toInputs.hE.le⟩
  exact ⟨⟨hu0, hX0⟩, hE⟩
noncomputable def q1OuterB3 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  let phi3 := derivWithin (fun x => sideDx2 P side (outer φm φp side) t x)
    (sideInterval P side t) (P.x0 t)
  let v1xx := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * v1xx + (1 / 6 : ℝ) * ξ ^ 3 * phi3
noncomputable def q1OuterD2 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  let phi3 := derivWithin (fun x => sideDx2 P side (outer φm φp side) t x)
    (sideInterval P side t) (P.x0 t)
  let v1xx := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  vx + ξ * v1xx + (1 / 2 : ℝ) * ξ ^ 2 * phi3
noncomputable def q1DiffApprox (D : Pieces) (side : Side) (σ ξ t q s : ℝ) : ℝ :=
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  let m := D.mu side (P.x0 t) t
  let Z2 := D.Q2 side ξ t q + σ * D.q0 side ξ t q
  let Z2xi := familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q
  let Z2xixi := familyXiXi (layerDomain side) (D.Q2 side) ξ t q +
    σ * familyXiXi (layerDomain side) (D.q0 side) ξ t q
  let bL := base3 P φm φp D side ξ t q
  let bO : (ℝ × ℝ) × ℝ := ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
  let hL := scL.B
  let hO := scO.B
  let kL := scL.M + σ * m + Z2
  let kO := scO.M + σ * m
  let B3 := q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let D0 := scL.h
  let D1 := scL.z + ξ * scL.j
  let D2 := q1OuterD2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let Vxx := familyXiXi (layerDomain side) (D.Q0 side) ξ t q +
    s * familyXiXi (layerDomain side) (D.Q1 side) ξ t q + s ^ 2 * Z2xixi
  let Vx := scL.Phi + s * scL.Q1xi + s ^ 2 * Z2xi
  let AL := pathTaylor (boxT P E side t) (asl P side t) bL ξ hL kL B3 s
  let A2L := pathSecond (boxT P E side t) (asl P side t) bL ξ hL kL
  let A2O := pathSecond (boxT P E side t) (asl P side t) bO ξ hO kO
  let F2L := q1F2 (P := P) (E := E) side t bL ξ hL kL
  let F2O := q1F2 (P := P) (E := E) side t bO ξ hO kO
  let A_diff2 := (scL.A0 - scO.A0) + s * (scL.A1 - scO.A1) + s ^ 2 * (A2L - A2O)
  let f_diff2 := (scL.f0 - scO.f0) + s * (scL.f1 - scO.f1) + s ^ 2 * (F2L - F2O)
  Vxx - AL * Vx - A_diff2 * (s * D0 + s ^ 2 * D1 + s ^ 3 * D2) +
    s * deriv P.x0 t * Vx -
    s ^ 2 * (scL.Q0t + s * familyT (D.Q1 side) ξ t q +
      deriv p₀ t * (scL.Q0p + s * familyP (D.Q1 side) ξ t q)) -
    s * f_diff2
noncomputable def q1PolyRem4 (D : Pieces) (side : Side) (σ ξ t q : ℝ) : ℝ :=
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  let m := D.mu side (P.x0 t) t
  let Z2 := D.Q2 side ξ t q + σ * D.q0 side ξ t q
  let Z2xi := familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q
  let bL := base3 P φm φp D side ξ t q
  let bO : (ℝ × ℝ) × ℝ := ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
  let B3 := q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let D1 := scL.z + ξ * scL.j
  let D2 := q1OuterD2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let A2L := pathSecond (boxT P E side t) (asl P side t) bL ξ scL.B (scL.M + σ * m + Z2)
  let A2O := pathSecond (boxT P E side t) (asl P side t) bO ξ scO.B (scO.M + σ * m)
  let A3L := q1A3 (P := P) (E := E) side t bL ξ scL.B (scL.M + σ * m + Z2) B3
  0 - (A2L * Z2xi + A3L * scL.Q1xi + (scL.A1 - scO.A1) * D2 + (A2L - A2O) * D1)
noncomputable def q1PolyRem5 (D : Pieces) (side : Side) (σ ξ t q : ℝ) : ℝ :=
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  let m := D.mu side (P.x0 t) t
  let Z2 := D.Q2 side ξ t q + σ * D.q0 side ξ t q
  let Z2xi := familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q
  let bL := base3 P φm φp D side ξ t q
  let bO : (ℝ × ℝ) × ℝ := ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
  let B3 := q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let D2 := q1OuterD2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
  let A2L := pathSecond (boxT P E side t) (asl P side t) bL ξ scL.B (scL.M + σ * m + Z2)
  let A2O := pathSecond (boxT P E side t) (asl P side t) bO ξ scO.B (scO.M + σ * m)
  let A3L := q1A3 (P := P) (E := E) side t bL ξ scL.B (scL.M + σ * m + Z2) B3
  0 - (A3L * Z2xi + (A2L - A2O) * D2)
theorem q1_s0_s1_cancel
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
    let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
    (familyXiXi (layerDomain side) (D.Q0 side) ξ t q - scL.A0 * scL.Phi = 0) ∧
    (familyXiXi (layerDomain side) (D.Q1 side) ξ t q - scL.A0 * scL.Q1xi - scL.A1 * scL.Phi -
      (scL.A0 - scO.A0) * scL.h + deriv P.x0 t * scL.Phi - (scL.f0 - scO.f0) = 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have ht := L.stageLaws.tube_inside t q hq
  have hQ0 : D.Q0 side = Q0cand P φm φp side := rfl
  have hX0 := x0_mem_sideInterval (side := side) (i4.toInputs.h.geometry.interface_inside t)
  have hu0' : outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ
  have hu0 : outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self hu0'
  have hs0 : familyXiXi (layerDomain side) (D.Q0 side) ξ t q - scL.A0 * scL.Phi = 0 := by
    simpa [scL, q2Scalars, base3, asl] using s0_cancellation (D := D) i (by rw [hQ0]) hξ ht
  refine ⟨hs0, ?_⟩
  have h1 := s1_bridge (D := D) (q := (c4StagePack i4 fixed).q) (q' := (c4StagePack i4 fixed).q')
    (r := (c4StagePack i4 fixed).r_com) (ξ := ξ) (t := t) (p := q) i
    (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap L.stageLaws.tube_inside (fun _ => rfl) rfl hξ
    (lt_min hq (lt_of_lt_of_le hq (c4StagePack i4 fixed).radius_le))
  have hred : scO.A0 * scL.h + scO.f0 = 0 := by
    simpa [scO, q1OuterScalars, scL, q2Scalars, asl, fsl] using outer_reduced_value i (side := side) (t := t)
  have hAu := dirc_u_eq (P := P) i hu0 hX0
  have hAx := dirc_x_eq (P := P) i hu0 hX0
  have hAe := dirc_e_eq (P := P) i hu0 hX0
  have h1' : familyXiXi (layerDomain side) (D.Q1 side) ξ t q - scL.A0 * scL.Q1xi -
      scL.Au0 * scL.Phi * D.Q1 side ξ t q =
      (scL.Au0 * (ξ * scL.h + scL.w) + ξ * scL.Ax0 + scL.Ae0 - deriv P.x0 t) * scL.Phi +
        scL.A0 * scL.h + scL.f0 := by
    dsimp only [layerLinearOp, scL, q2Scalars, asl, fsl, base3] at h1 ⊢
    rw [hAu, hAx, hAe]
    exact h1
  have hA1 : scL.A1 = scL.Au0 * (ξ * scL.h + scL.w + D.Q1 side ξ t q) + ξ * scL.Ax0 + scL.Ae0 := by
    simp only [scL, Q2Scalars.A1, Q2Scalars.B, Q2Scalars.L, q2Scalars]
  rw [hA1]
  linarith [h1', hred]
theorem q1_s2_cancel
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
    let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
    let m := D.mu side (P.x0 t) t
    let Z2 := D.Q2 side ξ t q + σ * D.q0 side ξ t q
    let Z2xi := familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q
    let Z2xixi := familyXiXi (layerDomain side) (D.Q2 side) ξ t q +
      σ * familyXiXi (layerDomain side) (D.q0 side) ξ t q
    let bL := base3 P φm φp D side ξ t q
    let A2L := pathSecond (boxT P E side t) (asl P side t) bL ξ scL.B (scL.M + σ * m + Z2)
    Z2xixi - scL.A0 * Z2xi - scL.A1 * scL.Q1xi - A2L * scL.Phi -
      (scL.A0 - scO.A0) * (scL.z + ξ * scL.j) - (scL.A1 - scO.A1) * scL.h +
      deriv P.x0 t * scL.Q1xi - (scL.Q0t + deriv p₀ t * scL.Q0p) - (scL.f1 - scO.f1) = 0 := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t q
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  let m := D.mu side (P.x0 t) t
  let Z2 := D.Q2 side ξ t q + σ * D.q0 side ξ t q
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hZ2xi := Z2xi_eq i4 fixed remaining side σ ξ t q hξ hq
  have hbL : base3 P φm φp D side ξ t q ∈ boxT P E side t := q1_base3_mem_boxT i4 fixed remaining side hξ hq
  have hshift : pathSecond (boxT P E side t) (asl P side t) (base3 P φm φp D side ξ t q)
      ξ scL.B (scL.M + σ * m + Z2) =
      scL.A2 + scL.Au0 * (σ * (m + D.q0 side ξ t q) + D.Q2 side ξ t q) := by
    have hs1 : scL.M + σ * m + Z2 = scL.M + (σ * (m + D.q0 side ξ t q) + D.Q2 side ξ t q) := by
      dsimp only [Z2]; ring
    rw [hs1, pathSecond_asl_shift, pathSecond_asl_eq_coefA2 i side t hbL]
    rfl
  have hq0_eq := c4StagePack_q0_second_cancel i4 fixed remaining side hξ hq
  have hQ2_eq : layerLinearOp P φm φp D side (D.Q2 side) ξ t q =
      q2Source P φm φp p₀ E D side ξ t q :=
    c4StagePack_q2cand_equation_piecesWithQ2 i4 fixed remaining
      (p2cand i4 fixed remaining) remaining.q1 remaining.delta side hξ hq
  have hX0 := x0_mem_sideInterval (side := side) (i4.toInputs.h.geometry.interface_inside t)
  have ht := L.stageLaws.tube_inside t q hq
  have hu0 : outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (by
      change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q ∈ Ioo P.stateLo P.stateHi
      exact Q0cand_amp_mem i ht.1 ht.2 hξ)
  have hAu := dirc_u_eq (P := P) i hu0 hX0
  have hQ2_lin : layerLinearOp P φm φp D side (D.Q2 side) ξ t q =
      familyXiXi (layerDomain side) (D.Q2 side) ξ t q -
        scL.A0 * familyXi (layerDomain side) (D.Q2 side) ξ t q -
        scL.Au0 * scL.Phi * D.Q2 side ξ t q := by
    dsimp only [layerLinearOp, scL, q2Scalars, asl, base3]
    rw [hAu]
  have hp0c : Continuous p₀ := (contDiff_p0 i).continuous
  have hq2S : q2Source P φm φp p₀ E D side ξ t q = scL.S := by
    have hD_indep : q2Source P φm φp p₀ E D side ξ t q =
        q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t q := rfl
    rw [hD_indep]
    exact q2Source_eq_S (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (D := instPieces i4 fixed remaining) (q := (c4StagePack i4 fixed).q)
      (q' := (c4StagePack i4 fixed).q') (r := (c4StagePack i4 fixed).r_com)
      (ξ := ξ) (t := t) (p := q) i
      (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
      (fun _ => rfl) rfl
      (L.stageLaws.Q0_family_class side) (L.stageLaws.Q1_family_class side)
      (sideDx_contDiffOn_one_outer2Frozen (side := side) (t := t) i)
      (fun x hx => q0_t_hasDerivAt i (side := side)
        (L.stageLaws.Q0_parameter_regular side) hp0c x t q hx hq)
      (fun x hx => q1_t_hasDerivAt i (side := side)
        (L.stageLaws.Q1_parameter_regular side) hp0c x t q hx hq)
      (fun x hx => q0_p_hasDerivAt (side := side)
        (L.stageLaws.Q0_parameter_regular side) x t q hx hq)
      (fun x hx => q1_p_hasDerivAt (side := side)
        (L.stageLaws.Q1_parameter_regular side) x t q hx hq)
      hp0c
      (fun τ hτ => L.stageLaws.Q0_boundary side τ q hτ)
      (fun τ hτ => L.stageLaws.Q1_boundary side τ q hτ)
      rfl (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
      (c4StagePack i4 fixed).gap L.stageLaws.tube_inside
      (c4StagePack i4 fixed).radius_le hξ hq
  have hQ2_S : familyXiXi (layerDomain side) (D.Q2 side) ξ t q -
      scL.A0 * familyXi (layerDomain side) (D.Q2 side) ξ t q -
      scL.Au0 * scL.Phi * D.Q2 side ξ t q = scL.S := by
    rw [← hQ2_lin, hQ2_eq, hq2S]
  have hC2_eq : scL.C2 = -scL.S :=
    Q2Scalars.C2_eq_neg_S scL (q2Scalars_id33_zero i D side ξ t q)
      (q2Scalars_id34_zero i D side ξ t q)
  have hO33 : scO.id33 = 0 := by
    have H := q2Scalars_id33_zero i (q1OuterPieces D σ) side ξ t q
    dsimp only [Q2Scalars.id33, q2Scalars, scO, q1OuterScalars] at H ⊢
    exact H
  have hO34 : scO.id34 = 0 := by
    have H := q2Scalars_id34_zero i (q1OuterPieces D σ) side ξ t q
    dsimp only [Q2Scalars.id34, q2Scalars, scO, q1OuterScalars] at H ⊢
    exact H
  have htauO : scO.tau = scL.tau := rfl
  have hO_id : scO.Abar * (scL.z + ξ * scL.j) + scO.A1 * scL.h + scO.f1 - scL.j + scL.tau = 0 := by
    have hcomb : scO.Abar * (scL.z + ξ * scL.j) + scO.A1 * scL.h + scO.f1 - scL.j + scL.tau =
        ξ * scO.id33 + scO.id34 := by
      rw [← htauO]
      simp only [Q2Scalars.id33, Q2Scalars.id34, Q2Scalars.A1, Q2Scalars.f1,
        Q2Scalars.B, Q2Scalars.L, scO, q1OuterScalars, scL, q2Scalars]
      ring
    rw [hcomb, hO33, hO34]
    ring
  have hC2_expand : scL.C2 = scL.j - scL.A0 * (ξ * scL.j + scL.z) - scL.A1 * (scL.h + scL.Q1xi) -
      scL.A2 * scL.Phi + scL.c * (scL.h + scL.Q1xi) - (scL.c * scL.h + scL.tau) -
      scL.Q0t - scL.rho * scL.Q0p - scL.f1 := rfl
  have hq0_clean : familyXiXi (layerDomain side) (D.q0 side) ξ t q -
      scL.A0 * familyXi (layerDomain side) (D.q0 side) ξ t q -
      scL.Au0 * scL.Phi * (m + D.q0 side ξ t q) = 0 := by
    simpa only [scL, q2Scalars, m] using hq0_eq
  have hrho : scL.rho = deriv p₀ t := rfl
  have hc : scL.c = deriv P.x0 t := rfl
  have hA0O : scO.Abar = scO.A0 := rfl
  rw [hrho, hc] at hC2_expand
  rw [hA0O] at hO_id
  dsimp only [scL, scO, D, m, Z2] at hQ2_S hC2_eq hC2_expand hO_id hq0_clean hshift ⊢
  rw [hZ2xi, hshift]
  linear_combination hQ2_S + σ * hq0_clean + hC2_eq - hC2_expand + hO_id
theorem q1_poly_identity
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) (s : ℝ) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    q1DiffApprox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q s =
      s ^ 3 * q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q +
        s ^ 4 * q1PolyRem4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q +
        s ^ 5 * q1PolyRem5 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  obtain ⟨hs0, hs1⟩ := q1_s0_s1_cancel i4 fixed remaining side hξ hq
  have hs2 := q1_s2_cancel i4 fixed remaining side σ hξ hq
  have hZ2xi := Z2xi_eq i4 fixed remaining side σ ξ t q hξ hq
  have hA1_eq : pathJet1 (boxT P E side t)
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).B ξ (asl P side t)
      (base3 P φm φp D side ξ t q) =
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A1 := by
    simp only [pathJet1, pathDiff, jetAlong, dirc, Q2Scalars.A1, q2Scalars, Pi.add_apply, Pi.mul_apply]
    ring
  have hf1_eq : pathJet1 (boxT P E side t)
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).B ξ (fsl P side t)
      (base3 P φm φp D side ξ t q) =
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).f1 := by
    simp only [pathJet1, pathDiff, jetAlong, dirc, fdirc, Q2Scalars.f1, q2Scalars, Pi.add_apply, Pi.mul_apply]
    ring
  have hA0_eq : asl P side t (base3 P φm φp D side ξ t q) =
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A0 := rfl
  have hf0_eq : fsl P side t (base3 P φm φp D side ξ t q) =
      (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).f0 := rfl
  have hA0O_eq : asl P side t ((outer φm φp side (P.x0 t) t, P.x0 t), 0) =
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A0 := rfl
  have hf0O_eq : fsl P side t ((outer φm φp side (P.x0 t) t, P.x0 t), 0) =
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).f0 := rfl
  have hA1O_eq : pathJet1 (boxT P E side t)
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).B ξ
      (asl P side t) ((outer φm φp side (P.x0 t) t, P.x0 t), 0) =
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A1 := by
    simp only [pathJet1, pathDiff, jetAlong, dirc, Q2Scalars.A1, q1OuterScalars, Pi.add_apply, Pi.mul_apply]
    ring
  have hf1O_eq : pathJet1 (boxT P E side t)
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).B ξ
      (fsl P side t) ((outer φm φp side (P.x0 t) t, P.x0 t), 0) =
      (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).f1 := by
    simp only [pathJet1, pathDiff, jetAlong, dirc, fdirc, Q2Scalars.f1, q1OuterScalars, Pi.add_apply, Pi.mul_apply]
    ring
  dsimp only [q1DiffApprox, q1W3, q1PolyRem4, q1PolyRem5, pathTaylor, q1A3, q1F2,
    q1OuterB3, q1OuterD2, pathA3, pathF2] at hs0 hs1 hs2 ⊢
  rw [hZ2xi] at hs2
  rw [hZ2xi, hA1_eq, hA0_eq]
  linear_combination hs0 + s * hs1 + s ^ 2 * hs2
private theorem continuousOn_q_base
    (side : Side) (ξ t r : ℝ) (hξ : ξ ∈ layerDomain side)
    {F : Family} (hF : FamilyClass (layerDomain side) p₀ r F) :
    ContinuousOn (fun q => F ξ t q) {q : ℝ | |q - p₀ t| < r} :=
  hF.joint_c1.continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun _ hq => ⟨hξ, hq⟩)
private theorem continuousOn_q_xi
    (side : Side) (ξ t r : ℝ) (hξ : ξ ∈ layerDomain side)
    {F : Family} (hF : FamilyClass (layerDomain side) p₀ r F) :
    ContinuousOn (fun q => familyXi (layerDomain side) F ξ t q) {q : ℝ | |q - p₀ t| < r} :=
  hF.xi_c1.continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun _ hq => ⟨hξ, hq⟩)
private theorem continuousOn_q_T
    (hp0 : Continuous p₀) (side : Side) (ξ t r : ℝ) (hξ : ξ ∈ layerDomain side)
    {F : Family} (hF : FamilyClass (layerDomain side) p₀ r F) :
    ContinuousOn (fun q => familyT F ξ t q) {q : ℝ | |q - p₀ t| < r} :=
  (contDiffOn_familyT (hn := le_rfl) hp0 hF.joint_c1 (uniqueDiffOn_parDom_left hp0 side r)).continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun _ hq => ⟨hξ, hq⟩)
private theorem continuousOn_q_P
    (hp0 : Continuous p₀) (side : Side) (ξ t r : ℝ) (hξ : ξ ∈ layerDomain side)
    {F : Family} (hF : FamilyClass (layerDomain side) p₀ r F) :
    ContinuousOn (fun q => familyP F ξ t q) {q : ℝ | |q - p₀ t| < r} :=
  (contDiffOn_familyP (hn := le_rfl) hF.joint_c1 (uniqueDiffOn_parDom_left hp0 side r)).continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun _ hq => ⟨hξ, hq⟩)
private theorem continuousOn_q_base3
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    ContinuousOn (fun q => base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q)
      {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hQ0 := continuousOn_q_base side ξ t
    (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q0_family_class side)
  exact ((continuousOn_const.add hQ0).prodMk continuousOn_const).prodMk continuousOn_const
private theorem continuousOn_q_dirc1
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side)
    {G : ((ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (boxT P E side t))
    (v : (ℝ × ℝ) × ℝ) :
    ContinuousOn (fun q => jetAlong (boxT P E side t) v 1 G
        (base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q))
      {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  have hJ : ContDiffOn ℝ (0 : ℕ) (jetAlong (boxT P E side t) v 1 G) (boxT P E side t) :=
    contDiffOn_jetAlong (k := 0) (boxT_uniqueDiff i4.toSimple side t) (by simpa using hG)
  exact hJ.continuousOn.comp (continuousOn_q_base3 i4 fixed remaining side hξ)
    (fun _ hq => q1_base3_mem_boxT i4 fixed remaining side hξ hq)
private theorem continuousOn_q_pathDiff
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side)
    {G : ((ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (boxT P E side t))
    {B : ℝ → ℝ} (hB : ContinuousOn B {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}) :
    ContinuousOn (fun q => pathDiff (boxT P E side t) (B q) ξ G
        (base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q))
      {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  have h1 := continuousOn_q_dirc1 i4 fixed remaining side hξ hG ((1, 0), 0)
  have h2 := continuousOn_q_dirc1 i4 fixed remaining side hξ hG ((0, 1), 0)
  have h3 := continuousOn_q_dirc1 i4 fixed remaining side hξ hG ((0, 0), 1)
  simp only [pathDiff, Pi.add_apply, Pi.mul_apply]
  fun_prop
private theorem continuousOn_q_pathSecond
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side)
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) F (boxT P E side t))
    {B M : ℝ → ℝ}
    (hB : ContinuousOn B {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com})
    (hM : ContinuousOn M {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}) :
    ContinuousOn (fun q => pathSecond (boxT P E side t) F
        (base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q) ξ (B q) (M q))
      {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  let K := boxT P E side t
  have hK := boxT_uniqueDiff i4.toSimple side t
  have hU1 := continuousOn_q_dirc1 i4 fixed remaining side hξ (hF.of_le (by norm_num)) ((1, 0), 0)
  have hX1 := continuousOn_q_dirc1 i4 fixed remaining side hξ (hF.of_le (by norm_num)) ((0, 1), 0)
  have hU2 := continuousOn_q_pathDiff i4 fixed remaining side hξ
    (contDiffOn_jetAlong (n := 1) (k := 1) hK hF) hB (G := jetAlong K ((1, 0), 0) 1 F)
  have hX2 := continuousOn_q_pathDiff i4 fixed remaining side hξ
    (contDiffOn_jetAlong (n := 1) (k := 1) hK hF) hB (G := jetAlong K ((0, 1), 0) 1 F)
  have hE2 := continuousOn_q_pathDiff i4 fixed remaining side hξ
    (contDiffOn_jetAlong (n := 1) (k := 1) hK hF) hB (G := jetAlong K ((0, 0), 1) 1 F)
  simp only [pathSecond, pathJet2, Pi.add_apply, Pi.mul_apply]
  fun_prop
private theorem continuousOn_q_pathThird_asl
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side)
    {B M : ℝ → ℝ} (N : ℝ)
    (hB : ContinuousOn B {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com})
    (hM : ContinuousOn M {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}) :
    ContinuousOn (fun q => pathThird (boxT P E side t) (asl P side t)
        (base3 P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side ξ t q) ξ (B q) (M q) N)
      {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
  let K := boxT P E side t
  have i := i4.toSimple
  have hK := boxT_uniqueDiff i side t
  have hA4 := asl_contDiffOn i side t
  have hA3 : ContDiffOn ℝ ((1 + 2 : ℕ) : ℕ∞ω) (asl P side t) K := hA4.of_le (by norm_num)
  have hA2 : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) (asl P side t) K := hA4.of_le (by norm_num)
  let U := jetAlong K ((1, 0), 0) 1 (asl P side t)
  let X := jetAlong K ((0, 1), 0) 1 (asl P side t)
  let E_ := jetAlong K ((0, 0), 1) 1 (asl P side t)
  have hU_c : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) U K := contDiffOn_jetAlong (n := 1) (k := 2) hK hA3
  have hX_c : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) X K := contDiffOn_jetAlong (n := 1) (k := 2) hK hA3
  have hE_c : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) E_ K := contDiffOn_jetAlong (n := 1) (k := 2) hK hA3
  have hU1 := continuousOn_q_dirc1 i4 fixed remaining side hξ (hA4.of_le (by norm_num)) ((1, 0), 0)
  have hX1 := continuousOn_q_dirc1 i4 fixed remaining side hξ (hA4.of_le (by norm_num)) ((0, 1), 0)
  have hdU := continuousOn_q_pathDiff i4 fixed remaining side hξ (hU_c.of_le (by norm_num)) hB
  have hdX := continuousOn_q_pathDiff i4 fixed remaining side hξ (hX_c.of_le (by norm_num)) hB
  have hj2 (G : ((ℝ × ℝ) × ℝ) → ℝ) (hG : ContDiffOn ℝ 1 G K) (w : (ℝ × ℝ) × ℝ) :=
    continuousOn_q_dirc1 i4 fixed remaining side hξ hG w
  have hUU := hj2 U (hU_c.of_le (by norm_num)) ((1, 0), 0)
  have hXU := hj2 U (hU_c.of_le (by norm_num)) ((0, 1), 0)
  have hUX := hj2 X (hX_c.of_le (by norm_num)) ((1, 0), 0)
  have hXX := hj2 X (hX_c.of_le (by norm_num)) ((0, 1), 0)
  have hUE := hj2 E_ (hE_c.of_le (by norm_num)) ((1, 0), 0)
  have hXE := hj2 E_ (hE_c.of_le (by norm_num)) ((0, 1), 0)
  have hpd2 (G : ((ℝ × ℝ) × ℝ) → ℝ) (hG : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) G K) (w : (ℝ × ℝ) × ℝ) :=
    continuousOn_q_pathDiff i4 fixed remaining side hξ
      (contDiffOn_jetAlong (n := 1) (k := 1) hK hG) hB (G := jetAlong K w 1 G)
  have hpUU := hpd2 U hU_c ((1, 0), 0); have hpXU := hpd2 U hU_c ((0, 1), 0); have hpEU := hpd2 U hU_c ((0, 0), 1)
  have hpUX := hpd2 X hX_c ((1, 0), 0); have hpXX := hpd2 X hX_c ((0, 1), 0); have hpEX := hpd2 X hX_c ((0, 0), 1)
  have hpUE := hpd2 E_ hE_c ((1, 0), 0); have hpXE := hpd2 E_ hE_c ((0, 1), 0); have hpEE := hpd2 E_ hE_c ((0, 0), 1)
  simp only [pathThird, pathJet3, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply]
  fun_prop
private theorem continuousOn_q_W3_and_rems
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let S := {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}
    ContinuousOn (fun q => q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q) S ∧
    ContinuousOn (fun q => q1PolyRem4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q) S ∧
    ContinuousOn (fun q => q1PolyRem5 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t q) S := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let S := {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}
  have i := i4.toSimple
  have hp0 : Continuous p₀ := (contDiff_p0 i).continuous
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hQ0 := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q0_family_class side)
  have hQ1 := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
  have hQ2 := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)
  have hq0 := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)
  have hPhi := continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q0_family_class side)
  have hQ1xi := continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
  have hQ2xi := continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)
  have hq0xi := continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)
  have hQ1t := continuousOn_q_T hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
  have hQ1p := continuousOn_q_P hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
  have hZ2xi : ContinuousOn (fun q =>
      familyXi (layerDomain side) (fun y τ r => D.Q2 side y τ r + σ * D.q0 side y τ r) ξ t q) S :=
    ContinuousOn.congr (by fun_prop) (fun q hq => Z2xi_eq i4 fixed remaining side σ ξ t q hξ hq)
  have hB : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).B) S := by
    simp only [Q2Scalars.B, Q2Scalars.L, q2Scalars, D]; fun_prop
  have hkL : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).M +
      σ * D.mu side (P.x0 t) t + (D.Q2 side ξ t q + σ * D.q0 side ξ t q)) S := by
    simp only [Q2Scalars.M, q2Scalars, D]; fun_prop
  have hA4 := asl_contDiffOn i side t
  have hF3 := fsl_contDiffOn i side t
  have hb3 := continuousOn_q_base3 i4 fixed remaining side (t := t) hξ
  have hA0L : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A0) S :=
    (hA4.continuousOn).comp hb3 (fun _ hq => q1_base3_mem_boxT i4 fixed remaining side hξ hq)
  have hjA (v : (ℝ × ℝ) × ℝ) : ContinuousOn (fun q =>
      dirc P E side t (asl P side t) v (base3 P φm φp D side ξ t q)) S := by
    dsimp only [dirc]
    exact continuousOn_q_dirc1 i4 fixed remaining side hξ (hA4.of_le (by norm_num)) v
  have hjF (v : (ℝ × ℝ) × ℝ) : ContinuousOn (fun q =>
      dirc P E side t (fsl P side t) v (base3 P φm φp D side ξ t q)) S := by
    dsimp only [dirc]
    exact continuousOn_q_dirc1 i4 fixed remaining side hξ (hF3.of_le (by norm_num)) v
  have hA1L : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A1) S := by
    simp only [Q2Scalars.A1, Q2Scalars.B, Q2Scalars.L, q2Scalars, D, dirc]
    have h1 := hjA ((1, 0), 0); have h2 := hjA ((0, 1), 0); have h3 := hjA ((0, 0), 1)
    dsimp only [D, dirc] at h1 h2 h3 hQ1
    fun_prop
  have hf1L : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).f1) S := by
    simp only [Q2Scalars.f1, Q2Scalars.B, Q2Scalars.L, q2Scalars, D, fdirc, dirc]
    have h1 := hjF ((1, 0), 0); have h2 := hjF ((0, 1), 0); have h3 := hjF ((0, 0), 1)
    dsimp only [D, dirc] at h1 h2 h3 hQ1
    fun_prop
  have hA2L := continuousOn_q_pathSecond i4 fixed remaining side hξ (hA4.of_le (by norm_num)) hB hkL
  have hA3L := continuousOn_q_pathThird_asl i4 fixed remaining side hξ
    (q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t) hB hkL
  have hF2L := continuousOn_q_pathSecond i4 fixed remaining side hξ (hF3.of_le (by norm_num)) hB hkL
  dsimp only [q1OuterB3, D] at hA3L
  dsimp only [D] at hZ2xi hB hkL hPhi hQ1xi hQ1t hQ1p hA0L hA1L hA2L hf1L hF2L
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [q1W3, q1A3, q1F2, pathA3, pathF2, D]
    fun_prop
  · dsimp only [q1PolyRem4, q1A3, q1OuterD2, q1OuterB3, pathA3, D]
    exact continuousOn_const.sub (by fun_prop)
  · dsimp only [q1PolyRem5, q1A3, q1OuterD2, q1OuterB3, pathA3, D]
    exact continuousOn_const.sub (by fun_prop)
theorem c4StagePack_q1_source_limit_raw
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    Tendsto (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t p -
        deriv (p1 P φm φp Qm Qp E) t * familyP (D.Q0 side) ξ t p)) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
  have i := i4.toSimple
  have hp0 : Continuous p₀ := (contDiff_p0 i).continuous
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous l := by unfold l Rev127ReviewPlanSecondOrder.level; fun_prop
    simpa [l, Rev127ReviewPlanSecondOrder.level] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hU : IsOpen {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} :=
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have hl_nh : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝[{q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com}] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl
      (hl.eventually (hU.mem_nhds hp))
  obtain ⟨hW3c, hR4c, hR5c⟩ := continuousOn_q_W3_and_rems i4 fixed remaining side σ hξ
  have hQ0pc := continuousOn_q_P hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q0_family_class side)
  have hQ1pc := continuousOn_q_P hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
  have hQ2pc := continuousOn_q_P hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)
  have hq0pc := continuousOn_q_P hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)
  have hQ2tc := continuousOn_q_T hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)
  have hq0tc := continuousOn_q_T hp0 side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)
  have hW3 : Tendsto (fun s => q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t (l s))
      (𝓝[>] 0) (𝓝 (q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t p)) :=
    (hW3c.continuousWithinAt hp).tendsto.comp hl_nh
  have hR4 : Tendsto (fun s => s * q1PolyRem4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t (l s))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul ((hR4c.continuousWithinAt hp).tendsto.comp hl_nh)
  have hR5 : Tendsto (fun s => s ^ 2 * q1PolyRem5 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t (l s))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.pow 2).mul ((hR5c.continuousWithinAt hp).tendsto.comp hl_nh)

  have hQ0p : Tendsto (fun s => familyP (D.Q0 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyP (D.Q0 side) ξ t p)) :=
    (hQ0pc.continuousWithinAt hp).tendsto.comp hl_nh
  have hQ1p : Tendsto (fun s => familyP (D.Q1 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyP (D.Q1 side) ξ t p)) :=
    (hQ1pc.continuousWithinAt hp).tendsto.comp hl_nh
  have hQ2p : Tendsto (fun s => familyP (D.Q2 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyP (D.Q2 side) ξ t p)) :=
    (hQ2pc.continuousWithinAt hp).tendsto.comp hl_nh
  have hq0p : Tendsto (fun s => familyP (D.q0 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyP (D.q0 side) ξ t p)) :=
    (hq0pc.continuousWithinAt hp).tendsto.comp hl_nh
  have hQ2t : Tendsto (fun s => familyT (D.Q2 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyT (D.Q2 side) ξ t p)) :=
    (hQ2tc.continuousWithinAt hp).tendsto.comp hl_nh
  have hq0t : Tendsto (fun s => familyT (D.q0 side) ξ t (l s)) (𝓝[>] 0) (𝓝 (familyT (D.q0 side) ξ t p)) :=
    (hq0tc.continuousWithinAt hp).tendsto.comp hl_nh
  have hPhi : Tendsto (fun s => familyXi (layerDomain side) (D.Q0 side) ξ t (l s)) (𝓝[>] 0)
      (𝓝 (familyXi (layerDomain side) (D.Q0 side) ξ t p)) :=
    ((continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q0_family_class side)).continuousWithinAt hp).tendsto.comp hl_nh
  have hQ1xi : Tendsto (fun s => familyXi (layerDomain side) (D.Q1 side) ξ t (l s)) (𝓝[>] 0)
      (𝓝 (familyXi (layerDomain side) (D.Q1 side) ξ t p)) :=
    ((continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)).continuousWithinAt hp).tendsto.comp hl_nh
  have hZ2xi : Tendsto (fun s => familyXi (layerDomain side) (D.Q2 side) ξ t (l s) +
      σ * familyXi (layerDomain side) (D.q0 side) ξ t (l s)) (𝓝[>] 0)
      (𝓝 (familyXi (layerDomain side) (D.Q2 side) ξ t p + σ * familyXi (layerDomain side) (D.q0 side) ξ t p)) :=
    (((continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)).continuousWithinAt hp).tendsto.comp hl_nh).add
      (tendsto_const_nhds.mul
        (((continuousOn_q_xi side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)).continuousWithinAt hp).tendsto.comp hl_nh))

  have hp1p2 : Tendsto (fun s => -(deriv (p1 P φm φp Qm Qp E) t + s * deriv (p2cand i4 fixed remaining) t) *
      (familyP (D.Q0 side) ξ t (l s) + s * familyP (D.Q1 side) ξ t (l s) +
        s ^ 2 * (familyP (D.Q2 side) ξ t (l s) + σ * familyP (D.q0 side) ξ t (l s))))
      (𝓝[>] 0) (𝓝 (-deriv (p1 P φm φp Qm Qp E) t * familyP (D.Q0 side) ξ t p)) := by
    have t1 : Tendsto (fun s => -(deriv (p1 P φm φp Qm Qp E) t + s * deriv (p2cand i4 fixed remaining) t))
        (𝓝[>] 0) (𝓝 (-deriv (p1 P φm φp Qm Qp E) t)) := by
      simpa using (tendsto_const_nhds.add (hid.mul_const (deriv (p2cand i4 fixed remaining) t))).neg
    have t2 : Tendsto (fun s => familyP (D.Q0 side) ξ t (l s) + s * familyP (D.Q1 side) ξ t (l s) +
        s ^ 2 * (familyP (D.Q2 side) ξ t (l s) + σ * familyP (D.q0 side) ξ t (l s)))
        (𝓝[>] 0) (𝓝 (familyP (D.Q0 side) ξ t p)) := by
      simpa using (hQ0p.add (hid.mul hQ1p)).add ((hid.pow 2).mul (hQ2p.add ((tendsto_const_nhds (x := σ)).mul hq0p)))
    simpa using t1.mul t2

  have hZ2tp : Tendsto (fun s => -s * ((familyT (D.Q2 side) ξ t (l s) + σ * familyT (D.q0 side) ξ t (l s)) +
      deriv p₀ t * (familyP (D.Q2 side) ξ t (l s) + σ * familyP (D.q0 side) ξ t (l s))))
      (𝓝[>] 0) (𝓝 0) := by
    have ht' := (hQ2t.add ((tendsto_const_nhds (x := σ)).mul hq0t)).add
      ((tendsto_const_nhds (x := deriv p₀ t)).mul (hQ2p.add ((tendsto_const_nhds (x := σ)).mul hq0p)))
    simpa using hid.neg.mul ht'

  have hA3_ev := c4StagePack_q1FixedBase_A_peano3 i4 fixed remaining side σ hξ hp
  obtain ⟨hA2L_ev, hf2L_ev⟩ := c4StagePack_q1FixedBase_Af_peano2 i4 fixed remaining side σ hξ hp
  obtain ⟨hA2O_ev, hf2O_ev⟩ := c4StagePack_outerBarrierBase_Af_peano2 i4 fixed remaining hm side σ (t := t) (p := p) hξ
  have hVxiO_ev := c4StagePack_outerBarrierBase_xi_taylor3 i4 fixed remaining side σ (t := t) (p := p) hξ
  have heA_term : Tendsto (fun s => -((sideA P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s))
      (P.x0 t + s * ξ) t s -
      pathTaylor (boxT P E side t) (asl P side t)
        ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t (l s), P.x0 t), 0) ξ
        (ξ * sideDx P side (outer φm φp side) t (P.x0 t) + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
          ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) + D.outer2 side (P.x0 t) t +
          σ * D.mu side (P.x0 t) t + (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        (q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t) s) / s ^ 3) *
      (familyXi (layerDomain side) (D.Q0 side) ξ t (l s) + s * familyXi (layerDomain side) (D.Q1 side) ξ t (l s) +
        s ^ 2 * (familyXi (layerDomain side) (D.Q2 side) ξ t (l s) +
          σ * familyXi (layerDomain side) (D.q0 side) ξ t (l s)))) (𝓝[>] 0) (𝓝 0) := by
    have hVx_lim : Tendsto (fun s => familyXi (layerDomain side) (D.Q0 side) ξ t (l s) +
        s * familyXi (layerDomain side) (D.Q1 side) ξ t (l s) +
        s ^ 2 * (familyXi (layerDomain side) (D.Q2 side) ξ t (l s) +
          σ * familyXi (layerDomain side) (D.q0 side) ξ t (l s)))
        (𝓝[>] 0) (𝓝 (familyXi (layerDomain side) (D.Q0 side) ξ t p)) := by
      simpa using (hPhi.add (hid.mul hQ1xi)).add ((hid.pow 2).mul hZ2xi)
    simpa [q1OuterB3] using hA3_ev.neg.mul hVx_lim
  have hVO_div_s : Tendsto (fun s => familyXi (layerDomain side)
      (outerBarrierBase P φm φp E D side σ s) ξ t p / s)
      (𝓝[>] 0) (𝓝 (sideDx P side (outer φm φp side) t (P.x0 t))) := by
    let D0 := sideDx P side (outer φm φp side) t (P.x0 t)
    let D1 := sideDx P side (regular1 P φm φp E side) t (P.x0 t) + ξ * sideDx2 P side (outer φm φp side) t (P.x0 t)
    let D2 := q1OuterD2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
    have herr : Tendsto (fun s => s ^ 2 * ((familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p -
        (s * D0 + s ^ 2 * D1 + s ^ 3 * D2)) / s ^ 3) + (D0 + s * D1 + s ^ 2 * D2))
        (𝓝[>] 0) (𝓝 D0) := by
      have t1 : Tendsto (fun s => s ^ 2 * ((familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p -
          (s * D0 + s ^ 2 * D1 + s ^ 3 * D2)) / s ^ 3)) (𝓝[>] 0) (𝓝 0) := by
        simpa [D0, D1, D2, q1OuterD2] using (hid.pow 2).mul hVxiO_ev
      have t2 : Tendsto (fun s => D0 + s * D1 + s ^ 2 * D2) (𝓝[>] 0) (𝓝 D0) := by
        simpa using (tendsto_const_nhds.add (hid.mul_const D1)).add ((hid.pow 2).mul_const D2)
      simpa using t1.add t2
    refine herr.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
  have hAdiff2_lim : Tendsto (fun s =>
      ((q2Scalars (p₀ := p₀) P φm φp D E side ξ t (l s)).A0 -
        (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A0) +
      s * ((q2Scalars (p₀ := p₀) P φm φp D E side ξ t (l s)).A1 -
        (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A1) +
      s ^ 2 * (pathSecond (boxT P E side t) (asl P side t) (base3 P φm φp D side ξ t (l s)) ξ
          (q2Scalars (p₀ := p₀) P φm φp D E side ξ t (l s)).B
          ((q2Scalars (p₀ := p₀) P φm φp D E side ξ t (l s)).M + σ * D.mu side (P.x0 t) t +
            (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s))) -
        pathSecond (boxT P E side t) (asl P side t) ((outer φm φp side (P.x0 t) t, P.x0 t), 0) ξ
          (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).B
          ((q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).M + σ * D.mu side (P.x0 t) t)))
      (𝓝[>] 0) (𝓝 ((q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).A0 -
        (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A0)) := by
    have hA4 := asl_contDiffOn i side t
    have hb3 := continuousOn_q_base3 i4 fixed remaining side (t := t) hξ
    have hA0c : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A0)
        {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} :=
      hA4.continuousOn.comp hb3 (fun _ hq => q1_base3_mem_boxT i4 fixed remaining side hξ hq)
    have hA1c : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).A1)
        {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
      have hjA (v : (ℝ × ℝ) × ℝ) : ContinuousOn (fun q =>
          dirc P E side t (asl P side t) v (base3 P φm φp D side ξ t q))
          {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
        dsimp only [dirc]
        exact continuousOn_q_dirc1 i4 fixed remaining side hξ (hA4.of_le (by norm_num)) v
      have hQ1c := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
      simp only [Q2Scalars.A1, Q2Scalars.B, Q2Scalars.L, q2Scalars, D, dirc]
      have h1 := hjA ((1, 0), 0); have h2 := hjA ((0, 1), 0); have h3 := hjA ((0, 0), 1)
      dsimp only [D, dirc] at h1 h2 h3 hQ1c
      fun_prop
    have hBc : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).B)
        {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
      have hQ1c := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.Q1_family_class side)
      simp only [Q2Scalars.B, Q2Scalars.L, q2Scalars, D]
      fun_prop
    have hkLc : ContinuousOn (fun q => (q2Scalars (p₀ := p₀) P φm φp D E side ξ t q).M +
        σ * D.mu side (P.x0 t) t + (D.Q2 side ξ t q + σ * D.q0 side ξ t q))
        {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} := by
      have hQ2c := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.family_class_Q2 side)
      have hq0c := continuousOn_q_base side ξ t (c4StagePack i4 fixed).r_com hξ (L.stageLaws.q0_family_class side)
      simp only [Q2Scalars.M, q2Scalars, D]
      fun_prop
    have hA2c := continuousOn_q_pathSecond i4 fixed remaining side hξ (hA4.of_le (by norm_num)) hBc hkLc
    have t0 := ((hA0c.continuousWithinAt hp).tendsto.comp hl_nh).sub
      (tendsto_const_nhds (x := (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A0))
    have t1 := hid.mul (((hA1c.continuousWithinAt hp).tendsto.comp hl_nh).sub
      (tendsto_const_nhds (x := (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).A1)))
    have t2 := (hid.pow 2).mul (((hA2c.continuousWithinAt hp).tendsto.comp hl_nh).sub
      (tendsto_const_nhds (x := pathSecond (boxT P E side t) (asl P side t)
        ((outer φm φp side (P.x0 t) t, P.x0 t), 0) ξ
        (q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).B
        ((q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).M +
          σ * D.mu side (P.x0 t) t))))
    simpa using (t0.add t1).add t2
  have heA2_term := ((hA2L_ev.sub hA2O_ev).neg.mul hVO_div_s).sub (hAdiff2_lim.mul hVxiO_ev)
  simp only [sub_zero, neg_zero, zero_mul, mul_zero, sub_self] at heA2_term
  have hef2_term := (hf2L_ev.sub hf2O_ev).neg
  simp only [sub_zero, neg_zero] at hef2_term
  have htot := ((((((hW3.add hR4).add hR5).add hp1p2).add hZ2tp).add heA_term).add heA2_term).add hef2_term
  have htot_lim : (q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t p + 0 + 0 +
      (-deriv (p1 P φm φp Qm Qp E) t * familyP (D.Q0 side) ξ t p) + 0 + 0 + 0 + 0) =
      q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side σ ξ t p -
        deriv (p1 P φm φp Qm Qp E) t * familyP (D.Q0 side) ξ t p := by ring
  have htot' := htot_lim ▸ htot
  refine htot'.congr' ?_
  filter_upwards [c4StagePack_scaledOp_barrierBase_fixed_eventually i4 fixed remaining side σ hξ hp,
    c4StagePack_q1FixedBase_derivs_ev i4 fixed remaining side σ hξ hp,
    eventually_ne_zero_gt] with s hfix ⟨hls, hxi, hxixi, ht', hp'⟩ hs
  rw [hfix]
  have hpoly := q1_poly_identity i4 fixed remaining side σ hξ hls s
  have hex_L : scaledOp P side p₀ (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ) s ξ t (l s) -
      scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p =
      (familyXiXi (layerDomain side) (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) ξ t (l s) -
        familyXiXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p) -
      sideA P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s)) (P.x0 t + s * ξ) t s *
        (familyXi (layerDomain side) (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) ξ t (l s) -
          familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p) -
      (sideA P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s)) (P.x0 t + s * ξ) t s -
        sideA P side (outerBarrierBase P φm φp E D side σ s ξ t p) (P.x0 t + s * ξ) t s) *
        familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p +
      s * deriv P.x0 t *
        (familyXi (layerDomain side) (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) ξ t (l s) -
          familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p) -
      s ^ 2 * ((deriv (fun τ => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ τ (l s)) t -
          deriv (fun τ => outerBarrierBase P φm φp E D side σ s ξ τ p) t) +
        deriv p₀ t * deriv (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t q) (l s)) -
      s * (sideF P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s)) (P.x0 t + s * ξ) t s -
        sideF P side (outerBarrierBase P φm φp E D side σ s ξ t p) (P.x0 t + s * ξ) t s) := by
    have hOp : deriv (fun q => outerBarrierBase P φm φp E D side σ s ξ t q) p = 0 := by
      simp only [outerBarrierBase, deriv_const']
    simp only [scaledOp, familyXiXi, familyXi, hOp, mul_zero, add_zero]
    ring
  rw [sub_right_comm, hex_L, hxi, hxixi, ht', hp']
  have hZ := Z2xi_eq i4 fixed remaining side σ ξ t (l s) hξ hls
  have hO2 : (c4StagePiecesQ2P2 i4 fixed remaining).outer2 = outer2Frozen P φm φp E := rfl
  have hML : (2⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
      ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
      (c4StagePiecesQ2P2 i4 fixed remaining).outer2 side (P.x0 t) t +
      σ * (c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t +
      ((c4StagePiecesQ2P2 i4 fixed remaining).Q2 side ξ t (l s) +
        σ * (c4StagePiecesQ2P2 i4 fixed remaining).q0 side ξ t (l s))) =
      ((q2Scalars (p₀ := p₀) P φm φp D E side ξ t (l s)).M + σ * D.mu side (P.x0 t) t +
        (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s))) := by
    simp only [Q2Scalars.M, q2Scalars, D]
  have hMO : (2⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
      ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
      (c4StagePiecesQ2P2 i4 fixed remaining).outer2 side (P.x0 t) t +
      σ * (c4StagePiecesQ2P2 i4 fixed remaining).mu side (P.x0 t) t) =
      ((q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t).M +
        σ * D.mu side (P.x0 t) t) := by
    rw [hO2]
    simp only [Q2Scalars.M, q1OuterScalars, D]
  rw [hML, hMO]
  simp only [q1DiffApprox, q1OuterB3, q1OuterD2, pathTaylor, pathA3, pathF2, q1A3, q1F2,
    pathSecond, pathJet2, pathJet1, pathDiff, jetAlong, dirc, fdirc, Q2Scalars.A1, Q2Scalars.f1,
    Q2Scalars.B, Q2Scalars.M, Q2Scalars.L, q2Scalars, q1OuterScalars, base3,
    Pi.add_apply, Pi.mul_apply, hO2, D, l] at hpoly ⊢
  rw [hZ] at hpoly
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  field_simp [hs, hs3] at hpoly ⊢
  linear_combination -hpoly
theorem c4StagePack_q1Source_eq_explicit
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    q1Source P φm φp Qm Qp p₀ E D side σ ξ t p =
      q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D side σ ξ t p := by
  have hlim := c4StagePack_q1_source_limit_raw i4 fixed remaining hm side σ hξ hp
  have hcoeff : coeff 3 (fun s =>
      scaledOp P side p₀ (barrierBase P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t p -
      scaledOp P side p₀ (outerBarrierBase P φm φp E (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t p) =
      q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p -
        deriv (p1 P φm φp Qm Qp E) t *
          familyP ((c4StagePiecesQ2P2 i4 fixed remaining).Q0 side) ξ t p :=
    hlim.limUnder_eq
  simp only [q1Source, q1ExplicitSource, hcoeff]
theorem c4StagePack_q1_source_limit
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    Tendsto (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-σ * q1Source P φm φp Qm Qp p₀ E D side σ ξ t p)) := by
  have hlim := c4StagePack_q1_source_limit_raw i4 fixed remaining hm side σ hξ hp
  have hsrc := c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hp
  have hσ2 : σ ^ 2 = 1 := by
    rcases hσ with rfl | rfl <;> ring
  have hval : -σ * q1Source P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p =
      q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p -
      deriv (p1 P φm φp Qm Qp E) t *
        familyP ((c4StagePiecesQ2P2 i4 fixed remaining).Q0 side) ξ t p := by
    rw [hsrc]
    simp only [q1ExplicitSource]
    linear_combination (q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p -
      deriv (p1 P φm φp Qm Qp E) t *
        familyP ((c4StagePiecesQ2P2 i4 fixed remaining).Q0 side) ξ t p) * hσ2
  dsimp only
  rw [hval]
  exact hlim
theorem c4StagePack_lower_scaled_cancellation
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    Tendsto (fun s => scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiff3 := c4StagePack_q1_source_limit_raw i4 fixed remaining hm side σ hξ hp
  have hdiff2 : Tendsto (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
      scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hm1 : Tendsto (fun s => s * ((scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul hdiff3
    refine hm1.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
  have hout2 := c4StagePack_outerBarrierBase_scaledOp_div_sq i4 fixed remaining hm side σ (t := t) (p := p) hξ
  have hsum := hdiff2.add hout2
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [] with s
  ring
theorem q1ExplicitSource_pieces_indep (D : Pieces) (q1 : Side → ℝ → Family)
    (p2 : ℝ → ℝ) (delta : ℝ) (side : Side) (σ ξ t p : ℝ) :
    q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      { D with q1 := q1, p2 := p2, delta := delta } side σ ξ t p =
      q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ ξ t p := by
  simp only [q1ExplicitSource, q1W3, q2Scalars, q1OuterScalars, base3]
end Rev128SecondOrderBarrier
