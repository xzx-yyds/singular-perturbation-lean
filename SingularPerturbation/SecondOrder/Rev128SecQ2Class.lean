import SingularPerturbation.SecondOrder.Rev128SecQ2Mass

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def q2SourceExt (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side w.2 x w.1)
noncomputable def q2PhiExt (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q2Phi (P := P) (φm := φm) (φp := φp) side w.2 x w.1)
noncomputable def q2AccExt (D : Pieces) (side : Side) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..z.1, q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side (x, z.2)) + q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side z.2.1 z.2.2
noncomputable def q2UExt (D : Pieces) (side : Side) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z /
    q2PhiExt (P := P) (φm := φm) (φp := φp) side z
noncomputable def q2PrimExt (D : Pieces) (side : Side) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..z.1, q2UExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side (x, z.2)
noncomputable def q2candExt (D : Pieces) (side : Side) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  q2PhiExt (P := P) (φm := φm) (φp := φp) side z *
    (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side z.2.1 /
    q2PhiExt (P := P) (φm := φm) (φp := φp) side (0, z.2) + q2PrimExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side z)
noncomputable def q2Ax (side : Side) (p : ℝ) (ξ t : ℝ) : ℝ :=
  derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
      (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) *
    q2Phi (P := P) (φm := φm) (φp := φp) side p ξ t
theorem q2scale_mem (side : Side) {x τ : ℝ} (hx : x ∈ layerDomain side)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : τ * x ∈ layerDomain side := by
  cases side with
  | minus =>
      have h : 0 ≤ τ * (-x) := mul_nonneg hτ.1 (neg_nonneg.mpr hx)
      simp only [layerDomain, mem_Iic]
      nlinarith
  | plus => exact mul_nonneg hτ.1 hx
theorem q2SourceExt_eq (D : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z =
      q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q2PhiExt_eq (side : Side) {z : ℝ × (ℝ × ℝ)} (hz : z.1 ∈ layerDomain side) :
    q2PhiExt (P := P) (φm := φm) (φp := φp) side z =
      q2Phi (P := P) (φm := φm) (φp := φp) side z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q2AccExt_eq (D : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z =
      q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z.2.1 z.2.2 z.1 := by
  simp only [q2AccExt, q2Acc]
  congr 1
  exact intervalIntegral.integral_congr (fun x hx => q2SourceExt_eq D side (uIcc_zero_subset side hz hx))
theorem q2UExt_eq (D : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2UExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z =
      q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z.2.1 z.2.2 z.1 := by
  rw [q2UExt, q2U, q2AccExt_eq D side hz, q2PhiExt_eq side hz]
theorem q2PrimExt_eq (D : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2PrimExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z =
      ∫ x in (0 : ℝ)..z.1, q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        D side z.2.1 z.2.2 x := by
  exact intervalIntegral.integral_congr (fun x hx => q2UExt_eq D side (uIcc_zero_subset side hz hx))
theorem q2candExt_eq (D : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z =
      q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side z.1 z.2.1 z.2.2 := by
  simp only [q2candExt, q2cand]
  rw [q2PhiExt_eq side hz, q2PhiExt_eq side (zero_mem_layerDomain side), q2PrimExt_eq D side hz]
theorem c4StagePack_q2SourceExt_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  exact contDiffOn_hestenesExt (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _)
    (c4StagePack_q2Source_contDiffOn_one i4 fixed remaining side)
theorem c4StagePack_q2PhiExt_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (q2PhiExt (P := P) (φm := φm) (φp := φp) side)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  exact contDiffOn_hestenesExt (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _)
    ((instLaws i4 fixed remaining).Q0_family_class side).xi_c1
theorem c4StagePack_q2AccExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hS := c4StagePack_q2SourceExt_contDiffOn i4 fixed remaining side
  have hI : ContDiffAt ℝ 1 (fun y : ℝ × (ℝ × ℝ) => ∫ x in (0 : ℝ)..y.1,
      q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side (x, y.2)) z := by
    refine contDiffAt_selfIntegral_of_contDiff
      (hfun := fun x w => q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side (x, w)) (z₀ := z) (fun τ _ => ?_)
    exact hS.contDiffAt (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod univ_mem (hU.mem_nhds hz))
  have hM := (c4StagePack_q2Mass_contDiffAt i4 fixed remaining side hz).comp z contDiffAt_snd
  exact hI.add hM
theorem c4StagePack_q2UExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q2UExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side) z := by
  have hA := c4StagePack_q2AccExt_contDiffAt i4 fixed remaining side hz
  have hP : ContDiffAt ℝ 1 (q2PhiExt (P := P) (φm := φm) (φp := φp) side) z :=
    (c4StagePack_q2PhiExt_contDiffOn i4 fixed remaining side).contDiffAt
      ((isOpen_univ.prod (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _)).mem_nhds
        ⟨mem_univ _, hz⟩)
  have hne : q2PhiExt (P := P) (φm := φm) (φp := φp) side z ≠ 0 := by
    rw [q2PhiExt_eq side hzJ]
    exact (c4StagePack_q2Phi_pos i4 fixed remaining side hzJ hz).ne'
  exact hA.div hP hne
theorem c4StagePack_q2PrimExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q2PrimExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side) z := by
  refine contDiffAt_selfIntegral_of_contDiff
    (hfun := fun x w => q2UExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side (x, w)) (z₀ := z) (fun τ hτ => ?_)
  exact c4StagePack_q2UExt_contDiffAt i4 fixed remaining side (q2scale_mem side hzJ hτ) hz
theorem c4StagePack_q2candExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hP : ContDiffAt ℝ 1 (q2PhiExt (P := P) (φm := φm) (φp := φp) side) z :=
    (c4StagePack_q2PhiExt_contDiffOn i4 fixed remaining side).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)
  have hP0 : ContDiffAt ℝ 1 (fun y : ℝ × (ℝ × ℝ) => q2PhiExt (P := P) (φm := φm)
      (φp := φp) side (0, y.2)) z := by
    refine (c4StagePack_q2PhiExt_contDiffOn i4 fixed remaining side).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds
        (show ((0 : ℝ), z.2) ∈ (univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com from
          ⟨mem_univ _, hz⟩)) |>.comp z (by fun_prop)
  have hB : ContDiffAt ℝ 1 (fun y : ℝ × (ℝ × ℝ) => q2Bnd (P := P) (φm := φm)
      (φp := φp) (E := E) side y.2.1) z := by
    have hb : ContDiff ℝ 1 (fun y : ℝ × (ℝ × ℝ) => q2Bnd (P := P) (φm := φm)
        (φp := φp) (E := E) side y.2.1) :=
      (outer2Frozen_trace_contDiff (P := P) (side := side) i4.toSimple).neg.comp
        (contDiff_fst.comp contDiff_snd)
    exact hb.contDiffAt
  have hne : q2PhiExt (P := P) (φm := φm) (φp := φp) side (0, z.2) ≠ 0 := by
    rw [q2PhiExt_eq side (zero_mem_layerDomain side)]
    exact (c4StagePack_q2Phi_pos i4 fixed remaining side (zero_mem_layerDomain side) hz).ne'
  exact hP.mul
    ((hB.div hP0 hne).add (c4StagePack_q2PrimExt_contDiffAt i4 fixed remaining side hzJ hz))
theorem c4StagePack_q2cand_parameter_regular
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2cand (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) (instPieces i4 fixed remaining) side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  intro z hz
  exact (c4StagePack_q2candExt_contDiffAt i4 fixed remaining side hz.1 hz.2).contDiffWithinAt.congr
    (fun w hw => (q2candExt_eq (instPieces i4 fixed remaining) side hw.1).symm)
    (q2candExt_eq (instPieces i4 fixed remaining) side hz.1).symm
theorem c4StagePack_q2Acc_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Acc (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) (instPieces i4 fixed remaining) side z.2.1 z.2.2 z.1)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  intro z hz
  exact (c4StagePack_q2AccExt_contDiffAt i4 fixed remaining side hz.2).contDiffWithinAt.congr
    (fun w hw => (q2AccExt_eq (instPieces i4 fixed remaining) side hw.1).symm)
    (q2AccExt_eq (instPieces i4 fixed remaining) side hz.1).symm
theorem c4StagePack_q2Coef_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Coef (P := P) (φm := φm) (φp := φp)
      side z.2.2 z.1 z.2.1) (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have h := contDiffOn_A0f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) i4.toSimple (fun _ => rfl)
    ((instLaws i4 fixed remaining).Q0_family_class side) (instLaws i4 fixed remaining).tube_inside
  exact h.congr (fun _ _ => rfl)
theorem c4StagePack_q2Ax_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Ax (P := P) (φm := φm) (φp := φp)
      side z.2.2 z.1 z.2.1) (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hA := contDiffOn_A02f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) i4.toSimple (fun _ => rfl)
    ((instLaws i4 fixed remaining).Q0_family_class side) (instLaws i4 fixed remaining).tube_inside
  have hP : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Phi (P := P) (φm := φm) (φp := φp)
      side z.2.2 z.1 z.2.1) (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    ((instLaws i4 fixed remaining).Q0_family_class side).xi_c1
  refine (hA.mul hP).congr (fun z hz => ?_)
  have hphase := (instLaws i4 fixed remaining).tube_inside z.2.1 z.2.2 hz.2
  have hu : outer φm φp side (P.x0 z.2.1) z.2.1 + Q0cand P φm φp side z.1 z.2.1 z.2.2 ∈
      Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hz.1)
  have hx : P.x0 z.2.1 ∈ sideInterval P side z.2.1 :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside z.2.1)
  have hd := dirc_u_eq (P := P) (E := E) (side := side) (t := z.2.1) i4.toSimple hu hx
  exact congrArg (fun v => v * q2Phi (P := P) (φm := φm) (φp := φp) side z.2.2 z.1 z.2.1) hd.symm
theorem c4StagePack_q2cand_xi_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => familyXi (layerDomain side)
      (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hY := c4StagePack_q2cand_parameter_regular i4 fixed remaining side
  have h := ((c4StagePack_q2Coef_contDiffOn i4 fixed remaining side).mul hY).add
    (c4StagePack_q2Acc_contDiffOn i4 fixed remaining side)
  refine h.congr (fun z hz => ?_)
  exact (c4StagePack_q2cand_hasDerivWithinAt_xi i4 fixed remaining side hz.1 hz.2).derivWithin
    (layerDomain_uniqueDiffOn side z.1 hz.1)
theorem c4StagePack_q2cand_xixi_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => familyXiXi (layerDomain side)
      (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hY := c4StagePack_q2cand_parameter_regular i4 fixed remaining side
  have hA := c4StagePack_q2Acc_contDiffOn i4 fixed remaining side
  have ha := c4StagePack_q2Coef_contDiffOn i4 fixed remaining side
  have h := (((c4StagePack_q2Ax_contDiffOn i4 fixed remaining side).mul hY).add
    (ha.mul ((ha.mul hY).add hA))).add (c4StagePack_q2Source_contDiffOn_one i4 fixed remaining side)
  refine h.continuousOn.congr (fun z hz => ?_)
  simpa only [q2Ax, q2Src, familyXiXi, familyXi] using
    (c4StagePack_q2cand_hasDerivWithinAt_xixi i4 fixed remaining side hz.1 hz.2).derivWithin
      (layerDomain_uniqueDiffOn side z.1 hz.1)
theorem c4StagePack_q2cand_familyClass
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    FamilyClass (layerDomain side) p₀ (c4StagePack i4 fixed).r_com
      (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side) := by
  refine ⟨c4StagePack_q2cand_parameter_regular i4 fixed remaining side,
    c4StagePack_q2cand_xi_contDiffOn i4 fixed remaining side, ?_, ?_,
    c4StagePack_q2cand_xixi_continuousOn i4 fixed remaining side⟩
  · intro ξ t p hξ hp
    have h := c4StagePack_q2cand_hasDerivWithinAt_xi i4 fixed remaining side hξ hp
    have hd := h.derivWithin (layerDomain_uniqueDiffOn side ξ hξ)
    have h' : HasDerivWithinAt (fun y => q2cand (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) (instPieces i4 fixed remaining) side y t p)
        (derivWithin (fun y => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side y t p) (layerDomain side) ξ)
        (layerDomain side) ξ := by
      rw [hd]
      exact h
    exact h'
  · intro ξ t p hξ hp
    have h := c4StagePack_q2cand_hasDerivWithinAt_xixi i4 fixed remaining side hξ hp
    have hd := h.derivWithin (layerDomain_uniqueDiffOn side ξ hξ)
    have h' : HasDerivWithinAt (fun y => familyXi (layerDomain side)
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side) y t p)
        (derivWithin (fun y => familyXi (layerDomain side)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side) y t p) (layerDomain side) ξ)
        (layerDomain side) ξ := by
      simp only [familyXi]
      rw [hd]
      exact h
    exact h'
theorem c4StagePack_q2cand_parameter_regular_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ) (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (piecesWithQ2 (instPieces i4 fixed remaining)
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining)) p2 q1 delta).Q2 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
  c4StagePack_q2cand_parameter_regular i4 fixed remaining side
theorem c4StagePack_q2cand_familyClass_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ) (side : Side) :
    FamilyClass (layerDomain side) p₀ (c4StagePack i4 fixed).r_com
      ((piecesWithQ2 (instPieces i4 fixed remaining)
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining)) p2 q1 delta).Q2 side) :=
  c4StagePack_q2cand_familyClass i4 fixed remaining side
end Rev128SecondOrderBarrier
