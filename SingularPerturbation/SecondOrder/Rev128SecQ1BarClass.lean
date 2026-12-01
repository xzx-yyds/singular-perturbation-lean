import SingularPerturbation.SecondOrder.Rev128SecQ1BarCand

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
open Rev127ReviewPlanSecondOrder FreeQ1
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def q1OutSrc (D : Pieces) (side : Side) (σ : ℝ) (x : ℝ) (w : ℝ × ℝ) : ℝ :=
  q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
    D side σ w.2 (orient side x) w.1
theorem c4StagePack_q1OutSrc_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) => q1OutSrc (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hs := c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining side σ
  refine ContDiffOn.comp (f := reflX side) hs (refl_cd side 1).contDiffOn ?_
  rintro ⟨x, w⟩ ⟨hx, hw⟩
  exact ⟨orient_mem side hx.le, hw⟩
theorem c4StagePack_q1Mass_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) {w : ℝ × ℝ}
    (hw : w ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (fun v : ℝ × ℝ => q1Mass (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ v.1 v.2) w := by
  obtain ⟨B, k, hB, hk, htail⟩ := c4StagePack_exists_q1ExplicitSource_tail3 i4 fixed remaining
  have hU : IsOpen (parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _
  have hC := c4StagePack_q1OutSrc_contDiffOn i4 fixed remaining side σ
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    isOpen_Ioi.prod hU
  have hcont1 : ContinuousOn
      (fun z : ℝ × (ℝ × ℝ) => fderiv ℝ
        (fun v => q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.1 v) z.2)
      (Ioi (0 : ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    have hfull := hC.continuousOn_fderiv_of_isOpen hopen (by norm_num)
    have hcomp := hfull.clm_comp (continuousOn_const
      (c := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
    refine hcomp.congr (fun z hz => ?_)
    have hin : HasFDerivAt (fun w : ℝ × ℝ => ((z.1 : ℝ), w))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z.2 :=
      _root_.hasFDerivAt_prodMk_right z.1 z.2
    exact ((hC.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp
      z.2 hin |>.fderiv
  have hbd0 : ∀ x ∈ Ioi (0 : ℝ), ∀ v ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com,
      |q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ x v| ≤ (2 * B) * Real.exp (-k * x) := by
    intro x hx v hv
    have h := (htail side σ hσ (orient side x) v.1 v.2 (orient_mem side hx.le) hv).1
    have h' := h.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2 * B) (Real.exp_pos _).le)
    simpa only [q1OutSrc, q1Src, orient_abs, abs_of_pos (mem_Ioi.mp hx)] using h'
  have hbd1 : ∀ x ∈ Ioi (0 : ℝ), ∀ v ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com,
      ‖fderiv ℝ (fun v' => q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ x v') v‖ ≤
        (2 * B) * Real.exp (-k * x) := by
    intro x hx v hv
    have hF : DifferentiableAt ℝ
        (fun z : ℝ × (ℝ × ℝ) => q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.1 z.2) (x, v) :=
      (hC.contDiffAt (hopen.mem_nhds ⟨hx, hv⟩)).differentiableAt one_ne_zero
    refine (norm_fderiv_snd_le hF).trans ?_
    have ht := (htail side σ hσ (orient side x) v.1 v.2 (orient_mem side hx.le) hv).2.1
    have hp := (htail side σ hσ (orient side x) v.1 v.2 (orient_mem side hx.le) hv).2.2
    change |familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ)
        (orient side x) v.1 v.2| +
      |familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ)
        (orient side x) v.1 v.2| ≤ (2 * B) * Real.exp (-k * x)
    have he : Real.exp (-k * |orient side x|) = Real.exp (-k * x) := by
      rw [orient_abs, abs_of_pos (mem_Ioi.mp hx)]
    rw [he] at ht hp
    nlinarith
  have hm := contDiffAt_halfLineIntegral_of_contDiff
    (hfun := fun x v => q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ x v)
    (B := 2 * B) hk hU hw hC hcont1 hbd0 hbd1
  cases side with
  | minus =>
      have heq : (fun v : ℝ × ℝ => q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) .minus σ v.1 v.2) =
          (fun v : ℝ × ℝ => ∫ x in Ioi (0 : ℝ), q1OutSrc (P := P) (φm := φm) (φp := φp)
            (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
            (c4StagePiecesQ2P2 i4 fixed remaining) .minus σ x v) := by
        funext v
        simp only [q1Mass, q1OutSrc, orient]
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0
          (fun x => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) .minus σ v.2 x v.1)).symm
      rw [heq]
      exact hm
  | plus =>
      simpa only [q1Mass, q1OutSrc, orient] using hm.neg
noncomputable def q1SourceExt (D : Pieces) (side : Side) (σ : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) D side σ w.2 x w.1)
noncomputable def q1AccExt (D : Pieces) (side : Side) (σ : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..z.1, q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) D side σ (x, z.2)) +
    q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      D side σ z.2.1 z.2.2
noncomputable def q1UExt (D : Pieces) (side : Side) (σ : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D side σ z /
    q2PhiExt (P := P) (φm := φm) (φp := φp) side z
noncomputable def q1PrimExt (D : Pieces) (side : Side) (σ : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..z.1, q1UExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) D side σ (x, z.2)
noncomputable def q1candExt (D : Pieces) (side : Side) (σ : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  q2PhiExt (P := P) (φm := φm) (φp := φp) side z *
    q1PrimExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D side σ z
theorem q1SourceExt_eq (D : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z =
      q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q1AccExt_eq (D : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z =
      q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z.2.1 z.2.2 z.1 := by
  simp only [q1AccExt, q1Acc]
  congr 1
  exact intervalIntegral.integral_congr
    (fun x hx => q1SourceExt_eq D side σ (uIcc_zero_subset side hz hx))
theorem q1UExt_eq (D : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1UExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D side σ z =
      q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z.2.1 z.2.2 z.1 := by
  rw [q1UExt, q1U, q1AccExt_eq D side σ hz, q2PhiExt_eq side hz]
theorem q1PrimExt_eq (D : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1PrimExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z =
      ∫ x in (0 : ℝ)..z.1, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D side σ z.2.1 z.2.2 x :=
  intervalIntegral.integral_congr
    (fun x hx => q1UExt_eq D side σ (uIcc_zero_subset side hz hx))
theorem q1candExt_eq (D : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z =
      q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ z.1 z.2.1 z.2.2 := by
  simp only [q1candExt, q1cand]
  rw [q2PhiExt_eq side hz, q1PrimExt_eq D side σ hz]
theorem c4StagePack_q1SourceExt_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) :
    ContDiffOn ℝ 1 (q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
  contDiffOn_hestenesExt (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _)
    (c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining side σ)
theorem c4StagePack_q1AccExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) {z : ℝ × (ℝ × ℝ)}
    (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hS := c4StagePack_q1SourceExt_contDiffOn i4 fixed remaining side σ
  have hI : ContDiffAt ℝ 1 (fun y : ℝ × (ℝ × ℝ) => ∫ x in (0 : ℝ)..y.1,
      q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ (x, y.2)) z := by
    refine contDiffAt_selfIntegral_of_contDiff
      (hfun := fun x w => q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ (x, w))
      (z₀ := z) (fun τ _ => ?_)
    exact hS.contDiffAt (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod univ_mem (hU.mem_nhds hz))
  have hM := (c4StagePack_q1Mass_contDiffAt i4 fixed remaining side hσ hz).comp z contDiffAt_snd
  exact hI.add hM
theorem c4StagePack_q1UExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q1UExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z := by
  have hA := c4StagePack_q1AccExt_contDiffAt i4 fixed remaining side hσ hz
  have hP : ContDiffAt ℝ 1 (q2PhiExt (P := P) (φm := φm) (φp := φp) side) z :=
    (c4StagePack_q2PhiExt_contDiffOn i4 fixed remaining side).contDiffAt
      ((isOpen_univ.prod (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _)).mem_nhds
        ⟨mem_univ _, hz⟩)
  have hne : q2PhiExt (P := P) (φm := φm) (φp := φp) side z ≠ 0 := by
    rw [q2PhiExt_eq side hzJ]
    exact (c4StagePack_q2Phi_pos i4 fixed remaining side hzJ hz).ne'
  exact hA.div hP hne
theorem c4StagePack_q1PrimExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q1PrimExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z := by
  refine contDiffAt_selfIntegral_of_contDiff
    (hfun := fun x w => q1UExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ (x, w))
    (z₀ := z) (fun τ hτ => ?_)
  exact c4StagePack_q1UExt_contDiffAt i4 fixed remaining side hσ (q2scale_mem side hzJ hτ) hz
theorem c4StagePack_q1candExt_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) {z : ℝ × (ℝ × ℝ)}
    (hzJ : z.1 ∈ layerDomain side) (hz : z.2 ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hP : ContDiffAt ℝ 1 (q2PhiExt (P := P) (φm := φm) (φp := φp) side) z :=
    (c4StagePack_q2PhiExt_contDiffOn i4 fixed remaining side).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)
  exact hP.mul (c4StagePack_q1PrimExt_contDiffAt i4 fixed remaining side hσ hzJ hz)
theorem c4StagePack_q1cand_parameter_regular
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q1cand (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  intro z hz
  exact (c4StagePack_q1candExt_contDiffAt i4 fixed remaining side hσ hz.1 hz.2).contDiffWithinAt.congr
    (fun w hw => (q1candExt_eq (c4StagePiecesQ2P2 i4 fixed remaining) side σ hw.1).symm)
    (q1candExt_eq (c4StagePiecesQ2P2 i4 fixed remaining) side σ hz.1).symm
theorem c4StagePack_q1Acc_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q1Acc (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.2.1 z.2.2 z.1)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  intro z hz
  exact (c4StagePack_q1AccExt_contDiffAt i4 fixed remaining side hσ hz.2).contDiffWithinAt.congr
    (fun w hw => (q1AccExt_eq (c4StagePiecesQ2P2 i4 fixed remaining) side σ hw.1).symm)
    (q1AccExt_eq (c4StagePiecesQ2P2 i4 fixed remaining) side σ hz.1).symm
theorem c4StagePack_q1cand_xi_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => familyXi (layerDomain side)
      (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hY := c4StagePack_q1cand_parameter_regular i4 fixed remaining side hσ
  have h := ((c4StagePack_q2Coef_contDiffOn i4 fixed remaining side).mul hY).add
    (c4StagePack_q1Acc_contDiffOn i4 fixed remaining side hσ)
  refine h.congr (fun z hz => ?_)
  exact (c4StagePack_q1cand_hasDerivWithinAt_xi i4 fixed remaining side σ hz.1 hz.2).derivWithin
    (layerDomain_uniqueDiffOn side z.1 hz.1)
theorem c4StagePack_q1cand_xixi_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => familyXiXi (layerDomain side)
      (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hY := c4StagePack_q1cand_parameter_regular i4 fixed remaining side hσ
  have hA := c4StagePack_q1Acc_contDiffOn i4 fixed remaining side hσ
  have ha := c4StagePack_q2Coef_contDiffOn i4 fixed remaining side
  have h := (((c4StagePack_q2Ax_contDiffOn i4 fixed remaining side).mul hY).add
    (ha.mul ((ha.mul hY).add hA))).add
    (c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining side σ)
  refine h.continuousOn.congr (fun z hz => ?_)
  simpa only [q2Ax, q1Src, familyXiXi, familyXi] using
    (c4StagePack_q1cand_hasDerivWithinAt_xixi i4 fixed remaining side σ hz.1 hz.2).derivWithin
      (layerDomain_uniqueDiffOn side z.1 hz.1)
theorem c4StagePack_q1cand_familyClass
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    FamilyClass (layerDomain side) p₀ (c4StagePack i4 fixed).r_com
      (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) := by
  refine ⟨c4StagePack_q1cand_parameter_regular i4 fixed remaining side hσ,
    c4StagePack_q1cand_xi_contDiffOn i4 fixed remaining side hσ, ?_, ?_,
    c4StagePack_q1cand_xixi_continuousOn i4 fixed remaining side hσ⟩
  · intro ξ t p hξ hp
    have h := c4StagePack_q1cand_hasDerivWithinAt_xi i4 fixed remaining side σ hξ hp
    have hd := h.derivWithin (layerDomain_uniqueDiffOn side ξ hξ)
    have h' : HasDerivWithinAt (fun y => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm)
        (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ y t p)
        (derivWithin (fun y => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ y t p)
          (layerDomain side) ξ)
        (layerDomain side) ξ := by
      rw [hd]
      exact h
    exact h'
  · intro ξ t p hξ hp
    have h := c4StagePack_q1cand_hasDerivWithinAt_xixi i4 fixed remaining side σ hξ hp
    have hd := h.derivWithin (layerDomain_uniqueDiffOn side ξ hξ)
    have h' : HasDerivWithinAt (fun y => familyXi (layerDomain side)
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ) y t p)
        (derivWithin (fun y => familyXi (layerDomain side)
          (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
            (c4StagePiecesQ2P2 i4 fixed remaining) side σ) y t p)
          (layerDomain side) ξ)
        (layerDomain side) ξ := by
      simp only [familyXi]
      rw [hd]
      exact h
    exact h'
end Rev128SecondOrderBarrier
