import SingularPerturbation.SecondOrder.Rev128SecQ2HestenesZero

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
noncomputable def q2OutSrc (D : Pieces) (side : Side) (x : ℝ) (w : ℝ × ℝ) : ℝ :=
  q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side w.2 (orient side x) w.1
theorem norm_fderiv_snd_le {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hF : DifferentiableAt ℝ F z) :
    ‖fderiv ℝ (fun w => F (z.1, w)) z.2‖ ≤
      |familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2| +
      |familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2| := by
  have hin : HasFDerivAt (fun w : ℝ × ℝ => ((z.1 : ℝ), w))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z.2 :=
    _root_.hasFDerivAt_prodMk_right z.1 z.2
  have hcomp : HasFDerivAt (fun w => F (z.1, w))
      ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z.2 :=
    hF.hasFDerivAt.comp z.2 hin
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun v => ?_)
  have hv : ((0, v) : ℝ × (ℝ × ℝ)) =
      v.1 • ((0 : ℝ), ((1 : ℝ), 0)) + v.2 • ((0 : ℝ), ((0 : ℝ), 1)) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hv, map_add, map_smul, map_smul,
    ← familyT_eq_fderiv hF, ← familyP_eq_fderiv hF]
  calc
    ‖v.1 • familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2 +
        v.2 • familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2‖
      ≤ |v.1| * |familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2| +
        |v.2| * |familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2| := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
          (v.1 • familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2)
          (v.2 • familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2)
    _ ≤ (|familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2| +
        |familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2|) * ‖v‖ := by
      have h1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
      have h2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
      nlinarith [abs_nonneg (familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2),
        abs_nonneg (familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2), norm_nonneg v]
theorem c4StagePack_q2OutSrc_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) => q2OutSrc (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) (instPieces i4 fixed remaining) side q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hs := c4StagePack_q2Source_contDiffOn_one (i4 := i4) (fixed := fixed)
    (remaining := remaining) side
  refine ContDiffOn.comp (f := reflX side) hs (refl_cd side 1).contDiffOn ?_
  rintro ⟨x, w⟩ ⟨hx, hw⟩
  exact ⟨orient_mem side hx.le, hw⟩
theorem c4StagePack_q2Mass_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {w : ℝ × ℝ}
    (hw : w ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (fun v : ℝ × ℝ => q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) (instPieces i4 fixed remaining) side v.1 v.2) w := by
  obtain ⟨B, k, hB, hk, htail⟩ := c4StagePack_exists_q2Source_tail3 i4 fixed remaining
  have hU : IsOpen (parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _
  have hC := c4StagePack_q2OutSrc_contDiffOn i4 fixed remaining side
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    isOpen_Ioi.prod hU
  have hcont1 : ContinuousOn
      (fun z : ℝ × (ℝ × ℝ) => fderiv ℝ
        (fun v => q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side z.1 v) z.2)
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
      |q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side x v| ≤ (2 * B) * Real.exp (-k * x) := by
    intro x hx v hv
    have h := (htail side (orient side x) v.1 v.2 (orient_mem side hx.le) hv).1
    have h' := h.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2 * B) (Real.exp_pos _).le)
    simpa only [q2OutSrc, q2Src, orient_abs, abs_of_pos (mem_Ioi.mp hx)] using h'
  have hbd1 : ∀ x ∈ Ioi (0 : ℝ), ∀ v ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com,
      ‖fderiv ℝ (fun v' => q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side x v') v‖ ≤ (2 * B) * Real.exp (-k * x) := by
    intro x hx v hv
    have hF : DifferentiableAt ℝ
        (fun z : ℝ × (ℝ × ℝ) => q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) (instPieces i4 fixed remaining) side z.1 z.2) (x, v) :=
      (hC.contDiffAt (hopen.mem_nhds ⟨hx, hv⟩)).differentiableAt one_ne_zero
    refine (norm_fderiv_snd_le hF).trans ?_
    have ht := (htail side (orient side x) v.1 v.2 (orient_mem side hx.le) hv).2.1
    have hp := (htail side (orient side x) v.1 v.2 (orient_mem side hx.le) hv).2.2
    change |familyT (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side)
        (orient side x) v.1 v.2| +
      |familyP (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side)
        (orient side x) v.1 v.2| ≤ (2 * B) * Real.exp (-k * x)
    have he : Real.exp (-k * |orient side x|) = Real.exp (-k * x) := by
      rw [orient_abs, abs_of_pos (mem_Ioi.mp hx)]
    rw [he] at ht hp
    nlinarith
  have hm := contDiffAt_halfLineIntegral_of_contDiff
    (hfun := fun x v => q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side x v)
    (B := 2 * B) hk hU hw hC hcont1 hbd0 hbd1
  cases side with
  | minus =>
      have heq : (fun v : ℝ × ℝ => q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) (instPieces i4 fixed remaining) .minus v.1 v.2) =
          (fun v : ℝ × ℝ => ∫ x in Ioi (0 : ℝ), q2OutSrc (P := P) (φm := φm) (φp := φp)
            (p₀ := p₀) (E := E) (instPieces i4 fixed remaining) .minus x v) := by
        funext v
        simp only [q2Mass, q2OutSrc, orient]
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0
          (fun x => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) .minus v.2 x v.1)).symm
      rw [heq]
      exact hm
  | plus =>
      simpa only [q2Mass, q2OutSrc, orient] using hm.neg
end Rev128SecondOrderBarrier
