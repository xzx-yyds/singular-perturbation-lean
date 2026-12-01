import SingularPerturbation.SecondOrder.Rev128SecFinalMatch

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomEngine.FirstOrderGeneral.VariationalPrep
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
def finalLayerInterval (side : Side) (M : ℝ) : Set ℝ :=
  match side with
  | .minus => Icc (-M) 0
  | .plus => Icc 0 M
theorem mem_finalLayerInterval {side : Side} {M ξ : ℝ} (_hM : 0 ≤ M)
    (hξ : ξ ∈ layerDomain side) (habs : |ξ| ≤ M) : ξ ∈ finalLayerInterval side M := by
  cases side with
  | minus =>
    change ξ ≤ 0 at hξ
    have habs' : -ξ ≤ M := by simpa [abs_of_nonpos hξ] using habs
    exact ⟨by linarith, hξ⟩
  | plus =>
    change 0 ≤ ξ at hξ
    exact ⟨hξ, by simpa [abs_of_nonneg hξ] using habs⟩
theorem finalLayerInterval_subset (side : Side) (M : ℝ) :
    finalLayerInterval side M ⊆ layerDomain side := by
  intro ξ hξ
  cases side with
  | minus => exact hξ.2
  | plus => exact hξ.1
private theorem finalQ0Parameter_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    0 < familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t (p₀ t) := by
  have hr := (c4StagePack i4 fixed).pos.2.2.1
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by simpa using hr
  have hpmin : |p₀ t - p₀ t| < min (c4StagePack i4 fixed).r_com
      (min ((c4StagePack i4 fixed).q / 2) ((c4StagePack i4 fixed).q' / 2)) := by
    exact hp.trans_le (le_min le_rfl (c4StagePack i4 fixed).radius_le)
  change 0 < familyP (Q0cand P φm φp side) ξ t (p₀ t)
  have hphase := (instLaws i4 fixed remaining).tube_inside t (p₀ t) hp
  rw [Q0cand_parameter_bridge i4.toSimple side ξ t (p₀ t) hξ hphase.1 hphase.2]
  have hpos (y : ℝ) (hy : y ∈ layerDomain side) :
      0 < familyXi (layerDomain side) (Q0cand P φm φp side) y t (p₀ t) :=
    familyXi_Q0cand_pos i4.toSimple (c4StagePack i4 fixed).pos.1
      (c4StagePack i4 fixed).pos.2.1 (c4StagePack i4 fixed).gap
      (instLaws i4 fixed remaining).tube_inside hpmin side hy
  exact div_pos (hpos ξ hξ) (hpos 0 (by cases side <;> simp [layerDomain]))
private theorem finalQ0Parameter_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (ξ : ℝ) :
    Function.Periodic (fun t => familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t (p₀ t)) P.T := by
  intro t
  simp only [i4.toSimple.tr.periodic t]
  have hev : (fun q => (finalPieces i4 fixed remaining).Q0 side ξ (t + P.T) q) =ᶠ[𝓝 (p₀ t)]
      (fun q => (finalPieces i4 fixed remaining).Q0 side ξ t q) := by
    filter_upwards with q
    exact Q0cand_periodic i4.toSimple side ξ t q
  exact hev.deriv_eq
private theorem finalQ0Parameter_continuousOn_period
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (M : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => familyP ((finalPieces i4 fixed remaining).Q0 side)
      z.1 z.2 (p₀ z.2)) (finalLayerInterval side M ×ˢ Icc (0 : ℝ) P.T) := by
  have hcont := (familyP_Q0cand_contDiffOn i4.toSimple
    (instLaws i4 fixed remaining).tube_inside side).continuousOn
  have hmap : Continuous (fun z : ℝ × ℝ => (z.1, (z.2, p₀ z.2))) :=
    continuous_fst.prodMk (continuous_snd.prodMk ((contDiff_p0 i4.toSimple).continuous.comp continuous_snd))
  apply hcont.comp hmap.continuousOn
  intro z hz
  have hr := (c4StagePack i4 fixed).pos.2.2.1
  refine ⟨?_, by simpa [parameterDomain] using hr⟩
  exact finalLayerInterval_subset side M hz.1
theorem finalPieces_exists_Q0Parameter_lower
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ t, ξ ∈ layerDomain side → |ξ| ≤ M →
      c ≤ familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t (p₀ t) := by
  let K := finalLayerInterval side M ×ˢ Icc (0 : ℝ) P.T
  have hK : IsCompact K := by
    dsimp only [K, finalLayerInterval]
    cases side <;> exact isCompact_Icc.prod isCompact_Icc
  have hcont := finalQ0Parameter_continuousOn_period i4 fixed remaining side M
  have hT := i4.toInputs.h.geometry.period_pos
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn
    ⟨(0, 0), by
      refine ⟨?_, ⟨le_rfl, hT.le⟩⟩
      cases side <;> simp [finalLayerInterval, hM]⟩ hcont
  have hzpos : 0 < familyP ((finalPieces i4 fixed remaining).Q0 side) z.1 z.2 (p₀ z.2) := by
    apply finalQ0Parameter_pos i4 fixed remaining side
    exact finalLayerInterval_subset side M hz.1
  refine ⟨familyP ((finalPieces i4 fixed remaining).Q0 side) z.1 z.2 (p₀ z.2), hzpos,
    fun ξ t hξ habs => ?_⟩
  rw [periodic_reduce (finalQ0Parameter_periodic i4 fixed remaining side ξ) t]
  have hmem : (ξ, t - ⌊t / P.T⌋ * P.T) ∈ K :=
    ⟨mem_finalLayerInterval hM hξ habs, rep_mem i4.toSimple t⟩
  exact hmin hmem
theorem varSol_zero_nonneg_of_nonneg {α β : ℝ → ℝ}
    (hβ0 : ∀ y, 0 ≤ β y) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ varSol α β 0 x := by
  simp only [varSol, zero_mul, zero_add, Diplom.linSol]
  apply mul_nonneg (Diplom.Phi_pos _ _ _ _).le
  exact intervalIntegral.integral_nonneg hx (fun y _ =>
    by simpa only [div_one] using div_nonneg (hβ0 y) (Diplom.Phi_pos _ _ _ _).le)
theorem varSol_zero_nonneg_of_nonpos {α β : ℝ → ℝ}
    (hβ0 : ∀ y, β y ≤ 0) {x : ℝ} (hx : x ≤ -1) :
    0 ≤ varSol α β 0 x := by
  simp only [varSol, zero_mul, zero_add, Diplom.linSol]
  apply mul_nonneg (Diplom.Phi_pos _ _ _ _).le
  rw [intervalIntegral.integral_symm]
  have hI : (∫ y in x..(-1), ((β y / (1 : ℝ)) / Diplom.Phi (fun _ => 1) (fun z => -α z) (-1) y)) ≤ 0 := by
    have hnonneg : 0 ≤ ∫ y in x..(-1),
        -((β y / (1 : ℝ)) / Diplom.Phi (fun _ => 1) (fun z => -α z) (-1) y) := by
      apply intervalIntegral.integral_nonneg hx
      intro y _
      simpa only [div_one] using neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (hβ0 y) (Diplom.Phi_pos _ _ _ _).le)
    rw [intervalIntegral.integral_neg] at hnonneg
    linarith
  exact neg_nonneg.mpr hI
theorem eq_varSol_on_Ici {w α β : ℝ → ℝ}
    (hw : ∀ x ∈ Ici (-1 : ℝ), HasDerivWithinAt w (α x * w x + β x) (Ici (-1 : ℝ)) x)
    (hw0 : w (-1) = 0) (hα : ContinuousOn α (Ici (-1 : ℝ)))
    (hβ : ContinuousOn β (Ici (-1 : ℝ))) :
    EqOn w (varSol (fun y => α (max y (-1))) (fun y => β (max y (-1))) 0) (Ici (-1 : ℝ)) := by
  let αe := fun y => α (max y (-1))
  let βe := fun y => β (max y (-1))
  have hαe : Continuous αe := by
    exact hα.comp_continuous (continuous_id.max continuous_const) (fun y => by simp)
  have hβe : Continuous βe := by
    exact hβ.comp_continuous (continuous_id.max continuous_const) (fun y => by simp)
  have hcont : ContinuousOn w (Ici (-1 : ℝ)) := fun x hx => (hw x hx).continuousWithinAt
  intro x hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα.mono (Icc_subset_Ici_self : Icc (-1 : ℝ) x ⊆ Ici (-1 : ℝ)))
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hKy : ∀ y ∈ Ico (-1 : ℝ) x, |α y| ≤ K := by
    intro y hy
    have hy' := hC y ⟨hy.1, hy.2.le⟩
    rw [Real.norm_eq_abs] at hy'
    exact hy'.trans (le_max_left _ _)
  have hv : ∀ y ∈ Ico (-1 : ℝ) x,
      LipschitzOnWith K (fun z => α y * z + β y) (Set.univ : Set ℝ) := by
    intro y hy
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    calc
      dist (α y * u + β y) (α y * v + β y) = |α y| * dist u v := by
        have h : α y * u + β y - (α y * v + β y) = α y * (u - v) := by ring
        rw [dist_eq_norm, dist_eq_norm, h, norm_mul, Real.norm_eq_abs]
      _ ≤ K * dist u v := mul_le_mul_of_nonneg_right (hKy y hy) dist_nonneg
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun y z => α y * z + β y) (s := fun _ => Set.univ) (K := K) hv
    (hcont.mono (Icc_subset_Ici_self : Icc (-1 : ℝ) x ⊆ Ici (-1 : ℝ)))
    (fun y hy => (hw y hy.1).mono ((Ici_subset_Ici).mpr hy.1))
    (fun _ _ => mem_univ _)
    ((varSol_continuous αe βe 0 hαe hβe).continuousOn)
    (fun y hy => by
      have hd := (varSol_hasDerivAt αe βe 0 hαe hβe y).hasDerivWithinAt (s := Ici y)
      simpa only [αe, βe, max_eq_left hy.1] using hd)
    (fun _ _ => mem_univ _) (by rw [hw0, varSol_initial])
  exact huniq ⟨hx, le_rfl⟩
private theorem finalLayerA_contDiffAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side)
    (z : ℝ × (ℝ × ℝ)) (hz : z.1 ∈ layerDomain side)
    (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1) :
    ContDiffAt ℝ 3 (fun w : ℝ × (ℝ × ℝ) => layerA P φm φp side w.1 w.2.1 w.2.2) z := by
  have ht : ContDiff ℝ 3 (fun w : ℝ × (ℝ × ℝ) => w.2.1) := by fun_prop
  have hu := ((outerT_contDiff i4.toSimple side).comp ht).contDiffAt.add
    (Q0cand_contDiffAt i4.toSimple hz hp)
  have hcoef : ContDiffOn ℝ 3 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i4.hAm4.of_le (by norm_num)
    | plus => exact i4.hAp4.of_le (by norm_num)
  have hφ := (phiA_contDiffOn i4.toSimple side hcoef).contDiffAt
    (stateStrip_mem_nhds (t := z.2.1) (Q0cand_amp_mem i4.toSimple hp.1 hp.2 hz))
  exact hφ.comp (f := fun w : ℝ × (ℝ × ℝ) =>
    (outerT P φm φp side w.2.1 + Q0cand P φm φp side w.1 w.2.1 w.2.2, w.2.1)) z
    (hu.prodMk ht.contDiffAt)
theorem finalCompanion_nonneg_plus
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {t p : ℝ} (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ (c4StagePiecesQ2P2 i4 fixed remaining).mu .plus (P.x0 t) t +
      (c4StagePiecesQ2P2 i4 fixed remaining).q0 .plus ξ t p := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let m := D.mu .plus (P.x0 t) t
  let abar := layerAbar P φm φp .plus t
  let α := fun y => layerA P φm φp .plus (y + 1) t p
  let β := fun _ : ℝ => -m * abar
  let w := fun y => m + D.q0 .plus (y + 1) t p
  have hphase := (instLaws i4 fixed remaining).tube_inside t p hp
  have hw : ∀ y ∈ Ici (-1 : ℝ), HasDerivWithinAt w (α y * w y + β y) (Ici (-1 : ℝ)) y := by
    intro y hy
    change -1 ≤ y at hy
    have hy0 : (0 : ℝ) ≤ y + 1 := by linarith
    have hfirst := c4StagePack_q0Full_first i4 fixed remaining .plus hy0 hp
    have hshift : HasDerivWithinAt (fun z : ℝ => z + 1) 1 (Ici (-1 : ℝ)) y :=
      ((hasDerivAt_id y).add_const 1).hasDerivWithinAt
    have hcomp := (hfirst.comp y hshift (fun z hz => by
      change -1 ≤ z at hz
      change 0 ≤ z + 1
      linarith)).const_add m
    convert hcomp using 1
    · funext z
      rfl
    · dsimp only [α, β, w]
      ring
  have hw0 : w (-1) = 0 := by
    have hb : D.q0 .plus 0 t p = -m := (instLaws i4 fixed remaining).q0_boundary .plus t p hp
    dsimp only [w]
    rw [show (-1 : ℝ) + 1 = 0 by ring, hb]
    ring
  have hα : ContinuousOn α (Ici (-1 : ℝ)) := by
    intro y hy
    change -1 ≤ y at hy
    have hy0 : (0 : ℝ) ≤ y + 1 := by linarith
    have hpoint := finalLayerA_contDiffAt i4 .plus (y + 1, t, p) hy0 hphase
    have hc : ContinuousAt (fun z : ℝ => (z + 1, t, p)) y := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℝ => (z + 1, t, p))
      (g := fun w : ℝ × (ℝ × ℝ) => layerA P φm φp .plus w.1 w.2.1 w.2.2)
      hpoint.continuousAt hc).continuousWithinAt
  have hβ : ContinuousOn β (Ici (-1 : ℝ)) := continuousOn_const
  have heq := eq_varSol_on_Ici hw hw0 hα hβ
  have hbar : abar < 0 := signP i4.toSimple t
  have hm : 0 < m := mu_pos i4.toSimple .plus (interface_mem_right i4.toSimple t)
  have hβ0 : ∀ y, 0 ≤ β y := by
    intro y
    dsimp only [β]
    rw [show -m * abar = m * (-abar) by ring]
    exact mul_nonneg hm.le (neg_nonneg.mpr hbar.le)
  intro ξ hξ
  change 0 ≤ ξ at hξ
  have hvar := varSol_zero_nonneg_of_nonneg (α := fun y => α (max y (-1)))
    (β := fun y => β (max y (-1))) hβ0 (x := ξ - 1) (by linarith)
  have hx : -1 ≤ ξ - 1 := by linarith
  have he := heq hx
  dsimp only [w] at he
  rw [show ξ - 1 + 1 = ξ by ring] at he
  change 0 ≤ m + D.q0 .plus ξ t p
  exact hvar.trans_eq he.symm
theorem finalCompanion_nonneg_minus
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {t p : ℝ} (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ ξ ∈ Iic (0 : ℝ), 0 ≤ (c4StagePiecesQ2P2 i4 fixed remaining).mu .minus (P.x0 t) t +
      (c4StagePiecesQ2P2 i4 fixed remaining).q0 .minus ξ t p := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let m := D.mu .minus (P.x0 t) t
  let abar := layerAbar P φm φp .minus t
  let α := fun y => -layerA P φm φp .minus (-y - 1) t p
  let β := fun _ : ℝ => m * abar
  let w := fun y => m + D.q0 .minus (-y - 1) t p
  have hphase := (instLaws i4 fixed remaining).tube_inside t p hp
  have hw : ∀ y ∈ Ici (-1 : ℝ), HasDerivWithinAt w (α y * w y + β y) (Ici (-1 : ℝ)) y := by
    intro y hy
    change -1 ≤ y at hy
    have hy0 : -y - 1 ≤ (0 : ℝ) := by linarith
    have hfirst := c4StagePack_q0Full_first i4 fixed remaining .minus hy0 hp
    have hshift : HasDerivWithinAt (fun z : ℝ => -z - 1) (-1 : ℝ) (Ici (-1 : ℝ)) y :=
      ((hasDerivAt_id y).neg.sub_const 1).hasDerivWithinAt
    have hcomp := (hfirst.comp y hshift (fun z hz => by
      change -1 ≤ z at hz
      change -z - 1 ≤ (0 : ℝ)
      linarith)).const_add m
    convert hcomp using 1
    · funext z
      rfl
    · dsimp only [α, β, w]
      ring
  have hw0 : w (-1) = 0 := by
    have hb : D.q0 .minus 0 t p = -m := (instLaws i4 fixed remaining).q0_boundary .minus t p hp
    dsimp only [w]
    rw [show -(-1 : ℝ) - 1 = 0 by ring, hb]
    ring
  have hα : ContinuousOn α (Ici (-1 : ℝ)) := by
    intro y hy
    change -1 ≤ y at hy
    have hy0 : -y - 1 ≤ (0 : ℝ) := by linarith
    have hpoint := finalLayerA_contDiffAt i4 .minus (-y - 1, t, p) hy0 hphase
    have hc : ContinuousAt (fun z : ℝ => (-z - 1, t, p)) y := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℝ => (-z - 1, t, p))
      (g := fun w : ℝ × (ℝ × ℝ) => layerA P φm φp .minus w.1 w.2.1 w.2.2)
      hpoint.continuousAt hc).continuousWithinAt.neg
  have hβ : ContinuousOn β (Ici (-1 : ℝ)) := continuousOn_const
  have heq := eq_varSol_on_Ici hw hw0 hα hβ
  have hbar : 0 < abar := signM i4.toSimple t
  have hm : 0 < m := mu_pos i4.toSimple .minus (interface_mem_left i4.toSimple t)
  have hβ0 : ∀ y, 0 ≤ β y := by
    intro y
    dsimp only [β]
    exact mul_nonneg hm.le hbar.le
  intro ξ hξ
  change ξ ≤ 0 at hξ
  have hvar := varSol_zero_nonneg_of_nonneg (α := fun y => α (max y (-1)))
    (β := fun y => β (max y (-1))) hβ0 (x := -ξ - 1) (by linarith)
  have hx : -1 ≤ -ξ - 1 := by linarith
  have he := heq hx
  dsimp only [w] at he
  rw [show -(-ξ - 1) - 1 = ξ by ring] at he
  change 0 ≤ m + D.q0 .minus ξ t p
  exact hvar.trans_eq he.symm
theorem finalPieces_companion_nonneg
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ ξ ∈ layerDomain side, 0 ≤ (finalPieces i4 fixed remaining).mu side (P.x0 t) t +
      (finalPieces i4 fixed remaining).q0 side ξ t p := by
  cases side with
  | minus =>
    intro ξ hξ
    exact finalCompanion_nonneg_minus i4 fixed remaining hp ξ hξ
  | plus =>
    intro ξ hξ
    exact finalCompanion_nonneg_plus i4 fixed remaining hp ξ hξ
end Rev128SecondOrderBarrier
