import SingularPerturbation.SecondOrder.Rev128SecFamJoint
import SingularPerturbation.SecondOrder.Rev128SecPhiLower2
import SingularPerturbation.SecondOrder.Rev128SecQ0C3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem famQ0_lt {A : ℝ → ℝ} {φ pm : ℝ} (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm)
    {ξ : ℝ} (hξ : ξ ≤ 0) : famQ0 A φ pm ξ p < pm - φ := by
  have hψ := h.famPsi_neg hp
  have hy : ξ + famPsi A φ pm p < 0 := by linarith
  have hy0 : ξ + famPsi A φ pm p ∈ Iic (0 : ℝ) := mem_Iic.mpr hy.le
  have hu := h.famInv_mem hy0
  have hΨu : famPsi A φ pm (famInv A φ pm (ξ + famPsi A φ pm p)) = ξ + famPsi A φ pm p :=
    h.famPsi_famInv hy0
  have hlt : famInv A φ pm (ξ + famPsi A φ pm p) < pm := by
    by_contra hcon
    have hge : pm ≤ famInv A φ pm (ξ + famPsi A φ pm p) := not_lt.mp hcon
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hmono := h.famPsi_strictMonoOn ⟨hp.1, hp.2.le⟩ hu (by linarith [hp.2, hlt])
      rw [hΨu] at hmono
      linarith
    · rw [← heq] at hΨu
      rw [FamCore.famPsi_self] at hΨu
      linarith
  have : famQ0 A φ pm ξ p = famInv A φ pm (ξ + famPsi A φ pm p) - φ := rfl
  rw [this]
  linarith
noncomputable def natCoord : Side → ℝ → ℝ
  | .minus => fun s => s
  | .plus => fun s => -s
theorem natCoord_mem_Ioo (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t p : ℝ}
    (hp : p ∈ Ioo (phiTrace P φm φp side t) (pmTrace P φm φp side t)) :
    natCoord side p ∈ Ioo P.stateLo P.stateHi := by
  have hφm := rangeM i t
  have hφp := rangeP i t
  have hp' := hp
  cases side with
  | minus =>
    simp only [phiTrace, pmTrace, traceM, traceP, natCoord] at hp' ⊢
    exact ⟨by linarith [hp'.1, hφm.1], by linarith [hp'.2, hφp.2]⟩
  | plus =>
    simp only [phiTrace, pmTrace, traceM, traceP, natCoord] at hp' ⊢
    exact ⟨by linarith [hp'.2, hφm.1], by linarith [hp'.1, hφp.2]⟩
theorem invPhi_lift (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {s₀ t₀ a : ℝ}
    (hi : s₀ ∈ Ioc (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀))
    (hs : natCoord side s₀ ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 3 (fun q : ℝ × (ℝ × ℝ) =>
      (Diplom.FF (famCoeff P side q.2.2) (phiTrace P φm φp side q.2.2) q.1)⁻¹) (s₀, (a, t₀)) := by
  have hpos : 0 < Diplom.FF (famCoeff P side t₀) (phiTrace P φm φp side t₀) s₀ :=
    (famCore_side i side t₀).phi_pos hi
  cases side with
  | minus =>
    refine lift_param (f := fun z : ℝ × ℝ =>
      (∫ u in (outer φm φp .minus (P.x0 z.2) z.2)..z.1, sideCoeff P .minus z.2 u)⁻¹) ?_
    exact invPhi_contDiffAt i .minus hs (ne_of_gt hpos)
  | plus =>
    have hpos' : 0 < ∫ u in (outer φm φp .plus (P.x0 t₀) t₀)..(-s₀), sideCoeff P .plus t₀ u := by
      have h : 0 < Diplom.FF (reflCoeff (sideCoeff P .plus t₀)) (-(traceP P φp t₀)) s₀ := hpos
      rw [FF_reflCoeff] at h
      simpa only [Diplom.FF, traceP, outer] using h
    have h := invPhi_contDiffAt i .plus (v₀ := -s₀) hs (ne_of_gt hpos')
    have h2 := h.comp (x := (s₀, (a, t₀))) (f := fun q : ℝ × (ℝ × ℝ) => (-q.1, q.2.2))
      (by fun_prop)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun q => ?_))
    change (Diplom.FF (reflCoeff (sideCoeff P .plus q.2.2)) (-(traceP P φp q.2.2)) q.1)⁻¹
      = (∫ u in (outer φm φp .plus (P.x0 q.2.2) q.2.2)..(-q.1), sideCoeff P .plus q.2.2 u)⁻¹
    rw [FF_reflCoeff]
    simp only [Diplom.FF, traceP, outer]
theorem famQ0_side_contDiffAt_neg (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ₀ t₀ p : ℝ} (hξ : ξ₀ ≤ 0)
    (hp : p ∈ Ioo (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀)) :
    ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) =>
      famQ0 (famCoeff P side z.2.1) (phiTrace P φm φp side z.2.1) (pmTrace P φm φp side z.2.1)
        z.1 z.2.2) (ξ₀, (t₀, p)) := by
  have hcore : ∀ t, FamCore (famCoeff P side t) (phiTrace P φm φp side t)
      (pmTrace P φm φp side t) := fun t => famCore_side i side t
  have hφ3 : ContDiffAt ℝ 3 (phiTrace P φm φp side) t₀ := by
    cases side with
    | minus => exact (outer_trace_contDiff i .minus).contDiffAt
    | plus => exact (outer_trace_contDiff i .plus).contDiffAt.neg
  have hpm3 : ContDiffAt ℝ 3 (pmTrace P φm φp side) t₀ := by
    cases side with
    | minus => exact (outer_trace_contDiff i .plus).contDiffAt
    | plus => exact (outer_trace_contDiff i .minus).contDiffAt.neg
  set u₀ : ℝ := phiTrace P φm φp side t₀ +
    famQ0 (famCoeff P side t₀) (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀) ξ₀ p
    with hu₀
  have huI : u₀ ∈ Ioo (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀) := by
    have hmem := (hcore t₀).famQ0_mem hp hξ
    have hlt := famQ0_lt (hcore t₀) hp hξ
    rw [hu₀]
    exact ⟨by linarith [hmem.1], by linarith⟩
  have hcu : u₀ ≤ p := by
    have hle := (hcore t₀).famQ0_le hp hξ
    rw [hu₀]
    linarith
  have hΨeq : famPsi (famCoeff P side t₀) (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀) u₀
      = ξ₀ + famPsi (famCoeff P side t₀) (phiTrace P φm φp side t₀)
        (pmTrace P φm φp side t₀) p := by
    have harg : ξ₀ + famPsi (famCoeff P side t₀) (phiTrace P φm φp side t₀)
        (pmTrace P φm φp side t₀) p ∈ Iic (0 : ℝ) := by
      have hneg := (hcore t₀).famPsi_neg hp
      exact mem_Iic.mpr (by linarith)
    have hinv : u₀ = famInv (famCoeff P side t₀) (phiTrace P φm φp side t₀)
        (pmTrace P φm φp side t₀)
        (ξ₀ + famPsi (famCoeff P side t₀) (phiTrace P φm φp side t₀)
          (pmTrace P φm φp side t₀) p) := by
      rw [hu₀]
      simp only [famQ0]
      ring
    rw [hinv]
    exact (hcore t₀).famPsi_famInv harg
  have hInvPhi : ∀ s ∈ Icc u₀ p, ContDiffAt ℝ 3 (fun q : ℝ × (ℝ × ℝ) =>
      (Diplom.FF (famCoeff P side q.2.2) (phiTrace P φm φp side q.2.2) q.1)⁻¹) (s, (u₀, t₀)) := by
    intro s hsI
    have hsp : s ∈ Ioo (phiTrace P φm φp side t₀) (pmTrace P φm φp side t₀) :=
      ⟨by linarith [hsI.1, huI.1], by linarith [hsI.2, hp.2]⟩
    exact invPhi_lift i side ⟨hsp.1, hsp.2.le⟩ (natCoord_mem_Ioo i side hsp)
  have hInvPhiC : ContDiffAt ℝ 3 (fun q : ℝ × (ℝ × ℝ) =>
      (Diplom.FF (famCoeff P side q.2.2) (phiTrace P φm φp side q.2.2) q.1)⁻¹) (p, (p, t₀)) :=
    invPhi_lift i side ⟨hp.1, hp.2.le⟩ (natCoord_mem_Ioo i side hp)
  exact famQ0_contDiffAt (A := famCoeff P side) (φ := phiTrace P φm φp side)
    (pm := pmTrace P φm φp side) (ξ₀ := ξ₀) (t₀ := t₀) (c := p) (u₀ := u₀)
    hcore hφ3 hpm3 hInvPhi hInvPhiC hp huI hcu hΨeq
theorem Q0cand_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {ξ₀ t₀ p : ℝ} (hξ : ξ₀ ∈ layerDomain side)
    (htube : traceM P φm t₀ < p ∧ p < traceP P φp t₀) :
    ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (ξ₀, (t₀, p)) := by
  cases side with
  | minus =>
    have hp : p ∈ Ioo (phiTrace P φm φp .minus t₀) (pmTrace P φm φp .minus t₀) := htube
    refine (famQ0_side_contDiffAt_neg i .minus hξ hp).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (fun z => rfl)
  | plus =>
    have hξ' : -ξ₀ ≤ 0 := by
      have h0 : (0 : ℝ) ≤ ξ₀ := hξ
      linarith
    have htb := htube
    simp only [traceM, traceP] at htb
    have hp : (-p) ∈ Ioo (phiTrace P φm φp .plus t₀) (pmTrace P φm φp .plus t₀) := by
      simp only [phiTrace, pmTrace, traceM, traceP]
      exact ⟨by linarith [htb.2], by linarith [htb.1]⟩
    have h := famQ0_side_contDiffAt_neg i .plus (ξ₀ := -ξ₀) (t₀ := t₀) (p := -p) hξ' hp
    have h2 := (h.comp (x := (ξ₀, (t₀, p))) (f := fun z : ℝ × (ℝ × ℝ) =>
      (-z.1, (z.2.1, -z.2.2))) (by fun_prop)).neg
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => ?_))
    simp only [Function.comp_apply, Q0cand, famCoeff, phiTrace, pmTrace, traceM, traceP]
theorem Q0cand_parameter_regular (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ side, ContDiffOn ℝ 3
      (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  obtain ⟨r, hr, htube⟩ := tube_inside_cand i
  refine ⟨r, hr, fun side => ?_⟩
  rintro ⟨ξ, t, p⟩ ⟨hξ, hp⟩
  exact (Q0cand_contDiffAt i hξ (htube t p hp)).contDiffWithinAt
theorem derivWithin_eq_deriv_of_differentiableAt {f : ℝ → ℝ} {J : Set ℝ} {x : ℝ}
    (hx : UniqueDiffWithinAt ℝ J x) (hf : DifferentiableAt ℝ f x) :
    derivWithin f J x = deriv f x :=
  (hf.hasDerivAt.hasDerivWithinAt).derivWithin hx
theorem hasDerivAt_axis {G : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hG : DifferentiableAt ℝ G z) :
    HasDerivAt (fun y : ℝ => G (y, (z.2.1, z.2.2))) (fderiv ℝ G z (1, (0, 0))) z.1 := by
  have hinj : HasDerivAt (fun y : ℝ => (y, (z.2.1, z.2.2))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk ((hasDerivAt_const z.1 z.2.1).prodMk
      (hasDerivAt_const z.1 z.2.2))
  exact hG.hasFDerivAt.comp_hasDerivAt z.1 hinj
theorem deriv_axis_eq_fderiv {G : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hG : DifferentiableAt ℝ G z) :
    deriv (fun y : ℝ => G (y, (z.2.1, z.2.2))) z.1 = fderiv ℝ G z (1, (0, 0)) :=
  (hasDerivAt_axis hG).deriv
theorem differentiableAt_axis {G : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hG : DifferentiableAt ℝ G z) :
    DifferentiableAt ℝ (fun y : ℝ => G (y, (z.2.1, z.2.2))) z.1 := by
  have hg : DifferentiableAt ℝ (fun y : ℝ => (y, (z.2.1, z.2.2))) z.1 := by fun_prop
  exact hG.comp z.1 hg
theorem familyXi_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)} {J : Set ℝ}
    (hJ : UniqueDiffWithinAt ℝ J z.1) (hF : DifferentiableAt ℝ F z) :
    familyXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2 = fderiv ℝ F z (1, (0, 0)) := by
  have h₁ : derivWithin (fun y : ℝ => F (y, (z.2.1, z.2.2))) J z.1
      = fderiv ℝ F z (1, (0, 0)) :=
    (derivWithin_eq_deriv_of_differentiableAt hJ (differentiableAt_axis hF)).trans
      (deriv_axis_eq_fderiv hF)
  simpa only [familyXi] using h₁
theorem familyXiXi_eq_fderiv2 {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)} {J : Set ℝ}
    (hJu : UniqueDiffOn ℝ J) (hz : z.1 ∈ J)
    (hdiff : ∀ y ∈ J, DifferentiableAt ℝ F (y, (z.2.1, z.2.2)))
    (hd2 : DifferentiableAt ℝ (fun w => fderiv ℝ F w (1, (0, 0))) z) :
    familyXiXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2
      = fderiv ℝ (fun w => fderiv ℝ F w (1, (0, 0))) z (1, (0, 0)) := by
  have hcongr : ∀ y ∈ J, familyXi J (fun ξ t p => F (ξ, (t, p))) y z.2.1 z.2.2
      = fderiv ℝ F (y, (z.2.1, z.2.2)) (1, (0, 0)) :=
    fun y hy => familyXi_eq_fderiv (hJu y hy) (hdiff y hy)
  have hstep : familyXiXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2
      = derivWithin (fun y => fderiv ℝ F (y, (z.2.1, z.2.2)) (1, (0, 0))) J z.1 := by
    simp only [familyXiXi, familyXi]
    exact derivWithin_congr (fun y hy => hcongr y hy) (hcongr z.1 hz)
  rw [hstep]
  have hdG : DifferentiableAt ℝ (fun y : ℝ => fderiv ℝ F (y, (z.2.1, z.2.2)) (1, (0, 0))) z.1 :=
    differentiableAt_axis hd2
  rw [derivWithin_eq_deriv_of_differentiableAt (hJu z.1 hz) hdG, deriv_axis_eq_fderiv hd2]
theorem Q0cand_familyClass (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    FamilyClass (layerDomain side) p₀ r (Q0cand P φm φp side) := by
  set J : Set ℝ := layerDomain side with hJ
  set F : ℝ × (ℝ × ℝ) → ℝ := fun z => Q0cand P φm φp side z.1 z.2.1 z.2.2 with hFx
  have hJu : UniqueDiffOn ℝ J := by
    cases side with
    | minus => simpa only [hJ, layerDomain] using uniqueDiffOn_Iic (0 : ℝ)
    | plus => simpa only [hJ, layerDomain] using uniqueDiffOn_Ici (0 : ℝ)
  have h3 : ∀ z ∈ J ×ˢ parameterDomain p₀ r, ContDiffAt ℝ 3 F z := by
    rintro ⟨ξ, t, p⟩ ⟨hξ, hp⟩
    exact Q0cand_contDiffAt i hξ (htube t p hp)
  have hfd : ∀ z ∈ J ×ˢ parameterDomain p₀ r, DifferentiableAt ℝ F z := fun z hz =>
    (h3 z hz).differentiableAt (by norm_num)
  have hfd2 : ∀ z ∈ J ×ˢ parameterDomain p₀ r,
      DifferentiableAt ℝ (fun w => fderiv ℝ F w (1, (0, 0))) z := fun z hz =>
    (((h3 z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1, (0 : ℝ), (0 : ℝ))))).differentiableAt (by norm_num)
  have hcd2 : ∀ z ∈ J ×ˢ parameterDomain p₀ r,
      ContDiffAt ℝ 1 (fun w : ℝ × (ℝ × ℝ) =>
        fderiv ℝ (fun v : ℝ × (ℝ × ℝ) => fderiv ℝ F v (1, (0, 0))) w (1, (0, 0))) z :=
    fun z hz => ((((h3 z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1, (0 : ℝ), (0 : ℝ))))).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1, (0 : ℝ), (0 : ℝ))))
  have hxi : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      familyXi J (Q0cand P φm φp side) z.1 z.2.1 z.2.2)
      (J ×ˢ parameterDomain p₀ r) := by
    intro z hz
    have hG : ContDiffAt ℝ 1 (fun w : ℝ × (ℝ × ℝ) => fderiv ℝ F w (1, (0, 0))) z :=
      ((h3 z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1, (0 : ℝ), (0 : ℝ))))
    exact hG.contDiffWithinAt.congr
      (fun w hw => familyXi_eq_fderiv (hJu w.1 hw.1) (hfd w hw))
      (familyXi_eq_fderiv (hJu z.1 hz.1) (hfd z hz))
  have hxixi : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      familyXiXi J (Q0cand P φm φp side) z.1 z.2.1 z.2.2)
      (J ×ˢ parameterDomain p₀ r) := by
    intro z hz
    exact (hcd2 z hz).contDiffWithinAt.congr
      (fun w hw => familyXiXi_eq_fderiv2 (z := w) hJu hw.1
        (fun y _ => hfd (y, w.2) ⟨by assumption, hw.2⟩) (hfd2 w hw))
      (familyXiXi_eq_fderiv2 (z := z) hJu hz.1
        (fun y _ => hfd (y, z.2) ⟨by assumption, hz.2⟩) (hfd2 z hz))
  refine ⟨fun z hz => ((h3 z hz).of_le (by norm_num)).contDiffWithinAt, hxi, ?_, ?_,
    hxixi.continuousOn⟩
  · intro ξ t p hξ hp
    have hz : (ξ, (t, p)) ∈ J ×ˢ parameterDomain p₀ r := ⟨hξ, hp⟩
    have hF : DifferentiableAt ℝ F (ξ, (t, p)) := hfd _ hz
    have h₁ : familyXi J (Q0cand P φm φp side) ξ t p
        = fderiv ℝ F (ξ, (t, p)) (1, (0, 0)) :=
      familyXi_eq_fderiv (hJu ξ hξ) hF
    rw [h₁]
    exact (hasDerivAt_axis hF).hasDerivWithinAt
  · intro ξ t p hξ hp
    have hz : (ξ, (t, p)) ∈ J ×ˢ parameterDomain p₀ r := ⟨hξ, hp⟩
    have hd2 : DifferentiableAt ℝ (fun w : ℝ × (ℝ × ℝ) => fderiv ℝ F w (1, (0, 0)))
        (ξ, (t, p)) := hfd2 _ hz
    have hdG : DifferentiableAt ℝ
        (fun y : ℝ => fderiv ℝ F (y, (t, p)) (1, (0, 0))) ξ := differentiableAt_axis hd2
    have heq : Set.EqOn (fun y : ℝ => familyXi J (Q0cand P φm φp side) y t p)
        (fun y : ℝ => fderiv ℝ F (y, (t, p)) (1, (0, 0))) J :=
      fun y hy => familyXi_eq_fderiv (hJu y hy) (hfd (y, (t, p)) ⟨hy, hp⟩)
    have hdW : DifferentiableWithinAt ℝ
        (fun y : ℝ => familyXi J (Q0cand P φm φp side) y t p) J ξ :=
      DifferentiableWithinAt.congr (s := J) (x := ξ)
        (hdG.differentiableWithinAt (s := J)) heq (heq hξ)
    exact hdW.hasDerivWithinAt
end Rev128SecondOrderBarrier
