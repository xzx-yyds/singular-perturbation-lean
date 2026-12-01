import SingularPerturbation.SecondOrder.Rev128SecMassAE
import SingularPerturbation.SecondOrder.Rev128SecQ0Tail

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem hasDerivAt_curve {F : ℝ → ℝ → ℝ} {c_t c_p : ℝ} {t : ℝ} {g : ℝ → ℝ}
    (hC1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => F z.1 z.2) (t, g t))
    (hft : HasDerivAt (fun s => F s (g t)) c_t t)
    (hfp : HasDerivAt (fun q => F t q) c_p (g t))
    (hg : HasDerivAt g (deriv g t) t) :
    HasDerivAt (fun s => F s (g s)) (c_t + deriv g t * c_p) t := by
  have hfd : HasFDerivAt (fun z : ℝ × ℝ => F z.1 z.2)
      (fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) (t, g t) :=
    ((hC1.differentiableAt (by norm_num))).hasFDerivAt
  have hcurve : HasDerivAt (fun s : ℝ => (s, g s)) ((1 : ℝ), deriv g t) t :=
    (hasDerivAt_id t).prodMk hg
  have hcomp := hfd.comp_hasDerivAt (x := t) hcurve
  have h1 : (fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) ((1 : ℝ), 0) = c_t := by
    have ha : HasDerivAt (fun s : ℝ => (s, g t)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (g t))
    have hb : HasDerivAt (fun s : ℝ => F s (g t))
        ((fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) ((1 : ℝ), 0)) t := by
      simpa only [Function.comp_def] using hfd.comp_hasDerivAt (x := t) ha
    exact hb.unique hft
  have h2 : (fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) ((0 : ℝ), 1) = c_p := by
    have ha : HasDerivAt (fun q : ℝ => (t, q)) ((0 : ℝ), (1 : ℝ)) (g t) :=
      (hasDerivAt_const (g t) t).prodMk (hasDerivAt_id (g t))
    have hb : HasDerivAt (fun q : ℝ => F t q)
        ((fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) ((0 : ℝ), 1)) (g t) := by
      simpa only [Function.comp_def] using hfd.comp_hasDerivAt (x := g t) ha
    exact hb.unique hfp
  have hsplit : ((1 : ℝ), deriv g t) = ((1 : ℝ), (0 : ℝ)) + deriv g t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : (fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, g t)) ((1 : ℝ), deriv g t)
      = c_t + deriv g t * c_p := by
    rw [hsplit, map_add, map_smul, h1, h2, smul_eq_mul]
  have hfun : ((fun z : ℝ × ℝ => F z.1 z.2) ∘ fun s : ℝ => (s, g s)) = fun s => F s (g s) := rfl
  rw [hfun, hval] at hcomp
  exact hcomp
theorem contDiffAt_Q0cand_slice (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) (t : ℝ) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => Q0cand P φm φp side ξ z.1 z.2) (t, p₀ t) := by
  have h3 := Q0cand_contDiffAt i (side := side) hξ (i.tr.in_interval t)
  exact h3.comp (x := (t, p₀ t)) (f := fun z : ℝ × ℝ => (ξ, (z.1, z.2)))
    (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))
theorem QcandField_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => QcandField P φm φp p₀ side ξ s)
      (q0T P φm φp side (p₀ t) ξ t
        + deriv p₀ t * familyP (Q0cand P φm φp side) ξ t (p₀ t)) t := by
  have ht := i.tr.in_interval t
  have hlo : φm (P.x0 t) t < p₀ t := ht.1
  have hhi : p₀ t < φp (P.x0 t) t := ht.2
  have hC1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Q0cand P φm φp side ξ z.1 z.2) (t, p₀ t) :=
    (contDiffAt_Q0cand_slice i side hξ t).of_le (by norm_num)
  have hft := Q0_sliceT_hasDerivAt i side hξ ⟨hlo, hhi⟩
  have hfp := Q0cand_slice_hasDerivAt i hlo hhi hξ
  have hp0 : HasDerivAt p₀ (deriv p₀ t) t :=
    ((contDiff_p0 i).differentiable (by norm_num) t).hasDerivAt
  have h := hasDerivAt_curve hC1 hft hfp hp0
  simpa only [QcandField] using h
theorem exists_layer_tail_data (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ q q' d r : ℝ, 0 < q ∧ 0 < q' ∧
      (∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) ∧ 0 < d ∧ 0 < r ∧
      (∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t) ∧
      (∀ (side : Side) (t p : ℝ), |p - p₀ t| < r →
        d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) := by
  obtain ⟨q, q', hq, hq', hleft, hright⟩ := exists_gap_all i
  obtain ⟨d, rφ, hd, hrφ, hminus, hplus⟩ := Phi0_lower_cand i
  obtain ⟨rt, hrt, htube⟩ := tube_inside_cand i
  refine ⟨q, q', d, min rt rφ, hq, hq', fun t => ⟨hleft t, hright t⟩, hd,
    lt_min hrt hrφ, ?_, ?_⟩
  · intro t p hp
    exact htube t p (lt_of_lt_of_le hp (min_le_left _ _))
  · intro side t p hp
    have hle : min rt rφ ≤ rφ := min_le_right _ _
    have h := lt_of_lt_of_le hp hle
    cases side
    · exact hminus t p h
    · exact hplus t p h
theorem exp_bound_mono {f : ℝ} {ξ κ κ' C C' : ℝ} (hκ' : κ' ≤ κ) (hC : 0 ≤ C) (hCC : C ≤ C')
    (h : |f| ≤ C * Real.exp (-κ * |ξ|)) :
    |f| ≤ C' * Real.exp (-κ' * |ξ|) := by
  refine h.trans ?_
  have hexp : Real.exp (-κ * |ξ|) ≤ Real.exp (-κ' * |ξ|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
  exact mul_le_mul hCC hexp (Real.exp_pos _).le (le_trans hC hCC)
theorem exists_QcandField_t_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
        |deriv (fun s => QcandField P φm φp p₀ side ξ s) t|
          ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data i
  obtain ⟨Cq, κq, hCq, hκq, hqT⟩ := exists_q0T_tail i hq hq' hgap hd htube hPhi
  obtain ⟨Cv, κv, hCv, hκv, hvP⟩ := exists_familyP_Q0cand_tail i hq hq' hgap hd htube hPhi
  obtain ⟨B, hB, hBd⟩ := p0_deriv_bound i (contDiff_p0 i)
  set κ : ℝ := min κq κv with hκdef
  have hκ : 0 < κ := lt_min hκq hκv
  have hκq' : κ ≤ κq := min_le_left _ _
  have hκv' : κ ≤ κv := min_le_right _ _
  refine ⟨Cq + B * Cv + 1, κ, by positivity, hκ, ?_⟩
  intro side ξ t hξ
  have hzero : |p₀ t - p₀ t| < r := by simpa using hr
  have hmin : |p₀ t - p₀ t| < min r (min (q / 2) (q' / 2)) := by
    rw [sub_self, abs_zero]
    exact lt_min hr (lt_min (by linarith) (by linarith))
  rw [(QcandField_hasDerivAt_t i side hξ).deriv]
  have h1 : |q0T P φm φp side (p₀ t) ξ t| ≤ Cq * Real.exp (-κ * |ξ|) :=
    exp_bound_mono hκq' hCq.le le_rfl (hqT side t ξ (p₀ t) hξ hmin)
  have hzero2 : |p₀ t - p₀ t| < min (q / 2) (q' / 2) := by
    rw [sub_self, abs_zero]
    exact lt_min (by linarith) (by linarith)
  have h2a : |familyP (Q0cand P φm φp side) ξ t (p₀ t)| ≤ Cv * Real.exp (-κv * |ξ|) := by
    have h := hvP side t ξ (p₀ t) hξ hzero hzero2 0 (by norm_num)
    have hfun : familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) 0 0 0 ξ t (p₀ t)
        = familyP (Q0cand P φm φp side) ξ t (p₀ t) := by
      simp [familyJet]
    rwa [hfun] at h
  have h2 : |familyP (Q0cand P φm φp side) ξ t (p₀ t)| ≤ Cv * Real.exp (-κ * |ξ|) :=
    exp_bound_mono hκv' hCv.le le_rfl h2a
  have h3 : |deriv p₀ t * familyP (Q0cand P φm φp side) ξ t (p₀ t)|
      ≤ (B * Cv) * Real.exp (-κ * |ξ|) := by
    rw [abs_mul]
    calc |deriv p₀ t| * |familyP (Q0cand P φm φp side) ξ t (p₀ t)|
        ≤ B * (Cv * Real.exp (-κ * |ξ|)) :=
          mul_le_mul (hBd t) h2 (abs_nonneg _) hB
      _ = (B * Cv) * Real.exp (-κ * |ξ|) := by ring
  have hnn : (0 : ℝ) ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
  calc |q0T P φm φp side (p₀ t) ξ t
        + deriv p₀ t * familyP (Q0cand P φm φp side) ξ t (p₀ t)|
      ≤ |q0T P φm φp side (p₀ t) ξ t|
        + |deriv p₀ t * familyP (Q0cand P φm φp side) ξ t (p₀ t)| := abs_add_le _ _
    _ ≤ Cq * Real.exp (-κ * |ξ|) + (B * Cv) * Real.exp (-κ * |ξ|) := add_le_add h1 h3
    _ = (Cq + B * Cv) * Real.exp (-κ * |ξ|) := by ring
    _ ≤ (Cq + B * Cv + 1) * Real.exp (-κ * |ξ|) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        linarith
theorem familyXi_Q0cand_slice_p_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    HasDerivAt (fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q)
      (familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p) p := by
  have hJ : UniqueDiffWithinAt ℝ (layerDomain side) ξ := layerDomain_uniqueDiff side hξ
  have h3 : ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (ξ, (t, p)) := Q0cand_contDiffAt i hξ ⟨hlo, hhi⟩
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
      Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p)) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hFF : HasFDerivAt
      (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2))
      (fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2))
        (ξ, (t, p))) (ξ, (t, p)) :=
    (h2.differentiableAt (by norm_num)).hasFDerivAt

  have hg : HasFDerivAt (fun w : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) w)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2))
        (ξ, (t, p))).flip ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (ξ, (t, p)) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (ξ, (t, p)))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using h0
  have hcurve : HasDerivAt (fun q : ℝ => (ξ, (t, q))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) p :=
    (hasDerivAt_const p ξ).prodMk ((hasDerivAt_const p t).prodMk (hasDerivAt_id p))
  have hgt := hg.comp_hasDerivAt (x := p) hcurve

  have hev : (fun q : ℝ =>
        (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) (ξ, (t, q)))
          ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =ᶠ[𝓝 p]
      (fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q) := by
    filter_upwards [Ioi_mem_nhds hlo, Iio_mem_nhds hhi] with q h1 h2
    have hd : DifferentiableAt ℝ (fun z : ℝ × (ℝ × ℝ) =>
        Q0cand P φm φp side z.1 z.2.1 z.2.2) (ξ, (t, q)) :=
      (Q0cand_contDiffAt i hξ ⟨h1, h2⟩).differentiableAt (by norm_num)
    exact (familyXi_eq_fderiv hJ hd).symm
  have hcurveEq : HasDerivAt (fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q)
      (((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
            Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p))).flip
          ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) p :=
    hgt.congr_of_eventuallyEq hev.symm

  have hflip : (((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
          Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p))).flip
        ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))))
      = ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
            Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p)))
          ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp only [ContinuousLinearMap.flip_apply]
  have hsymm := h3.isSymmSndFDerivAt (𝕜 := ℝ) (n := 3) (by norm_num)
  have hswap : ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
          Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p)))
        ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      = ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
            Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p)))
          ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := hsymm _ _
  have hg2 : HasFDerivAt (fun w : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) w)
          ((0 : ℝ), ((0 : ℝ), (1 : ℝ))))
      ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2))
        (ξ, (t, p))).flip ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) (ξ, (t, p)) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) (ξ, (t, p)))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using h0
  have hfpval : familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p
      = ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
            Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p)))
          ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    have hcongr : ∀ y ∈ layerDomain side,
        (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) (y, (t, p)))
            ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
          = familyP (Q0cand P φm φp side) y t p := by
      intro y hy
      have hd : DifferentiableAt ℝ (fun z : ℝ × (ℝ × ℝ) =>
          Q0cand P φm φp side z.1 z.2.1 z.2.2) (y, (t, p)) :=
        (Q0cand_contDiffAt i hy ⟨hlo, hhi⟩).differentiableAt (by norm_num)
      exact (familyP_eq_fderiv hd).symm
    have hstep : familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p
        = derivWithin (fun y => (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
            Q0cand P φm φp side z.1 z.2.1 z.2.2) (y, (t, p)))
              ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) (layerDomain side) ξ := by
      simp only [familyXi]
      exact (derivWithin_congr hcongr (hcongr ξ hξ)).symm
    have hdaxis : DifferentiableAt ℝ (fun w : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) w)
          ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) (ξ, (t, p)) := hg2.differentiableAt
    rw [hstep, derivWithin_eq_deriv_of_differentiableAt hJ (differentiableAt_axis hdaxis),
      deriv_axis_eq_fderiv hdaxis,
      show fderiv ℝ (fun w : ℝ × (ℝ × ℝ) =>
          (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2) w)
            ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) (ξ, (t, p))
        = ((fderiv ℝ (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) =>
              Q0cand P φm φp side z.1 z.2.1 z.2.2)) (ξ, (t, p))).flip
            ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) from hg2.fderiv,
      ContinuousLinearMap.flip_apply]
  refine hcurveEq.congr_deriv ?_
  rw [hflip, hswap, ← hfpval]
theorem contDiffAt_familyXi_slice (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {r : ℝ} (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) (t : ℝ) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ =>
      familyXi (layerDomain side) (Q0cand P φm φp side) ξ z.1 z.2) (t, p₀ t) := by
  have hxi1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      familyXi (layerDomain side) (Q0cand P φm φp side) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    (Q0cand_familyClass i htube side).xi_c1
  have hincl : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (ξ, (z.1, z.2))) (parameterDomain p₀ r) := by
    fun_prop
  have h2v : ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
      familyXi (layerDomain side) (Q0cand P φm φp side) ξ z.1 z.2)
      (parameterDomain p₀ r) := by
    have h := hxi1.comp hincl (fun z hz => ⟨hξ, hz⟩)
    simpa only [Function.comp_def] using h
  have hp0c : Continuous p₀ := (contDiff_p0 i).continuous
  have hopen : IsOpen (parameterDomain p₀ r) := by
    have hcont : Continuous (fun z : ℝ × ℝ => |z.2 - p₀ z.1|) :=
      (continuous_snd.sub (hp0c.comp continuous_fst)).abs
    simpa only [parameterDomain] using isOpen_lt hcont continuous_const
  refine h2v.contDiffAt (hopen.mem_nhds ?_)
  show |p₀ t - p₀ t| < r
  simpa using hr
theorem familyXi_Q0cand_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {r : ℝ} (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s (p₀ s))
      (q0Wxi P φm φp side (p₀ t) t ξ
        + deriv p₀ t * familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)) t := by
  have hC1 := contDiffAt_familyXi_slice i side hr htube hξ t
  have ht := i.tr.in_interval t
  have hft : HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s (p₀ t))
      (q0Wxi P φm φp side (p₀ t) t ξ) t := by
    simpa only [q0Wxi, q0At, q0W, q0R] using Q0xi_t_hasDerivAt i side hξ ht
  have hfp := familyXi_Q0cand_slice_p_hasDerivAt i side hξ ht.1 ht.2
  have hp0 : HasDerivAt p₀ (deriv p₀ t) t :=
    ((contDiff_p0 i).differentiable (by norm_num) t).hasDerivAt
  exact hasDerivAt_curve hC1 hft hfp hp0
theorem exists_familyXi_Q0cand_t_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |deriv (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s (p₀ s)) t|
        ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data i
  obtain ⟨Cq, κq, hCq, hκq, hqT⟩ := exists_q0T_tail i hq hq' hgap hd htube hPhi
  obtain ⟨Cv, κv, hCv, hκv, hvP⟩ := exists_familyP_Q0cand_tail i hq hq' hgap hd htube hPhi
  obtain ⟨C0, κ0, hC0, hκ0, hQ0⟩ := exists_Q0cand_tail i hq hq' hgap
  obtain ⟨MPm, hMPm0, hMPm⟩ := exists_psiTilde_t_bound i .minus
  obtain ⟨MPp, hMPp0, hMPp⟩ := exists_psiTilde_t_bound i .plus
  obtain ⟨MAm, hMAm0, hMAm⟩ := exists_coef_value_bound i .minus
  obtain ⟨MAp, hMAp0, hMAp⟩ := exists_coef_value_bound i .plus
  obtain ⟨B, hB, hBd⟩ := p0_deriv_bound i (contDiff_p0 i)
  set MP : ℝ := max MPm MPp with hMPdef
  set MA : ℝ := max MAm MAp with hMAdef
  have hMP : 0 ≤ MP := le_trans hMPm0 (le_max_left _ _)
  have hMA : 0 ≤ MA := le_trans hMAm0 (le_max_left _ _)
  have hMPh : ∀ (side : Side) (kk t' : ℝ),
      outer φm φp side (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
        |deriv (fun s' => psiTilde P φm φp side kk s') t'| ≤ MP * |kk| := by
    intro side kk t' hh
    cases side
    · exact (hMPm kk t' hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hMPp kk t' hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hMAh : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPair P side (u, t)| ≤ MA := by
    intro side t u hu
    cases side
    · exact (hMAm t u hu).trans (le_max_left _ _)
    · exact (hMAp t u hu).trans (le_max_right _ _)
  set κ : ℝ := min (min κq κ0) κv with hκdef
  have hκ : 0 < κ := lt_min (lt_min hκq hκ0) hκv
  have hκq' : κ ≤ κq := le_trans (min_le_left _ _) (min_le_left _ _)
  have hκ0' : κ ≤ κ0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hκv' : κ ≤ κv := min_le_right _ _
  refine ⟨MA * Cq + MP * C0 + B * (MA * Cv) + 1, κ, by positivity, hκ, ?_⟩
  intro side ξ t hξ

  have ht := i.tr.in_interval t
  have hamp : q0W P φm φp side t ξ (p₀ t) ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ
  have hWxi : |q0Wxi P φm φp side (p₀ t) t ξ|
      ≤ (MA * Cq) * Real.exp (-κq * |ξ|) + (MP * C0) * Real.exp (-κ0 * |ξ|) := by
    have hA : |q0At P φm φp side t ξ (p₀ t)| ≤ MA :=
      hMAh side t _ (Ioo_subset_Icc_self hamp)
    have hqTb : |q0T P φm φp side (p₀ t) ξ t| ≤ Cq * Real.exp (-κq * |ξ|) := by
      refine hqT side t ξ (p₀ t) hξ ?_
      rw [sub_self, abs_zero]
      exact lt_min hr (lt_min (by linarith) (by linarith))
    have h1 : |q0T P φm φp side (p₀ t) ξ t * q0At P φm φp side t ξ (p₀ t)|
        ≤ (MA * Cq) * Real.exp (-κq * |ξ|) := by
      rw [abs_mul]
      calc |q0T P φm φp side (p₀ t) ξ t| * |q0At P φm φp side t ξ (p₀ t)|
          ≤ (Cq * Real.exp (-κq * |ξ|)) * MA :=
            mul_le_mul hqTb hA (abs_nonneg _) (by positivity)
        _ = (MA * Cq) * Real.exp (-κq * |ξ|) := by ring
    have hR : |q0R P φm φp side (p₀ t) ξ t| ≤ (MP * C0) * Real.exp (-κ0 * |ξ|) := by
      have h1 := q0R_abs_le (MP := MP) i side (hMPh side) hamp
      have h2 : |Q0cand P φm φp side ξ t (p₀ t)| ≤ C0 * Real.exp (-κ0 * |ξ|) := by
        refine hQ0 side t ξ (p₀ t) hξ ?_
        rw [sub_self, abs_zero]
        exact lt_min (by linarith) (by linarith)
      calc |q0R P φm φp side (p₀ t) ξ t| ≤ MP * |Q0cand P φm φp side ξ t (p₀ t)| := h1
        _ ≤ MP * (C0 * Real.exp (-κ0 * |ξ|)) := mul_le_mul_of_nonneg_left h2 hMP
        _ = (MP * C0) * Real.exp (-κ0 * |ξ|) := by ring
    have := abs_add_le (q0T P φm φp side (p₀ t) ξ t * q0At P φm φp side t ξ (p₀ t))
      (q0R P φm φp side (p₀ t) ξ t)
    simpa only [q0Wxi] using this.trans (add_le_add h1 hR)

  have hA' : |familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)|
      ≤ (MA * Cv) * Real.exp (-κ * |ξ|) := by
    have h1 : |familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)|
        ≤ MA * |familyP (Q0cand P φm φp side) ξ t (p₀ t)| :=
      familyXi_familyP_Q0cand_abs_le i (fun u hu => hMAh side t u hu) ht.1 ht.2 hξ
    have h2 : |familyP (Q0cand P φm φp side) ξ t (p₀ t)| ≤ Cv * Real.exp (-κv * |ξ|) := by
      have h := hvP side t ξ (p₀ t) hξ (by rw [sub_self, abs_zero]; exact hr)
        (by rw [sub_self, abs_zero]; exact lt_min (by linarith) (by linarith)) 0 (by norm_num)
      have hfun : familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) 0 0 0 ξ t (p₀ t)
          = familyP (Q0cand P φm φp side) ξ t (p₀ t) := by
        simp [familyJet]
      rwa [hfun] at h
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hMA)).trans ?_
    rw [show MA * (Cv * Real.exp (-κv * |ξ|)) = (MA * Cv) * Real.exp (-κv * |ξ|) from by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ]))
      (by positivity)
  have h3 : |deriv p₀ t * familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)|
      ≤ (B * (MA * Cv)) * Real.exp (-κ * |ξ|) := by
    rw [abs_mul]
    calc |deriv p₀ t| * |familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)|
        ≤ B * ((MA * Cv) * Real.exp (-κ * |ξ|)) :=
          mul_le_mul (hBd t) hA' (abs_nonneg _) hB
      _ = (B * (MA * Cv)) * Real.exp (-κ * |ξ|) := by ring
  have hW2 : |q0Wxi P φm φp side (p₀ t) t ξ|
      ≤ (MA * Cq + MP * C0) * Real.exp (-κ * |ξ|) := by
    refine hWxi.trans ?_
    have e1 : Real.exp (-κq * |ξ|) ≤ Real.exp (-κ * |ξ|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
    have e2 : Real.exp (-κ0 * |ξ|) ≤ Real.exp (-κ * |ξ|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
    have h1 : (MA * Cq) * Real.exp (-κq * |ξ|) ≤ (MA * Cq) * Real.exp (-κ * |ξ|) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have h2 : (MP * C0) * Real.exp (-κ0 * |ξ|) ≤ (MP * C0) * Real.exp (-κ * |ξ|) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    calc (MA * Cq) * Real.exp (-κq * |ξ|) + (MP * C0) * Real.exp (-κ0 * |ξ|)
        ≤ (MA * Cq) * Real.exp (-κ * |ξ|) + (MP * C0) * Real.exp (-κ * |ξ|) := add_le_add h1 h2
      _ = (MA * Cq + MP * C0) * Real.exp (-κ * |ξ|) := by ring
  rw [(familyXi_Q0cand_hasDerivAt_t i side hr htube hξ).deriv]
  have hnn : (0 : ℝ) ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
  calc |q0Wxi P φm φp side (p₀ t) t ξ
        + deriv p₀ t * familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)|
      ≤ |q0Wxi P φm φp side (p₀ t) t ξ|
        + |deriv p₀ t * familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)| :=
        abs_add_le _ _
    _ ≤ (MA * Cq + MP * C0) * Real.exp (-κ * |ξ|) + (B * (MA * Cv)) * Real.exp (-κ * |ξ|) :=
        add_le_add hW2 h3
    _ = (MA * Cq + MP * C0 + B * (MA * Cv)) * Real.exp (-κ * |ξ|) := by ring
    _ ≤ (MA * Cq + MP * C0 + B * (MA * Cv) + 1) * Real.exp (-κ * |ξ|) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        linarith
end Rev128SecondOrderBarrier
