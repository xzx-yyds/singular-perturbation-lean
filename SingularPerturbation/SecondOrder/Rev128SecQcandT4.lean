import SingularPerturbation.SecondOrder.Rev128SecQcandT3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Q3fun (P : EquationData) (φm φp : Field) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun w => Q0cand P φm φp side w.1 w.2.1 w.2.2
theorem Q3fun_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffAt ℝ 3 (Q3fun P φm φp side) (ξ, (t, p)) :=
  Q0cand_contDiffAt i hξ htube
theorem familyT_as_fderiv (P : EquationData) (φm φp : Field) (side : Side) {ξ t p : ℝ}
    (hd : DifferentiableAt ℝ (Q3fun P φm φp side) (ξ, (t, p))) :
    (fderiv ℝ (Q3fun P φm φp side) (ξ, (t, p))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
      = familyT (Q0cand P φm φp side) ξ t p := by
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, (s, p))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) t :=
    (hasDerivAt_const t ξ).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, (s, p))) (x := t) hcurve
  simpa only [Function.comp_def, familyT, Q3fun] using h.deriv.symm
theorem familyP_as_fderiv (P : EquationData) (φm φp : Field) (side : Side) {ξ t p : ℝ}
    (hd : DifferentiableAt ℝ (Q3fun P φm φp side) (ξ, (t, p))) :
    (fderiv ℝ (Q3fun P φm φp side) (ξ, (t, p))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
      = familyP (Q0cand P φm φp side) ξ t p := by
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, (t, s))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) p :=
    (hasDerivAt_const p ξ).prodMk ((hasDerivAt_const p t).prodMk (hasDerivAt_id p))
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, (t, s))) (x := p) hcurve
  simpa only [Function.comp_def, familyP, Q3fun] using h.deriv.symm
theorem q0T_eq_Q3 (P : EquationData) (φm φp : Field) (side : Side) {ξ t p : ℝ}
    (hd : DifferentiableAt ℝ (Q3fun P φm φp side) (ξ, (t, p))) :
    q0T P φm φp side p ξ t
      = (fderiv ℝ (Q3fun P φm φp side) (ξ, (t, p))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
  have hd' : DifferentiableAt ℝ (Q0slice P φm φp side p) (ξ, t) :=
    DifferentiableAt.comp (g := Q3fun P φm φp side)
      (f := fun z : ℝ × ℝ => (z.1, (z.2, p))) (ξ, t) hd
      (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const p)))
  have h1 : q0T P φm φp side p ξ t = deriv (fun s => Q0cand P φm φp side ξ s p) t := by
    have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
    have h := hd'.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
    exact h.deriv.symm
  have h2 : deriv (fun s => Q0cand P φm φp side ξ s p) t
      = (fderiv ℝ (Q3fun P φm φp side) (ξ, (t, p))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
    have hcurve : HasDerivAt (fun s : ℝ => (ξ, (s, p))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) t :=
      (hasDerivAt_const t ξ).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, (s, p))) (x := t) hcurve
    exact h.deriv
  rw [h1, h2]
noncomputable def qT3 (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    ℝ × ℝ → ℝ :=
  fun z => (fderiv ℝ (Q3fun P φm φp side) (z.1, (z.2, p₀ z.2)))
    ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
noncomputable def pP3 (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    ℝ × ℝ → ℝ :=
  fun z => (fderiv ℝ (Q3fun P φm φp side) (z.1, (z.2, p₀ z.2)))
    ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
theorem contDiffAt_curve3 (i : SecondBarrierInputsSimple P φm φp p₀ E) (ξ t : ℝ) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1, (z.2, p₀ z.2))) (ξ, t) := by
  have hp : ContDiff ℝ 2 (fun z : ℝ × ℝ => p₀ z.2) :=
    ((contDiff_p0 i).of_le (by norm_num)).comp (by fun_prop)
  exact (contDiff_fst.prodMk (contDiff_snd.prodMk hp)).contDiffAt
theorem qT3_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    ContDiffAt ℝ 2 (qT3 P φm φp p₀ side) (ξ, t) := by
  have ht := i.tr.in_interval t
  have h3 : ContDiffAt ℝ 3 (Q3fun P φm φp side) (ξ, (t, p₀ t)) := Q3fun_contDiffAt i side hξ ht
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (Q3fun P φm φp side)) (ξ, (t, p₀ t)) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hcomp := h2.comp (x := (ξ, t)) (contDiffAt_curve3 i ξ t)
  exact ContDiffAt.clm_apply hcomp contDiffAt_const
theorem pP3_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    ContDiffAt ℝ 2 (pP3 P φm φp p₀ side) (ξ, t) := by
  have ht := i.tr.in_interval t
  have h3 : ContDiffAt ℝ 3 (Q3fun P φm φp side) (ξ, (t, p₀ t)) := Q3fun_contDiffAt i side hξ ht
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (Q3fun P φm φp side)) (ξ, (t, p₀ t)) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hcomp := h2.comp (x := (ξ, t)) (contDiffAt_curve3 i ξ t)
  exact ContDiffAt.clm_apply hcomp contDiffAt_const
theorem V1fun_eventuallyEq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V1fun P φm φp p₀ side =ᶠ[𝓝 (ξ, t)]
      fun z => qT3 P φm φp p₀ side z + deriv p₀ z.2 * pP3 P φm φp p₀ side z := by
  have ht := i.tr.in_interval t
  have h3 : ContDiffAt ℝ 3 (Q3fun P φm φp side) (ξ, (t, p₀ t)) := Q3fun_contDiffAt i side hξ ht
  have hct : Tendsto (fun z : ℝ × ℝ => (z.1, (z.2, p₀ z.2))) (𝓝 (ξ, t)) (𝓝 (ξ, (t, p₀ t))) :=
    (contDiffAt_curve3 i ξ t).continuousAt
  have hev : ∀ᶠ z in 𝓝 (ξ, t),
      ContDiffAt ℝ 3 (Q3fun P φm φp side) (z.1, (z.2, p₀ z.2)) :=
    hct.eventually (h3.eventually (by simp))
  filter_upwards [hev] with z hz
  have hd : DifferentiableAt ℝ (Q3fun P φm φp side) (z.1, (z.2, p₀ z.2)) :=
    hz.differentiableAt (by norm_num)
  have hq := q0T_eq_Q3 P φm φp side hd
  have hpp := familyP_as_fderiv P φm φp side hd
  simp only [V1fun, qT3, pP3, hq, hpp]
theorem V1fun_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    ContDiffAt ℝ 2 (V1fun P φm φp p₀ side) (ξ, t) := by
  have hq := qT3_contDiffAt_two i side (t := t) hξ
  have hp := pP3_contDiffAt_two i side (t := t) hξ
  have hdp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => deriv p₀ z.2) (ξ, t) := by
    have h2 : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) (deriv p₀) := by
      rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
      exact p0_deriv_contDiff (contDiff_p0 i)
    exact (h2.comp (by fun_prop : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.2))).contDiffAt
  have hsum : ContDiffAt ℝ 2
      (fun z => qT3 P φm φp p₀ side z + deriv p₀ z.2 * pP3 P φm φp p₀ side z) (ξ, t) :=
    hq.add (hdp.mul hp)
  exact hsum.congr_of_eventuallyEq (V1fun_eventuallyEq i side (t := t) hξ)
noncomputable def V1xi (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    ℝ × ℝ → ℝ :=
  fun z => (fderiv ℝ (V1fun P φm φp p₀ side) z) ((1 : ℝ), (0 : ℝ))
noncomputable def V2fun (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    ℝ × ℝ → ℝ :=
  fun z => (fderiv ℝ (V1fun P φm φp p₀ side) z) ((0 : ℝ), (1 : ℝ))
theorem V1fun_differentiableAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    DifferentiableAt ℝ (V1fun P φm φp p₀ side) (ξ, t) :=
  (V1fun_contDiffAt_two i side hξ).differentiableAt (by norm_num)
theorem V2fun_contDiffAt_one (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    ContDiffAt ℝ 1 (V2fun P φm φp p₀ side) (ξ, t) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t) :=
    (V1fun_contDiffAt_two i side hξ).fderiv_right (m := 1) (n := 2) (by norm_num)
  exact ContDiffAt.clm_apply h1 contDiffAt_const
theorem V2fun_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V2fun P φm φp p₀ side (ξ, t) = deriv (fun s => V1fun P φm φp p₀ side (ξ, s)) t := by
  have hd : DifferentiableAt ℝ (V1fun P φm φp p₀ side) (ξ, t) :=
    V1fun_differentiableAt i side hξ
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
  exact h.deriv.symm
theorem V1fun_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => V1fun P φm φp p₀ side (ξ, s)) (V2fun P φm φp p₀ side (ξ, t)) t := by
  have hd : DifferentiableAt ℝ (V1fun P φm φp p₀ side) (ξ, t) :=
    V1fun_differentiableAt i side hξ
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
  exact hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
theorem V1xi_eq_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r) (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V1xi P φm φp p₀ side (ξ, t)
      = Acoef P φm φp p₀ side ξ t * V1fun P φm φp p₀ side (ξ, t)
        + q0R P φm φp side (p₀ t) ξ t := by
  have hd : DifferentiableAt ℝ (V1fun P φm φp p₀ side) (ξ, t) :=
    V1fun_differentiableAt i side hξ
  have hcurve : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t)
  have hamb : HasDerivWithinAt (fun y => V1fun P φm φp p₀ side (y, t))
      (V1xi P φm φp p₀ side (ξ, t)) (layerDomain side) ξ :=
    (hd.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, t)) (x := ξ) hcurve).hasDerivWithinAt
  have hu := layerDomain_uniqueDiff side hξ
  have h1 : derivWithin (fun y => V1fun P φm φp p₀ side (y, t)) (layerDomain side) ξ
      = Acoef P φm φp p₀ side ξ t * V1fun P φm φp p₀ side (ξ, t)
        + q0R P φm φp side (p₀ t) ξ t :=
    (V1fun_xi_ode (p₀ := p₀) i side hr htube (t := t) hξ).derivWithin hu
  have h2 : derivWithin (fun y => V1fun P φm φp p₀ side (y, t)) (layerDomain side) ξ
      = V1xi P φm φp p₀ side (ξ, t) := hamb.derivWithin hu
  rw [h1] at h2
  exact h2.symm
theorem V2fun_xi_value (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    (fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) ((1 : ℝ), (0 : ℝ))
      = deriv (fun s => V1xi P φm φp p₀ side (ξ, s)) t := by
  have h2 : ContDiffAt ℝ 2 (V1fun P φm φp p₀ side) (ξ, t) := V1fun_contDiffAt_two i side hξ
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t) :=
    h2.fderiv_right (m := 1) (n := 2) (by norm_num)
  have hFF : HasFDerivAt (fderiv ℝ (V1fun P φm φp p₀ side))
      (fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)) (ξ, t) :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hg : HasFDerivAt (fun w => (fderiv ℝ (V1fun P φm φp p₀ side) w) ((0 : ℝ), (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)).flip ((0 : ℝ), (1 : ℝ)))
      (ξ, t) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (ξ, t))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using h0
  have hg2 : HasFDerivAt (fun w => (fderiv ℝ (V1fun P φm φp p₀ side) w) ((1 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)).flip ((1 : ℝ), (0 : ℝ)))
      (ξ, t) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (ξ, t))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using h0
  have hstep : (fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) ((1 : ℝ), (0 : ℝ))
      = ((fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)) ((1 : ℝ), (0 : ℝ)))
        ((0 : ℝ), (1 : ℝ)) := by
    have hV2 : V2fun P φm φp p₀ side
        = fun w => (fderiv ℝ (V1fun P φm φp p₀ side) w) ((0 : ℝ), (1 : ℝ)) := rfl
    rw [hV2, hg.fderiv]
    simp only [ContinuousLinearMap.flip_apply]
  have ht : deriv (fun s => V1xi P φm φp p₀ side (ξ, s)) t
      = ((fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)) ((0 : ℝ), (1 : ℝ)))
        ((1 : ℝ), (0 : ℝ)) := by
    have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
    have hcomp := hg2.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
    have hval : HasDerivAt (fun s : ℝ => V1xi P φm φp p₀ side (ξ, s))
        (((fderiv ℝ (fderiv ℝ (V1fun P φm φp p₀ side)) (ξ, t)) ((0 : ℝ), (1 : ℝ)))
          ((1 : ℝ), (0 : ℝ))) t := by
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.flip_apply]
    exact hval.deriv
  rw [hstep, ht]
  exact h2.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2) (by norm_num) _ _
theorem V2fun_eq_iterated (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V2fun P φm φp p₀ side (ξ, t)
      = deriv (fun s => deriv (fun u => QcandField P φm φp p₀ side ξ u) s) t := by
  rw [V2fun_eq_deriv i side hξ]
  refine Filter.EventuallyEq.deriv_eq ?_
  exact Filter.EventuallyEq.of_eq
    (funext fun s => V1fun_eq_deriv (p₀ := p₀) i side (t := s) hξ)
theorem V2fun_xi_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t dq : ℝ} (hξ : ξ ∈ layerDomain side)
    (hdq : HasDerivAt (fun s => q0R P φm φp side (p₀ s) ξ s) dq t) :
    HasDerivWithinAt (fun s => V2fun P φm φp p₀ side (s, t))
      ((coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
            * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
          + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t))
          * V1fun P φm φp p₀ side (ξ, t)
        + Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
        + dq) (layerDomain side) ξ := by
  have hdV : HasDerivAt (fun s => V1fun P φm φp p₀ side (ξ, s)) (V2fun P φm φp p₀ side (ξ, t)) t :=
    V1fun_t_hasDerivAt i side hξ
  have hdA : HasDerivAt (fun s => Acoef P φm φp p₀ side ξ s)
      (coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
          * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
        + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)) t :=
    Acoef_hasDerivAt_t i side hξ
  have hsum : HasDerivAt
      (fun s => Acoef P φm φp p₀ side ξ s * V1fun P φm φp p₀ side (ξ, s)
        + q0R P φm φp side (p₀ s) ξ s)
      ((coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
            * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
          + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t))
          * V1fun P φm φp p₀ side (ξ, t)
        + Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t) + dq) t :=
    (hdA.mul hdV).add hdq
  have hderiv : deriv (fun s => V1xi P φm φp p₀ side (ξ, s)) t
      = ((coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
            * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
          + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t))
          * V1fun P φm φp p₀ side (ξ, t)
        + Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t) + dq) := by
    rw [show (fun s => V1xi P φm φp p₀ side (ξ, s))
        = (fun s => Acoef P φm φp p₀ side ξ s * V1fun P φm φp p₀ side (ξ, s)
            + q0R P φm φp side (p₀ s) ξ s) from
          funext (fun s => V1xi_eq_ode i side hr htube hξ)]
    exact hsum.deriv
  have hd2 : DifferentiableAt ℝ (V2fun P φm φp p₀ side) (ξ, t) :=
    (V2fun_contDiffAt_one i side hξ).differentiableAt (by norm_num)
  have haxis : HasDerivAt (fun s => V2fun P φm φp p₀ side (s, t))
      ((fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) ((1 : ℝ), (0 : ℝ))) ξ :=
    hd2.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) (x := ξ)
      ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t))
  rw [V2fun_xi_value i side hξ, hderiv] at haxis
  exact haxis.hasDerivWithinAt
end Rev128SecondOrderBarrier
