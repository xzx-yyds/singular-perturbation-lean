import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1T

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem derivWithin_eq_deriv_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s x) (h : HasDerivAt f f' x) :
    derivWithin f s x = deriv f x := by
  rw [h.deriv]
  exact h.hasDerivWithinAt.derivWithin hs
theorem layerDomain_uniqueDiff (side : Side) {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    UniqueDiffWithinAt ℝ (layerDomain side) ξ := by
  cases side
  · exact uniqueDiffOn_Iic 0 ξ hξ
  · exact uniqueDiffOn_Ici 0 ξ hξ
theorem Q0slice_xi_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p s ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm s < p ∧ p < traceP P φp s) :
    HasDerivAt (fun y => Q0cand P φm φp side y s p)
      ((fderiv ℝ (Q0slice P φm φp side p) (ξ, s)) ((1 : ℝ), (0 : ℝ))) ξ := by
  have h3 := Q0slice_contDiffAt i side hξ htube
  have hd : DifferentiableAt ℝ (Q0slice P φm φp side p) (ξ, s) :=
    h3.differentiableAt (by norm_num)
  have hcurve : HasDerivAt (fun y : ℝ => (y, s)) ((1 : ℝ), (0 : ℝ)) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ s)
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, s)) (x := ξ) hcurve
  simpa only [Function.comp_def, Q0slice] using h
theorem familyXi_Q0slice_eq_fderiv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p s ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm s < p ∧ p < traceP P φp s) :
    familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p
      = (fderiv ℝ (Q0slice P φm φp side p) (ξ, s)) ((1 : ℝ), (0 : ℝ)) := by
  have h := Q0slice_xi_hasDerivAt i side hξ htube
  have hdw := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hξ) h
  show derivWithin (fun z => Q0cand P φm φp side z s p) (layerDomain side) ξ = _
  rw [hdw, h.deriv]
theorem q0T_xi_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    HasDerivAt (fun y => q0T P φm φp side p y t)
      ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) ξ := by
  have h3 := Q0slice_contDiffAt i side hξ htube
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hFF : HasFDerivAt (fderiv ℝ (Q0slice P φm φp side p))
      (fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t)) (ξ, t) :=
    (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hg : HasFDerivAt
      (fun z : ℝ × ℝ => (fderiv ℝ (Q0slice P φm φp side p) z) ((0 : ℝ), (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t)).flip ((0 : ℝ), (1 : ℝ)))
      (ξ, t) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (ξ, t))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add]
      using h0
  have hcurve : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t)
  have h := hg.comp_hasDerivAt (f := fun y : ℝ => (y, t)) (x := ξ) hcurve
  simpa only [Function.comp_def, q0T, ContinuousLinearMap.flip_apply] using h
theorem q0T_xi_value (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)))
      = q0T P φm φp side p ξ t
          * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
        + Q0cand P φm φp side ξ t p
          * ∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (Q0cand P φm φp side ξ t p) t x := by
  have h3 := Q0slice_contDiffAt i side hξ htube
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hFF : HasFDerivAt (fderiv ℝ (Q0slice P φm φp side p))
      (fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t)) (ξ, t) :=
    (h2.differentiableAt (by norm_num)).hasFDerivAt

  have hsymm := h3.isSymmSndFDerivAt (𝕜 := ℝ) (n := 3) (by norm_num)
  have hswap : ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)))
      = ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) := hsymm _ _
  rw [hswap]

  have hg : HasFDerivAt
      (fun z : ℝ × ℝ => (fderiv ℝ (Q0slice P φm φp side p) z) ((1 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t)).flip ((1 : ℝ), (0 : ℝ)))
      (ξ, t) := by
    have h0 := hFF.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (ξ, t))
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add]
      using h0
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
  have hgt : HasDerivAt
      (fun s : ℝ => (fderiv ℝ (Q0slice P φm φp side p) (ξ, s)) ((1 : ℝ), (0 : ℝ)))
      (((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t)).flip ((1 : ℝ), (0 : ℝ)))
        ((0 : ℝ), (1 : ℝ))) t :=
    hg.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
  have hgt' : HasDerivAt
      (fun s : ℝ => (fderiv ℝ (Q0slice P φm φp side p) (ξ, s)) ((1 : ℝ), (0 : ℝ)))
      (((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((0 : ℝ), (1 : ℝ))) ((1 : ℝ), (0 : ℝ))) t := by
    simpa only [ContinuousLinearMap.flip_apply] using hgt

  have hcm : Continuous (fun s => φm (P.x0 s) s) := (outer_trace_contDiff i .minus).continuous
  have hcp : Continuous (fun s => φp (P.x0 s) s) := (outer_trace_contDiff i .plus).continuous
  have hev : ∀ᶠ s in 𝓝 t, traceM P φm s < p ∧ p < traceP P φp s :=
    (hcm.continuousAt.eventually (Iio_mem_nhds htube.1)).and
      (hcp.continuousAt.eventually (Ioi_mem_nhds htube.2))
  have hgt'' : HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p)
      (((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((0 : ℝ), (1 : ℝ))) ((1 : ℝ), (0 : ℝ))) t :=
    hgt'.congr_of_eventuallyEq
      (Filter.eventually_of_mem hev (fun s hs => familyXi_Q0slice_eq_fderiv i side hξ hs))
  exact hgt''.unique (Q0xi_t_hasDerivAt i side hξ htube)
theorem q0T_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    HasDerivWithinAt (fun y => q0T P φm φp side p y t)
      (q0T P φm φp side p ξ t
          * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
        + Q0cand P φm φp side ξ t p
          * ∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (Q0cand P φm φp side ξ t p) t x)
      (layerDomain side) ξ := by
  have h := q0T_xi_hasDerivAt i side hξ htube
  rw [q0T_xi_value i side hξ htube] at h
  exact h.hasDerivWithinAt
end Rev128SecondOrderBarrier
