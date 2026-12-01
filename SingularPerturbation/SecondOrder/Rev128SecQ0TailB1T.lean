import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Q0slice (P : EquationData) (φm φp : Field) (side : Side) (p : ℝ) :
    ℝ × ℝ → ℝ :=
  fun z => Q0cand P φm φp side z.1 z.2 p
noncomputable def q0T (P : EquationData) (φm φp : Field) (side : Side) (p : ℝ) (ξ t : ℝ) : ℝ :=
  (fderiv ℝ (Q0slice P φm φp side p) (ξ, t)) (0, 1)
theorem Q0slice_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffAt ℝ 3 (Q0slice P φm φp side p) (ξ, t) :=
  Q0_slice_contDiffAt i side hξ htube
theorem Q0_sliceT_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    HasDerivAt (fun s => Q0cand P φm φp side ξ s p) (q0T P φm φp side p ξ t) t :=
  Q0_slice_hasDerivAt i side hξ htube
theorem q0T_continuousAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ContinuousAt (fun s => q0T P φm φp side p ξ s) t := by
  have h3 := Q0slice_contDiffAt i side hξ htube
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t) :=
    h3.fderiv_right (m := 2) (n := 3) (by norm_num)
  have hW : ContinuousAt
      (fun z : ℝ × ℝ => (fderiv ℝ (Q0slice P φm φp side p) z) ((0 : ℝ), (1 : ℝ))) (ξ, t) :=
    h2.continuousAt.clm_apply continuousAt_const
  have hcurve : ContinuousAt (fun s : ℝ => (ξ, s)) t := by
    exact ((continuous_const : Continuous (fun _ : ℝ => ξ)).prodMk continuous_id).continuousAt
  exact hW.comp hcurve
theorem familyXi_Q0cand_eq_psiTilde (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      = psiTilde P φm φp side (Q0cand P φm φp side ξ t p) t :=
  familyXi_Q0cand_eq_all i hlo hhi hξ
theorem Q0xi_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p)
      (q0T P φm φp side p ξ t
          * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
        + Q0cand P φm φp side ξ t p
          * ∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (Q0cand P φm φp side ξ t p) t x) t := by
  have hlo : φm (P.x0 t) t < p := htube.1
  have hhi : p < φp (P.x0 t) t := htube.2
  have hq : outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i hlo hhi hξ

  have hcm : Continuous (fun s => φm (P.x0 s) s) := (outer_trace_contDiff i .minus).continuous
  have hcp : Continuous (fun s => φp (P.x0 s) s) := (outer_trace_contDiff i .plus).continuous
  have hev : ∀ᶠ s in 𝓝 t, traceM P φm s < p ∧ p < traceP P φp s := by
    have h1 : ∀ᶠ s in 𝓝 t, φm (P.x0 s) s < p :=
      hcm.continuousAt.eventually (Iio_mem_nhds hlo)
    have h2 : ∀ᶠ s in 𝓝 t, p < φp (P.x0 s) s :=
      hcp.continuousAt.eventually (Ioi_mem_nhds hhi)
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hδball : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hqs : ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun s' => Q0cand P φm φp side ξ s' p) (q0T P φm φp side p ξ s) s :=
    fun s hs => Q0_sliceT_hasDerivAt i side hξ (hball hs)
  have hqd : ContinuousAt (fun s => q0T P φm φp side p ξ s) t :=
    q0T_continuousAt i side hξ htube
  have hchain := psiTilde_comp_hasDerivAt i side hδball hq hqs hqd
  refine hchain.congr_of_eventuallyEq ?_
  refine Filter.eventually_of_mem hδball (fun s hs => ?_)
  exact familyXi_Q0cand_eq_psiTilde i hξ (hball hs).1 (hball hs).2
end Rev128SecondOrderBarrier
