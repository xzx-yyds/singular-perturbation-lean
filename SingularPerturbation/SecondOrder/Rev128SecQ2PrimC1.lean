import SingularPerturbation.SecondOrder.Rev128SecQ1FreeRegular
import SingularPerturbation.SecondOrder.Rev128SecQ2SelfIntegral

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem contDiffAt_selfIntegral_of_contDiff [ProperSpace H]
    {hfun : ℝ → H → ℝ} {z₀ : ℝ × H}
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun q : ℝ × H => hfun q.1 q.2) (τ * z₀.1, z₀.2)) :
    ContDiffAt ℝ 1 (fun z : ℝ × H => ∫ x in (0 : ℝ)..z.1, hfun x z.2) z₀ := by
  have hEq : (fun z : ℝ × H => ∫ x in (0 : ℝ)..z.1, hfun x z.2)
      = fun z : ℝ × H => z.1 * ∫ σ in (0 : ℝ)..1, hfun (σ * z.1) z.2 :=
    funext (fun z => selfIntegral_eq_fst_mul hfun z)
  rw [hEq]
  refine contDiffAt_fst.mul ?_
  refine contDiffAt_unitIntegral (X := ℝ × H) 1
    (g := fun (σ : ℝ) (x : ℝ × H) => hfun (σ * x.1) x.2) ?_
  intro τ hτ
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × H => hfun q.1 q.2) (τ * z₀.1, z₀.2) := hh τ hτ
  have hmap : ContDiffAt ℝ 1 (fun p : ℝ × (ℝ × H) => (p.1 * p.2.1, p.2.2)) (τ, z₀) := by fun_prop
  exact h1.comp (τ, z₀) hmap
theorem contDiffAt_halfLineIntegral_of_contDiff
    {hfun : ℝ → H → ℝ} {B k : ℝ} {W : Set H} (hk : 0 < k) (hW : IsOpen W) {w₀ : H} (hw₀ : w₀ ∈ W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => hfun q.1 q.2) (Ioi (0 : ℝ) ×ˢ W))
    (hcont1 : ContinuousOn (fun p : ℝ × H => fderiv ℝ (fun w' => hfun p.1 w') p.2)
      (Ioi (0 : ℝ) ×ˢ W))
    (hbd0 : ∀ x ∈ Ioi (0 : ℝ), ∀ w ∈ W, |hfun x w| ≤ B * Real.exp (-k * x))
    (hbd1 : ∀ x ∈ Ioi (0 : ℝ), ∀ w ∈ W,
      ‖fderiv ℝ (fun w' => hfun x w') w‖ ≤ B * Real.exp (-k * x)) :
    ContDiffAt ℝ 1 (fun w : H => ∫ x in Ioi (0 : ℝ), hfun x w) w₀ := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set bd : ℝ → ℝ := fun x => B * Real.exp (-k * x) with hbd
  have hbdI : Integrable bd μ := by
    have h1 : IntegrableOn (fun x : ℝ => B * Real.exp (-k * |x|)) (Ici (0 : ℝ)) :=
      integrableOn_exp_abs_Ici (C := B) hk
    refine ((h1.mono_set Ioi_subset_Ici_self).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_pos hx]
  have hslice : ∀ x ∈ Ioi (0 : ℝ), ContDiffOn ℝ 1 (fun w' : H => hfun x w') W := by
    intro x hx
    exact hh.comp (by fun_prop : ContDiffOn ℝ 1 (fun w' : H => (x, w')) W)
      (fun w' hw' => ⟨hx, hw'⟩)
  have hmeasF : ∀ w ∈ W, AEStronglyMeasurable (fun x : ℝ => hfun x w) μ := by
    intro w hw
    have hc : ContinuousOn (fun x : ℝ => hfun x w) (Ioi (0 : ℝ)) :=
      hh.continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x, w)) (Ioi 0))
        (fun x hx => ⟨hx, hw⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hF'meas : ∀ w ∈ W,
      AEStronglyMeasurable (fun x : ℝ => fderiv ℝ (fun w' : H => hfun x w') w) μ := by
    intro w hw
    have hc : ContinuousOn (fun x : ℝ => fderiv ℝ (fun w' : H => hfun x w') w) (Ioi (0 : ℝ)) :=
      hcont1.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x, w)) (Ioi 0))
        (fun x hx => ⟨hx, hw⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hInt : ∀ w ∈ W, Integrable (fun x : ℝ => hfun x w) μ := by
    intro w hw
    refine hbdI.mono' (hmeasF w hw) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [hbd, Real.norm_eq_abs] using hbd0 x hx w hw
  have hall : ∀ w ∈ W, HasFDerivAt (fun w' : H => ∫ x in Ioi (0 : ℝ), hfun x w')
      (∫ x in Ioi (0 : ℝ), fderiv ℝ (fun w' : H => hfun x w') w) w := by
    intro w hw
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (F := fun (w' : H) (x : ℝ) => hfun x w')
      (F' := fun (w' : H) (x : ℝ) => fderiv ℝ (fun w'' : H => hfun x w'') w')
      (x₀ := w) (s := W) (bound := bd) (hW.mem_nhds hw) ?_ (hInt w hw) (hF'meas w hw) ?_ hbdI ?_
    · filter_upwards [hW.mem_nhds hw] with w' hw'
      exact hmeasF w' hw'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w' hw'
      simpa only [hbd] using hbd1 x hx w' hw'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w' hw'
      exact ((hslice x hx).contDiffAt (hW.mem_nhds hw')).differentiableAt (by norm_num) |>.hasFDerivAt
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    ⟨fun w => ∫ x in Ioi (0 : ℝ), fderiv ℝ (fun w' : H => hfun x w') w,
     ⟨W, hW.mem_nhds hw₀, fun w hw => hall w hw⟩, ?_⟩
  refine contDiffAt_zero.mpr ⟨W, hW.mem_nhds hw₀, fun w hw => ?_⟩
  have hcont2 : ∀ w ∈ W, ContinuousWithinAt
      (fun w => ∫ x in Ioi (0 : ℝ), fderiv ℝ (fun w' : H => hfun x w') w) W w := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated (μ := μ) (bound := bd) ?_ ?_ hbdI ?_
    · filter_upwards [hW.mem_nhds hw] with w' hw'
      exact hF'meas w' hw'
    · filter_upwards [hW.mem_nhds hw] with w' hw'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa only [hbd] using hbd1 x hx w' hw'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hc : ContinuousWithinAt (fun p : ℝ × H => fderiv ℝ (fun w' => hfun p.1 w') p.2)
          (Ioi 0 ×ˢ W) (x, w) := hcont1 _ ⟨hx, hw⟩
      exact (hc.comp (by fun_prop : ContinuousWithinAt (fun u : H => ((x : ℝ), u)) W w)
        (fun u hu => ⟨hx, hu⟩)).continuousAt (hW.mem_nhds hw)
  exact hcont2 w hw
end Rev128SecondOrderBarrier
