import SingularPerturbation.Analysis.TailIntegral

open Set Filter MeasureTheory
open scoped Interval Topology
open SingularPerturbation.HalfLine
open SingularPerturbation.Parametric

namespace Examples.HalfLineParameterEstimates

private abbrev Tube := (univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1

private theorem open_tube : IsOpen Tube := isOpen_univ.prod isOpen_Ioo

private theorem independent_smooth {S : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f S) (r : ℕ) :
    ParamSmooth r S Tube (fun p => f p.1) := by
  refine ⟨fun z _ => (contDiffOn_const (c := f z)), ?_⟩
  intro k _
  cases k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.continuous.comp_continuousOn
      (hf.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  | succ k =>
    refine (continuousOn_const (c := (0 : (ℝ × ℝ) [×(k+1)]→L[ℝ] ℝ))).congr ?_
    intro p _
    simp [pjet, iteratedFDerivWithin_succ_const]

private theorem constant_jets {c : ℝ} {x : ℝ} {t : ℝ × ℝ} {B : ℝ}
    (hc : |c| ≤ B) (k : ℕ) :
    ‖pjet k Tube (fun _ => c) (x,t)‖ ≤ B := by
  cases k with
  | zero => simpa only [pjet, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hc
  | succ k =>
    simp only [pjet, iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
    exact (abs_nonneg _).trans hc

/-- The nonzero exponential source exercises the full flux theorem at arbitrary order. -/
theorem check_nonzero_flux (r : ℕ) :
    let H : ℝ × (ℝ × ℝ) → ℝ := fun q => Real.exp (-2*q.1)
    ParamSmooth r (Ici 0) Tube (outwardFlux H) ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ Tube,
      pjet k Tube (outwardFlux H) (x,w) = -(∫ z in Ici x, pjet k Tube H (z,w))) ∧
    (∀ x ≥ 0, ∀ w ∈ Tube, HasDerivWithinAt (fun z => outwardFlux H (z,w))
      (Real.exp (-2*x)) (Ici 0) x) ∧
    ∀ x ≥ 0, ∀ w ∈ Tube, outwardFlux H (x,w) = -(Real.exp (-2*x)/2) := by
  let H : ℝ × (ℝ × ℝ) → ℝ := fun q => Real.exp (-2*q.1)
  have hs : ParamSmooth r (Ici 0) Tube H := independent_smooth
    ((show Continuous (fun x : ℝ => Real.exp (-2*x)) from by fun_prop).continuousOn) r
  have ht : PolyTail r Tube H (fun _ => 1) (fun _ => 0) 2 := by
    intro k _ x _ w _
    change ‖pjet k Tube (fun _ => Real.exp (-2*x)) (x,w)‖ ≤ _
    apply constant_jets _ k
    simp [polyExp, abs_of_pos (Real.exp_pos _)]
  obtain ⟨h,he,_,hd⟩ := outwardFlux_paramReg r open_tube hs (by norm_num) (fun _ _ => zero_le_one) ht
  refine ⟨h,he,hd,fun x _ w _ => ?_⟩
  change -(∫ z in Ici x, Real.exp (-2*z)) = _
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  ring

end Examples.HalfLineParameterEstimates
