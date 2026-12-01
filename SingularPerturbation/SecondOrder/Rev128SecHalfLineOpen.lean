import SingularPerturbation.SecondOrder.Rev128SecHalfLineParamSharp

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem integrableOn_exp_abs_Iio {C κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun ξ : ℝ => C * Real.exp (-κ * |ξ|)) (Iio 0) :=
  (integrableOn_exp_abs_Iic hκ (C := C)).mono_set Iio_subset_Iic_self
theorem integrableOn_exp_abs_Ioi {C κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun ξ : ℝ => C * Real.exp (-κ * |ξ|)) (Ioi 0) :=
  (integrableOn_exp_abs_Ici hκ (C := C)).mono_set Ioi_subset_Ici_self
theorem contDiffAt_two_integral_Iio {G : ℝ → ℝ → ℝ} {C : ℕ → ℝ} {κ t₀ : ℝ} (hκ : 0 < κ)
    (hmeas0 : ∀ t, AEStronglyMeasurable (fun x => G x t) (volume.restrict (Iio 0)))
    (hmeas1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => G x s) t) (volume.restrict (Iio 0)))
    (hmeas2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => G x s) t) (volume.restrict (Iio 0)))
    (hbd0 : ∀ x ∈ Iio (0 : ℝ), ∀ t, |G x t| ≤ C 0 * Real.exp (-κ * |x|))
    (hcd : ∀ x ∈ Iio (0 : ℝ), ∀ t, ContDiffAt ℝ 2 (fun t => G x t) t)
    (hbd1 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => G x s) t| ≤ C 1 * Real.exp (-κ * |x|))
    (hbd2 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => G x u) s) t| ≤ C 2 * Real.exp (-κ * |x|)) :
    ContDiffAt ℝ 2 (fun t => ∫ x in Iio (0 : ℝ), G x t) t₀ := by
  have hI : ∀ k : ℕ, Integrable (fun x : ℝ => C k * Real.exp (-κ * |x|))
      (volume.restrict (Iio (0 : ℝ))) := fun k => integrableOn_exp_abs_Iio hκ (C := C k)
  have key := contDiffAt_integral_of_dominated_sharp (n := 2) (X := ℝ) (E := ℝ)
    (F := fun x t => G x t) (μ := volume.restrict (Iio (0 : ℝ)))
    (bound := fun k x => C k * Real.exp (-κ * |x|)) (s := univ) (x₀ := t₀)
    univ_mem (hI 0) (fun t _ => hmeas0 t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      intro t _
      simpa only [Real.norm_eq_abs] using hbd0 x hx t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      intro t _
      exact hcd x hx t)
    (fun k hk t _ => by
      interval_cases k
      · simpa only [Nat.zero_add] using hmeas1 t
      · simpa only [Nat.zero_add] using hmeas2 t)
    (fun k hk => by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      intro t _
      interval_cases k
      · rw [show (0 : ℕ) + 1 = 1 from rfl, norm_iteratedFDeriv_one_eq_abs_deriv]
        exact hbd1 x hx t
      · rw [show (1 : ℕ) + 1 = 2 from rfl, norm_iteratedFDeriv_two_eq_abs_deriv_deriv]
        exact hbd2 x hx t)
    (fun k hk => hI (k + 1))
  exact key
theorem contDiffAt_two_integral_Ioi {G : ℝ → ℝ → ℝ} {C : ℕ → ℝ} {κ t₀ : ℝ} (hκ : 0 < κ)
    (hmeas0 : ∀ t, AEStronglyMeasurable (fun x => G x t) (volume.restrict (Ioi 0)))
    (hmeas1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => G x s) t) (volume.restrict (Ioi 0)))
    (hmeas2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => G x s) t) (volume.restrict (Ioi 0)))
    (hbd0 : ∀ x ∈ Ioi (0 : ℝ), ∀ t, |G x t| ≤ C 0 * Real.exp (-κ * |x|))
    (hcd : ∀ x ∈ Ioi (0 : ℝ), ∀ t, ContDiffAt ℝ 2 (fun t => G x t) t)
    (hbd1 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => G x s) t| ≤ C 1 * Real.exp (-κ * |x|))
    (hbd2 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => G x u) s) t| ≤ C 2 * Real.exp (-κ * |x|)) :
    ContDiffAt ℝ 2 (fun t => ∫ x in Ioi (0 : ℝ), G x t) t₀ := by
  have hI : ∀ k : ℕ, Integrable (fun x : ℝ => C k * Real.exp (-κ * |x|))
      (volume.restrict (Ioi (0 : ℝ))) := fun k => integrableOn_exp_abs_Ioi hκ (C := C k)
  have key := contDiffAt_integral_of_dominated_sharp (n := 2) (X := ℝ) (E := ℝ)
    (F := fun x t => G x t) (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun k x => C k * Real.exp (-κ * |x|)) (s := univ) (x₀ := t₀)
    univ_mem (hI 0) (fun t _ => hmeas0 t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t _
      simpa only [Real.norm_eq_abs] using hbd0 x hx t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t _
      exact hcd x hx t)
    (fun k hk t _ => by
      interval_cases k
      · simpa only [Nat.zero_add] using hmeas1 t
      · simpa only [Nat.zero_add] using hmeas2 t)
    (fun k hk => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t _
      interval_cases k
      · rw [show (0 : ℕ) + 1 = 1 from rfl, norm_iteratedFDeriv_one_eq_abs_deriv]
        exact hbd1 x hx t
      · rw [show (1 : ℕ) + 1 = 2 from rfl, norm_iteratedFDeriv_two_eq_abs_deriv_deriv]
        exact hbd2 x hx t)
    (fun k hk => hI (k + 1))
  exact key
theorem massM_eq_integral_Iio (H : ℝ → ℝ → ℝ) (t : ℝ) :
    massM H t = ∫ x in Iio (0 : ℝ), H x t := by
  rw [massM, integral_Iic_eq_integral_Iio]
theorem massP_eq_integral_Ioi (H : ℝ → ℝ → ℝ) (t : ℝ) :
    massP H t = ∫ x in Ioi (0 : ℝ), H x t := rfl
end Rev128SecondOrderBarrier
