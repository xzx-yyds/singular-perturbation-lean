import SingularPerturbation.SecondOrder.Rev128SecHalfLineParamC2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral ENNReal
namespace Rev128SecondOrderBarrier
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiffAt_integral_of_dominated_sharp :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : ℝ → X → E} {μ : Measure ℝ} {bound : ℕ → ℝ → ℝ} {s : Set X} {x₀ : X},
      s ∈ 𝓝 x₀ →
      Integrable (bound 0) μ →
      (∀ x ∈ s, AEStronglyMeasurable (fun ξ => F ξ x) μ) →
      (∀ᵐ ξ ∂μ, ∀ x ∈ s, ‖F ξ x‖ ≤ bound 0 ξ) →
      (∀ᵐ ξ ∂μ, ∀ x ∈ s, ContDiffAt ℝ ((n : ℕ) : ℕ∞ω) (fun x => F ξ x) x) →
      (∀ k < n, ∀ x ∈ s,
        AEStronglyMeasurable (fun ξ => iteratedFDeriv ℝ (k + 1) (F ξ) x) μ) →
      (∀ k < n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ (k + 1) (F ξ) x‖ ≤ bound (k + 1) ξ) →
      (∀ k < n, Integrable (bound (k + 1)) μ) →
      ContDiffAt ℝ (n : ℕ∞ω) (fun x => ∫ ξ, F ξ x ∂μ) x₀ := by
  intro n
  induction n with
  | zero =>
    intro E _ _ F μ bound s x₀ hs hb0 hmeas hbd hcd _ _ _
    have hx0 : x₀ ∈ s := mem_of_mem_nhds hs
    have hmeas' : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun ξ => F ξ x) μ :=
      Filter.mem_of_superset hs hmeas
    have hbd' : ∀ᶠ x in 𝓝 x₀, ∀ᵐ ξ ∂μ, ‖F ξ x‖ ≤ bound 0 ξ := by
      refine Filter.mem_of_superset hs ?_
      intro x hx
      filter_upwards [hbd] with ξ hξ
      exact hξ x hx
    have hcont' : ∀ᵐ ξ ∂μ, ContinuousAt (fun x => F ξ x) x₀ := by
      filter_upwards [hcd] with ξ hξ
      exact (hξ x₀ hx0).continuousAt
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hpoint : ∀ x ∈ Metric.ball x₀ ρ, ContinuousAt (fun y => ∫ ξ, F ξ y ∂μ) x := by
      intro x hx
      have hsx : Metric.ball x₀ ρ ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mp hx)
      have hmem : ∀ y ∈ Metric.ball x₀ ρ, y ∈ s := fun y hy => hball (Metric.mem_ball.mp hy)
      have hmeas'' : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ξ => F ξ y) μ :=
        Filter.mem_of_superset hsx fun y hy => hmeas y (hmem y hy)
      have hbd'' : ∀ᶠ y in 𝓝 x, ∀ᵐ ξ ∂μ, ‖F ξ y‖ ≤ bound 0 ξ := by
        refine Filter.mem_of_superset hsx ?_
        intro y hy
        filter_upwards [hbd] with ξ hξ
        exact hξ y (hmem y hy)
      have hcont'' : ∀ᵐ ξ ∂μ, ContinuousAt (fun y => F ξ y) x := by
        filter_upwards [hcd] with ξ hξ
        exact (hξ x (hmem x (Metric.mem_ball.mp hx))).continuousAt
      exact continuousAt_of_dominated (μ := μ) (F := fun y ξ => F ξ y)
        (bound := bound 0) hmeas'' hbd'' hb0 hcont''
    exact contDiffAt_zero.mpr
      ⟨Metric.ball x₀ ρ, Metric.ball_mem_nhds x₀ hρ,
        fun x hx => (hpoint x hx).continuousWithinAt⟩
  | succ n ih =>
    intro E _ _ F μ bound s x₀ hs hb0 hmeas hbd hcd hmeas' hbd' hbdint
    have hx0 : x₀ ∈ s := mem_of_mem_nhds hs
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hs
    set F₁ : ℝ → X → (X →L[ℝ] E) := fun ξ x => fderiv ℝ (F ξ) x with hF₁
    have hlev0 : ∀ (ξ : ℝ) (x : X),
        F₁ ξ x = fderivIteratedIso X E (iteratedFDeriv ℝ 1 (F ξ) x) :=
      fun ξ x => fderiv_eq_fderivIteratedIso (F ξ) x
    have hlev : ∀ (j : ℕ) (ξ : ℝ) (x : X),
        iteratedFDeriv ℝ j (F₁ ξ) x
          = continuousMultilinearCurryRightEquiv' ℝ j X E
              (iteratedFDeriv ℝ (j + 1) (F ξ) x) := fun j ξ x =>
      iteratedFDeriv_fderiv_eq j (F ξ) x
    have h₁meas : ∀ x ∈ s, AEStronglyMeasurable (fun ξ => F₁ ξ x) μ := fun x hx =>
      aestronglyMeasurable_congr_isometry (fderivIteratedIso X E)
        (fun ξ => hlev0 ξ x) (hmeas' 0 (by omega) x hx)
    have h₁bd : ∀ᵐ ξ ∂μ, ∀ x ∈ s, ‖F₁ ξ x‖ ≤ bound 1 ξ := by
      filter_upwards [hbd' 0 (by omega)] with ξ hξ
      intro x hx
      rw [norm_congr_isometry (fderivIteratedIso X E) (hlev0 ξ x)]
      exact hξ x hx
    have h₁cd : ∀ᵐ ξ ∂μ, ∀ x ∈ s, ContDiffAt ℝ ((n : ℕ) : ℕ∞ω) (fun x => F₁ ξ x) x := by
      filter_upwards [hcd] with ξ hξ
      intro x hx
      have hbase := hξ x hx
      have hcoe : ((n + 1 : ℕ) : ℕ∞ω) = ((n : ℕ) : ℕ∞ω) + 1 := by
        push_cast
        ring
      rw [hcoe] at hbase
      exact hbase.fderiv_right (m := ((n : ℕ) : ℕ∞ω)) (by simp)
    have h₂meas : ∀ k < n, ∀ x ∈ s,
        AEStronglyMeasurable (fun ξ => iteratedFDeriv ℝ (k + 1) (F₁ ξ) x) μ := by
      intro k hk x hx
      exact aestronglyMeasurable_congr_isometry _
        (fun ξ => hlev (k + 1) ξ x) (hmeas' (k + 1) (by omega) x hx)
    have h₂bd : ∀ k < n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ (k + 1) (F₁ ξ) x‖ ≤ (fun j => bound (j + 1)) (k + 1) ξ := by
      intro k hk
      filter_upwards [hbd' (k + 1) (by omega)] with ξ hξ
      intro x hx
      rw [norm_congr_isometry _ (hlev (k + 1) ξ x)]
      exact hξ x hx
    have h₂bdint : ∀ k < n, Integrable ((fun j => bound (j + 1)) (k + 1)) μ :=
      fun k hk => hbdint (k + 1) (by omega)
    have hb1 : Integrable ((fun j => bound (j + 1)) 0) μ := hbdint 0 (by omega)
    have hIH := ih (E := X →L[ℝ] E) (F := F₁) (bound := fun j => bound (j + 1)) (s := s)
      hs hb1 h₁meas h₁bd h₁cd h₂meas h₂bd h₂bdint
    have hIH' : ContDiffAt ℝ (n : ℕ∞ω) (fun x => ∫ ξ, fderiv ℝ (F ξ) x ∂μ) x₀ := hIH
    have hfdiff : ∀ x ∈ Metric.ball x₀ ρ,
        HasFDerivAt (fun y => ∫ ξ, F ξ y ∂μ) (∫ ξ, fderiv ℝ (F ξ) x ∂μ) x := by
      intro x hx
      have hsx : Metric.ball x₀ ρ ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mp hx)
      have hmem : ∀ y ∈ Metric.ball x₀ ρ, y ∈ s := fun y hy => hball (Metric.mem_ball.mp hy)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
        (F := fun y ξ => F ξ y) (F' := fun y ξ => fderiv ℝ (F ξ) y)
        (s := Metric.ball x₀ ρ) (bound := bound 1) hsx ?_ ?_ ?_ ?_ ?_ ?_
      · exact Filter.mem_of_superset hsx fun y hy => hmeas y (hmem y hy)
      · refine Integrable.mono' hb0 (hmeas x (hmem x hx)) ?_
        filter_upwards [hbd] with ξ hξ
        exact hξ x (hmem x hx)
      · exact aestronglyMeasurable_congr_isometry (fderivIteratedIso X E)
          (fun ξ => hlev0 ξ x) (hmeas' 0 (by omega) x (hmem x hx))
      · filter_upwards [hbd' 0 (by omega)] with ξ hξ
        intro y hy
        rw [norm_congr_isometry (fderivIteratedIso X E) (hlev0 ξ y)]
        exact hξ y (hmem y hy)
      · exact hbdint 0 (by omega)
      · filter_upwards [hcd] with ξ hξ
        intro y hy
        exact ((hξ y (hmem y hy)).differentiableAt (by simp)).hasFDerivAt
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨(fun x => ∫ ξ, fderiv ℝ (F ξ) x ∂μ),
        ⟨Metric.ball x₀ ρ, Metric.ball_mem_nhds x₀ hρ, hfdiff⟩, hIH'⟩
section Scalar
theorem norm_iteratedFDeriv_one_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖iteratedFDeriv ℝ 1 f x‖ = |deriv f x| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs]
theorem norm_iteratedFDeriv_two_eq_abs_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖iteratedFDeriv ℝ 2 f x‖ = |deriv (fun y => deriv f y) x| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', iteratedDeriv_one,
    Real.norm_eq_abs]
theorem contDiffAt_two_integral_Iic {G : ℝ → ℝ → ℝ} {C : ℕ → ℝ} {κ t₀ : ℝ} (hκ : 0 < κ)
    (hmeas0 : ∀ t, AEStronglyMeasurable (fun x => G x t) (volume.restrict (Iic 0)))
    (hmeas1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => G x s) t) (volume.restrict (Iic 0)))
    (hmeas2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => G x s) t) (volume.restrict (Iic 0)))
    (hbd0 : ∀ x ∈ Iic (0 : ℝ), ∀ t, |G x t| ≤ C 0 * Real.exp (-κ * |x|))
    (hcd : ∀ x ∈ Iic (0 : ℝ), ∀ t, ContDiffAt ℝ 2 (fun t => G x t) t)
    (hbd1 : ∀ x ∈ Iic (0 : ℝ), ∀ t,
      |deriv (fun s => G x s) t| ≤ C 1 * Real.exp (-κ * |x|))
    (hbd2 : ∀ x ∈ Iic (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => G x u) s) t| ≤ C 2 * Real.exp (-κ * |x|)) :
    ContDiffAt ℝ 2 (fun t => ∫ x in Iic (0 : ℝ), G x t) t₀ := by
  have hI : ∀ k : ℕ, Integrable (fun x : ℝ => C k * Real.exp (-κ * |x|))
      (volume.restrict (Iic (0 : ℝ))) := fun k => integrableOn_exp_abs_Iic hκ (C := C k)
  have key := contDiffAt_integral_of_dominated_sharp (n := 2) (X := ℝ) (E := ℝ)
    (F := fun x t => G x t) (μ := volume.restrict (Iic (0 : ℝ)))
    (bound := fun k x => C k * Real.exp (-κ * |x|)) (s := univ) (x₀ := t₀)
    univ_mem (hI 0) (fun t _ => hmeas0 t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      intro t _
      simpa only [Real.norm_eq_abs] using hbd0 x hx t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      intro t _
      exact hcd x hx t)
    (fun k hk t _ => by
      interval_cases k
      · simpa only [Nat.zero_add] using hmeas1 t
      · simpa only [Nat.zero_add] using hmeas2 t)
    (fun k hk => by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      intro t _
      interval_cases k
      · rw [show (0 : ℕ) + 1 = 1 from rfl, norm_iteratedFDeriv_one_eq_abs_deriv]
        exact hbd1 x hx t
      · rw [show (1 : ℕ) + 1 = 2 from rfl, norm_iteratedFDeriv_two_eq_abs_deriv_deriv]
        exact hbd2 x hx t)
    (fun k hk => hI (k + 1))
  exact key
end Scalar
end Rev128SecondOrderBarrier
