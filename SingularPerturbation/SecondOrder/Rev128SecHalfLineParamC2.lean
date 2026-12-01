import SingularPerturbation.SecondOrder.Rev128SecDecay

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral ENNReal
namespace Rev128SecondOrderBarrier
universe u
variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  {μ : Measure α}
omit [TopologicalSpace α] in
theorem aestronglyMeasurable_congr_isometry {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B)
    {f : α → A} {g : α → B} (h : ∀ a, g a = e (f a)) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable g μ :=
  (e.continuous.comp_aestronglyMeasurable hf).congr
    (Filter.Eventually.of_forall fun a => (h a).symm)
omit [TopologicalSpace α] in
theorem integrable_congr_isometry {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) {f : α → A} {g : α → B}
    (h : ∀ a, g a = e (f a)) (hf : Integrable f μ) : Integrable g μ := by
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_congr_isometry e h hf.aestronglyMeasurable
  exact hf.congr' hg (Filter.Eventually.of_forall fun a => by
    rw [h a, LinearIsometryEquiv.norm_map])
omit [MeasurableSpace α] in
theorem continuousAt_congr_isometry {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) {f : α → A} {g : α → B}
    {x : α} (h : ∀ a, g a = e (f a)) (hf : ContinuousAt f x) : ContinuousAt g x :=
  (e.continuous.continuousAt.comp hf).congr
    (Filter.Eventually.of_forall fun a => (h a).symm)
theorem norm_congr_isometry {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) {f : A} {g : B}
    (h : g = e f) : ‖g‖ = ‖f‖ := by
  rw [h, LinearIsometryEquiv.norm_map]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiffAt_congr_isometry {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) {f : X → A} {g : X → B}
    (h : ∀ a, g a = e (f a)) {x : X} {N : ℕ∞ω} (hf : ContDiffAt ℝ N f x) :
    ContDiffAt ℝ N g x :=
  ((e.contDiff.contDiffAt).comp x hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a => h a)
theorem iteratedFDeriv_fderiv_eq (k : ℕ) (f : X → E) (x : X) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y) x
      = continuousMultilinearCurryRightEquiv' ℝ k X E (iteratedFDeriv ℝ (k + 1) f x) := by
  conv_rhs => rw [iteratedFDeriv_succ_eq_comp_right (f := f) (n := k) (x := x)]
  exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
noncomputable def fderivIteratedIso (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X [×1]→L[ℝ] E) ≃ₗᵢ[ℝ] (X →L[ℝ] E) :=
  (continuousMultilinearCurryRightEquiv' ℝ 0 X E).trans
    (continuousMultilinearCurryFin0 ℝ X (X →L[ℝ] E))
theorem fderiv_eq_fderivIteratedIso (f : X → E) (x : X) :
    fderiv ℝ f x = fderivIteratedIso X E (iteratedFDeriv ℝ 1 f x) := by
  have h := iteratedFDeriv_fderiv_eq (k := 0) f x
  have h0 : iteratedFDeriv ℝ 0 (fun y => fderiv ℝ f y) x
      = (continuousMultilinearCurryFin0 ℝ X (X →L[ℝ] E)).symm (fderiv ℝ f x) := by
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  rw [h0] at h
  have h2 := congrArg (continuousMultilinearCurryFin0 ℝ X (X →L[ℝ] E)) h
  simp only [LinearIsometryEquiv.apply_symm_apply] at h2
  rw [h2]
  rfl
theorem fun_eq_curry0 (f : X → E) (x : X) :
    f x = (continuousMultilinearCurryFin0 ℝ X E) (iteratedFDeriv ℝ 0 f x) := by
  rw [iteratedFDeriv_zero_eq_comp]
  rfl
theorem contDiffAt_integral_of_dominated :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : ℝ → X → E} {μ : Measure ℝ} {bound : ℕ → ℝ → ℝ} {s : Set X} {x₀ : X},
      s ∈ 𝓝 x₀ →
      Integrable (fun ξ => F ξ x₀) μ →
      Integrable (bound 0) μ →
      (∀ x ∈ s, AEStronglyMeasurable (fun ξ => F ξ x) μ) →
      (∀ᵐ ξ ∂μ, ∀ x ∈ s, ‖F ξ x‖ ≤ bound 0 ξ) →
      (∀ᵐ ξ ∂μ, ∀ x ∈ s, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun x => F ξ x) x) →
      (∀ k ≤ n, Integrable (fun ξ => iteratedFDeriv ℝ (k + 1) (F ξ) x₀) μ) →
      (∀ k ≤ n, ∀ x ∈ s,
        AEStronglyMeasurable (fun ξ => iteratedFDeriv ℝ (k + 1) (F ξ) x) μ) →
      (∀ k ≤ n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ (k + 1) (F ξ) x‖ ≤ bound (k + 1) ξ) →
      (∀ k ≤ n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ContDiffAt ℝ ((n - k : ℕ) : ℕ∞ω)
          (fun y => iteratedFDeriv ℝ (k + 1) (F ξ) y) x) →
      (∀ k ≤ n, Integrable (bound (k + 1)) μ) →
      ContDiffAt ℝ (n : ℕ∞ω) (fun x => ∫ ξ, F ξ x ∂μ) x₀ := by
  intro n
  induction n with
  | zero =>
    intro E _ _ F μ bound s x₀ hs hint hb0 hmeas hbd hcd _ _ _ _ _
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
    intro E _ _ F μ bound s x₀ hs hint hb0 hmeas hbd hcd hint' hmeas' hbd' hcd' hintb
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

    have h₁int : Integrable (fun ξ => F₁ ξ x₀) μ :=
      integrable_congr_isometry (fderivIteratedIso X E) (fun ξ => hlev0 ξ x₀)
        (hint' 0 (Nat.zero_le _))
    have h₁meas : ∀ x ∈ s, AEStronglyMeasurable (fun ξ => F₁ ξ x) μ := fun x hx =>
      aestronglyMeasurable_congr_isometry (fderivIteratedIso X E)
        (fun ξ => hlev0 ξ x) (hmeas' 0 (Nat.zero_le _) x hx)
    have h₁bd : ∀ᵐ ξ ∂μ, ∀ x ∈ s, ‖F₁ ξ x‖ ≤ bound 1 ξ := by
      filter_upwards [hbd' 0 (Nat.zero_le _)] with ξ hξ
      intro x hx
      rw [norm_congr_isometry (fderivIteratedIso X E) (hlev0 ξ x)]
      exact hξ x hx
    have h₁cd : ∀ᵐ ξ ∂μ, ∀ x ∈ s, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun x => F₁ ξ x) x := by
      filter_upwards [hcd] with ξ hξ
      intro x hx
      have hbase := hξ x hx
      have hcoe : ((n + 1 + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 := by norm_num
      rw [hcoe] at hbase
      have hd : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun y => fderiv ℝ (F ξ) y) x :=
        hbase.fderiv_right (m := ((n + 1 : ℕ) : ℕ∞ω)) (by simp)
      exact hd

    have h₂int : ∀ k ≤ n, Integrable (fun ξ => iteratedFDeriv ℝ (k + 1) (F₁ ξ) x₀) μ := by
      intro k hk
      exact integrable_congr_isometry _ (fun ξ => hlev (k + 1) ξ x₀)
        (hint' (k + 1) (by omega))
    have h₂meas : ∀ k ≤ n, ∀ x ∈ s,
        AEStronglyMeasurable (fun ξ => iteratedFDeriv ℝ (k + 1) (F₁ ξ) x) μ := by
      intro k hk x hx
      exact aestronglyMeasurable_congr_isometry _
        (fun ξ => hlev (k + 1) ξ x) (hmeas' (k + 1) (by omega) x hx)
    have h₂bd : ∀ k ≤ n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ (k + 1) (F₁ ξ) x‖ ≤ bound (k + 2) ξ := by
      intro k hk
      filter_upwards [hbd' (k + 1) (by omega)] with ξ hξ
      intro x hx
      rw [norm_congr_isometry _ (hlev (k + 1) ξ x)]
      exact hξ x hx
    have h₂cd : ∀ k ≤ n, ∀ᵐ ξ ∂μ, ∀ x ∈ s,
        ContDiffAt ℝ ((n - k : ℕ) : ℕ∞ω)
          (fun y => iteratedFDeriv ℝ (k + 1) (F₁ ξ) y) x := by
      intro k hk
      filter_upwards [hcd' (k + 1) (by omega)] with ξ hξ
      intro x hx
      have hbase := hξ x hx
      have hcoe : ((n + 1 - (k + 1) : ℕ) : ℕ∞ω) = ((n - k : ℕ) : ℕ∞ω) := by
        rw [show n + 1 - (k + 1) = n - k by omega]
      rw [hcoe] at hbase
      exact contDiffAt_congr_isometry _
        (fun y => hlev (k + 1) ξ y) hbase
    have h₂bdint : ∀ k ≤ n, Integrable (bound (k + 2)) μ := fun k hk =>
      hintb (k + 1) (by omega)

    have hb1 : Integrable (bound (0 + 1)) μ := hintb 0 (Nat.zero_le _)
    have hIH := ih (E := X →L[ℝ] E) (F := F₁) (bound := fun j => bound (j + 1)) (s := s)
      hs h₁int hb1 h₁meas h₁bd h₁cd h₂int h₂meas h₂bd h₂cd h₂bdint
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
          (fun ξ => hlev0 ξ x) (hmeas' 0 (Nat.zero_le _) x (hmem x hx))
      · filter_upwards [hbd' 0 (Nat.zero_le _)] with ξ hξ
        intro y hy
        rw [norm_congr_isometry (fderivIteratedIso X E) (hlev0 ξ y)]
        exact hξ y (hmem y hy)
      · exact hintb 0 (Nat.zero_le _)
      · filter_upwards [hcd] with ξ hξ
        intro y hy
        exact ((hξ y (hmem y hy)).differentiableAt (by simp)).hasFDerivAt
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨(fun x => ∫ ξ, fderiv ℝ (F ξ) x ∂μ),
        ⟨Metric.ball x₀ ρ, Metric.ball_mem_nhds x₀ hρ, hfdiff⟩, hIH'⟩
theorem integrableOn_exp_abs_Iic {C κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun ξ : ℝ => C * Real.exp (-κ * |ξ|)) (Iic 0) := by
  have hbase : IntegrableOn (fun ξ : ℝ => Real.exp (κ * ξ)) (Iic 0) :=
    integrableOn_exp_mul_Iic hκ 0
  refine (hbase.const_mul C).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
  simp only [abs_of_nonpos (a := ξ) hξ]
  ring_nf
theorem integrableOn_exp_abs_Ici {C κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun ξ : ℝ => C * Real.exp (-κ * |ξ|)) (Ici 0) := by
  have hbase : IntegrableOn (fun ξ : ℝ => Real.exp (-κ * ξ)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (a := -κ) (by linarith) 0)
  refine (hbase.const_mul C).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
  simp only [abs_of_nonneg (a := ξ) hξ]
end Rev128SecondOrderBarrier
