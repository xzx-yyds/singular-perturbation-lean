import SingularPerturbation.MathlibBridge

open Real
open scoped Topology
namespace DiplomP2d
variable {f : ℝ → ℝ → ℝ → ℝ}
theorem stretch_forward {ε : ℝ} (hε : ε ≠ 0) {y : ℝ → ℝ}
    (hy : ∀ x : ℝ, HasDerivAt y (f (y x) x ε / ε) x) :
    ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ => y (ε * ξ)) (f (y (ε * ξ)) (ε * ξ) ε) ξ := by
  intro ξ
  have hlin : HasDerivAt (fun ξ : ℝ => ε * ξ) ε ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ε
  have hcomp := (hy (ε * ξ)).comp ξ hlin
  have hval : f (y (ε * ξ)) (ε * ξ) ε / ε * ε = f (y (ε * ξ)) (ε * ξ) ε := by
    field_simp
  rw [hval] at hcomp
  simpa [Function.comp_def] using hcomp
theorem stretch_backward {ε : ℝ} (hε : ε ≠ 0) {Y : ℝ → ℝ}
    (hY : ∀ ξ : ℝ, HasDerivAt Y (f (Y ξ) (ε * ξ) ε) ξ) :
    ∀ x : ℝ, HasDerivAt (fun x : ℝ => Y (x / ε)) (f (Y (x / ε)) x ε / ε) x := by
  intro x
  have hlin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) x := by
    simpa using (hasDerivAt_id x).div_const ε
  have harg : ε * (x / ε) = x := by field_simp
  have hYx : HasDerivAt Y (f (Y (x / ε)) x ε) (x / ε) := by
    have h := hY (x / ε)
    rwa [harg] at h
  have hcomp := hYx.comp x hlin
  have hval : f (Y (x / ε)) x ε * (1 / ε) = f (Y (x / ε)) x ε / ε := by ring
  rw [hval] at hcomp
  simpa [Function.comp_def] using hcomp
theorem stretch_iff {ε : ℝ} (hε : ε ≠ 0) {y : ℝ → ℝ} :
    (∀ x : ℝ, HasDerivAt y (f (y x) x ε / ε) x) ↔
      ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ => y (ε * ξ)) (f (y (ε * ξ)) (ε * ξ) ε) ξ := by
  constructor
  · exact stretch_forward hε
  · intro hY x
    have h := stretch_backward (f := f) hε hY x
    have harg : ∀ x : ℝ, ε * (x / ε) = x := fun x => by field_simp
    simp only [harg] at h
    exact h
theorem stretch_init (ε : ℝ) (y : ℝ → ℝ) : (fun ξ : ℝ => y (ε * ξ)) 0 = y 0 := by
  simp
def augField (f : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p => (f p.1 (ε * p.2) ε, 1)
theorem exists_local_solution_stretched {f : ℝ → ℝ → ℝ → ℝ} {ε y0 : ℝ}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => f p.1 (ε * p.2) ε) (y0, 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Y : ℝ → ℝ,
      Y 0 = y0 ∧ ∀ ξ ∈ Set.Ioo (-ε₀) ε₀, HasDerivAt Y (f (Y ξ) (ε * ξ) ε) ξ := by
  have hg : ContDiffAt ℝ 1 (augField f ε) (y0, 0) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => f p.1 (ε * p.2) ε) (y0, 0) := hf
    have h2 : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (1 : ℝ)) (y0, 0) := contDiffAt_const
    have h := h1.prodMk h2
    exact h
  obtain ⟨r, hr, ε₀, hε₀, hsol⟩ :=
    hg.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt (0 : ℝ)
  have hmem : ((y0, 0) : ℝ × ℝ) ∈ Metric.closedBall ((y0, 0) : ℝ × ℝ) r := by
    rw [Metric.mem_closedBall]
    simpa using hr.le
  obtain ⟨α, hα0, hα⟩ := hsol (y0, 0) hmem
  refine ⟨ε₀, hε₀, fun t => (α t).1, ?_, ?_⟩
  · simp [hα0]
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 - ε₀) (0 + ε₀) := by simpa using ht

    have hβ : (α t).2 = t := by
      have hderiv : Set.EqOn (deriv (fun s : ℝ => (α s).2 - s)) 0 (Set.Ioo (-ε₀) ε₀) := by
        intro s hs
        have hs' : s ∈ Set.Ioo (0 - ε₀) (0 + ε₀) := by simpa using hs
        have h1 : HasDerivAt (fun s : ℝ => (α s).2) 1 s := by
          have hv : (ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL
              ContinuousLinearMap.toSpanSingleton ℝ (augField f ε (α s))) 1 = 1 := by simp [augField]
          have h := (hα s hs').hasFDerivAt.snd.hasDerivAt
          rw [hv] at h
          exact h
        have h3 : HasDerivAt (fun s : ℝ => (α s).2 - s) (1 - 1) s :=
          h1.sub (hasDerivAt_id s)
        simpa using h3.deriv
      have hdiff : DifferentiableOn ℝ (fun s : ℝ => (α s).2 - s) (Set.Ioo (-ε₀) ε₀) := by
        intro s hs
        have hs' : s ∈ Set.Ioo (0 - ε₀) (0 + ε₀) := by simpa using hs
        have h1 : HasDerivAt (fun s : ℝ => (α s).2) 1 s := by
          have hv : (ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL
              ContinuousLinearMap.toSpanSingleton ℝ (augField f ε (α s))) 1 = 1 := by simp [augField]
          have h := (hα s hs').hasFDerivAt.snd.hasDerivAt
          rw [hv] at h
          exact h
        exact (h1.sub (hasDerivAt_id s)).differentiableAt.differentiableWithinAt
      have hconst : (fun s : ℝ => (α s).2 - s) 0 = (fun s : ℝ => (α s).2 - s) t :=
        IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hdiff hderiv
          (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀) ht
      have hbeta0 : (fun s : ℝ => (α s).2 - s) 0 = 0 := by
        simp [hα0]
      rw [hbeta0] at hconst
      linarith

    have hfst : HasDerivAt (fun t : ℝ => (α t).1) ((augField f ε (α t)).1) t := by
      simpa using (hα t ht').hasFDerivAt.fst.hasDerivAt
    have hval : (augField f ε (α t)).1 = f (α t).1 (ε * (α t).2) ε := rfl
    rw [hval, hβ] at hfst
    exact hfst
theorem stretch_backward_on {ε : ℝ} (hε : 0 < ε) {Y : ℝ → ℝ} {ε₀ : ℝ}
    (hY : ∀ ξ ∈ Set.Ioo (-ε₀) ε₀, HasDerivAt Y (f (Y ξ) (ε * ξ) ε) ξ) :
    ∀ x ∈ Set.Ioo (-(ε * ε₀)) (ε * ε₀),
      HasDerivAt (fun x : ℝ => Y (x / ε)) (f (Y (x / ε)) x ε / ε) x := by
  intro x hx
  rw [Set.mem_Ioo] at hx
  have hx' : x / ε ∈ Set.Ioo (-ε₀) ε₀ := by
    rw [Set.mem_Ioo]
    constructor
    · rw [lt_div_iff₀ hε]
      linarith [hx.1]
    · rw [div_lt_iff₀ hε]
      linarith [hx.2]
  have hlin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) x := by
    simpa using (hasDerivAt_id x).div_const ε
  have harg : ε * (x / ε) = x := by field_simp
  have hYx : HasDerivAt Y (f (Y (x / ε)) x ε) (x / ε) := by
    have h := hY (x / ε) hx'
    rwa [harg] at h
  have hcomp := hYx.comp x hlin
  have hval : f (Y (x / ε)) x ε * (1 / ε) = f (Y (x / ε)) x ε / ε := by ring
  rw [hval] at hcomp
  simpa [Function.comp_def] using hcomp
theorem exists_local_solution_original {f : ℝ → ℝ → ℝ → ℝ} {ε y0 : ℝ} (hε : 0 < ε)
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => f p.1 (ε * p.2) ε) (y0, 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ y : ℝ → ℝ,
      y 0 = y0 ∧ ∀ x ∈ Set.Ioo (-(ε * ε₀)) (ε * ε₀),
        HasDerivAt y (f (y x) x ε / ε) x := by
  obtain ⟨ε₀, hε₀, Y, hY0, hY⟩ := exists_local_solution_stretched (f := f) hf
  refine ⟨ε₀, hε₀, fun x => Y (x / ε), ?_, ?_⟩
  · simp only [zero_div, hY0]
  · exact stretch_backward_on (f := f) hε hY
theorem stretched_solution_unique {f : ℝ → ℝ → ℝ → ℝ} {ε K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y₁ y₂ : ℝ, |f y₁ x ε - f y₂ x ε| ≤ K * |y₁ - y₂|)
    {a b : ℝ} {Y₁ Y₂ : ℝ → ℝ}
    (h1 : ContinuousOn Y₁ (Set.Icc a b))
    (h1' : ∀ t ∈ Set.Ico a b, HasDerivAt Y₁ (f (Y₁ t) (ε * t) ε) t)
    (h2 : ContinuousOn Y₂ (Set.Icc a b))
    (h2' : ∀ t ∈ Set.Ico a b, HasDerivAt Y₂ (f (Y₂ t) (ε * t) ε) t)
    (h0 : Y₁ a = Y₂ a) :
    Set.EqOn Y₁ Y₂ (Set.Icc a b) := by
  refine ODE_solution_unique (v := fun t y => f y (ε * t) ε) (K := ⟨K, hK⟩) ?_ h1 ?_ h2 ?_ h0
  · intro t
    refine LipschitzWith.of_dist_le_mul (fun y₁ y₂ => ?_)
    rw [Real.dist_eq, Real.dist_eq]
    exact hLip (ε * t) y₁ y₂
  · intro t ht
    exact (h1' t ht).hasDerivWithinAt
  · intro t ht
    exact (h2' t ht).hasDerivWithinAt
end DiplomP2d
