import SingularPerturbation.MathlibBridge

open Set Real MeasureTheory Filter
open scoped Topology intervalIntegral
namespace DiplomP2j
theorem transversality_local_unique {g : ℝ → ℝ} {x₀ c : ℝ}
    (hg : HasDerivAt g c x₀) (hc : c ≠ 0) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ → g x ≠ g x₀ := by
  have hpos : 0 < |c| / 2 := by positivity
  have h1 : ∀ᶠ y in 𝓝[≠] x₀, |slope g x₀ y - c| < |c| / 2 := by
    have h := hg.tendsto_slope.eventually (Metric.ball_mem_nhds c hpos)
    simpa [Real.dist_eq] using h
  have hev : ∀ᶠ y in 𝓝[≠] x₀, |c| / 2 < |slope g x₀ y| := by
    filter_upwards [h1] with y hy
    have htri : |c| ≤ |slope g x₀ y| + |slope g x₀ y - c| := by
      simpa using abs_sub_le (0 : ℝ) (slope g x₀ y) c
    linarith
  rw [eventually_nhdsWithin_iff] at hev
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδprop⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hxne hxdist
  have hx' : dist x x₀ < δ := by simpa [Real.dist_eq, abs_sub_comm] using hxdist
  have hslope := hδprop hx' hxne
  intro hgx
  have hzero : slope g x₀ x = 0 := by
    simp [slope, hgx]
  rw [hzero] at hslope
  simp at hslope
  linarith
theorem transversal_of_deriv_ne_zero {g : ℝ → ℝ} {x₀ : ℝ}
    (hd : DifferentiableAt ℝ g x₀) (h : deriv g x₀ ≠ 0) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ → g x ≠ g x₀ :=
  transversality_local_unique hd.hasDerivAt h
theorem first_order_correction_unique (D G : ℝ) (hD : D ≠ 0) :
    ∃! x1 : ℝ, D * x1 + G = 0 := by
  have hw : D * (-G / D) + G = 0 := by
    field_simp [hD]
    ring
  refine ⟨-G / D, hw, ?_⟩
  intro y hy
  have h1 : D * y = -G := by linarith
  have h2 : D * (-G / D) = -G := by
    field_simp [hD]
  have h3 : D * y = D * (-G / D) := by rw [h1, h2]
  exact mul_left_cancel₀ hD h3
theorem first_order_correction_eq (D G : ℝ) (hD : D ≠ 0) :
    D * (-G / D) + G = 0 := by
  field_simp [hD]
  ring
end DiplomP2j
