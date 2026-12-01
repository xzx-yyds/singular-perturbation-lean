import SingularPerturbation.FirstOrder.R52RightReg

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
namespace DiplomPhysical.Pullback.ProtoR54
theorem abstract_moving_chain {Y V : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t₀ ξ₀ Dt g' : ℝ}
    (hYt : HasDerivAt (fun s => Y ξ₀ s) Dt t₀)
    (hsp : ∀ᶠ s in 𝓝 t₀, ∀ z ∈ uIcc ξ₀ (g s), HasDerivAt (fun u => Y u s) (V z s) z)
    (hVc : ContinuousAt (fun p : ℝ × ℝ => V p.1 p.2) (ξ₀, t₀))
    (hg : HasDerivAt g g' t₀) (hg0 : g t₀ = ξ₀) :
    HasDerivAt (fun s => Y (g s) s) (Dt + V ξ₀ t₀ * g') t₀ := by

  have hf1 : HasDerivAt (fun s => Y ξ₀ s) Dt t₀ := hYt

  have hwit : ∀ᶠ s in 𝓝 t₀, ∃ z : ℝ,
      |z - ξ₀| ≤ |g s - ξ₀| ∧ Y (g s) s - Y ξ₀ s = V z s * (g s - ξ₀) := by
    filter_upwards [hsp] with s hspS

    have hfc1 : ContinuousOn (fun u => Y u s) (Icc ξ₀ (g s)) := fun x hx =>
      (hspS x (Set.Icc_subset_uIcc hx)).continuousAt.continuousWithinAt
    have hfc2 : ContinuousOn (fun u => Y u s) (Icc (g s) ξ₀) := fun x hx =>
      (hspS x ((Set.uIcc_comm (g s) ξ₀) ▸ Set.Icc_subset_uIcc hx)).continuousAt.continuousWithinAt
    have hder1 : ∀ x ∈ Ioo ξ₀ (g s), HasDerivAt (fun u => Y u s) (V x s) x :=
      fun x hx => hspS x (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hx))
    have hder2 : ∀ x ∈ Ioo (g s) ξ₀, HasDerivAt (fun u => Y u s) (V x s) x :=
      fun x hx => hspS x ((Set.uIcc_comm (g s) ξ₀) ▸ Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hx))
    rcases lt_trichotomy ξ₀ (g s) with hlt | heq | hgt
    · obtain ⟨c, hcmem, hceq⟩ :=
        exists_hasDerivAt_eq_slope (f := fun u => Y u s) (f' := fun u => V u s) hlt
          hfc1 hder1
      refine ⟨c, ?_, ?_⟩
      · have h2 : 0 ≤ c - ξ₀ := by linarith [hcmem.1]
        have h3 : 0 ≤ g s - ξ₀ := by linarith
        rw [abs_of_nonneg h2, abs_of_nonneg h3]
        linarith [hcmem.2]
      · rw [hceq]
        field_simp
    · refine ⟨ξ₀, ?_, ?_⟩
      · simp only [sub_self, abs_zero]
        exact abs_nonneg _
      · rw [heq]; ring
    · obtain ⟨c, hcmem, hceq⟩ :=
        exists_hasDerivAt_eq_slope (f := fun u => Y u s) (f' := fun u => V u s) hgt
          hfc2 hder2
      refine ⟨c, ?_, ?_⟩
      · have h1 : c - ξ₀ ≤ 0 := by linarith [hcmem.2]
        have h3 : g s - ξ₀ ≤ 0 := by linarith
        rw [abs_of_nonpos h1, abs_of_nonpos h3]
        linarith [hcmem.1]
      · rw [hceq]
        field_simp
        ring

  classical
  let c : ℝ → ℝ := fun s => Classical.epsilon (fun z =>
    |z - ξ₀| ≤ |g s - ξ₀| ∧ Y (g s) s - Y ξ₀ s = V z s * (g s - ξ₀))
  have hc : ∀ᶠ s in 𝓝 t₀, |c s - ξ₀| ≤ |g s - ξ₀| ∧
      Y (g s) s - Y ξ₀ s = V (c s) s * (g s - ξ₀) :=
    hwit.mono (fun _ hs => Classical.epsilon_spec hs)

  have hc0 : Tendsto (fun s => c s - ξ₀) (𝓝 t₀) (𝓝 0) := by
    have hgerr : Tendsto (fun s => g s - ξ₀) (𝓝 t₀) (𝓝 0) := by
      simpa [hg0] using hg.continuousAt.tendsto.sub_const (g t₀)
    have hle : ∀ᶠ s in 𝓝 t₀, ‖c s - ξ₀‖ ≤ |g s - ξ₀| := by
      filter_upwards [hc] with s hs
      rw [Real.norm_eq_abs]
      exact hs.1
    have hq : Tendsto (fun s => |g s - ξ₀|) (𝓝 t₀) (𝓝 0) := by
      simpa using hgerr.abs
    exact squeeze_zero_norm' hle hq
  have hcT : Tendsto (fun s => c s) (𝓝 t₀) (𝓝 ξ₀) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℝ => ξ₀) (𝓝 t₀) (𝓝 ξ₀)).add hc0
    simpa using this
  have hpair : Tendsto (fun s => (c s, s)) (𝓝 t₀) (𝓝 (ξ₀, t₀)) := by
    rw [nhds_prod_eq]
    exact hcT.prodMk tendsto_id
  have hA : Tendsto (fun s => V (c s) s) (𝓝 t₀) (𝓝 (V ξ₀ t₀)) := by
    have := hVc.tendsto.comp hpair
    simpa only [Function.comp_def] using this

  have hB : Tendsto (fun s => (g s - ξ₀) * (s - t₀)⁻¹) (𝓝[≠] t₀) (𝓝 g') := by
    have h := hasDerivAt_iff_tendsto_slope.mp hg
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [slope, smul_eq_mul, vsub_eq_sub, ← hg0, mul_comm]

  have hB0 : (fun s => Y (g s) s - Y ξ₀ s) t₀ = 0 := by
    simp only [hg0, sub_self]
  have hslope : Tendsto (slope (fun s => Y (g s) s - Y ξ₀ s) t₀) (𝓝[≠] t₀)
      (𝓝 (V ξ₀ t₀ * g')) := by
    have hprod := (hA.mono_left inf_le_left).mul hB
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hc.filter_mono inf_le_left] with s _ hs
    simp only [slope, smul_eq_mul, vsub_eq_sub, hB0, sub_zero]
    rw [hs.2]
    ring
  have hf2 : HasDerivAt (fun s => Y (g s) s - Y ξ₀ s) (V ξ₀ t₀ * g') t₀ :=
    hasDerivAt_iff_tendsto_slope.mpr hslope
  have hsum := hf1.add hf2
  have hfun : (fun s => Y ξ₀ s) + (fun s => Y (g s) s - Y ξ₀ s) = fun s => Y (g s) s := by
    funext s
    simp only [Pi.add_apply]
    ring
  rw [hfun] at hsum
  exact hsum
end DiplomPhysical.Pullback.ProtoR54
