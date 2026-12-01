import SingularPerturbation.SecondOrder.Rev128SecP2Level

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
noncomputable def levelCurve (p a b : ℝ) : ℝ → ℝ := fun s => p + s * a + s ^ 2 * b
private theorem tendsto_levelCurve_within {p a b δ : ℝ} (hδ : 0 < δ) :
    Tendsto (levelCurve p a b) (𝓝[>] (0 : ℝ)) (𝓝[Icc (p - δ) (p + δ)] p) := by
  have hc : ContinuousAt (levelCurve p a b) 0 := by
    change ContinuousAt (fun s : ℝ => p + s * a + s ^ 2 * b) 0
    fun_prop
  have hp : Tendsto (levelCurve p a b) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have h : Tendsto (levelCurve p a b) (𝓝[>] (0 : ℝ)) (𝓝 (levelCurve p a b 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [levelCurve] using h
  refine tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
  have hopen : Ioo (p - δ) (p + δ) ∈ 𝓝 p := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hp.eventually hopen] with s hs
  exact ⟨hs.1.le, hs.2.le⟩
private theorem taylor_one_eval_at {f : ℝ → ℝ} {S : Set ℝ} {p y : ℝ} :
    taylorWithinEval f 1 S p y = f p + (y - p) * iteratedDerivWithin 1 f S p := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [smul_eq_mul]
theorem taylor_one_level {f : ℝ → ℝ} {p a b d₁ δ : ℝ} (hδ : 0 < δ)
    (hc : ContDiffOn ℝ 1 f (Icc (p - δ) (p + δ)))
    (hd : iteratedDerivWithin 1 f (Icc (p - δ) (p + δ)) p = d₁) :
    Tendsto (fun s => (f (levelCurve p a b s) - f p - s * a * d₁) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let l := levelCurve p a b
  have hp : p ∈ Icc (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  have hb := Real.taylor_tendsto (s := Icc (p - δ) (p + δ)) (x₀ := p) (n := 1)
    (convex_Icc _ _) hp hc
  have hb' := hb.comp (tendsto_levelCurve_within (a := a) (b := b) hδ)
  have hr : Tendsto (fun s => (f (l s) - f p - (l s - p) * d₁) / (l s - p))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hb'.congr' (Filter.Eventually.of_forall (fun s => ?_))
    simp only [Function.comp_def, taylor_one_eval_at, hd, pow_one, l]
    ring
  have ha : Tendsto (fun s => (l s - p) / s) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hh : Tendsto (fun s : ℝ => a + s * b) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hc : ContinuousAt (fun s : ℝ => a + s * b) 0 := by fun_prop
      have h : Tendsto (fun s : ℝ => a + s * b) (𝓝[>] (0 : ℝ))
          (𝓝 ((fun s : ℝ => a + s * b) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    refine hh.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp [hs]
    simp only [l, levelCurve]
    ring
  have hprod := hr.mul ha
  rw [zero_mul] at hprod
  have hsmall : Tendsto (fun s : ℝ => s * b * d₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => s * b * d₁) 0 := by fun_prop
    have hh : Tendsto (fun s : ℝ => s * b * d₁) (𝓝[>] (0 : ℝ))
        (𝓝 ((fun s : ℝ => s * b * d₁) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh
  have hsum := hprod.add hsmall
  rw [zero_add] at hsum
  change Tendsto (fun s => (f (l s) - f p - s * a * d₁) / s) (𝓝[>] (0 : ℝ)) (𝓝 0)
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  by_cases h : l s - p = 0
  · have hlp : l s = p := sub_eq_zero.mp h
    have hz : s * (a + s * b) = 0 := by
      dsimp [l, levelCurve] at h
      nlinarith
    have hrel : a + s * b = 0 := (mul_eq_zero.mp hz).resolve_left hs
    rw [hlp]
    field_simp [hs]
    linear_combination (s * d₁) * hrel
  · field_simp [hs, h]
    dsimp [l, levelCurve]
    ring
theorem taylor_two_level {f : ℝ → ℝ} {p a b d₁ d₂ δ : ℝ} (hδ : 0 < δ)
    (hc : ContDiffOn ℝ 2 f (Icc (p - δ) (p + δ)))
    (hd₁ : iteratedDerivWithin 1 f (Icc (p - δ) (p + δ)) p = d₁)
    (hd₂ : iteratedDerivWithin 2 f (Icc (p - δ) (p + δ)) p = d₂) :
    Tendsto (fun s => (f (levelCurve p a b s) - f p - s * a * d₁ -
      s ^ 2 * (b * d₁ + (a ^ 2 / 2) * d₂)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let l := levelCurve p a b
  have hp : p ∈ Icc (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  have hb := Real.taylor_tendsto (s := Icc (p - δ) (p + δ)) (x₀ := p) (n := 2)
    (convex_Icc _ _) hp hc
  have hb' := hb.comp (tendsto_levelCurve_within (a := a) (b := b) hδ)
  have hr : Tendsto (fun s => (f (l s) - f p - (l s - p) * d₁ -
      ((l s - p) ^ 2 / 2) * d₂) / (l s - p) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hb'.congr' (Filter.Eventually.of_forall (fun s => ?_))
    simp only [Function.comp_def, taylor_two_eval, hd₁, hd₂, l]
    ring
  have ha : Tendsto (fun s => (l s - p) / s) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hh : Tendsto (fun s : ℝ => a + s * b) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hc : ContinuousAt (fun s : ℝ => a + s * b) 0 := by fun_prop
      have h : Tendsto (fun s : ℝ => a + s * b) (𝓝[>] (0 : ℝ))
          (𝓝 ((fun s : ℝ => a + s * b) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    refine hh.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp [hs]
    simp only [l, levelCurve]
    ring
  have hprod := hr.mul (ha.pow 2)
  rw [zero_mul] at hprod
  have hsmall : Tendsto (fun s : ℝ => s * a * b * d₂ + (s ^ 2 * b ^ 2 / 2) * d₂)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc1 : ContinuousAt (fun s : ℝ => s * a * b * d₂) 0 := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => (s ^ 2 * b ^ 2 / 2) * d₂) 0 := by fun_prop
    have h1 : Tendsto (fun s : ℝ => s * a * b * d₂) (𝓝[>] (0 : ℝ))
        (𝓝 ((fun s : ℝ => s * a * b * d₂) 0)) := hc1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => (s ^ 2 * b ^ 2 / 2) * d₂) (𝓝[>] (0 : ℝ))
        (𝓝 ((fun s : ℝ => (s ^ 2 * b ^ 2 / 2) * d₂) 0)) := hc2.tendsto.mono_left nhdsWithin_le_nhds
    have hh := h1.add h2
    simpa using hh
  have hsum := hprod.add hsmall
  rw [zero_add] at hsum
  change Tendsto (fun s => (f (l s) - f p - s * a * d₁ -
    s ^ 2 * (b * d₁ + (a ^ 2 / 2) * d₂)) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  by_cases h : l s - p = 0
  · have hlp : l s = p := sub_eq_zero.mp h
    have hz : s * (a + s * b) = 0 := by
      dsimp [l, levelCurve] at h
      nlinarith
    have hrel : a + s * b = 0 := (mul_eq_zero.mp hz).resolve_left hs
    rw [hlp]
    have ha : a = -s * b := by linarith
    rw [ha]
    field_simp [hs]
    ring
  · field_simp [hs, h]
    dsimp [l, levelCurve]
    ring
end Rev128SecondOrderBarrier
