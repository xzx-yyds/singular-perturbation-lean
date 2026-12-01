import SingularPerturbation.Physical
set_option autoImplicit false
open Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.RegularData
open scoped Topology ContDiff
namespace Rev127ReviewPlanSecondOrder
noncomputable def coeff (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun s => g s / s ^ n)
end Rev127ReviewPlanSecondOrder
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem coeff_eq_of_tendsto {n : ℕ} {g : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    coeff n g = c :=
  h.limUnder_eq
theorem taylorWithinEval_two_eq {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (h0 : f 0 = 0) (h1 : iteratedDerivWithin 1 f s 0 = 0) :
    taylorWithinEval f 2 s 0 x
      = ((2 : ℝ)⁻¹ * x ^ 2) * iteratedDerivWithin 2 f s 0 := by
  rw [taylor_within_apply, Finset.sum_eq_single 2]
  · simp only [sub_zero, smul_eq_mul, Nat.factorial]
    norm_num
  · intro j hj hjne
    have hjlt : j < 2 := by
      have := Finset.mem_range.mp hj
      omega
    interval_cases j
    · simpa only [iteratedDerivWithin_zero, sub_zero, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_smul] using h0
    · simp only [h1, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem tendsto_div_sq_of_peano {f : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hf : ContDiffOn ℝ 2 f (Icc 0 E)) (h0 : f 0 = 0) (hd : HasDerivAt f 0 0) :
    Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedDerivWithin 2 f (Icc 0 E) 0 / 2)) := by
  have hmem : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hI1 : iteratedDerivWithin 1 f (Icc 0 E) 0 = 0 := by
    rw [iteratedDerivWithin_one]
    exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hE).uniqueDiffWithinAt hmem)
  have hbase := Real.taylor_tendsto (s := Icc 0 E) (convex_Icc 0 E) hmem hf
  have hrew : (fun x : ℝ => (f x - taylorWithinEval f 2 (Icc 0 E) 0 x) / (x - 0) ^ 2)
      = (fun x : ℝ => (f x - ((2 : ℝ)⁻¹ * x ^ 2)
          * iteratedDerivWithin 2 f (Icc 0 E) 0) / x ^ 2) := by
    funext x
    rw [taylorWithinEval_two_eq h0 hI1, sub_zero]
  rw [hrew] at hbase

  have hsplit := hbase.add_const
    ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0)
  simp only [zero_add] at hsplit
  have hfact : ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0)
      = iteratedDerivWithin 2 f (Icc 0 E) 0 / 2 := by ring
  rw [hfact] at hsplit
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 E] 0 := by
    rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hE))]
    refine nhdsWithin_mono _ ?_
    intro z hz
    exact ⟨le_of_lt hz.2, le_of_lt hz.1⟩
  refine (hsplit.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
  have h1 : (f x - 2⁻¹ * x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0) / x ^ 2
      = f x / x ^ 2 - 2⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0 := by
    have hrew2 : 2⁻¹ * x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0
        = 2⁻¹ * (x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0) := by ring
    rw [hrew2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hx0]
  rw [h1]
  ring
theorem nhdsGT_le_nhdsWithin_Icc {δ : ℝ} (hδ : 0 < δ) :
    𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) δ] 0 := by
  rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hδ))]
  refine nhdsWithin_mono _ ?_
  intro z hz
  exact ⟨le_of_lt hz.2, le_of_lt hz.1⟩

theorem eventually_ne_zero_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ne_of_gt hs

theorem taylorWithinEval_one_eq {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    taylorWithinEval f 1 s 0 x = f 0 + x * iteratedDerivWithin 1 f s 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [smul_eq_mul]

theorem l1_zero {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContDiffOn ℝ 1 h (Icc (0 : ℝ) δ)) (h0 : h 0 = 0)
    (hd : derivWithin h (Icc (0 : ℝ) δ) 0 = 0) :
    Tendsto (fun s => h s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hbase := Real.taylor_tendsto (s := Icc (0 : ℝ) δ) (convex_Icc 0 δ) hmem hc
  have hrew : (fun x : ℝ => (h x - taylorWithinEval h 1 (Icc (0 : ℝ) δ) 0 x) / (x - 0) ^ 1)
      = (fun x : ℝ => h x / x) := by
    funext x
    rw [taylorWithinEval_one_eq, iteratedDerivWithin_one, h0, hd]
    simp
  rw [hrew] at hbase
  exact hbase.mono_left (nhdsGT_le_nhdsWithin_Icc hδ)

theorem l2_zero {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContDiffOn ℝ 2 h (Icc (0 : ℝ) δ)) (h0 : h 0 = 0)
    (hd : HasDerivAt h 0 0) (hd2 : iteratedDerivWithin 2 h (Icc (0 : ℝ) δ) 0 = 0) :
    Tendsto (fun s => h s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_div_sq_of_peano (f := h) hδ hc h0 hd
  rw [hd2] at h
  simpa using h

theorem sq_of_div (h : ℝ → ℝ) (hh : Tendsto (fun s => h s / s) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => s * h s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine hh.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp

theorem sq_mul_sub {B : ℝ → ℝ} (hB : ContinuousAt B 0) :
    Tendsto (fun s => s ^ 2 * (B s - B 0) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun s => B s - B 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s => B s - B 0) (𝓝 (0 : ℝ)) (𝓝 (B 0 - B 0)) :=
      hB.tendsto.sub_const (B 0)
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp

theorem div_sq_mul {f B : ℝ → ℝ} (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hB : ContinuousAt B 0) :
    Tendsto (fun s => f s * B s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (B 0)) := hB.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s => f s / s ^ 2 * B s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hf.mul h2
    simpa using h
  refine h3.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp

theorem div_sq_add {f g : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : Tendsto (fun s => g s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (f s + g s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => f s / s ^ 2 + g s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hf.add hg
    simpa using h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  rw [add_div]

theorem div_sq_sub {f g : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : Tendsto (fun s => g s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (f s - g s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => f s / s ^ 2 - g s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hf.sub hg
    simpa using h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  rw [sub_div]

theorem div_sq_const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => c * f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => c * (f s / s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hf.const_mul c
    simpa using h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp

theorem div_sq_neg {f : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => -f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => -(f s / s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hf.neg
    simpa using h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  rw [neg_div]

theorem frozen_limit_of_split {G r : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hsplit : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s = c₀ + c₁ * s + c₂ * s ^ 2 + r s)
    (h0 : c₀ = 0) (h1 : c₁ = 0)
    (hr : Tendsto (fun s => r s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    coeff 2 G = c₂ ∧ Tendsto (fun s => G s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 c₂) := by
  have hquot : Tendsto (fun s => G s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 c₂) := by
    have hr' : Tendsto (fun s => r s / s ^ 2 + c₂) (𝓝[>] (0 : ℝ)) (𝓝 (0 + c₂)) :=
      hr.add_const c₂
    rw [zero_add] at hr'
    refine hr'.congr' ?_
    filter_upwards [hsplit, eventually_ne_zero_gt] with s hs hne
    rw [hs, h0, h1, zero_mul, zero_add]
    field_simp
    ring
  refine ⟨?_, hquot⟩
  rw [coeff_eq_of_tendsto hquot]
end Rev128SecondOrderBarrier
