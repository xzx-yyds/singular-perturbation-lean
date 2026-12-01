import SingularPerturbation.Rev129D2Kernel

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter
open scoped Topology Interval

theorem deriv_nonpos_of_isMinOn_Ioc {g : ℝ → ℝ} {r₀ r_star g' : ℝ}
    (hr_star : r_star ∈ Ioc 0 r₀)
    (hmin : ∀ r ∈ Icc 0 r₀, g r_star ≤ g r)
    (hg : HasDerivAt g g' r_star) : g' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope := hg.tendsto_slope_zero_left
  have hpos_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 < (g (r_star + h) - g r_star) / h :=
    (hslope.eventually (lt_mem_nhds hpos)).mono fun h hh => by
      simpa [smul_eq_mul, div_eq_inv_mul] using hh
  have hmem_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), r_star + h ∈ Icc 0 r₀ ∧ h < 0 := by
    have h1 : Ioo (-r_star) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr hr_star.1)
    filter_upwards [h1] with h hh
    exact ⟨⟨by linarith [hh.1], by linarith [hh.2, hr_star.2]⟩, hh.2⟩
  rcases (hpos_ev.and hmem_ev).exists with ⟨h, hh_pos, hr_mem, hh_neg⟩
  have hlt : g (r_star + h) - g r_star < 0 := by
    nlinarith [div_mul_cancel₀ (g (r_star + h) - g r_star) hh_neg.ne]
  linarith [hmin (r_star + h) hr_mem]

theorem second_deriv_nonneg_of_isLocalMin {f f₁ : ℝ → ℝ} {x f'' : ℝ}
    (hmin : IsLocalMin f x)
    (hf : ∀ y, HasDerivAt f (f₁ y) y)
    (hf₁ : HasDerivAt f₁ f'' x) : 0 ≤ f'' := by
  by_contra hneg
  push Not at hneg
  have h0 : f₁ x = 0 := by
    have := hmin.deriv_eq_zero
    rw [(hf x).deriv] at this
    exact this
  have hslope := hf₁.tendsto_slope_zero_right
  have hneg_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (f₁ (x + h) - f₁ x) / h < 0 :=
    (hslope.eventually (gt_mem_nhds hneg)).mono fun h hh => by
      simpa [smul_eq_mul, div_eq_inv_mul] using hh
  have hlt_ev : ∀ᶠ y in 𝓝[>] x, f₁ y < 0 := by
    have hmap : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun y : ℝ => y - x) x := continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact sub_pos.mpr (mem_Ioi.mp hy)
    filter_upwards [hmap.eventually hneg_ev, self_mem_nhdsWithin] with y hy hyx
    have hy0 : 0 < y - x := sub_pos.mpr (mem_Ioi.mp hyx)
    have hdiv : (f₁ y - f₁ x) / (y - x) < 0 := by simpa [add_sub_cancel] using hy
    have hmul : f₁ y - f₁ x < 0 := by
      nlinarith [div_mul_cancel₀ (f₁ y - f₁ x) hy0.ne']
    linarith
  have hmvt_ev : ∀ᶠ y in 𝓝[>] x, f x ≤ f y :=
    hmin.filter_mono nhdsWithin_le_nhds
  have h_all : ∀ᶠ y in 𝓝[>] x, ∀ z ∈ Ioo x y, f₁ z < 0 := by
    rw [eventually_nhdsWithin_iff] at hlt_ev
    rcases Filter.Eventually.exists_mem hlt_ev with ⟨U, hU_nhds, hU⟩
    rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨ρ, hρ, hB⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy _hyx z hz
    have hz_ball : z ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      have : |z - x| < |y - x| := by
        rw [abs_of_pos (sub_pos.mpr hz.1), abs_of_pos (sub_pos.mpr (lt_trans hz.1 hz.2))]
        linarith [hz.2]
      linarith
    exact hU z (hB hz_ball) hz.1
  rcases (h_all.and (hmvt_ev.and self_mem_nhdsWithin)).exists with ⟨y, hneg_z, hle_y, hyx⟩
  have hcont : ContinuousOn f (Icc x y) := fun z _ => (hf z).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo x y, HasDerivAt f (f₁ z) z := fun z _ => hf z
  rcases exists_hasDerivAt_eq_slope f f₁ hyx hcont hdiff with ⟨c, hc, hslope_eq⟩
  have hfc : f₁ c < 0 := hneg_z c hc
  have h1 : (f y - f x) / (y - x) < 0 := hslope_eq ▸ hfc
  have hy0 : 0 < y - x := sub_pos.mpr hyx
  have h2 : f y - f x < 0 := by nlinarith [div_mul_cancel₀ (f y - f x) hy0.ne']
  linarith [hle_y]

theorem GderivX_continuous_y (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Continuous (fun y => GderivX m r x y) := by
  have h1 : Continuous (fun y : ℝ => (r, x, y)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h2 : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2) ∘
      fun y : ℝ => (r, x, y)) univ :=
    (GderivX_continuousOn m).comp h1.continuousOn fun _ _ => ⟨hr, trivial⟩
  exact continuousOn_univ.mp h2

theorem GderivX_continuousOn_2d (m : ℕ) {a b y : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => GderivX m p.1 p.2 y) (Icc a b ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (p.1, p.2, y)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have h2 : ContinuousOn ((fun q : ℝ × ℝ × ℝ => GderivX m q.1 q.2.1 q.2.2) ∘
      fun p : ℝ × ℝ => (p.1, p.2, y)) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    (GderivX_continuousOn m).comp h1.continuousOn fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, trivial⟩
  exact h2

theorem GderivX_compact_bdd (m : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc a b, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |GderivX m r x y| ≤ M := by
  let K : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : K ⊆ (Ioi 0) ×ˢ univ := fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, trivial⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => |GderivX m p.1 p.2.1 p.2.2|) K :=
    (GderivX_continuousOn m).abs.mono hK_sub
  rcases hKc.bddAbove_image hcont with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun r hr x hx y hy => ?_⟩
  exact (hM ⟨(r, x, y), ⟨hr, hx, hy⟩, rfl⟩).trans (le_max_left _ _)

theorem G_conv_continuousOn {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y in (-1 : ℝ)..1, G p.1 p.2 y * φ y)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := by
  rcases GderivX_compact_bdd 0 ha (b := b) with ⟨MG, hMG, hG_bd⟩
  rcases (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hφ.continuousOn.abs with ⟨Mφ, hMφ⟩
  let M : ℝ := MG * max Mφ 0
  have h_uIoc : Ι (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  intro p₀ hp₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hrp : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
    have hG_cont : Continuous (fun y => GderivX 0 p.1 p.2 y) := GderivX_continuous_y 0 hrp p.2
    have heq : (fun y => G p.1 p.2 y * φ y) = fun y => GderivX 0 p.1 p.2 y * φ y := by
      funext y; rw [G_eq_GderivX_zero hrp]
    rw [heq]
    exact (hG_cont.mul hφ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine Eventually.of_forall fun y hy => ?_
    have hy1 : y ∈ Icc (-1 : ℝ) 1 := h_uIoc hy
    have hrp : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
    rw [Real.norm_eq_abs, abs_mul, G_eq_GderivX_zero hrp]
    have hb1 : |GderivX 0 p.1 p.2 y| ≤ MG := hG_bd p.1 hp.1 p.2 hp.2 y hy1
    have hb2 : |φ y| ≤ max Mφ 0 := (hMφ ⟨y, hy1, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul hb1 hb2 (abs_nonneg _) hMG
  · refine Eventually.of_forall fun y _ => ?_
    have hG : ContinuousOn (fun p : ℝ × ℝ => GderivX 0 p.1 p.2 y)
        (Icc a b ×ˢ Icc (-1 : ℝ) 1) := GderivX_continuousOn_2d 0 ha
    have h0 : ContinuousOn (fun p : ℝ × ℝ => GderivX 0 p.1 p.2 y * φ y)
        (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
      hG.mul_const (φ y)
    have hGeq : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2 y * φ y)
        (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
      h0.congr fun p hp => by rw [G_eq_GderivX_zero (lt_of_lt_of_le ha hp.1.1)]
    exact hGeq p₀ hp₀

theorem G_conv_hasDerivAt_x (m : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {r x : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x' => ∫ y in (-1 : ℝ)..1, GderivX m r x' y * φ y)
      (∫ y in (-1 : ℝ)..1, GderivX (m + 1) r x y * φ y) x := by
  let K : Set (ℝ × ℝ × ℝ) := Icc r r ×ˢ (Icc (x - 1) (x + 1) ×ˢ Icc (-1 : ℝ) 1)
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => |GderivX (m + 1) p.1 p.2.1 p.2.2|) K :=
    (GderivX_continuousOn (m + 1)).abs.mono fun p hp => ⟨lt_of_lt_of_le hr hp.1.1, trivial⟩
  rcases hKc.bddAbove_image hcont with ⟨MG, hMG⟩
  rcases (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hφ.continuousOn.abs with ⟨Mφ, hMφ⟩
  let M : ℝ := max MG 0 * max Mφ 0
  have hIoo_mem : Ioo (x - 1) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have h_uIoc : Ι (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
  have hmeas_fn : ∀ x', AEStronglyMeasurable (fun y => GderivX m r x' y * φ y)
      (volume.restrict (Ι (-1 : ℝ) 1)) := fun x' =>
    ((GderivX_continuous_y m hr x').mul hφ).aestronglyMeasurable
  have hmeas_d : AEStronglyMeasurable (fun y => GderivX (m + 1) r x y * φ y)
      (volume.restrict (Ι (-1 : ℝ) 1)) :=
    ((GderivX_continuous_y (m + 1) hr x).mul hφ).aestronglyMeasurable
  have hint_0 : IntervalIntegrable (fun y => GderivX m r x y * φ y) volume (-1) 1 :=
    ((GderivX_continuous_y m hr x).mul hφ).intervalIntegrable _ _
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M)
    (F' := fun x' y => GderivX (m + 1) r x' y * φ y) hIoo_mem
    (Eventually.of_forall hmeas_fn) hint_0 hmeas_d ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun y hy x' hx' => ?_
    have hy1 : y ∈ Icc (-1 : ℝ) 1 := h_uIoc hy
    have hx'1 : x' ∈ Icc (x - 1) (x + 1) := ⟨hx'.1.le, hx'.2.le⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |GderivX (m + 1) r x' y| ≤ max MG 0 :=
      (hMG ⟨(r, x', y), ⟨⟨le_rfl, le_rfl⟩, hx'1, hy1⟩, rfl⟩).trans (le_max_left _ _)
    have hb2 : |φ y| ≤ max Mφ 0 := (hMφ ⟨y, hy1, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul hb1 hb2 (abs_nonneg _) (le_max_right _ _)
  · refine Eventually.of_forall fun y _ x' _ => ?_
    exact (GderivX_hasDerivAt_x m hr x' y).mul_const (φ y)

theorem G_conv_hasDerivAt_r {φ : ℝ → ℝ} (hφ : Continuous φ)
    {r x : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => ∫ y in (-1 : ℝ)..1, G s x y * φ y)
      (∫ y in (-1 : ℝ)..1, GderivX 2 r x y * φ y) r := by
  let K : Set (ℝ × ℝ × ℝ) := Icc (r / 2) (3 * r / 2) ×ˢ (Icc x x ×ˢ Icc (-1 : ℝ) 1)
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => |GderivX 2 p.1 p.2.1 p.2.2|) K :=
    (GderivX_continuousOn 2).abs.mono fun p hp =>
      ⟨lt_of_lt_of_le (half_pos hr) (by simpa [K] using hp.1.1), trivial⟩
  rcases hKc.bddAbove_image hcont with ⟨MG, hMG⟩
  rcases (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hφ.continuousOn.abs with ⟨Mφ, hMφ⟩
  let M : ℝ := max MG 0 * max Mφ 0
  have hIoo_mem : Ioo (r / 2) (3 * r / 2) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have h_uIoc : Ι (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
  have hmeas_fn : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (fun y => G s x y * φ y)
      (volume.restrict (Ι (-1 : ℝ) 1)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have heq : (fun y => G s x y * φ y) = fun y => GderivX 0 s x y * φ y := by
      funext y; rw [G_eq_GderivX_zero hs]
    rw [heq]
    exact ((GderivX_continuous_y 0 hs x).mul hφ).aestronglyMeasurable
  have hmeas_d : AEStronglyMeasurable (fun y => GderivX 2 r x y * φ y)
      (volume.restrict (Ι (-1 : ℝ) 1)) :=
    ((GderivX_continuous_y 2 hr x).mul hφ).aestronglyMeasurable
  have hint_0 : IntervalIntegrable (fun y => G r x y * φ y) volume (-1) 1 := by
    have heq : (fun y => G r x y * φ y) = fun y => GderivX 0 r x y * φ y := by
      funext y; rw [G_eq_GderivX_zero hr]
    rw [heq]
    exact ((GderivX_continuous_y 0 hr x).mul hφ).intervalIntegrable _ _
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M)
    (F' := fun s y => GderivX 2 s x y * φ y) hIoo_mem
    hmeas_fn hint_0 hmeas_d ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun y hy s hs => ?_
    have hy1 : y ∈ Icc (-1 : ℝ) 1 := h_uIoc hy
    have hs1 : s ∈ Icc (r / 2) (3 * r / 2) := ⟨hs.1.le, hs.2.le⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |GderivX 2 s x y| ≤ max MG 0 :=
      (hMG ⟨(s, x, y), ⟨hs1, ⟨le_rfl, le_rfl⟩, hy1⟩, rfl⟩).trans (le_max_left _ _)
    have hb2 : |φ y| ≤ max Mφ 0 := (hMφ ⟨y, hy1, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul hb1 hb2 (abs_nonneg _) (le_max_right _ _)
  · refine Eventually.of_forall fun y _ s hs => ?_
    have hspos : 0 < s := by linarith [hs.1, hr]
    have heq : (fun s' => G s' x y * φ y) =ᶠ[𝓝 s] (fun s' => GderivX 0 s' x y * φ y) := by
      filter_upwards [Ioi_mem_nhds hspos] with s' hs'
      rw [G_eq_GderivX_zero hs']
    exact ((GderivX_hasDerivAt_r 0 hspos x y).mul_const (φ y)).congr_of_eventuallyEq heq

end Rev129PeriodicTransmission
