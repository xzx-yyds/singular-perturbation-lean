import SingularPerturbation.FirstOrder.R4Fix

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace DiplomPhysical.Pullback.ProtoR4Move
open DiplomPhysical.Pullback.ProtoR4Fix
variable {l r : ℝ} {f : ℝ → ℝ → ℝ}
theorem slice_intervalIntegrable (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {a b s : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    IntervalIntegrable (fun v => f v s) volume a b := by
  have hc : ContinuousOn (fun v => f v s) (Icc l r) :=
    hf.continuousOn.comp (f := fun v : ℝ => (v, s)) (continuousOn_id.prodMk continuousOn_const)
      (fun v hv => ⟨hv, trivial⟩)
  exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
theorem abs_sub_le_of_mem_uIoc {a b v : ℝ} (hv : v ∈ uIoc a b) : |v - a| ≤ |b - a| := by
  have hv' : v ∈ uIcc a b := uIoc_subset_uIcc hv
  simp only [uIcc, mem_Icc] at hv'
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at hv'
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith [hv'.2]
  · rw [min_eq_right h, max_eq_left h] at hv'
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith [hv'.1]
set_option maxHeartbeats 1600000 in
theorem variable_upper_hasDerivAt (hl : l < r)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {c : ℝ} {w : ℝ → ℝ} {w' : ℝ} (hc : c ∈ Icc l r)
    (hwmem : ∀ s, w s ∈ Icc l r) (hwd : HasDerivAt w w' t) :
    HasDerivAt (fun s => ∫ v in c..w s, f v s)
      (w' * f (w t) t + ∫ v in c..w t, deriv (fun s => f v s) t) t := by

  have h1 : HasDerivAt (fun s => ∫ v in c..w t, f v s)
      (∫ v in c..w t, deriv (fun s => f v s) t) t :=
    frozen_endpoint_hasDerivAt hl hf hc (hwmem t) t

  have h2 : HasDerivAt (fun s => ∫ v in w t..w s, f v s) (f (w t) t * w') t := by
    let Rl : ℝ → ℝ := fun y => (projIcc l r hl.le y : ℝ)
    have hRl : ∀ y, Rl y ∈ Icc l r := fun y => (projIcc l r hl.le y).property
    have hRl_eq : ∀ {y : ℝ}, y ∈ Icc l r → Rl y = y := by
      intro y hy; simp only [Rl, projIcc_of_mem hl.le hy]
    have hRlcont : Continuous Rl :=
      continuous_subtype_val.comp (continuous_projIcc (h := hl.le))
    have hcont : Continuous (fun v : ℝ => f (Rl v) t) :=
      hf.continuousOn.comp_continuous (hRlcont.prodMk continuous_const)
        (fun v => ⟨hRl v, trivial⟩)

    have hbase0 : HasDerivAt (fun y => ∫ v in w t..y, f (Rl v) t) (f (Rl (w t)) t) (w t) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_univ
          (fun x _ => hcont.continuousAt) (w t) trivial)
        hcont.continuousAt
    have hbase1 : HasDerivAt (fun s => ∫ v in w t..w s, f (Rl v) t) (f (Rl (w t)) t * w') t :=
      hbase0.comp t hwd
    rw [hRl_eq (hwmem t)] at hbase1
    have hbase : HasDerivAt (fun s => ∫ v in w t..w s, f v t) (f (w t) t * w') t :=
      hbase1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
        intervalIntegral.integral_congr fun v hv => by
          rw [hRl_eq (uIcc_subset_Icc (hwmem t) (hwmem s) hv)])

    have hrem : HasDerivAt (fun s => ∫ v in w t..w s, (f v s - f v t)) 0 t := by
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      set δc : ℝ := ε / (2 * (|w'| + 1) + 2) with hδcdef
      have hδcpos : 0 < δc := by rw [hδcdef]; positivity
      have hcontAt : ContinuousWithinAt (Function.uncurry f) (Icc l r ×ˢ univ) (w t, t) :=
        hf.continuousOn (w t, t) ⟨hwmem t, trivial⟩
      obtain ⟨δ₁, hδ₁, hδ₁prop⟩ :=
        Metric.continuousWithinAt_iff.mp hcontAt δc hδcpos
      have hwδ : ∀ᶠ y in 𝓝 t, |w y - w t| < δ₁ := by
        obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp hwd.continuousAt δ₁ hδ₁
        filter_upwards [Metric.ball_mem_nhds t hδ] with y hy
        simpa [Real.dist_eq] using hδp hy
      have hdist : ∀ᶠ y in 𝓝[≠] t, |y - t| < δ₁ := by
        have hb : ∀ᶠ y in 𝓝 t, dist y t < δ₁ := Metric.ball_mem_nhds t hδ₁
        exact (hb.mono (fun y hy => by simpa [Real.dist_eq] using hy)).filter_mono
          nhdsWithin_le_nhds
      have hsl : Tendsto (slope w t) (𝓝[≠] t) (𝓝 w') :=
        hasDerivAt_iff_tendsto_slope.mp hwd
      have hslope : ∀ᶠ y in 𝓝[≠] t, |slope w t y| ≤ |w'| + 1 := by
        have h := Metric.tendsto_nhds.mp hsl 1 one_pos
        exact h.mono (fun y hy => by
          rw [Real.dist_eq] at hy
          have h3 : |slope w t y| - |w'| ≤ |slope w t y - w'| := by
            simpa using abs_sub_abs_le_abs_sub (slope w t y) w'
          linarith [hy, h3])
      filter_upwards [hwδ.filter_mono nhdsWithin_le_nhds, hdist, hslope,
        self_mem_nhdsWithin] with y hyw hyy hys hne
      show dist (slope (fun s => ∫ v in w t..w s, (f v s - f v t)) t y) 0 < ε
      rw [Real.dist_eq, sub_zero]
      have hseg : |∫ v in w t..w y, (f v y - f v t)| ≤ 2 * δc * |w y - w t| := by
        have H := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun v => f v y - f v t) (C := 2 * δc) (a := w t) (b := w y) (fun v hv => by
            rw [Real.norm_eq_abs]
            have hvIcc : v ∈ Icc l r :=
              uIcc_subset_Icc (hwmem t) (hwmem y) (uIoc_subset_uIcc hv)
            have hvseg : |v - w t| < δ₁ := (abs_sub_le_of_mem_uIoc hv).trans_lt hyw
            have hA : |f v y - f (w t) t| < δc := by
              have := hδ₁prop (x := (v, y)) ⟨hvIcc, trivial⟩ (by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by simpa [Real.dist_eq] using hvseg,
                  by simpa [Real.dist_eq] using hyy⟩)
              simpa only [Function.uncurry_apply_pair, Real.dist_eq] using this
            have hB : |f v t - f (w t) t| < δc := by
              have := hδ₁prop (x := (v, t)) ⟨hvIcc, trivial⟩ (by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by simpa [Real.dist_eq] using hvseg, by simpa using hδ₁⟩)
              simpa only [Function.uncurry_apply_pair, Real.dist_eq] using this
            calc |f v y - f v t| = |(f v y - f (w t) t) - (f v t - f (w t) t)| := by ring_nf
              _ ≤ |f v y - f (w t) t| + |f v t - f (w t) t| := abs_sub _ _
              _ ≤ δc + δc := add_le_add hA.le hB.le
              _ = 2 * δc := by ring)
        simpa only [Real.norm_eq_abs] using H
      have hslope_eq : slope (fun s => ∫ v in w t..w s, (f v s - f v t)) t y
          = (∫ v in w t..w y, (f v y - f v t)) / (y - t) := by
        rw [slope_def_field]
        simp
      rw [hslope_eq, abs_div]
      have habs : (0 : ℝ) < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hquot : |w y - w t| / |y - t| ≤ |w'| + 1 := by
        have h2' : |w y - w t| = |slope w t y| * |y - t| := by
          rw [slope_def_field, abs_div]
          field_simp
        rw [h2', mul_div_cancel_right₀ _ (ne_of_gt habs)]
        exact hys
      calc |∫ v in w t..w y, (f v y - f v t)| / |y - t|
          ≤ (2 * δc * |w y - w t|) / |y - t| :=
            div_le_div_of_nonneg_right hseg (le_of_lt habs)
        _ = 2 * δc * (|w y - w t| / |y - t|) := by ring
        _ ≤ 2 * δc * (|w'| + 1) := by
            exact mul_le_mul_of_nonneg_left hquot (by positivity)
        _ < ε := by
            rw [hδcdef]
            have hD : (0 : ℝ) < 2 * (|w'| + 1) + 2 := by positivity
            field_simp
            nlinarith [abs_nonneg w', hε]

    have hsum := hbase.add hrem
    have hid : ∀ s, ∫ v in w t..w s, f v s
        = (∫ v in w t..w s, f v t) + ∫ v in w t..w s, (f v s - f v t) := by
      intro s
      have hsub : ∫ v in w t..w s, (f v s - f v t)
          = (∫ v in w t..w s, f v s) - ∫ v in w t..w s, f v t :=
        intervalIntegral.integral_sub (f := fun v : ℝ => f v s) (g := fun v : ℝ => f v t)
          (slice_intervalIntegrable hf (hwmem t) (hwmem s))
          (slice_intervalIntegrable hf (hwmem t) (hwmem s))
      rw [hsub]
      ring
    simpa only [add_zero] using
      hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => hid s)

  have hsum := h1.add h2
  have hval : (∫ v in c..w t, deriv (fun s => f v s) t) + f (w t) t * w'
      = w' * f (w t) t + ∫ v in c..w t, deriv (fun s => f v s) t := by ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (slice_intervalIntegrable hf hc (hwmem t))
    (slice_intervalIntegrable hf (hwmem t) (hwmem s))).symm
set_option maxHeartbeats 1600000 in
theorem moving_endpoint_hasDerivAt (hl : l < r)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {e u : ℝ → ℝ} {e' u' : ℝ}
    (hemem : ∀ s, e s ∈ Icc l r) (humem : ∀ s, u s ∈ Icc l r)
    (hed : HasDerivAt e e' t) (hud : HasDerivAt u u' t) :
    HasDerivAt (fun s => ∫ v in e s..u s, f v s)
      (f (u t) t * u' - f (e t) t * e' + ∫ v in e t..u t, deriv (fun s => f v s) t) t := by

  have hFr : HasDerivAt (fun s => ∫ v in e t..u t, f v s)
      (∫ v in e t..u t, deriv (fun s => f v s) t) t :=
    frozen_endpoint_hasDerivAt hl hf (hemem t) (humem t) t

  have hU0 : HasDerivAt (fun s => ∫ v in u t..u s, f v s)
      (u' * f (u t) t + ∫ v in u t..u t, deriv (fun s => f v s) t) t :=
    variable_upper_hasDerivAt hl hf (humem t) humem hud
  have hU : HasDerivAt (fun s => ∫ v in u t..u s, f v s) (u' * f (u t) t) t := by
    simpa only [intervalIntegral.integral_same, add_zero] using hU0

  have hE0 : HasDerivAt (fun s => ∫ v in e t..e s, f v s)
      (e' * f (e t) t + ∫ v in e t..e t, deriv (fun s => f v s) t) t :=
    variable_upper_hasDerivAt hl hf (hemem t) hemem hed
  have hE : HasDerivAt (fun s => ∫ v in e t..e s, f v s) (e' * f (e t) t) t := by
    simpa only [intervalIntegral.integral_same, add_zero] using hE0

  have hsum : HasDerivAt
      ((fun s => ∫ v in e t..u t, f v s) - (fun s => ∫ v in e t..e s, f v s)
        + fun s => ∫ v in u t..u s, f v s)
      (((∫ v in e t..u t, deriv (fun s => f v s) t) - e' * f (e t) t)
        + u' * f (u t) t) t :=
    (hFr.sub hE).add hU
  have hval : (((∫ v in e t..u t, deriv (fun s => f v s) t) - e' * f (e t) t)
        + u' * f (u t) t)
      = f (u t) t * u' - f (e t) t * e' + ∫ v in e t..u t, deriv (fun s => f v s) t := by
    ring
  rw [hval] at hsum

  have hid : ∀ s, ∫ v in e s..u s, f v s
      = ((∫ v in e t..u t, f v s) - ∫ v in e t..e s, f v s) + ∫ v in u t..u s, f v s := by
    intro s
    have hA : IntervalIntegrable (fun v => f v s) volume (e s) (e t) :=
      slice_intervalIntegrable hf (hemem s) (hemem t)
    have hB : IntervalIntegrable (fun v => f v s) volume (e t) (u s) :=
      slice_intervalIntegrable hf (hemem t) (humem s)
    have hC : IntervalIntegrable (fun v => f v s) volume (e t) (u t) :=
      slice_intervalIntegrable hf (hemem t) (humem t)
    have hD : IntervalIntegrable (fun v => f v s) volume (u t) (u s) :=
      slice_intervalIntegrable hf (humem t) (humem s)
    have h1 := intervalIntegral.integral_add_adjacent_intervals hA hB
    have h2 := intervalIntegral.integral_add_adjacent_intervals hC hD
    have h3 := intervalIntegral.integral_symm (μ := volume) (a := e t) (b := e s) (f := fun v => f v s)
    linarith only [h1, h2, h3]
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact hid s
end DiplomPhysical.Pullback.ProtoR4Move
