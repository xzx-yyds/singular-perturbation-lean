/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge

/-! 一个内界面上的单侧导数与分段比较原理。 -/

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral

namespace DiplomOneSided

def HasLeftDerivAt (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  HasDerivWithinAt f f' (Set.Iio t) t

def HasRightDerivAt (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  HasDerivWithinAt f f' (Set.Ioi t) t

theorem leftDeriv_nonpos_of_localMin {f : ℝ → ℝ} {f' t : ℝ}
    (hmin : ∀ᶠ x in 𝓝[Set.Iio t] t, f t ≤ f x)
    (hd : HasLeftDerivAt f f' t) : f' ≤ 0 := by
  unfold HasLeftDerivAt at hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Iio t)] at hd
  refine le_of_tendsto_of_tendsto hd tendsto_const_nhds ?_
  filter_upwards [hmin, self_mem_nhdsWithin] with x hx hxs
  have hnum : 0 ≤ f x - f t := sub_nonneg.mpr hx
  have hden : x - t < 0 := sub_neg.mpr hxs
  show slope f t x ≤ 0
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos hnum hden.le

theorem rightDeriv_nonneg_of_localMin {f : ℝ → ℝ} {f' t : ℝ}
    (hmin : ∀ᶠ x in 𝓝[Set.Ioi t] t, f t ≤ f x)
    (hd : HasRightDerivAt f f' t) : 0 ≤ f' := by
  unfold HasRightDerivAt at hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)] at hd
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hd ?_
  filter_upwards [hmin, self_mem_nhdsWithin] with x hx hxs
  have hnum : 0 ≤ f x - f t := sub_nonneg.mpr hx
  have hden : 0 < x - t := sub_pos.mpr hxs
  show (0 : ℝ) ≤ slope f t x
  rw [slope_def_field]
  exact div_nonneg hnum hden.le

theorem cornerMin_derivs_zero {f : ℝ → ℝ} {fL fR t : ℝ}
    (hminL : ∀ᶠ x in 𝓝[Set.Iio t] t, f t ≤ f x)
    (hminR : ∀ᶠ x in 𝓝[Set.Ioi t] t, f t ≤ f x)
    (hL : HasLeftDerivAt f fL t) (hR : HasRightDerivAt f fR t)
    (hjump : fR ≤ fL) : fL = 0 ∧ fR = 0 := by
  have h1 : fL ≤ 0 := leftDeriv_nonpos_of_localMin hminL hL
  have h2 : 0 ≤ fR := rightDeriv_nonneg_of_localMin hminR hR
  constructor <;> linarith

end DiplomOneSided

namespace DiplomJump

theorem leftCorner_contradiction
    (w wL wL2 : ℝ → ℝ) (a t₀ : ℝ) (hat : a < t₀)
    (hcont : ContinuousOn w (Set.Icc a t₀))
    (hcontL : ContinuousOn wL (Set.Icc a t₀))
    (hd : ∀ x ∈ Set.Ioo a t₀, HasDerivAt w (wL x) x)
    (hd2 : ∀ x ∈ Set.Ioo a t₀, HasDerivAt wL (wL2 x) x)
    (hneg : ∀ x ∈ Set.Ioo a t₀, wL2 x < 0)
    (hmin : ∀ x ∈ Set.Icc a t₀, w t₀ ≤ w x)
    (hwLt : wL t₀ = 0) : False := by
  set x₀ := (a + t₀) / 2 with hx₀def
  have hx₀a : a < x₀ := by simp [hx₀def]; linarith
  have hx₀t : x₀ < t₀ := by simp [hx₀def]; linarith
  have hcontw : ContinuousOn w (Set.Icc x₀ t₀) :=
    hcont.mono (Set.Icc_subset_Icc hx₀a.le le_rfl)
  have hcontL' : ContinuousOn wL (Set.Icc x₀ t₀) :=
    hcontL.mono (Set.Icc_subset_Icc hx₀a.le le_rfl)
  obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope wL wL2 hx₀t hcontL'
    (fun x hx => hd2 x ⟨by linarith [hx.1], hx.2⟩)
  have hcneg : wL2 c < 0 := hneg c ⟨by linarith [hc.1], hc.2⟩
  have hden : 0 < t₀ - x₀ := by linarith
  have hwLx₀ : 0 < wL x₀ := by
    have hdiv : (wL t₀ - wL x₀) / (t₀ - x₀) < 0 := by
      rw [← hcval]; exact hcneg
    have hnum : wL t₀ - wL x₀ < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ (wL t₀ - wL x₀) / (t₀ - x₀) := div_nonneg h hden.le
      linarith
    rw [hwLt] at hnum
    linarith
  obtain ⟨c₂, hc₂, hc₂val⟩ := exists_hasDerivAt_eq_slope w wL hx₀t hcontw
    (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
  have hc₂x : x₀ < c₂ := hc₂.1
  have hc₂t : c₂ < t₀ := hc₂.2
  have hcontL'' : ContinuousOn wL (Set.Icc c₂ t₀) :=
    hcontL.mono (Set.Icc_subset_Icc (by linarith [hc₂x]) le_rfl)
  obtain ⟨c₃, hc₃, hc₃val⟩ := exists_hasDerivAt_eq_slope wL wL2 hc₂t hcontL''
    (fun x hx => hd2 x ⟨by linarith [hx.1, hc₂x], hx.2⟩)
  have hc₃neg : wL2 c₃ < 0 := hneg c₃ ⟨by linarith [hc₃.1, hc₂x], hc₃.2⟩
  have hden₂ : 0 < t₀ - c₂ := by linarith
  have hwLc₂ : 0 < wL c₂ := by
    have hdiv : (wL t₀ - wL c₂) / (t₀ - c₂) < 0 := by
      rw [← hc₃val]; exact hc₃neg
    have hnum : wL t₀ - wL c₂ < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ (wL t₀ - wL c₂) / (t₀ - c₂) := div_nonneg h hden₂.le
      linarith
    rw [hwLt] at hnum
    linarith
  have hgt : w t₀ > w x₀ := by
    have hdiv : 0 < (w t₀ - w x₀) / (t₀ - x₀) := by
      rw [← hc₂val]; exact hwLc₂
    have hpos : 0 < w t₀ - w x₀ := (div_pos_iff_of_pos_right hden).mp hdiv
    linarith
  have hminx : w t₀ ≤ w x₀ := hmin x₀ ⟨hx₀a.le, hx₀t.le⟩
  linarith

end DiplomJump

namespace DiplomJumpMax

theorem deriv2_nonneg_of_isLocalMin_local {v g g' : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin v x₀)
    (hv : ∀ᶠ x in 𝓝 x₀, HasDerivAt v (g x) x)
    (hg : HasDerivAt g (g' x₀) x₀)
    (hneg : g' x₀ < 0) : False := by
  rw [Metric.eventually_nhds_iff] at hv
  rcases hv with ⟨r, hr, hrprop⟩
  have hx₀r : dist x₀ x₀ < r := by simp [hr]
  have hg0 : g x₀ = 0 := hmin.hasDerivAt_eq_zero (hrprop hx₀r)
  have hmin' : ∀ᶠ y in 𝓝 x₀, v x₀ ≤ v y := hmin
  rw [Metric.eventually_nhds_iff] at hmin'
  rcases hmin' with ⟨η, hη, hηprop⟩
  have hlim := hg.tendsto_slope
  have hev : ∀ᶠ y in 𝓝[≠] x₀, slope g x₀ y < 0 := by
    have h := hlim.eventually (Iio_mem_nhds hneg)
    simpa using h
  rw [eventually_nhdsWithin_iff] at hev
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδprop⟩
  set d := min (min δ η) r / 2 with hd
  have hdpos : 0 < d := by
    have : 0 < min (min δ η) r := lt_min (lt_min hδ hη) hr
    positivity
  have hdδ : d < δ := by
    have : min (min δ η) r ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    simp [hd]
    linarith
  have hdη : d < η := by
    have : min (min δ η) r ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
    simp [hd]
    linarith
  have hdr : d < r := by
    have : min (min δ η) r ≤ r := min_le_right _ _
    simp [hd]
    linarith
  set y := x₀ + d with hy
  have hypos : x₀ < y := by simp [hy]; linarith
  have hneg_right : ∀ z, x₀ < z → z < y → g z < 0 := by
    intro z hz1 hz2
    have hdist : dist z x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hzne : z ≠ x₀ := by linarith
    have hsl := hδprop hdist hzne
    have hslope : slope g x₀ z = g z / (z - x₀) := by
      simp [slope, hg0, div_eq_inv_mul]
    rw [hslope] at hsl
    have hzpos : 0 < z - x₀ := by linarith
    by_contra h
    push Not at h
    have hquot : 0 ≤ g z / (z - x₀) := div_nonneg h hzpos.le
    linarith
  have hvcont : ContinuousOn v (Set.Icc x₀ y) := by
    intro z hz
    have hzr : dist z x₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2, hypos, hdr]
    exact (hrprop hzr).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn v (Set.Icc x₀ y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ y)
    · exact hvcont
    · intro z hz
      have hz' : x₀ < z ∧ z < y := by simpa using hz
      have hzr : dist z x₀ < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz'.1])]
        linarith [hz'.2, hypos, hdr]
      have hzd : deriv v z = g z := (hrprop hzr).deriv
      rw [hzd]
      exact hneg_right z hz'.1 hz'.2
  have hlt : v y < v x₀ :=
    hanti (left_mem_Icc.mpr (le_of_lt hypos)) (right_mem_Icc.mpr (le_of_lt hypos)) hypos
  have hdistη : dist y x₀ < η := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hdpos])]
    simp [hy]
    linarith
  have hle := hηprop hdistη
  linarith

theorem jump_max_principle
    (w wL wL2 wR wR2 q : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hcont : ContinuousOn w (Set.Icc 0 1))
    (hq : ∀ x, 0 ≤ q x)
    (hL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt w (wL x) x)
    (hL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt wL (wL2 x) x)
    (hR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt w (wR x) x)
    (hR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt wR (wR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, wL2 x - q x * w x < 0)
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, wR2 x - q x * w x < 0)
    (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1)
    (hcontL : ContinuousOn wL (Set.Icc 0 t₀))
    (_hcontR : ContinuousOn wR (Set.Icc t₀ 1))
    (hLt : HasDerivWithinAt w (wL t₀) (Set.Iio t₀) t₀)
    (hRt : HasDerivWithinAt w (wR t₀) (Set.Ioi t₀) t₀)
    (hjump : wR t₀ ≤ wL t₀) :
    ∀ x ∈ Set.Icc 0 1, 0 ≤ w x := by
  by_contra h
  push Not at h
  obtain ⟨x₁, hx₁, hx₁neg⟩ := h
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁⟩ hcont
  have hminneg : w x₀ < 0 := lt_of_le_of_lt (hx₀min hx₁) hx₁neg
  rcases lt_trichotomy x₀ t₀ with hlt | heq | hgt
  ·
    have hx₀0 : 0 < x₀ := by
      rcases eq_or_lt_of_le hx₀mem.1 with rfl | hpos
      · linarith [h0]
      · exact hpos
    have hx₀_int : x₀ ∈ Set.Ioo 0 t₀ := ⟨hx₀0, hlt⟩
    have hloc : IsLocalMin w x₀ :=
      hx₀min.isLocalMin (Icc_mem_nhds hx₀0 (lt_trans hlt ht₀1))
    have hev : ∀ᶠ x in 𝓝 x₀, HasDerivAt w (wL x) x := by
      filter_upwards [Ioo_mem_nhds hx₀0 hlt] with x hx using hL x hx
    have hneg : wL2 x₀ < 0 := by
      have hineq := hineqL x₀ hx₀_int
      have hqw : q x₀ * w x₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hq x₀) hminneg.le
      linarith
    exact deriv2_nonneg_of_isLocalMin_local hloc hev (hL2 x₀ hx₀_int) hneg
  ·
    subst x₀
    have hminL : ∀ᶠ x in 𝓝[Set.Iio t₀] t₀, w t₀ ≤ w x := by
      have hpos : ∀ᶠ x in 𝓝[Set.Iio t₀] t₀, (0:ℝ) < x :=
        nhdsWithin_le_nhds (Ioi_mem_nhds ht₀0)
      filter_upwards [self_mem_nhdsWithin, hpos] with x hx hxpos
      exact hx₀min ⟨hxpos.le, hx.le.trans ht₀1.le⟩
    have hminR : ∀ᶠ x in 𝓝[Set.Ioi t₀] t₀, w t₀ ≤ w x := by
      have hlt1 : ∀ᶠ x in 𝓝[Set.Ioi t₀] t₀, x < (1:ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht₀1)
      filter_upwards [self_mem_nhdsWithin, hlt1] with x hx hxlt
      exact hx₀min ⟨(lt_trans ht₀0 hx).le, hxlt.le⟩
    have hzero := DiplomOneSided.cornerMin_derivs_zero hminL hminR hLt hRt hjump
    obtain ⟨hwL0, hwR0⟩ := hzero
    have hcontAt : ContinuousAt w t₀ :=
      hcont.continuousAt (Icc_mem_nhds ht₀0 ht₀1)
    have hev : ∀ᶠ x in 𝓝 t₀, w x < 0 :=
      hcontAt.eventually (Iio_mem_nhds hminneg)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hδprop⟩
    set a := max 0 (t₀ - δ / 2) with hadef
    have ha : a < t₀ := by
      rw [hadef]
      exact max_lt ht₀0 (by linarith)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hcont_a : ContinuousOn w (Set.Icc a t₀) :=
      hcont.mono (Set.Icc_subset_Icc ha0 ht₀1.le)
    have hcontL_a : ContinuousOn wL (Set.Icc a t₀) :=
      hcontL.mono (Set.Icc_subset_Icc ha0 le_rfl)
    have hd_a : ∀ x ∈ Set.Ioo a t₀, HasDerivAt w (wL x) x :=
      fun x hx => hL x ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩
    have hd2_a : ∀ x ∈ Set.Ioo a t₀, HasDerivAt wL (wL2 x) x :=
      fun x hx => hL2 x ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩
    have hneg_a : ∀ x ∈ Set.Ioo a t₀, wL2 x < 0 := by
      intro x hx
      have hxlt : x > t₀ - δ / 2 := lt_of_le_of_lt (le_max_right _ _) hx.1
      have hx2 : x < t₀ := hx.2
      have hdist : dist x t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      have hwx : w x < 0 := hδprop hdist
      have hineq := hineqL x ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩
      have hqw : q x * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hq x) hwx.le
      linarith
    have hmin_a : ∀ x ∈ Set.Icc a t₀, w t₀ ≤ w x :=
      fun x hx => hx₀min ⟨ha0.trans hx.1, (hx.2.trans ht₀1.le)⟩
    exact DiplomJump.leftCorner_contradiction w wL wL2 a t₀ ha
      hcont_a hcontL_a hd_a hd2_a hneg_a hmin_a hwL0
  ·
    have hx₀1 : x₀ < 1 := by
      rcases eq_or_lt_of_le hx₀mem.2 with rfl | hlt1
      · linarith [h1]
      · exact hlt1
    have hx₀_int : x₀ ∈ Set.Ioo t₀ 1 := ⟨hgt, hx₀1⟩
    have hloc : IsLocalMin w x₀ :=
      hx₀min.isLocalMin (Icc_mem_nhds (lt_trans ht₀0 hgt) hx₀1)
    have hev : ∀ᶠ x in 𝓝 x₀, HasDerivAt w (wR x) x := by
      filter_upwards [Ioo_mem_nhds hgt hx₀1] with x hx using hR x hx
    have hneg : wR2 x₀ < 0 := by
      have hineq := hineqR x₀ hx₀_int
      have hqw : q x₀ * w x₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hq x₀) hminneg.le
      linarith
    exact deriv2_nonneg_of_isLocalMin_local hloc hev (hR2 x₀ hx₀_int) hneg

end DiplomJumpMax

namespace DiplomJumpNonstrict

theorem phi_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    have h := (hasDerivAt_const (x := x) (c := (1:ℝ))).sub (hasDerivAt_id x)
    convert h using 1
    · ext y
      rfl
    · ring
  convert h1.mul h2 using 1
  ring

theorem phi_deriv2 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
  have h1 : HasDerivAt (fun y : ℝ => (2:ℝ) * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  have h := (hasDerivAt_const (x := x) (c := (1:ℝ))).sub h1
  convert h using 1
  ring

theorem phi_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ x * (1 - x) := by
  have h1 : 0 ≤ x := hx.1
  have h2 : 0 ≤ 1 - x := by linarith [hx.2]
  exact mul_nonneg h1 h2

theorem jump_max_principle_le
    (w wL wL2 wR wR2 q : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hcont : ContinuousOn w (Set.Icc 0 1))
    (hq : ∀ x, 0 ≤ q x)
    (hL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt w (wL x) x)
    (hL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt wL (wL2 x) x)
    (hR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt w (wR x) x)
    (hR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt wR (wR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, wL2 x - q x * w x ≤ 0)
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, wR2 x - q x * w x ≤ 0)
    (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1)
    (hcontL : ContinuousOn wL (Set.Icc 0 t₀))
    (hcontR : ContinuousOn wR (Set.Icc t₀ 1))
    (hLt : HasDerivWithinAt w (wL t₀) (Set.Iio t₀) t₀)
    (hRt : HasDerivWithinAt w (wR t₀) (Set.Ioi t₀) t₀)
    (hjump : wR t₀ ≤ wL t₀) :
    ∀ x ∈ Set.Icc 0 1, 0 ≤ w x := by
  have hphi : ∀ ε > 0, ∀ x ∈ Set.Icc 0 1, 0 ≤ w x + ε * (x * (1 - x)) := by
    intro ε hε x hx
    refine DiplomJumpMax.jump_max_principle
      (fun y => w y + ε * (y * (1 - y)))
      (fun y => wL y + ε * (1 - 2 * y))
      (fun y => wL2 y - 2 * ε)
      (fun y => wR y + ε * (1 - 2 * y))
      (fun y => wR2 y - 2 * ε)
      q t₀ ht₀0 ht₀1 ?_ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x hx
    ·
      have hphi_cont : Continuous (fun y : ℝ => y * (1 - y)) := by fun_prop
      exact hcont.add (continuous_const.mul hphi_cont).continuousOn
    ·
      intro y hy
      exact (hL y hy).add ((phi_deriv y).const_mul ε)
    ·
      intro y hy
      have hlin : HasDerivAt (fun z : ℝ => ε * (1 - 2 * z)) (ε * (-2)) y :=
        (phi_deriv2 y).const_mul ε
      have h := (hL2 y hy).add hlin
      convert h using 1
      ring
    ·
      intro y hy
      exact (hR y hy).add ((phi_deriv y).const_mul ε)
    ·
      intro y hy
      have hlin : HasDerivAt (fun z : ℝ => ε * (1 - 2 * z)) (ε * (-2)) y :=
        (phi_deriv2 y).const_mul ε
      have h := (hR2 y hy).add hlin
      convert h using 1
      ring
    ·
      intro y hy
      have hineq := hineqL y hy
      have hphi_nn : 0 ≤ y * (1 - y) := phi_nonneg ⟨hy.1.le, (hy.2.trans ht₀1).le⟩
      have hqphi : 0 ≤ q y * (y * (1 - y)) := mul_nonneg (hq y) hphi_nn
      have hsplit : (wL2 y - 2 * ε) - q y * (w y + ε * (y * (1 - y)))
          = (wL2 y - q y * w y) - ε * (2 + q y * (y * (1 - y))) := by ring
      rw [hsplit]
      nlinarith [hineq, hqphi, hε]
    ·
      intro y hy
      have hineq := hineqR y hy
      have hphi_nn : 0 ≤ y * (1 - y) := phi_nonneg ⟨(lt_trans ht₀0 hy.1).le, hy.2.le⟩
      have hqphi : 0 ≤ q y * (y * (1 - y)) := mul_nonneg (hq y) hphi_nn
      have hsplit : (wR2 y - 2 * ε) - q y * (w y + ε * (y * (1 - y)))
          = (wR2 y - q y * w y) - ε * (2 + q y * (y * (1 - y))) := by ring
      rw [hsplit]
      nlinarith [hineq, hqphi, hε]
    ·
      have hz : (0:ℝ) * (1 - 0) = 0 := by norm_num
      rw [hz, mul_zero, add_zero]
      exact h0
    ·
      have hz : (1:ℝ) * (1 - 1) = 0 := by norm_num
      rw [hz, mul_zero, add_zero]
      exact h1
    ·
      have hlin : Continuous (fun y : ℝ => ε * (1 - 2 * y)) := by fun_prop
      exact hcontL.add hlin.continuousOn
    ·
      have hlin : Continuous (fun y : ℝ => ε * (1 - 2 * y)) := by fun_prop
      exact hcontR.add hlin.continuousOn
    ·
      exact hLt.add ((phi_deriv t₀).const_mul ε).hasDerivWithinAt
    ·
      exact hRt.add ((phi_deriv t₀).const_mul ε).hasDerivWithinAt
    ·
      nlinarith [hjump]
  intro x hx
  by_contra hneg
  push Not at hneg
  have hphi_nn : 0 ≤ x * (1 - x) := phi_nonneg hx
  set c := x * (1 - x) with hc
  have hc1 : 0 ≤ c + 1 := by linarith
  have hε : 0 < (-w x) / (2 * (c + 1)) := by
    have : 0 < -w x := by linarith
    have : 0 < 2 * (c + 1) := by linarith
    positivity
  have hle := hphi ((-w x) / (2 * (c + 1))) hε x hx
  have hbound : ((-w x) / (2 * (c + 1))) * c ≤ -w x / 2 := by
    have h1 : c ≤ c + 1 := by linarith
    have h2 : 0 < 2 * (c + 1) := by linarith
    calc ((-w x) / (2 * (c + 1))) * c
        ≤ ((-w x) / (2 * (c + 1))) * (c + 1) := by
          apply mul_le_mul_of_nonneg_left h1
          positivity
      _ = -w x / 2 := by
          field_simp
  linarith

end DiplomJumpNonstrict

namespace DiplomPiecewiseBarrier

theorem lower_solution_le_solution
    (q y α αL αL2 αR αR2 yL yR : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hycont : ContinuousOn y (Set.Icc 0 1))
    (hαcont : ContinuousOn α (Set.Icc 0 1))
    (hαy0 : α 0 ≤ y 0) (hαy1 : α 1 ≤ y 1)
    (hyL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt y (yL x) x)
    (hyL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt yL (q (α x)) x)
    (hyR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt y (yR x) x)
    (hyR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt yR (q (α x)) x)
    (hαL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt α (αL x) x)
    (hαL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt αL (αL2 x) x)
    (hαR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt α (αR x) x)
    (hαR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt αR (αR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, q (α x) ≤ αL2 x)
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, q (α x) ≤ αR2 x)
    (hycontL : ContinuousOn yL (Set.Icc 0 t₀))
    (hycontR : ContinuousOn yR (Set.Icc t₀ 1))
    (hαcontL : ContinuousOn αL (Set.Icc 0 t₀))
    (_hαcontR : ContinuousOn αR (Set.Icc t₀ 1))
    (hyLt : HasDerivWithinAt y (yL t₀) (Set.Iio t₀) t₀)
    (hyRt : HasDerivWithinAt y (yR t₀) (Set.Ioi t₀) t₀)
    (hαLt : HasDerivWithinAt α (αL t₀) (Set.Iio t₀) t₀)
    (hαRt : HasDerivWithinAt α (αR t₀) (Set.Ioi t₀) t₀)
    (hjump : yR t₀ - αR t₀ ≤ yL t₀ - αL t₀) :
    ∀ x ∈ Set.Icc 0 1, α x ≤ y x := by
  have h := DiplomJumpNonstrict.jump_max_principle_le
    (fun x => y x - α x)
    (fun x => yL x - αL x)
    (fun x => q (α x) - αL2 x)
    (fun x => yR x - αR x)
    (fun x => q (α x) - αR2 x)
    (fun _ => 0) t₀ ht₀0 ht₀1
    (hycont.sub hαcont)
    (fun _ => le_refl 0)
    (fun x hx => (hyL x hx).sub (hαL x hx))
    (fun x hx => (hyL2 x hx).sub (hαL2 x hx))
    (fun x hx => (hyR x hx).sub (hαR x hx))
    (fun x hx => (hyR2 x hx).sub (hαR2 x hx))
    (fun x hx => by
      have := hineqL x hx
      simp only [zero_mul, sub_zero]
      linarith)
    (fun x hx => by
      have := hineqR x hx
      simp only [zero_mul, sub_zero]
      linarith)
    (by linarith)
    (by linarith)
    (hycontL.sub hαcontL)
    (hycontR.sub _hαcontR)
    (hyLt.sub hαLt)
    (hyRt.sub hαRt)
    hjump
  intro x hx
  have := h x hx
  linarith

theorem upper_solution_ge_solution
    (q y β βL βL2 βR βR2 yL yR : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hycont : ContinuousOn y (Set.Icc 0 1))
    (hβcont : ContinuousOn β (Set.Icc 0 1))
    (hyβ0 : y 0 ≤ β 0) (hyβ1 : y 1 ≤ β 1)
    (hyL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt y (yL x) x)
    (hyL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt yL (q (β x)) x)
    (hyR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt y (yR x) x)
    (hyR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt yR (q (β x)) x)
    (hβL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt β (βL x) x)
    (hβL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt βL (βL2 x) x)
    (hβR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt β (βR x) x)
    (hβR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt βR (βR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, βL2 x ≤ q (β x))
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, βR2 x ≤ q (β x))
    (hycontL : ContinuousOn yL (Set.Icc 0 t₀))
    (hycontR : ContinuousOn yR (Set.Icc t₀ 1))
    (hβcontL : ContinuousOn βL (Set.Icc 0 t₀))
    (_hβcontR : ContinuousOn βR (Set.Icc t₀ 1))
    (hyLt : HasDerivWithinAt y (yL t₀) (Set.Iio t₀) t₀)
    (hyRt : HasDerivWithinAt y (yR t₀) (Set.Ioi t₀) t₀)
    (hβLt : HasDerivWithinAt β (βL t₀) (Set.Iio t₀) t₀)
    (hβRt : HasDerivWithinAt β (βR t₀) (Set.Ioi t₀) t₀)
    (hjump : βR t₀ - yR t₀ ≤ βL t₀ - yL t₀) :
    ∀ x ∈ Set.Icc 0 1, y x ≤ β x := by
  have h := DiplomJumpNonstrict.jump_max_principle_le
    (fun x => β x - y x)
    (fun x => βL x - yL x)
    (fun x => βL2 x - q (β x))
    (fun x => βR x - yR x)
    (fun x => βR2 x - q (β x))
    (fun _ => 0) t₀ ht₀0 ht₀1
    (hβcont.sub hycont)
    (fun _ => le_refl 0)
    (fun x hx => (hβL x hx).sub (hyL x hx))
    (fun x hx => (hβL2 x hx).sub (hyL2 x hx))
    (fun x hx => (hβR x hx).sub (hyR x hx))
    (fun x hx => (hβR2 x hx).sub (hyR2 x hx))
    (fun x hx => by
      have := hineqL x hx
      simp only [zero_mul, sub_zero]
      linarith)
    (fun x hx => by
      have := hineqR x hx
      simp only [zero_mul, sub_zero]
      linarith)
    (by linarith)
    (by linarith)
    (hβcontL.sub hycontL)
    (_hβcontR.sub hycontR)
    (hβLt.sub hyLt)
    (hβRt.sub hyRt)
    hjump
  intro x hx
  have := h x hx
  linarith

end DiplomPiecewiseBarrier
