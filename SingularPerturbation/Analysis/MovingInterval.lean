/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge

/-! Moving closed and open intervals, with the signed affine coordinate change. -/

open Set Filter
open scoped Topology Interval

namespace SingularPerturbation.Parametric

abbrev unitStrip : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ
abbrev unitOpenStrip : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ univ

def closedSide (a : ℝ → ℝ) (b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ uIcc b (a p.2)}
def openSide (a : ℝ → ℝ) (b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ uIoo b (a p.2)}

noncomputable def chartFwd (a : ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (b + (a p.2 - b) * p.1, p.2)

noncomputable def chartInv (a : ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - b) / (a p.2 - b), p.2)

variable {a : ℝ → ℝ} {b : ℝ}

theorem contDiff_chartFwd {r : WithTop ℕ∞} (ha : ContDiff ℝ r a) : ContDiff ℝ r (chartFwd a b) :=
  (contDiff_const.add (((ha.comp contDiff_snd).sub contDiff_const).mul contDiff_fst)).prodMk contDiff_snd

theorem contDiff_chartInv {r : WithTop ℕ∞} (ha : ContDiff ℝ r a) (hn : ∀ t, a t - b ≠ 0) :
    ContDiff ℝ r (chartInv a b) :=
  ((contDiff_fst.sub contDiff_const).div ((ha.comp contDiff_snd).sub contDiff_const)
    (fun p => hn p.2)).prodMk contDiff_snd

theorem chartInv_chartFwd (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) : chartInv a b (chartFwd a b p) = p := by
  apply Prod.ext
  · change (b + (a p.2 - b) * p.1 - b) / (a p.2 - b) = p.1
    field_simp [hn p.2]
    ring
  · rfl

theorem chartFwd_chartInv (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) : chartFwd a b (chartInv a b p) = p := by
  apply Prod.ext
  · change b + (a p.2 - b) * ((p.1 - b) / (a p.2 - b)) = p.1
    field_simp [hn p.2]
    ring
  · rfl

private theorem affine_closed_iff {e y : ℝ} (hn : e - b ≠ 0) :
    b + (e - b) * y ∈ uIcc b e ↔ y ∈ Icc 0 1 := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [uIcc_of_ge (by linarith : e ≤ b), mem_Icc, mem_Icc]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨by by_contra! hn'; linarith [mul_pos_of_neg_of_neg h hn'],
        by by_contra! hn'; nlinarith [mul_neg_of_neg_of_pos h (sub_pos.mpr hn')]⟩
    · rintro ⟨hl,hr⟩
      exact ⟨by nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr hr)],
        by linarith [mul_nonpos_of_nonpos_of_nonneg h.le hl]⟩
  · rw [uIcc_of_le (by linarith : b ≤ e), mem_Icc, mem_Icc]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (e-b)*y) h,
        by by_contra! hn'; nlinarith [mul_pos h (sub_pos.mpr hn')]⟩
    · rintro ⟨hl,hr⟩
      exact ⟨by linarith [mul_nonneg h.le hl], by nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hr)]⟩

private theorem affine_open_iff {e y : ℝ} (hn : e - b ≠ 0) :
    b + (e - b) * y ∈ uIoo b e ↔ y ∈ Ioo 0 1 := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [uIoo_of_ge (by linarith : e ≤ b), mem_Ioo, mem_Ioo]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨pos_of_mul_neg_right (by linarith : (e-b)*y < 0) h.le,
        by by_contra! hn'; nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hn')]⟩
    · rintro ⟨hl,hr⟩
      exact ⟨by nlinarith [mul_pos_of_neg_of_neg h (sub_neg.mpr hr)],
        by linarith [mul_neg_of_neg_of_pos h hl]⟩
  · rw [uIoo_of_le (by linarith : b ≤ e), mem_Ioo, mem_Ioo]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨pos_of_mul_pos_right (by linarith : 0 < (e-b)*y) h.le,
        by by_contra! hn'; nlinarith [mul_nonneg h.le (sub_nonneg.mpr hn')]⟩
    · rintro ⟨hl,hr⟩
      exact ⟨by linarith [mul_pos h hl], by nlinarith [mul_neg_of_pos_of_neg h (sub_neg.mpr hr)]⟩

theorem chartFwd_mem_closedSide (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) :
    chartFwd a b p ∈ closedSide a b ↔ p ∈ unitStrip := by
  simpa only [closedSide, chartFwd, mem_ofPred_eq, mem_prod, mem_univ, and_true] using affine_closed_iff (hn p.2)

theorem chartFwd_mem_openSide (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) :
    chartFwd a b p ∈ openSide a b ↔ p ∈ unitOpenStrip := by
  simpa only [openSide, chartFwd, mem_ofPred_eq, mem_prod, mem_univ, and_true] using affine_open_iff (hn p.2)

theorem chartInv_mem_unitStrip (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) :
    chartInv a b p ∈ unitStrip ↔ p ∈ closedSide a b := by
  rw [← chartFwd_mem_closedSide hn, chartFwd_chartInv hn]

theorem chartInv_mem_unitOpenStrip (hn : ∀ t, a t - b ≠ 0) (p : ℝ × ℝ) :
    chartInv a b p ∈ unitOpenStrip ↔ p ∈ openSide a b := by
  rw [← chartFwd_mem_openSide hn, chartFwd_chartInv hn]

theorem uniqueDiffOn_closedSide (ha : ContDiff ℝ 1 a) (hn : ∀ t, a t - b ≠ 0) :
    UniqueDiffOn ℝ (closedSide a b) := by
  have himg : chartFwd a b '' unitStrip = closedSide a b := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; exact (chartFwd_mem_closedSide hn q).2 hq
    · intro hp; exact ⟨chartInv a b p, (chartInv_mem_unitStrip hn p).2 hp, chartFwd_chartInv hn p⟩
  rw [← himg]
  apply ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).image
  · intro p _
    exact ((contDiff_chartFwd (b := b) ha).differentiable (by norm_num) p).hasFDerivAt.hasFDerivWithinAt
  · intro p _
    apply Function.Surjective.denseRange
    have H := ((contDiff_chartFwd (b := b) ha).differentiable (by norm_num) (chartInv a b (chartFwd a b p))).hasFDerivAt.comp
      (chartFwd a b p) ((contDiff_chartInv ha hn).differentiable (by norm_num) (chartFwd a b p)).hasFDerivAt
    have he : chartFwd a b ∘ chartInv a b = id := funext (chartFwd_chartInv hn)
    rw [he, chartInv_chartFwd hn] at H
    have hId := H.unique (hasFDerivAt_id (chartFwd a b p))
    intro x
    refine ⟨fderiv ℝ (chartInv a b) (chartFwd a b p) x, ?_⟩
    exact DFunLike.congr_fun hId x

/-- The pullback is equivalent to physical relative smoothness on the entire closed side. -/
theorem contDiffOn_closedSide_iff {r : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ r a) (hn : ∀ t, a t - b ≠ 0) :
    ContDiffOn ℝ r u (closedSide a b) ↔ ContDiffOn ℝ r (u ∘ chartFwd a b) unitStrip := by
  constructor
  · intro hu
    exact hu.comp (contDiff_chartFwd ha).contDiffOn (fun p hp => (chartFwd_mem_closedSide hn p).2 hp)
  · intro hu
    exact (hu.comp (contDiff_chartInv ha hn).contDiffOn
      (fun p hp => (chartInv_mem_unitStrip hn p).2 hp)).congr (fun p _ => by simp [chartFwd_chartInv hn])

theorem chart_space_derivWithin {u : ℝ × ℝ → ℝ} {t x v : ℝ} (hn : ∀ t, a t - b ≠ 0)
    (hd : HasDerivWithinAt (fun y => u (chartFwd a b (y,t))) v (Icc 0 1) (chartInv a b (x,t)).1) :
    HasDerivWithinAt (fun x' => u (x',t)) ((a t - b)⁻¹ * v) (uIcc b (a t)) x := by
  have hlin : HasDerivAt (fun x' => (chartInv a b (x',t)).1) ((a t - b)⁻¹) x := by
    simpa [chartInv] using ((hasDerivAt_id x).sub_const b).div_const (a t - b)
  have hm : MapsTo (fun x' => (chartInv a b (x',t)).1) (uIcc b (a t)) (Icc 0 1) :=
    fun x' hx' => ((chartInv_mem_unitStrip hn (x',t)).2 hx').1
  have h := hd.comp x hlin.hasDerivWithinAt hm
  simpa [Function.comp_def, chartInv, chartFwd, div_eq_mul_inv, mul_comm, hn t, ← mul_assoc] using h.congr
    (fun x' _ => congrArg u (chartFwd_chartInv hn (x',t)).symm) (congrArg u (chartFwd_chartInv hn (x,t)).symm)

theorem chart_space_derivAt {u : ℝ × ℝ → ℝ} {t x v : ℝ} (hn : ∀ t, a t - b ≠ 0)
    (hx : x ∈ uIoo b (a t))
    (hd : HasDerivWithinAt (fun y => u (chartFwd a b (y,t))) v (Icc 0 1) (chartInv a b (x,t)).1) :
    HasDerivAt (fun x' => u (x',t)) ((a t - b)⁻¹ * v) x :=
  (chart_space_derivWithin hn hd).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) uIoo_subset_uIcc_self)

theorem chart_trace_eq (u : ℝ × ℝ → ℝ) (t : ℝ) :
    u (a t,t) = u (chartFwd a b (1,t)) := by simp [chartFwd]

theorem contDiff_chart_trace {r : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ r (u ∘ chartFwd a b) unitStrip) : ContDiff ℝ r (fun t => u (a t,t)) := by
  rw [← contDiffOn_univ]
  exact (hw.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ _ => ⟨by norm_num, trivial⟩)).congr
    (fun t _ => chart_trace_eq (b := b) u t)

theorem chart_trace_hasDerivAt {u : ℝ × ℝ → ℝ} {t v : ℝ}
    (hd : HasDerivAt (fun t => u (chartFwd a b (1,t))) v t) :
    HasDerivAt (fun t => u (a t,t)) v t := by
  simpa only [chart_trace_eq (b := b) u] using hd

def SidePeriodic (a : ℝ → ℝ) (b : ℝ) (u : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x t, (x,t) ∈ closedSide a b → u (x,t+T) = u (x,t)

theorem sidePeriodic_iff {T : ℝ} {u : ℝ × ℝ → ℝ} (ha : Function.Periodic a T)
    (hn : ∀ t, a t - b ≠ 0) : SidePeriodic a b u T ↔
    ∀ y ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => u (chartFwd a b (y,t))) T := by
  constructor
  · intro hu y hy t
    simpa [chartFwd, ha t] using hu (chartFwd a b (y,t)).1 t
      ((chartFwd_mem_closedSide hn (y,t)).2 ⟨hy,trivial⟩)
  · intro hw x t hx
    let y := (chartInv a b (x,t)).1
    have hy : y ∈ Icc 0 1 := ((chartInv_mem_unitStrip hn (x,t)).2 hx).1
    have h1 : chartFwd a b (y,t) = (x,t) := chartFwd_chartInv hn (x,t)
    have h2 : chartFwd a b (y,t+T) = (x,t+T) := by
      apply Prod.ext
      · simpa [chartFwd, ha t] using congrArg Prod.fst h1
      · rfl
    simpa only [h1,h2] using hw y hy t

theorem abs_length_lower_bound {T : ℝ} (hT : 0 < T) (hc : Continuous a)
    (ha : Function.Periodic a T) (hn : ∀ t, a t - b ≠ 0) :
    ∃ c > 0, ∀ t, c ≤ |a t - b| := by
  let f := fun t => |a t - b|
  have hf : Continuous f := (hc.sub continuous_const).abs
  have hp : Function.Periodic f T := fun t => by simp [f, ha t]
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hf.continuousOn
  refine ⟨f t, abs_pos.2 (hn t), fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico hT x 0
  change f t ≤ f x
  rw [he]
  exact ht (Ico_subset_Icc_self (by simpa using hy))

theorem sidePeriodic_uniform_bound {T : ℝ} {u : ℝ × ℝ → ℝ} (hT : 0 < T)
    (hc : Continuous a) (hp : Function.Periodic a T) (hn : ∀ t, a t - b ≠ 0)
    (hu : ContinuousOn u (closedSide a b)) (hper : SidePeriodic a b u T) :
    ∃ C : ℝ, ∀ p ∈ closedSide a b, |u p| ≤ C := by
  have hw : ContinuousOn (u ∘ chartFwd a b) (Icc 0 1 ×ˢ Icc 0 T) := hu.comp
    (contDiff_chartFwd (r := 0) (contDiff_zero.2 hc)).continuous.continuousOn
    (fun p hp' => (chartFwd_mem_closedSide hn p).2 ⟨hp'.1,trivial⟩)
  obtain ⟨C,hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hw).isBounded.exists_norm_le
  refine ⟨C, fun p hmem => ?_⟩
  let q := chartInv a b p
  have hq : q.1 ∈ Icc 0 1 := ((chartInv_mem_unitStrip hn p).2 hmem).1
  obtain ⟨t,ht,he⟩ := ((sidePeriodic_iff hp hn).1 hper q.1 hq).exists_mem_Ico hT q.2 0
  have hv := hC _ ⟨(q.1,t), ⟨hq,Ico_subset_Icc_self (by simpa using ht)⟩, rfl⟩
  change u (chartFwd a b (q.1,q.2)) = u (chartFwd a b (q.1,t)) at he
  have hq' : (q.1,q.2) = q := Prod.eta _
  rw [hq', chartFwd_chartInv hn p] at he
  rw [he]
  simpa [Function.comp_def, Real.norm_eq_abs] using hv

end SingularPerturbation.Parametric
