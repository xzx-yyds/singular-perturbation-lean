/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.LinearVolterra

/-! Nonlinear parameter-dependent Volterra equations, using only the supplied solution slices. -/

open Set Filter MeasureTheory Asymptotics SingularPerturbation.Parametric
open scoped Topology Interval

namespace SingularPerturbation.Volterra

section ODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : ℝ} {U : Set E} {W : Set (ℝ × ℝ × E)}
  {F : ℝ × ℝ × E → ℝ} {d : E → ℝ} {w v : ℝ × E → ℝ}

/-- The equation and its domain restrictions, with no joint regularity assumed. -/
def IsVolterraSolution (R : ℝ) (U : Set E) (W : Set (ℝ × ℝ × E))
    (F : ℝ × ℝ × E → ℝ) (d : E → ℝ) (w : ℝ × E → ℝ) : Prop :=
  ∀ t ∈ U, ContinuousOn (fun y => w (y,t)) (Icc 0 R) ∧
    (∀ y ∈ Icc 0 R, (w (y,t),y,t) ∈ W) ∧
    (∀ y ∈ Icc 0 R, w (y,t) = d t + ∫ z in (0:ℝ)..y, F (w (z,t),z,t))

private theorem segment_zero {y : ℝ} (hy : y ∈ Icc 0 R) : uIcc (0:ℝ) y ⊆ Icc 0 R := by
  rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2

omit [NormedSpace ℝ E] in
private theorem slice_rhs_cont (hF : ContinuousOn F W) (hw : IsVolterraSolution R U W F d w)
    {t : E} (ht : t ∈ U) : ContinuousOn (fun z => F (w (z,t),z,t)) (Icc 0 R) :=
  hF.comp ((hw t ht).1.prodMk (continuous_id.prodMk continuous_const).continuousOn)
    (hw t ht).2.1

omit [NormedSpace ℝ E] in
/-- The time derivative remains relative at both endpoints. -/
theorem hasDerivWithinAt_volterraSolution (hF : ContinuousOn F W)
    (hw : IsVolterraSolution R U W F d w) {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) :
    HasDerivWithinAt (fun z => w (z,t)) (F (w (y,t),y,t)) (Icc 0 R) y := by
  have hc := slice_rhs_cont hF hw ht
  have h := hasDerivWithinAt_upperIntegral (U := (univ : Set ℝ))
    (g := fun q => F (w (q.1,t),q.1,t))
    (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)) (mem_univ (0 : ℝ)) hy
  exact (h.const_add (d t)).congr ((hw t ht).2.2) ((hw t ht).2.2 y hy)

/-- A compact subset of an open set has a common ball radius on which the
linearization at every center has the prescribed error. -/
private theorem uniform_taylor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K V : Set X} {f : X → ℝ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hf : ContDiffOn ℝ 1 f V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ K, ∀ x, ‖x - b‖ < δ →
      ‖f x - f b - fderiv ℝ f b (x - b)‖ ≤ ε * ‖x - b‖ := by
  let D := fderiv ℝ f
  have hD := hf.continuousOn_fderiv_of_isOpen hV (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let P := fun u : X × X => u.1 + u.2
  let V' : Set (X × X) := {u | P u ∈ V ∧ u.2 ∈ V}
  have hP : Continuous P := continuous_fst.add continuous_snd
  have hV' : IsOpen V' := (hV.preimage hP).inter (hV.preimage continuous_snd)
  have he : ∀ᶠ a : X in 𝓝 0, ∀ b ∈ K, a + b ∈ V ∧ ‖D (a+b) - D b‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro b hb
    have hb' : (0,b) ∈ V' := ⟨by simpa [P] using hKV hb,hKV hb⟩
    have hc : ContinuousOn (fun u : X × X => ‖D (P u) - D u.2‖) V' :=
      ((hD.comp hP.continuousOn (fun _ hu => hu.1)).sub
        (hD.comp continuous_snd.continuousOn (fun _ hu => hu.2))).norm
    have hn := hV'.mem_nhds hb'
    have hsmall := ((hc (0,b) hb').continuousAt hn).eventually_lt continuousAt_const
      (by simpa [P] using hε)
    filter_upwards [hn, hsmall] with a haV he
    exact ⟨haV.1, he⟩
  obtain ⟨δ,hδ,hN⟩ := Metric.mem_nhds_iff.1 he
  refine ⟨δ,hδ,fun b hb x hx => ?_⟩
  let B := Metric.ball b δ
  have hbB : b ∈ B := Metric.mem_ball_self hδ
  have hxB : x ∈ B := by rwa [Metric.mem_ball, dist_eq_norm]
  have hloc z (hz : z ∈ B) : z ∈ V ∧ ‖D z - D b‖ < ε := by
    have hh := hN (show z - b ∈ Metric.ball 0 δ from by
      simpa only [B, Metric.mem_ball, dist_eq_norm, sub_zero] using hz) b hb
    rwa [sub_add_cancel] at hh
  let g := fun z => f z - D b z
  have hg z (hz : z ∈ B) : HasFDerivAt g (D z - D b) z :=
    (((hf.differentiableOn (by norm_num) z (hloc z hz).1).differentiableAt
      (hV.mem_nhds (hloc z hz).1)).hasFDerivAt).sub (D b).hasFDerivAt
  have H := (convex_ball b δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).differentiableAt)
    (fun z hz => by rw [(hg z hz).fderiv]; exact (hloc z hz).2.le) hbB hxB
  simpa only [g, map_sub, sub_sub_sub_comm] using H

private theorem compare_slices {w₁ w₂ f₁ f₂ : ℝ → ℝ} {a₁ a₂ c L : ℝ}
    (hw₁ : ContinuousOn w₁ (Icc 0 R)) (hw₂ : ContinuousOn w₂ (Icc 0 R))
    (hf₁ : ContinuousOn f₁ (Icc 0 R)) (hf₂ : ContinuousOn f₂ (Icc 0 R))
    (he₁ : ∀ y ∈ Icc 0 R, w₁ y = a₁ + ∫ z in (0:ℝ)..y, f₁ z)
    (he₂ : ∀ y ∈ Icc 0 R, w₂ y = a₂ + ∫ z in (0:ℝ)..y, f₂ z)
    (hL : 0 ≤ L) (hc : 0 ≤ c) {y : ℝ} (hy : y ∈ Icc 0 R)
    (hbound : ∀ z ∈ Icc 0 y, ‖f₁ z - f₂ z‖ ≤ c + L * ‖w₁ z - w₂ z‖) :
    ‖w₁ y - w₂ y‖ ≤ (‖a₁ - a₂‖ + c*y) * Real.exp (L*y) := by
  let φ := fun z => ‖w₁ z - w₂ z‖
  have hφ := (hw₁.sub hw₂).norm
  apply gronwall_integral (φ := φ) (R := y) (hφ.mono (Icc_subset_Icc_right hy.2)) hL _ ⟨hy.1,le_rfl⟩
  intro x hx
  have hx' : x ∈ Icc 0 R := ⟨hx.1,hx.2.trans hy.2⟩
  have hs := segment_zero hx'
  have hi₁ := (hf₁.mono hs).intervalIntegrable (μ := volume)
  have hi₂ := (hf₂.mono hs).intervalIntegrable (μ := volume)
  have he : w₁ x - w₂ x = (a₁ - a₂) + ∫ z in (0:ℝ)..x, f₁ z - f₂ z := by
    rw [he₁ x hx', he₂ x hx', intervalIntegral.integral_sub hi₁ hi₂]; ring
  change ‖w₁ x - w₂ x‖ ≤ _
  rw [he, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add_right ((intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_) _)
  have hiφ : IntervalIntegrable (fun z => L * φ z) volume 0 x :=
    ((continuousOn_const.mul hφ).mono hs).intervalIntegrable
  refine (intervalIntegral.integral_mono_on hx.1 ((hf₁.sub hf₂).norm.mono hs).intervalIntegrable
      (intervalIntegrable_const.add hiφ) (fun z hz => hbound z (Icc_subset_Icc_right hx.2 hz))).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const hiφ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hx.2 hc]

/-- A continuous separation with a subcritical initial value cannot escape when the
subcritical estimate is valid on every prefix on which the separation stays below threshold. -/
private theorem no_first_exit {φ : ℝ → ℝ} {δ : ℝ} (hφ : ContinuousOn φ (Icc 0 R))
    (h0 : φ 0 < δ) (h : ∀ y ∈ Icc 0 R, (∀ z ∈ Icc 0 y, φ z ≤ δ) → φ y < δ) :
    ∀ y ∈ Icc 0 R, φ y < δ := by
  by_contra! hfail
  obtain ⟨y,hy,hy'⟩ := hfail
  let S := Icc (0:ℝ) R ∩ φ ⁻¹' Ici δ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x,hx⟩ := hS.exists_isLeast ⟨y,hy,hy'⟩
  have hprefix : ∀ z ∈ Icc 0 x, φ z ≤ δ := by
    intro z hz
    have hz' : z ∈ Icc 0 R := ⟨hz.1,hz.2.trans hx.1.1.2⟩
    by_contra! hbad
    obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hz.1 (hφ.mono (Icc_subset_Icc_right hz'.2))
      (show δ ∈ Icc (φ 0) (φ z) from ⟨h0.le,hbad.le⟩)
    have hqx : q = x := le_antisymm (hq.2.trans hz.2)
      (hx.2 ⟨⟨hq.1,hq.2.trans hz'.2⟩,hq'.symm.le⟩)
    have hqz : q = z := le_antisymm hq.2 (hqx ▸ hz.2)
    exact hbad.ne (hqz ▸ hq').symm
  exact (not_lt_of_ge hx.1.2) (h x hx.1.1 hprefix)

private theorem reference_taylor (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W)
    (hw : IsVolterraSolution R U W F d w) {t : E} (ht : t ∈ U) :
    ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Icc 0 R, ∀ x : ℝ × ℝ × E,
      ‖x - (w (z,t),z,t)‖ < δ →
      ‖F x - F (w (z,t),z,t) - fderiv ℝ F (w (z,t),z,t) (x - (w (z,t),z,t))‖ ≤
        ε * ‖x - (w (z,t),z,t)‖ := by
  let γ := fun z => (w (z,t),z,t)
  have hγ : ContinuousOn γ (Icc 0 R) := (hw t ht).1.prodMk (continuous_id.prodMk continuous_const).continuousOn
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := uniform_taylor (isCompact_Icc.image_of_continuousOn hγ) hW
    (show γ '' Icc 0 R ⊆ W from image_subset_iff.mpr (hw t ht).2.1) hF hε
  exact ⟨δ,hδ,fun z hz => H (γ z) (mem_image_of_mem γ hz)⟩

private theorem reference_lipschitz (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W)
    (hw : IsVolterraSolution R U W F d w) {t : E} (ht : t ∈ U) :
    ∃ L ≥ 0, ∃ δ > 0, ∀ z ∈ Icc 0 R, ∀ x : ℝ × ℝ × E,
      ‖x - (w (z,t),z,t)‖ < δ → ‖F x - F (w (z,t),z,t)‖ ≤ L * ‖x - (w (z,t),z,t)‖ := by
  let γ := fun z => (w (z,t),z,t)
  have hD := hF.continuousOn_fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hγ : ContinuousOn (fun z => fderiv ℝ F (γ z)) (Icc 0 R) :=
    hD.comp ((hw t ht).1.prodMk (continuous_id.prodMk continuous_const).continuousOn) (hw t ht).2.1
  obtain ⟨L,hL⟩ := (isCompact_Icc.image_of_continuousOn hγ).isBounded.exists_norm_le
  obtain ⟨δ,hδ,H⟩ := reference_taylor hW hF hw ht 1 zero_lt_one
  refine ⟨max L 0 + 1, by positivity, δ,hδ,fun z hz x hx => ?_⟩
  let D := fderiv ℝ F (γ z)
  have hDL : ‖D‖ ≤ max L 0 := (hL _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have he : F x - F (γ z) = (F x - F (γ z) - D (x - γ z)) + D (x - γ z) := by abel
  change ‖F x - F (γ z)‖ ≤ _
  rw [he, add_mul, add_comm (max L 0 * _) (1 * _)]
  exact (norm_add_le _ _).trans (add_le_add (H z hz x hx)
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hDL (norm_nonneg _))))

omit [NormedSpace ℝ E] in
private theorem graph_sub_norm (z u₁ u₂ : ℝ) (s t : E) :
    ‖(u₁,z,s) - (u₂,z,t)‖ = max ‖u₁-u₂‖ ‖s-t‖ := by
  change max ‖u₁-u₂‖ (max ‖z-z‖ ‖s-t‖) = _
  rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]

private theorem stable_prefix (hR : 0 ≤ R) (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W)
    (hw : IsVolterraSolution R U W F d w) {t : E} (ht : t ∈ U) :
    ∃ L ≥ 0, ∃ δ > 0, ∀ {v : ℝ × E → ℝ}, IsVolterraSolution R U W F d v → ∀ {s : E}, s ∈ U →
      ‖s-t‖ ≤ δ → (‖d s-d t‖ + L * ‖s-t‖ * R) * Real.exp (L*R) < δ →
      ∀ y ∈ Icc 0 R, ‖v (y,s)-w (y,t)‖ ≤ (‖d s-d t‖ + L * ‖s-t‖ * y) * Real.exp (L*y) := by
  obtain ⟨L,hL,η,hη,H⟩ := reference_lipschitz hW hF hw ht
  refine ⟨L,hL,η/2,by positivity,?_⟩
  intro v hv s hs hst hsmall
  let φ := fun z => ‖v (z,s)-w (z,t)‖
  have hφ : ContinuousOn φ (Icc 0 R) := ((hv s hs).1.sub (hw t ht).1).norm
  have hcompare y (hy : y ∈ Icc 0 R) (hprefix : ∀ z ∈ Icc 0 y, φ z ≤ η/2) :
      φ y ≤ (‖d s-d t‖ + L * ‖s-t‖ * y) * Real.exp (L*y) := by
    apply compare_slices (hv s hs).1 (hw t ht).1 (slice_rhs_cont hF.continuousOn hv hs)
      (slice_rhs_cont hF.continuousOn hw ht) (hv s hs).2.2 (hw t ht).2.2 hL (by positivity) hy
    intro z hz
    have H' := H z ⟨hz.1,hz.2.trans hy.2⟩ (v (z,s),z,s)
    rw [graph_sub_norm] at H'
    refine (H' (lt_of_le_of_lt (max_le (hprefix z hz) hst) (by linarith))).trans ?_
    have he : max (φ z) ‖s-t‖ ≤ φ z + ‖s-t‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    calc
      _ ≤ L * (φ z + ‖s-t‖) := mul_le_mul_of_nonneg_left he hL
      _ = _ := by ring
  have hm y (hy : y ∈ Icc 0 R) :
      (‖d s-d t‖ + L * ‖s-t‖ * y) * Real.exp (L*y) ≤
        (‖d s-d t‖ + L * ‖s-t‖ * R) * Real.exp (L*R) :=
    mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hL (norm_nonneg _))) _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hL)) (by positivity) (by positivity)
  have h0 := (hm 0 ⟨le_rfl,hR⟩).trans_lt hsmall
  have hz0 : φ 0 = ‖d s-d t‖ := by
    dsimp [φ]; rw [(hv s hs).2.2 0 ⟨le_rfl,hR⟩, (hw t ht).2.2 0 ⟨le_rfl,hR⟩]
    simp
  have hstay := no_first_exit hφ (by simpa [hz0] using h0)
    (fun y hy hp => ((hcompare y hy hp).trans (hm y hy)).trans_lt hsmall)
  exact fun y hy => hcompare y hy (fun z hz => (hstay z ⟨hz.1,hz.2.trans hy.2⟩).le)

/-- Uniqueness uses only continuity of the two time slices, not continuity in the parameter. -/
theorem volterra_unique_of_contDiffOn {r : ℕ} (hr : 1 ≤ r) (hR : 0 ≤ R)
    (hW : IsOpen W) (hF : ContDiffOn ℝ r F W)
    (hw : IsVolterraSolution R U W F d w) (hv : IsVolterraSolution R U W F d v)
    {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) : v (y,t) = w (y,t) := by
  obtain ⟨L,hL,δ,hδ,H⟩ := stable_prefix hR hW (hF.of_le (by exact_mod_cast hr)) hw ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa using H hv ht (by simpa using hδ.le) (by simpa using hδ) y hy) (norm_nonneg _)))

private theorem initial_remainder (hU : IsOpen U) (hd : ContDiffOn ℝ 1 d U) {t : E} (ht : t ∈ U) :
    HasFDerivAt d (fderiv ℝ d t) t :=
  ((hd.differentiableOn (by norm_num) t ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt

/-- The parameter comparison is simultaneous over the whole closed interval. -/
theorem volterra_eventually_uniform_lipschitz (hR : 0 ≤ R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) (hd : ContDiffOn ℝ 1 d U)
    (hw : IsVolterraSolution R U W F d w) {t : E} (ht : t ∈ U) :
    ∃ C ≥ 0, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ y ∈ Icc 0 R, ‖w (y,s)-w (y,t)‖ ≤ C * ‖s-t‖ := by
  obtain ⟨L,hL,δ,hδ,H⟩ := stable_prefix hR hW hF hw ht
  let A := ‖fderiv ℝ d t‖ + 1
  let C := (A + L*R) * Real.exp (L*R)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hA (mul_nonneg hL hR)) (Real.exp_pos _).le
  refine ⟨C,hC,?_⟩
  have hrem := (hasFDerivAt_iff_isLittleO.mp (initial_remainder hU hd ht)).bound zero_lt_one
  have hnear : ∀ᶠ s in 𝓝 t, ‖s-t‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    simpa only [Metric.mem_ball, dist_eq_norm] using hs
  have hclose : ∀ᶠ s in 𝓝 t, C * ‖s-t‖ < δ :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually_lt
      continuousAt_const (by simpa using hδ)
  filter_upwards [hU.mem_nhds ht, hrem, hnear, hclose] with s hs hrem hsδ hsC
  have hinit : ‖d s-d t‖ ≤ A * ‖s-t‖ := by
    have he : d s-d t = (fderiv ℝ d t) (s-t) + (d s-d t-(fderiv ℝ d t) (s-t)) := by abel
    change ‖d s - d t - (fderiv ℝ d t) (s-t)‖ ≤ 1 * ‖s-t‖ at hrem
    rw [he]
    dsimp only [A]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((fderiv ℝ d t).le_opNorm _) hrem)
  have hab y (hy : y ∈ Icc 0 R) :
      (‖d s-d t‖ + L*‖s-t‖*y) * Real.exp (L*y) ≤ C * ‖s-t‖ := by
    calc
      _ ≤ ((A+L*R) * ‖s-t‖) * Real.exp (L*R) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hL)) (by positivity) (by positivity)
        rw [add_mul]
        exact add_le_add hinit (by
          rw [mul_right_comm L R]; exact mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hL (norm_nonneg _)))
      _ = _ := by dsimp [C]; ring
  exact ⟨hs, fun y hy => (H hw hs hsδ.le ((hab R ⟨hR,le_rfl⟩).trans_lt hsC) y hy).trans (hab y hy)⟩

/-- Joint continuity of a supplied family of continuous time slices. -/
theorem volterra_continuousOn (hR : 0 ≤ R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) (hd : ContDiffOn ℝ 1 d U) (hw : IsVolterraSolution R U W F d w) :
    ContinuousOn w (Icc 0 R ×ˢ U) := by
  intro p hp
  obtain ⟨C,hC,H⟩ := volterra_eventually_uniform_lipschitz hR hU hW hF hd hw hp.2
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hc : ContinuousAt (fun s : E => C * ‖s-p.2‖) p.2 :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
  have hsmall := hc.eventually_lt continuousAt_const (show C * ‖p.2-p.2‖ < ε/2 by simpa using half_pos hε)
  have h₁ := (continuous_snd.continuousAt (x := p)).tendsto.eventually (H.and hsmall)
  have htend : Tendsto Prod.fst (𝓝[Icc 0 R ×ˢ U] p) (𝓝[Icc 0 R] p.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hq => hq.1)
  have ht : ContinuousWithinAt (fun z => dist (w (z,p.2)) (w p)) (Icc 0 R) p.1 :=
    ((hw p.2 hp.2).1 p.1 hp.1).dist continuousWithinAt_const
  have h₂ := htend.eventually (ht.eventually_lt continuousWithinAt_const
    (show dist (w (p.1,p.2)) (w (p.1,p.2)) < ε/2 by simpa using half_pos hε))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂, self_mem_nhdsWithin] with q hq hq' hqS
  have H' := (hq.1.2 q.1 hqS.1).trans_lt hq.2
  calc
    dist (w q) (w p) ≤ dist (w q) (w (q.1,p.2)) + dist (w (q.1,p.2)) (w p) := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm (w q)] ; linarith

noncomputable def volterraStateCoeff (F : ℝ × ℝ × E → ℝ) (w : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ F (w p,p) (1,0)

noncomputable def volterraParamSource (F : ℝ × ℝ × E → ℝ) (w : ℝ × E → ℝ) (p : ℝ × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ F (w p,p)).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))

/-- The parameter variation with initial value `Dd`, defined independently of derivatives of `w`. -/
noncomputable def volterraParamVariation (F : ℝ × ℝ × E → ℝ) (d : E → ℝ)
    (w : ℝ × E → ℝ) : ℝ × E → (E →L[ℝ] ℝ) :=
  factorSolution (volterraStateCoeff F w) (volterraParamSource F w) (fderiv ℝ d)

noncomputable def volterraJointDerivative (F : ℝ × ℝ × E → ℝ) (d : E → ℝ)
    (w : ℝ × E → ℝ) (p : ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (F (w p,p)) +
    (volterraParamVariation F d w p).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem coeffs_contDiff {k : ℕ} (hW : IsOpen W) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F W) (hd : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) d U)
    (hw : IsVolterraSolution R U W F d w) (hwk : ContDiffOn ℝ k w (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ k (volterraStateCoeff F w) (Icc 0 R ×ˢ U) ∧
    ContDiffOn ℝ k (volterraParamSource F w) (Icc 0 R ×ˢ U) ∧
    ContDiffOn ℝ k (fderiv ℝ d) U := by
  have hD := (hF.fderiv_of_isOpen hW (m := (k : WithTop ℕ∞)) le_rfl).comp
    (hwk.prodMk contDiff_id.contDiffOn) (fun p hp => (hw p.2 hp.2).2.1 p.1 hp.1)
  let L : E →L[ℝ] (ℝ × ℝ × E) := (ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ × E)).contDiff.comp_contDiffOn hD,
    ((ContinuousLinearMap.compL ℝ E (ℝ × ℝ × E) ℝ).flip L).contDiff.comp_contDiffOn hD,
    hd.fderiv_of_isOpen hU le_rfl⟩

/-- The CLM variation solves the relative time IVP, including both endpoints. -/
theorem hasDerivWithinAt_volterraParamVariation (hR : 0 ≤ R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) (hd : ContDiffOn ℝ 1 d U) (hw : IsVolterraSolution R U W F d w)
    {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) :
    HasDerivWithinAt (fun z => volterraParamVariation F d w (z,t))
      (volterraStateCoeff F w (y,t) • volterraParamVariation F d w (y,t) + volterraParamSource F w (y,t))
      (Icc 0 R) y := by
  obtain ⟨hP,hN,_⟩ := coeffs_contDiff (k := 0) hW hU (by simpa using hF) (by simpa using hd) hw
    (contDiffOn_zero.mpr (volterra_continuousOn hR hU hW hF hd hw))
  exact hasDerivWithinAt_factorSolution hP.continuousOn hN.continuousOn ht hy

@[simp] theorem volterraParamVariation_zero (F : ℝ × ℝ × E → ℝ) (d : E → ℝ)
    (w : ℝ × E → ℝ) (t : E) : volterraParamVariation F d w (0,t) = fderiv ℝ d t :=
  factorSolution_zero _ _ _ _

private theorem linear_graph_sub (D : (ℝ × ℝ × E) →L[ℝ] ℝ) (z u₁ u₂ : ℝ) (s t : E) :
    D ((u₁,z,s) - (u₂,z,t)) = D (1,0) * (u₁-u₂) + D (0,0,s-t) := by
  have he : (u₁,z,s) - (u₂,z,t) = (u₁-u₂) • ((1,0) : ℝ × ℝ × E) + (0,0,s-t) := by
    ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul, mul_comm (u₁-u₂)]

/-- The parameter derivative is the integration-factor solution of the linear variational equation. -/
theorem volterra_hasFDerivAt_param (hR : 0 ≤ R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) (hd : ContDiffOn ℝ 1 d U) (hw : IsVolterraSolution R U W F d w)
    {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) :
    HasFDerivAt (fun s => w (y,s)) (volterraParamVariation F d w (y,t)) t := by
  let P := volterraStateCoeff F w
  let N := volterraParamSource F w
  let B := volterraParamVariation F d w
  obtain ⟨hP,hN,_⟩ := coeffs_contDiff (k := 0) hW hU (by simpa using hF) (by simpa using hd) hw
    (contDiffOn_zero.mpr (volterra_continuousOn hR hU hW hF hd hw))
  have hPs : ContinuousOn (fun z => P (z,t)) (Icc 0 R) := hP.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hPs).isBounded.exists_norm_le
  let L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hPL z (hz : z ∈ Icc 0 R) : ‖P (z,t)‖ ≤ L :=
    (hM _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hB : ContinuousOn (fun z => B (z,t)) (Icc 0 R) := fun z hz =>
    (hasDerivWithinAt_factorSolution (d := fderiv ℝ d) hP.continuousOn hN.continuousOn ht hz).continuousWithinAt
  obtain ⟨C,hC,hstab⟩ := volterra_eventually_uniform_lipschitz hR hU hW hF hd hw ht
  let J := max C 1
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_right _ _)
  rw [hasFDerivAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro ε hε
  let e := ε / ((1 + J*R) * Real.exp (L*R))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ,hδ,htay⟩ := reference_taylor hW hF hw ht e he
  have hsmall : ∀ᶠ s in 𝓝 t, J * ‖s-t‖ < δ :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually_lt
      continuousAt_const (by simpa using hδ)
  have hinit := (hasFDerivAt_iff_isLittleO.mp (initial_remainder hU hd ht)).bound he
  filter_upwards [hstab,hsmall,hinit] with s hs hδs his
  let a := s-t
  let ℓ := ContinuousLinearMap.apply ℝ ℝ a
  let g := fun z => P (z,t) • B (z,t) + N (z,t)
  have hG : ContinuousOn g (Icc 0 R) := (hPs.smul hB).add (hN.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩))
  have hlin z (hz : z ∈ Icc 0 R) : ℓ (B (z,t)) = ℓ (fderiv ℝ d t) + ∫ x in (0:ℝ)..z, ℓ (g x) := by
    change ℓ (factorSolution P N (fderiv ℝ d) (z,t)) = _
    rw [factorSolution_integral hP.continuousOn hN.continuousOn ht hz, map_add]
    exact congrArg (ℓ (fderiv ℝ d t) + ·) (ℓ.intervalIntegral_comp_comm ((hG.mono (segment_zero hz)).intervalIntegrable)).symm
  let v := fun z => w (z,t) + ℓ (B (z,t))
  let f₂ := fun z => F (w (z,t),z,t) + ℓ (g z)
  have hv : ContinuousOn v (Icc 0 R) := (hw t ht).1.add (ℓ.continuous.comp_continuousOn hB)
  have hf₂ : ContinuousOn f₂ (Icc 0 R) := (slice_rhs_cont hF.continuousOn hw ht).add (ℓ.continuous.comp_continuousOn hG)
  have hvEq z (hz : z ∈ Icc 0 R) : v z = (d t + ℓ (fderiv ℝ d t)) + ∫ x in (0:ℝ)..z, f₂ x := by
    have H := (slice_rhs_cont hF.continuousOn hw ht).mono (segment_zero hz)
    have I := (ℓ.continuous.comp_continuousOn hG).mono (segment_zero hz)
    change w (z,t) + ℓ (B (z,t)) = _
    have he : (∫ x in (0:ℝ)..z, f₂ x) = (∫ x in (0:ℝ)..z, F (w (x,t),x,t)) +
        ∫ x in (0:ℝ)..z, ℓ (g x) := intervalIntegral.integral_add H.intervalIntegrable I.intervalIntegrable
    rw [(hw t ht).2.2 z hz, hlin z hz, he]
    ring
  have H := compare_slices (hw s hs.1).1 hv (slice_rhs_cont hF.continuousOn hw hs.1) hf₂
    (hw s hs.1).2.2 hvEq hL (c := e * J * ‖a‖) (by positivity) hy (fun z hz => by
      have hz' : z ∈ Icc 0 R := ⟨hz.1,hz.2.trans hy.2⟩
      let x : ℝ × ℝ × E := (w (z,s),z,s)
      let b : ℝ × ℝ × E := (w (z,t),z,t)
      let D := fderiv ℝ F b
      have hn : ‖x-b‖ ≤ J * ‖a‖ := by
        change ‖(w (z,s),z,s) - (w (z,t),z,t)‖ ≤ _
        rw [graph_sub_norm]
        exact max_le ((hs.2 z hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (by simpa using mul_le_mul_of_nonneg_right (le_max_right C 1) (norm_nonneg a))
      have ht' := htay z hz' x (hn.trans_lt hδs)
      have hsplit : F x - f₂ z = (F x - F b - D (x-b)) + P (z,t) * (w (z,s)-v z) := by
        have hl := linear_graph_sub D z (w (z,s)) (w (z,t)) s t
        change D (x-b) = P (z,t) * (w (z,s)-w (z,t)) + (N (z,t)) a at hl
        rw [hl]
        change F x - (F b + (P (z,t) * B (z,t) a + N (z,t) a)) = _
        dsimp [v,ℓ]
        ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add (ht'.trans ?_) ?_)
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hn he.le
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hPL z hz') (norm_nonneg _))
  change ‖d s - d t - (fderiv ℝ d t) a‖ ≤ e * ‖a‖ at his
  have his' : ‖d s - (d t + ℓ (fderiv ℝ d t))‖ ≤ e * ‖a‖ := by
    rwa [sub_add_eq_sub_sub]
  have hu : (‖d s - (d t + ℓ (fderiv ℝ d t))‖ + e * J * ‖a‖ * y) * Real.exp (L*y) ≤ ε * ‖a‖ := by
    calc
      _ ≤ ((e * ‖a‖) + e * J * ‖a‖ * R) * Real.exp (L*R) :=
        mul_le_mul (add_le_add his' (mul_le_mul_of_nonneg_left hy.2 (by positivity)))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hL)) (by positivity) (by positivity)
      _ = ε * ‖a‖ := by
        dsimp [e]
        have hne : (1 + J*R) * Real.exp (L*R) ≠ 0 := by positivity
        field_simp
  simpa only [v,ℓ,ContinuousLinearMap.apply_apply,sub_add_eq_sub_sub] using H.trans hu

theorem volterra_hasFDerivWithinAt (hR : 0 ≤ R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) (hd : ContDiffOn ℝ 1 d U) (hw : IsVolterraSolution R U W F d w)
    {p : ℝ × E} (hp : p ∈ Icc 0 R ×ˢ U) :
    HasFDerivWithinAt w (volterraJointDerivative F d w p) (Icc 0 R ×ˢ U) p := by
  let S := Icc 0 R ×ˢ U
  let g := fun q : ℝ × E => F (w q,q)
  have hg : ContinuousOn g S := hF.continuousOn.comp
    ((volterra_continuousOn hR hU hW hF hd hw).prodMk continuous_id.continuousOn)
    (fun q hq => (hw q.2 hq.2).2.1 q.1 hq.1)
  let f := fun q : ℝ × E => (q.1-p.1) • g p + w (p.1,q.2)
  have h₁ : HasFDerivAt (fun q : ℝ × E => (q.1-p.1) • g p)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (g p)) p :=
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.sub_const p.1).smul_const (g p)
  have h₂ := (volterra_hasFDerivAt_param hR hU hW hF hd hw hp.2 hp.1).comp p
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have hf : HasFDerivWithinAt f (volterraJointDerivative F d w p) S p :=
    (h₁.add h₂).hasFDerivWithinAt
  have he : (fun q => w q - f q) =o[𝓝[S] p] (fun q => q - p) := by
    apply IsLittleO.of_bound
    intro ε hε
    have hc : ∀ᶠ q in 𝓝[S] p, ‖g q-g p‖ < ε :=
      ((hg p hp).sub (continuousWithinAt_const (b := g p))).norm.eventually_lt continuousWithinAt_const (by simpa only [Pi.sub_apply, sub_self, norm_zero] using hε)
    obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.1 hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ),
      self_mem_nhdsWithin (s := S)] with q hq hqS
    have hseg : uIcc p.1 q.1 ⊆ Icc 0 R := uIcc_subset_Icc hp.1 hqS.1
    have hs : ContinuousOn (fun z => g (z,q.2)) (Icc 0 R) := slice_rhs_cont hF.continuousOn hw hqS.2
    have hi := (hs.mono hseg).intervalIntegrable (μ := volume)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hs.mono (segment_zero hp.1)).intervalIntegrable hi
    have hrew : w q - f q = ∫ z in p.1..q.1, g (z,q.2)-g p := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
      change w (q.1,q.2) - ((q.1-p.1) • g p + w (p.1,q.2)) = _
      rw [(hw q.2 hqS.2).2.2 q.1 hqS.1, (hw q.2 hqS.2).2.2 p.1 hp.1, ← hsplit]
      abel
    rw [hrew]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) (fun z hz => ?_)).trans ?_
    · have hdist : dist (z,q.2) p ≤ dist q p := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_le_max (by
          rw [dist_comm z p.1, dist_comm q.1 p.1]
          exact Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc hz)) le_rfl
      exact (hnear ⟨Metric.mem_ball.2 (lt_of_le_of_lt hdist hq), ⟨hseg (uIoc_subset_uIcc hz),hqS.2⟩⟩).le
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  apply (he.add hf).congr_left
  intro q
  change _ - _ + (f q-f p-_) = _
  have hfp : f p = w p := by simp [f]
  rw [hfp]
  abel

section Higher
variable [FiniteDimensional ℝ E]

/-- Joint relative regularity at every positive finite order; no derivative of a top-order jet is used. -/
theorem contDiffOn_volterraSolution (r : ℕ) (hr : 1 ≤ r) (hR : 0 < R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ r F W) (hd : ContDiffOn ℝ r d U) (hw : IsVolterraSolution R U W F d w) :
    ContDiffOn ℝ r w (Icc 0 R ×ˢ U) := by
  have hS := (uniqueDiffOn_Icc hR).prod hU.uniqueDiffOn
  have hF₁ := hF.of_le (by exact_mod_cast hr : (1 : WithTop ℕ∞) ≤ r)
  have hd₁ := hd.of_le (by exact_mod_cast hr : (1 : WithTop ℕ∞) ≤ r)
  have H := fun p hp => volterra_hasFDerivWithinAt hR.le hU hW hF₁ hd₁ hw (p := p) hp
  suffices hh : ∀ k : ℕ, k ≤ r → ContDiffOn ℝ k w (Icc 0 R ×ˢ U) from hh r le_rfl
  intro k
  induction k with
  | zero => exact fun _ => contDiffOn_zero.mpr (volterra_continuousOn hR.le hU hW hF₁ hd₁ hw)
  | succ k ih =>
    intro hk
    simp only [Nat.cast_succ]
    rw [contDiffOn_succ_iff_fderivWithin hS]
    refine ⟨fun p hp => (H p hp).differentiableWithinAt, by norm_num, ?_⟩
    have hk' : (k : WithTop ℕ∞) + 1 ≤ r := by exact_mod_cast hk
    have hwk := ih ((Nat.le_succ k).trans hk)
    obtain ⟨hP,hN,hD⟩ := coeffs_contDiff hW hU (hF.of_le hk') (hd.of_le hk') hw hwk
    have hB := contDiffOn_factorSolution k hR hU hP hN hD
    have hG := (hF.of_le (show (k : WithTop ℕ∞) ≤ r by exact_mod_cast (Nat.le_succ k).trans hk)).comp
      (hwk.prodMk contDiff_id.contDiffOn) (fun p hp => (hw p.2 hp.2).2.1 p.1 hp.1)
    have h₁ := (ContinuousLinearMap.smulRightL ℝ (ℝ × E) ℝ (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn hG
    have h₂ := ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip
      (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.comp_contDiffOn hB
    exact (h₁.add h₂).congr (fun p hp => (H p hp).fderivWithin (hS p hp))

/-- The ODE slope retains the full order of the input, without needing higher joint regularity of `w`. -/
theorem contDiffOn_volterraSlope (r : ℕ) (hr : 1 ≤ r) (hR : 0 < R) (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContDiffOn ℝ r F W) (hd : ContDiffOn ℝ r d U) (hw : IsVolterraSolution R U W F d w) :
    ContDiffOn ℝ r (fun p : ℝ × E => F (w p,p)) (Icc 0 R ×ˢ U) :=
  hF.comp ((contDiffOn_volterraSolution r hr hR hU hW hF hd hw).prodMk contDiff_id.contDiffOn)
    (fun p hp => (hw p.2 hp.2).2.1 p.1 hp.1)

end Higher

omit [NormedSpace ℝ E] in
/-- Turn a time-slice IVP into the exact Volterra equation on the closed slab. -/
theorem isVolterraSolution_of_ivp (hF : ContinuousOn F W)
    (hc : ∀ t ∈ U, ContinuousOn (fun y => w (y,t)) (Icc 0 R))
    (hgraph : ∀ t ∈ U, ∀ y ∈ Icc 0 R, (w (y,t),y,t) ∈ W)
    (h0 : ∀ t ∈ U, w (0,t) = d t)
    (hder : ∀ t ∈ U, ∀ y ∈ Ioo 0 R,
      HasDerivAt (fun z => w (z,t)) (F (w (y,t),y,t)) y) : IsVolterraSolution R U W F d w := by
  intro t ht
  refine ⟨hc t ht,hgraph t ht,fun y hy => ?_⟩
  have hf : ContinuousOn (fun z => F (w (z,t),z,t)) (Icc 0 R) :=
    hF.comp ((hc t ht).prodMk (continuous_id.prodMk continuous_const).continuousOn) (hgraph t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    ((hc t ht).mono (Icc_subset_Icc_right hy.2)) (fun z hz => hder t ht z ⟨hz.1,hz.2.trans_le hy.2⟩)
    ((hf.mono (segment_zero hy)).intervalIntegrable (μ := volume))
  rw [h,h0 t ht]
  ring

/-- Any parameter shift preserving the data preserves the supplied solution. -/
theorem volterra_invariant_of_shift {r : ℕ} (hr : 1 ≤ r) (hR : 0 ≤ R)
    (hW : IsOpen W) (hF : ContDiffOn ℝ r F W) (hw : IsVolterraSolution R U W F d w)
    {σ : E → E} (hσ : MapsTo σ U U) (hd : ∀ t ∈ U, d (σ t) = d t)
    (hper : ∀ t ∈ U, ∀ z ∈ Icc 0 R, ∀ u, F (u,z,σ t) = F (u,z,t))
    {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) : w (y,σ t) = w (y,t) := by
  -- Compare in the original tube, without requiring the shifted graph to lie in W at the unshifted parameter.
  obtain ⟨L,hL,δ,hδ,H⟩ := reference_lipschitz hW (hF.of_le (by exact_mod_cast hr)) hw ht
  let φ := fun z => ‖w (z,σ t)-w (z,t)‖
  have hφ : ContinuousOn φ (Icc 0 R) := ((hw (σ t) (hσ ht)).1.sub (hw t ht).1).norm
  have hwσ := hw (σ t) (hσ ht)
  have h0 : φ 0 = 0 := by
    dsimp [φ]; rw [hwσ.2.2 0 ⟨le_rfl,hR⟩, (hw t ht).2.2 0 ⟨le_rfl,hR⟩]; simp [hd t ht]
  have hcompare z (hz : z ∈ Icc 0 R) (hprefix : ∀ x ∈ Icc 0 z, φ x ≤ δ/2) : φ z = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    have he := compare_slices hwσ.1 (hw t ht).1 (slice_rhs_cont hF.continuousOn hw (hσ ht))
      (slice_rhs_cont hF.continuousOn hw ht) hwσ.2.2 (hw t ht).2.2 hL (c := 0) le_rfl hz (fun x hx => by
        have hxR : x ∈ Icc 0 R := ⟨hx.1,hx.2.trans hz.2⟩
        rw [hper t ht x hxR, zero_add]
        have hh := H x hxR (w (x,σ t),x,t)
        rw [graph_sub_norm, sub_self, norm_zero, max_eq_left (norm_nonneg _)] at hh
        exact hh ((hprefix x hx).trans_lt (by linarith)))
    simpa [φ,hd t ht] using he
  have hstay := no_first_exit hφ (δ := δ/2) (by rw [h0]; positivity)
    (fun z hz hp => by rw [hcompare z hz hp]; positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (hcompare y hy (fun z hz =>
    (hstay z ⟨hz.1,hz.2.trans hy.2⟩).le)))

end ODE

section Coordinates
variable {R : ℝ} {r : ℕ}

/-- Scalar parameter entry for `(y,t)`. -/
theorem contDiffOn_volterraSolution_real (hr : 1 ≤ r) (hR : 0 < R)
    {U : Set ℝ} {W : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ} {d : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hF : ContDiffOn ℝ r F W) (hd : ContDiffOn ℝ r d U)
    (hw : IsVolterraSolution R U W F d w) : ContDiffOn ℝ r w (Icc 0 R ×ˢ U) :=
  contDiffOn_volterraSolution r hr hR hU hW hF hd hw

/-- Two-coordinate parameter entry for `(ρ,(t,p))`. -/
theorem contDiffOn_volterraSolution_real_pair (hr : 1 ≤ r) (hR : 0 < R)
    {U : Set (ℝ × ℝ)} {W : Set (ℝ × ℝ × ℝ × ℝ)}
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {d : ℝ × ℝ → ℝ} {w : ℝ × ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hF : ContDiffOn ℝ r F W) (hd : ContDiffOn ℝ r d U)
    (hw : IsVolterraSolution R U W F d w) : ContDiffOn ℝ r w (Icc 0 R ×ˢ U) :=
  contDiffOn_volterraSolution r hr hR hU hW hF hd hw

/-- If the entire real phase line is available, periodic data give a periodic solution on every time slice. -/
theorem volterra_periodic (hr : 1 ≤ r) (hR : 0 ≤ R)
    {W : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ} {d : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (hF : ContDiffOn ℝ r F W) (hw : IsVolterraSolution R univ W F d w)
    {T : ℝ} (hd : Function.Periodic d T) (hper : ∀ u y, Function.Periodic (fun t => F (u,y,t)) T)
    {y : ℝ} (hy : y ∈ Icc 0 R) : Function.Periodic (fun t => w (y,t)) T := fun t =>
  volterra_invariant_of_shift hr hR hW hF hw (σ := fun t => t+T) (fun _ _ => mem_univ _)
    (fun t _ => hd t) (fun t _ y _ u => hper u y t) (mem_univ t) hy

/-- Advance the real phase by a period while holding the second parameter fixed. -/
theorem volterra_periodic_real_pair (hr : 1 ≤ r) (hR : 0 ≤ R)
    {U : Set (ℝ × ℝ)} {W : Set (ℝ × ℝ × ℝ × ℝ)}
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {d : ℝ × ℝ → ℝ} {w : ℝ × ℝ × ℝ → ℝ}
    (hW : IsOpen W) (hF : ContDiffOn ℝ r F W) (hw : IsVolterraSolution R U W F d w)
    {T : ℝ} (hU : MapsTo (fun q : ℝ × ℝ => (q.1+T,q.2)) U U)
    (hd : ∀ p, Function.Periodic (fun t => d (t,p)) T)
    (hper : ∀ u y p, Function.Periodic (fun t => F (u,y,t,p)) T)
    {t p y : ℝ} (ht : (t,p) ∈ U) (hy : y ∈ Icc 0 R) : w (y,t+T,p) = w (y,t,p) :=
  volterra_invariant_of_shift hr hR hW hF hw hU (fun q _ => hd q.2 q.1)
    (fun q _ y _ u => hper u y q.2 q.1) ht hy

end Coordinates
end SingularPerturbation.Volterra
