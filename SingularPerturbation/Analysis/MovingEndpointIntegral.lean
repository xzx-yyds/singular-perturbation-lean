/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/


import SingularPerturbation.MathlibBridge

/-! # Smooth parametric integrals with moving endpoints -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SingularPerturbation.Analysis

section Fixed
universe u v
variable {H : Type u} {G : Type (max u v)} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set H}

omit [NormedSpace ℝ H] [NormedSpace ℝ G] in
private theorem slice_continuous {g : ℝ × H → G}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ U)) {x : H} (hx : x ∈ U) :
    ContinuousOn (fun t => g (t, x)) (Icc 0 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx⟩)

omit [NormedSpace ℝ H] in
private theorem fixed_continuous {g : ℝ × H → G} (hg : ContinuousOn g (Icc 0 1 ×ˢ U)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) U := by
  let j : U × ℝ → ℝ × H := fun q => (max 0 (min q.2 1), q.1.val)
  have hj : Continuous j := (continuous_const.max (continuous_snd.min continuous_const)).prodMk
    (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous (g ∘ j) := hg.comp_continuous hj (fun q =>
    ⟨⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩, q.1.prop⟩)
  apply continuousOn_iff_continuous_domRestrict.2
  apply ((intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (a₀ := 0) (f := fun x t => g (j (x, t))) hc).comp
    (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).congr
  intro x
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [j, min_eq_left ht.2, max_eq_right ht.1]

private theorem fixed_hasFDerivAt {g : ℝ × H → G} {D : ℝ × H → H →L[ℝ] G}
    (hU : IsOpen U) (hg : ContinuousOn g (Icc 0 1 ×ˢ U)) (hD : ContinuousOn D (Icc 0 1 ×ˢ U))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, HasFDerivAt (fun y => g (t, y)) (D (t, x)) x)
    {x : H} (hx : x ∈ U) : HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (t, y))
      (∫ t in (0 : ℝ)..1, D (t, x)) x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (slice_continuous hD hx)).isBounded.exists_norm_le
  let I := Icc (0 : ℝ) 1
  let F : U × I → H →L[ℝ] G := fun p => D (p.2.val, p.1.val)
  have hF : Continuous F := hD.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
    (fun p => ⟨p.2.prop, p.1.prop⟩)
  let xU : U := ⟨x, hx⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : ∀ᶠ y : U in 𝓝 xU, ∀ t : I, ‖F (y, t)‖ < M + 1 := by
    have hb := (isCompact_univ : IsCompact (univ : Set I)).eventually_forall_of_forall_eventually
      (x₀ := xU) (P := fun y t => ‖F (y, t)‖ < M + 1) (fun t _ =>
        hF.norm.continuousAt.eventually_lt continuousAt_const
          ((hM _ (mem_image_of_mem _ t.prop)).trans_lt (by linarith)))
    exact hb.mono (fun _ h t => h t (mem_univ t))
  obtain ⟨s, hs, hsu, hsb⟩ : ∃ s ∈ 𝓝 x, s ⊆ U ∧
      ∀ y ∈ s, ∀ t ∈ I, ‖D (t, y)‖ ≤ M + 1 := by
    rw [show 𝓝 xU = Filter.comap Subtype.val (𝓝 x) from nhds_subtype_eq_comap] at he
    obtain ⟨s, hs, h⟩ := Filter.mem_comap.1 he
    exact ⟨s ∩ U, Filter.inter_mem hs (hU.mem_nhds hx), inter_subset_right,
      fun y hy t ht => (h (show (⟨y, hy.2⟩ : U) ∈ Subtype.val ⁻¹' s from hy.1) ⟨t, ht⟩).le⟩
  have sub : Ι (0 : ℝ) 1 ⊆ I := uIoc_subset_uIcc.trans (by rw [uIcc_of_le zero_le_one])
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (bound := fun _ => M + 1) hs
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact ((slice_continuous hg hy).mono sub).aestronglyMeasurable measurableSet_uIoc
  · exact (slice_continuous hg hx).intervalIntegrable_of_Icc zero_le_one
  · exact ((slice_continuous hD hx).mono sub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with t ht y hy using hsb y hy t (sub ht)
  · exact intervalIntegrable_const
  · filter_upwards with t ht y hy using hd t (sub ht) y (hsu hy)

private theorem fixed_contDiffOn_nat {g : ℝ × H → G} (hU : IsOpen U) (k : ℕ)
    (hg : ContDiffOn ℝ k g (Icc 0 1 ×ˢ U)) :
    ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) U := by
  induction k generalizing G with
  | zero => exact contDiffOn_zero.2 (fixed_continuous hg.continuousOn)
  | succ k ih =>
    simp only [Nat.cast_succ] at hg ⊢
    have hS := (uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)).prod hU.uniqueDiffOn
    let L := ContinuousLinearMap.inr ℝ ℝ H
    let D : ℝ × H → H →L[ℝ] G := fun p => (fderivWithin ℝ g (Icc 0 1 ×ˢ U) p).comp L
    have hD : ContDiffOn ℝ k D (Icc 0 1 ×ˢ U) :=
      ((ContinuousLinearMap.compL ℝ H (ℝ × H) G).flip L).contDiff.comp_contDiffOn
        ((contDiffOn_succ_iff_fderivWithin hS).1 hg).2.2
    have hder {x : H} (hx : x ∈ U) := fixed_hasFDerivAt hU hg.continuousOn hD.continuousOn
      (fun t ht y hy => by
        have hl : HasFDerivAt (fun z : H => (t, z)) L y :=
          (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
        have hg' := (hg.differentiableOn (by positivity) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
        exact (hg'.comp y hl.hasFDerivWithinAt (fun z hz => ⟨ht, hz⟩)).hasFDerivAt (hU.mem_nhds hy)) hx
    rw [contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx => (hder hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (G := H →L[ℝ] G) hD).congr
      (fun x hx => (hder hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx))

end Fixed

/-- Integration on the unit interval preserves finite or infinite smoothness in the parameter. -/
theorem contDiffOn_integral_unit {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set H} {g : ℝ × H → G} {n : ℕ∞} (hU : IsOpen U)
    (hg : ContDiffOn ℝ n g (Icc 0 1 ×ˢ U)) :
    ContDiffOn ℝ n (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) U := by
  let e : ULift.{u} G ≃L[ℝ] G := (LinearIsometryEquiv.ulift ℝ G).toContinuousLinearEquiv
  have hg' := e.symm.contDiff.comp_contDiffOn hg
  apply contDiffOn_iff_forall_nat_le.2
  intro k hk
  have h := fixed_contDiffOn_nat hU k (hg'.of_le (by exact_mod_cast hk))
  apply (e.contDiff.comp_contDiffOn h).congr
  intro x _
  change (∫ t in (0 : ℝ)..1, g (t, x)) = e (∫ t in (0 : ℝ)..1, e.symm (g (t, x)))
  simp only [intervalIntegral, map_sub, ← e.integral_comp_comm, ContinuousLinearEquiv.apply_symm_apply]

/-- A parametric Lebesgue interval integral with Cⁿ endpoints is Cⁿ if the integrand is Cⁿ
on the region swept out by the intervals. The endpoints need not be ordered or distinct. -/
lemma contDiffOn_movingEndpointIntegral
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ → E} {u : Set H} {a b : H → ℝ} {n : ℕ∞}
    (hf : ContDiffOn ℝ n f.uncurry {p | p.1 ∈ u ∧ p.2 ∈ [[a p.1, b p.1]]})
    (hu : IsOpen u) (ha : ContDiffOn ℝ n a u) (hb : ContDiffOn ℝ n b u) :
    ContDiffOn ℝ n (fun x ↦ ∫ t in a x..b x, f x t) u := by
  let g (x : H) (t : ℝ) := f x (t * (b x - a x) + a x)
  have hfst : MapsTo Prod.fst (u ×ˢ [[(0 : ℝ), 1]]) u := fun _ hx ↦ hx.1
  have ha' := ha.comp contDiff_fst.contDiffOn hfst
  have hb' := hb.comp contDiff_fst.contDiffOn hfst
  have hg : ContDiffOn ℝ n g.uncurry (u ×ˢ [[(0 : ℝ), 1]]) := by
    apply hf.comp (contDiff_fst.contDiffOn.prodMk ((contDiff_snd.contDiffOn.mul
      (hb'.sub ha')).add ha'))
    intro p hp
    refine ⟨hp.1, ?_⟩
    change p.2 * (b p.1 - a p.1) + a p.1 ∈ [[a p.1, b p.1]]
    rw [← AffineMap.lineMap_apply_ring']
    exact (convex_uIcc (𝕜 := ℝ) _ _).lineMap_mem left_mem_uIcc right_mem_uIcc
      (uIcc_of_le (zero_le_one' ℝ) ▸ hp.2)
  have hg' : ContDiffOn ℝ n (fun p : ℝ × H => g p.2 p.1) (Icc 0 1 ×ˢ u) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp => ⟨hp.2, uIcc_of_le (zero_le_one' ℝ) ▸ hp.1⟩)
  have h := (hb.sub ha).smul (contDiffOn_integral_unit hu hg')
  convert h using 1
  ext x : 1
  change (∫ t in a x..b x, f x t) = (b x - a x) • ∫ t in 0..1, g x t
  simpa only [g, mul_zero, zero_add, mul_one, sub_add_cancel, mul_comm] using
    (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (f x) (b x - a x) (a x)).symm

/-- A parametric Lebesgue interval integral of a Cⁿ function with Cⁿ endpoints is Cⁿ. -/
lemma contDiff_movingEndpointIntegral
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H × ℝ → E} {a b : H → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ n f) (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun x ↦ ∫ t in a x..b x, f (x, t)) := by
  apply contDiffOn_univ.1
  exact contDiffOn_movingEndpointIntegral
    (f := fun x t ↦ f (x, t)) hf.contDiffOn isOpen_univ ha.contDiffOn hb.contDiffOn

end SingularPerturbation.Analysis
