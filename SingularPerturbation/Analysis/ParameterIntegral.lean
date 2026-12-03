/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge

/-! Finite interval integrals with a parameter and relative derivatives at the endpoints. -/

open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval

namespace SingularPerturbation.Parametric

universe u
variable {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable def upperIntegral (g : ℝ × E → G) (p : ℝ × E) : G :=
  ∫ z in (0 : ℝ)..p.1, g (z, p.2)

omit [CompleteSpace G] [NormedSpace ℝ E] [NormedSpace ℝ G] in
private theorem slice_continuous {s : Set ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (s ×ˢ U)) {p : E} (hp : p ∈ U) :
    ContinuousOn (fun z => g (z, p)) s :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz, hp⟩)

omit [NormedSpace ℝ E] [CompleteSpace G] in
private theorem fixed_continuous {a b : ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (uIcc a b ×ˢ U)) :
    ContinuousOn (fun p => ∫ z in a..b, g (z, p)) U := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  let C := uIcc a b
  let j : U × C → ℝ × E := fun q => (q.2.val, q.1.val)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst)
  have hgj : Continuous (g ∘ j) := hg.comp_continuous hj (fun q => ⟨q.2.prop, q.1.prop⟩)
  let : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_uIcc
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := ε / (|b - a| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hu : ∀ᶠ q : U in 𝓝 p, ∀ z : C, dist (g (z.val, q.val)) (g (z.val, p.val)) < δ := by
    have H := (isCompact_univ : IsCompact (univ : Set C)).eventually_forall_of_forall_eventually
      (x₀ := p) (P := fun q z => dist (g (z.val, q.val)) (g (z.val, p.val)) < δ)
    simpa only [mem_univ, true_implies] using H (fun z _ => by
      have hc : Continuous (fun q : U × C => dist (g (q.2.val, q.1.val)) (g (q.2.val, p.val))) :=
        hgj.dist (hgj.comp (continuous_const.prodMk continuous_snd))
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ))
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨η, hη, fun q hq => ?_⟩
  have hq := hηball (Metric.mem_ball.2 hq)
  change dist (∫ z in a..b, g (z, q.val)) (∫ z in a..b, g (z, p.val)) < ε
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (slice_continuous hg q.prop).intervalIntegrable (slice_continuous hg p.prop).intervalIntegrable]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun z hz => ?_) ?_
  · exact le_of_lt (by simpa only [dist_eq_norm] using hq ⟨z, uIoc_subset_uIcc hz⟩)
  · dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < |b - a| + 1)]
    nlinarith

omit [CompleteSpace G] in
private theorem fixed_hasFDerivAt [FiniteDimensional ℝ E] {a b : ℝ} {U : Set E}
    {g : ℝ × E → G} {D : ℝ × E → E →L[ℝ] G} (hU : IsOpen U)
    (hg : ContinuousOn g (uIcc a b ×ˢ U)) (hD : ContinuousOn D (uIcc a b ×ˢ U))
    (hd : ∀ z ∈ uIcc a b, ∀ p ∈ U, HasFDerivAt (fun q => g (z, q)) (D (z, p)) p)
    {p : E} (hp : p ∈ U) : HasFDerivAt (fun q => ∫ z in a..b, g (z, q))
      (∫ z in a..b, D (z, p)) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hp)
  have hs : Metric.closedBall p (ε / 2) ⊆ U := fun q hq => hball (by
    rw [Metric.mem_closedBall] at hq
    exact Metric.mem_ball.2 (by linarith))
  have hK : IsCompact (uIcc a b ×ˢ Metric.closedBall p (ε / 2)) :=
    isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hD.mono (prod_mono_right hs))).isBounded.exists_norm_le
  have hm {q : E} (hq : q ∈ U) : AEStronglyMeasurable (fun z => g (z, q))
      (volume.restrict (uIoc a b)) :=
    ((slice_continuous hg hq).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (a := a) (b := b) (F := fun q z => g (z,q)) (F' := fun q z => D (z,q))
    (s := Metric.closedBall p (ε / 2)) (bound := fun _ => M)
  · exact Metric.closedBall_mem_nhds _ (by positivity)
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact hm hq
  · exact (slice_continuous hg hp).intervalIntegrable
  · exact ((slice_continuous hD hp).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with z hz q hq
    exact hM _ ⟨(z,q), ⟨uIoc_subset_uIcc hz,hq⟩, rfl⟩
  · exact intervalIntegrable_const
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with z hz q hq
    exact hd z (uIoc_subset_uIcc hz) q (hs hq)

noncomputable def paramDeriv (R : ℝ) (U : Set E) (g : ℝ × E → G) (p : ℝ × E) : E →L[ℝ] G :=
  (fderivWithin ℝ g (Icc 0 R ×ˢ U) p).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [CompleteSpace G] in
private theorem slice_hasFDerivAt {R : ℝ} {U : Set E} {g : ℝ × E → G} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g (Icc 0 R ×ˢ U)) {z : ℝ} (hz : z ∈ Icc 0 R) {p : E} (hp : p ∈ U) :
    HasFDerivAt (fun q => g (z, q)) (paramDeriv R U g (z, p)) p := by
  have hlin : HasFDerivAt (fun q : E => (z, q)) (ContinuousLinearMap.inr ℝ ℝ E) p :=
    (hasFDerivAt_const z p).prodMk (hasFDerivAt_id p)
  exact (((hg (z, p) ⟨hz,hp⟩).hasFDerivWithinAt).comp p hlin.hasFDerivWithinAt
    (fun _ hq => ⟨hz,hq⟩)).hasFDerivAt (hU.mem_nhds hp)

omit [CompleteSpace G] in
private theorem paramDeriv_contDiffOn {R : ℝ} {U : Set E} {r : ℕ} {g : ℝ × E → G}
    (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (paramDeriv R U g) (Icc 0 R ×ˢ U) := by
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) G).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn
    ((contDiffOn_succ_iff_fderivWithin ((uniqueDiffOn_Icc hR).prod hU.uniqueDiffOn)).1 hg).2.2

omit [CompleteSpace G] in
/-- First Fréchet parameter derivative, with any fixed endpoint in the closed interval. -/
theorem hasFDerivAt_fixedIntegral [FiniteDimensional ℝ E] {R y : ℝ} {U : Set E}
    {g : ℝ × E → G} (hR : 0 < R) (hy : y ∈ Icc 0 R) (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hg : ContDiffOn ℝ 1 g (Icc 0 R ×ˢ U)) :
    HasFDerivAt (fun q => upperIntegral g (y, q)) (upperIntegral (paramDeriv R U g) (y, p)) p := by
  have hi : uIcc 0 y ⊆ Icc 0 R := by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
  exact fixed_hasFDerivAt hU (hg.continuousOn.mono (prod_mono_left hi))
    ((paramDeriv_contDiffOn (r := 0) hR hU hg).continuousOn.mono (prod_mono_left hi))
    (fun z hz q hq => slice_hasFDerivAt hU (hg.differentiableOn (by norm_num)) (hi hz) hq) hp

omit [NormedSpace ℝ E] [CompleteSpace G] in
theorem continuousOn_upperIntegral {R : ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) :
    ContinuousOn (upperIntegral g) (Icc 0 R ×ˢ U) := by
  have hM : MapsTo (fun q : ℝ × (ℝ × E) => (q.2.1 * q.1, q.2.2))
      (uIcc (0 : ℝ) 1 ×ˢ (Icc 0 R ×ˢ U)) (Icc 0 R ×ˢ U) := by
    rw [uIcc_of_le zero_le_one]
    rintro ⟨z, y, p⟩ ⟨hz, hy, hp⟩
    exact ⟨⟨mul_nonneg hy.1 hz.1, (mul_le_of_le_one_right hy.1 hz.2).trans hy.2⟩, hp⟩
  have hc : Continuous (fun q : ℝ × (ℝ × E) => (q.2.1 * q.1, q.2.2)) :=
    ((continuous_fst.comp continuous_snd).mul continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)
  refine (continuous_fst.continuousOn.smul (fixed_continuous (hg.comp hc.continuousOn hM))).congr ?_
  intro p hp
  simpa [upperIntegral, mul_comm] using
    (intervalIntegral.smul_integral_comp_mul_right (fun z => g (z,p.2)) (a := 0) (b := 1) p.1).symm

omit [NormedSpace ℝ E] in
/-- The spatial derivative uses the full closed relative interval, including both endpoints. -/
theorem hasDerivWithinAt_upperIntegral {R : ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) {p : E} (hp : p ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) :
    HasDerivWithinAt (fun x => upperIntegral g (x,p)) (g (y,p)) (Icc 0 R) y := by
  have hc := slice_continuous hg hp
  let : Fact (y ∈ Icc 0 R) := ⟨hy⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 R) (t := Icc 0 R)
    (a := 0) (b := y) (f := fun z => g (z,p))
  · apply ContinuousOn.intervalIntegrable (hc.mono ?_)
    rw [uIcc_of_le hy.1]
    exact Icc_subset_Icc_right hy.2
  · exact ⟨Icc 0 R, self_mem_nhdsWithin, hc.aestronglyMeasurable measurableSet_Icc⟩
  · exact hc y hy

/-- Joint relative first derivative: the parameter component integrates only the parameter jet. -/
theorem hasFDerivWithinAt_upperIntegral [FiniteDimensional ℝ E] {R : ℝ} {U : Set E}
    {g : ℝ × E → G} (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g (Icc 0 R ×ˢ U))
    {p : ℝ × E} (hp : p ∈ Icc 0 R ×ˢ U) :
    HasFDerivWithinAt (upperIntegral g)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g p)).comp (ContinuousLinearMap.fst ℝ ℝ E) +
        (upperIntegral (paramDeriv R U g) p).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (Icc 0 R ×ˢ U) p := by
  let S := Icc 0 R ×ˢ U
  let f : ℝ × E → G := fun q => (q.1 - p.1) • g p + upperIntegral g (p.1, q.2)
  have h1 : HasFDerivAt (fun q : ℝ × E => (q.1 - p.1) • g p)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g p)).comp (ContinuousLinearMap.fst ℝ ℝ E)) p := by
    have he : (((1 : ℝ →L[ℝ] ℝ).smulRight (g p)).comp (ContinuousLinearMap.fst ℝ ℝ E)) =
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (g p) := ContinuousLinearMap.ext (fun _ => rfl)
    rw [he]
    exact ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.sub_const p.1).smul_const (g p)
  have h2 := (hasFDerivAt_fixedIntegral hR hp.1 hU hp.2 hg).comp p
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have hf := (h1.add h2).hasFDerivWithinAt (s := S)
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  have he : (fun q => upperIntegral g q - f q) =o[𝓝[S] p] (fun q => q - p) := by
    apply IsLittleO.of_bound
    intro ε hε
    have hc : ∀ᶠ q in 𝓝[S] p, ‖g q - g p‖ < ε :=
      ((hg.continuousOn p hp).sub (continuousWithinAt_const (b := g p))).norm.eventually_lt
        continuousWithinAt_const (by simpa using hε)
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.1 hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ),
      self_mem_nhdsWithin (s := S)] with q hq hqS
    have hseg : uIcc p.1 q.1 ⊆ Icc 0 R := uIcc_subset_Icc hp.1 hqS.1
    have hseg₁ : uIcc 0 p.1 ⊆ Icc 0 R := by
      rw [uIcc_of_le hp.1.1]
      exact Icc_subset_Icc_right hp.1.2
    have hslice := slice_continuous hg.continuousOn hqS.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hslice.mono hseg₁).intervalIntegrable (hslice.mono hseg).intervalIntegrable
    have hrew : upperIntegral g q - f q = ∫ z in p.1..q.1, g (z,q.2) - g p := by
      rw [intervalIntegral.integral_sub (hslice.mono hseg).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const]
      dsimp [upperIntegral, f]
      rw [← hsplit]
      abel
    rw [hrew]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) (fun z hz => ?_)).trans ?_
    · have hdist : dist (z,q.2) p ≤ dist q p := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_le_max (by
          rw [dist_comm z p.1, dist_comm q.1 p.1]
          exact Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc hz)) le_rfl
      exact le_of_lt (hnear ⟨Metric.mem_ball.2 (lt_of_le_of_lt hdist hq), ⟨hseg (uIoc_subset_uIcc hz), hqS.2⟩⟩)
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have H := he.add hf
  apply H.congr_left
  intro q
  change _ - _ + (f q - f p - _) = _
  have hfp : f p = upperIntegral g p := by simp [f]
  rw [hfp]
  abel

/-- Joint regularity at every finite order, on the full product strip. -/
theorem contDiffOn_upperIntegral [FiniteDimensional ℝ E] (r : ℕ) {R : ℝ} {U : Set E}
    {g : ℝ × E → G} (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (upperIntegral g) (Icc 0 R ×ˢ U) := by
  induction r generalizing G with
  | zero => exact contDiffOn_zero.2 (continuousOn_upperIntegral hg.continuousOn)
  | succ r ih =>
    simp only [Nat.cast_succ] at hg ⊢
    have hS := (uniqueDiffOn_Icc hR).prod hU.uniqueDiffOn
    rw [contDiffOn_succ_iff_fderivWithin hS]
    have hd := fun p hp => hasFDerivWithinAt_upperIntegral hR hU (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))) (p := p) hp
    refine ⟨fun p hp => (hd p hp).differentiableWithinAt, fun h => ?_, ?_⟩
    · norm_num at h
    · have hparam := ih (paramDeriv_contDiffOn hR hU hg)
      have ha : ContDiffOn ℝ r (fun p => (((1 : ℝ →L[ℝ] ℝ).smulRight (g p)).comp
          (ContinuousLinearMap.fst ℝ ℝ E))) (Icc 0 R ×ˢ U) := by
        exact ((ContinuousLinearMap.compL ℝ (ℝ × E) ℝ G).flip (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn
          (((ContinuousLinearMap.smulRightL ℝ ℝ G) (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
            (hg.of_le (by exact_mod_cast Nat.le_succ r)))
      have hb := ((ContinuousLinearMap.compL ℝ (ℝ × E) E G).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.comp_contDiffOn hparam
      exact (ha.add hb).congr (fun p hp => (hd p hp).fderivWithin (hS p hp))

/-- Fixed upper integral as a smooth function of the parameter. -/
theorem contDiffOn_fixedIntegral [FiniteDimensional ℝ E] (r : ℕ) {R y : ℝ} {U : Set E}
    {g : ℝ × E → G} (hR : 0 < R) (hy : y ∈ Icc 0 R) (hU : IsOpen U)
    (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (fun p => upperIntegral g (y,p)) U :=
  (contDiffOn_upperIntegral r hR hU hg).comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun _ hp => ⟨hy,hp⟩)

open scoped Pointwise in
omit [CompleteSpace G] in
private theorem iteratedFDerivWithin_slice {k : ℕ} {R z : ℝ} {U : Set E} {g : ℝ × E → G}
    (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ k g (Icc 0 R ×ˢ U))
    (hz : z ∈ Icc 0 R) {p : E} (hp : p ∈ U) :
    iteratedFDerivWithin ℝ k (fun q => g (z,q)) U p =
      (iteratedFDerivWithin ℝ k g (Icc 0 R ×ˢ U) (z,p)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let S := Icc 0 R ×ˢ U
  let v : ℝ × E := (z,0)
  let S' := (fun x : ℝ × E => v + x) ⁻¹' S
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hS' : v +ᵥ S' = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have he : v + (x - v) = x := by abel
      exact ⟨x - v, by change v + (x-v) ∈ S; rwa [he], he⟩
  have huv : L ⁻¹' S' = U := by ext q; change (z + 0, 0 + q) ∈ S ↔ q ∈ U; simp [S, hz]
  have he : S' = Icc (-z) (R-z) ×ˢ U := by
    ext x; change ((z + x.1 ∈ Icc 0 R) ∧ (0 + x.2 ∈ U)) ↔ x.1 ∈ Icc (-z) (R-z) ∧ x.2 ∈ U
    simp only [zero_add, mem_Icc]
    constructor <;> rintro ⟨⟨hl, hr⟩, hu⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hu⟩
  have hd : UniqueDiffOn ℝ S' := he ▸ (uniqueDiffOn_Icc (by linarith : -z < R-z)).prod hU.uniqueDiffOn
  have hc : ContDiffOn ℝ k (fun x => g (v + x)) S' :=
    hg.comp ((contDiff_const.add contDiff_id).contDiffOn) (mapsTo_preimage _ _)
  have h := L.iteratedFDerivWithin_comp_right hc hd (huv ▸ hU.uniqueDiffOn)
    (show L p ∈ S' from by change (z + 0, 0 + p) ∈ S; simpa [S] using And.intro hz hp)
    (i := k) le_rfl
  rw [huv, iteratedFDerivWithin_comp_add_left, hS'] at h
  simpa only [Function.comp_def, L, v, Prod.mk_add_mk, ContinuousLinearMap.inr_apply, add_zero, zero_add] using h

/-- Every available iterated parameter derivative commutes with the fixed-end integral. -/
theorem iteratedFDerivWithin_fixedIntegral [FiniteDimensional ℝ E] (k : ℕ) {R y : ℝ} {U : Set E}
    {g : ℝ × E → G} (hR : 0 < R) (hy : y ∈ Icc 0 R) (hU : IsOpen U)
    (hg : ContDiffOn ℝ k g (Icc 0 R ×ˢ U)) {p : E} (hp : p ∈ U) :
    iteratedFDerivWithin ℝ k (fun q => upperIntegral g (y,q)) U p =
      ∫ z in 0..y, iteratedFDerivWithin ℝ k (fun q => g (z,q)) U p := by
  have hseg : uIcc 0 y ⊆ Icc 0 R := by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
  induction k generalizing G with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    let L := (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change L (upperIntegral g (y,p)) = ∫ z in 0..y, iteratedFDerivWithin ℝ 0 (fun q => g (z,q)) U p
    simp_rw [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
    exact (L.intervalIntegral_comp_comm ((slice_continuous hg.continuousOn hp).mono hseg).intervalIntegrable).symm
  | succ k ih =>
    have h1 : ContDiffOn ℝ 1 g (Icc 0 R ×ˢ U) := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hD : ContDiffOn ℝ k (paramDeriv R U g) (Icc 0 R ×ˢ U) :=
      paramDeriv_contDiffOn hR hU (by simpa only [Nat.cast_succ] using hg)
    have he : EqOn (fderivWithin ℝ (fun q => upperIntegral g (y,q)) U)
        (fun q => upperIntegral (paramDeriv R U g) (y,q)) U := fun q hq =>
      (hasFDerivAt_fixedIntegral hR hy hU hq h1).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn q hq)
    have he' {z : ℝ} (hz : z ∈ Icc 0 R) : EqOn (fderivWithin ℝ (fun q => g (z,q)) U)
        (fun q => paramDeriv R U g (z,q)) U := fun q hq =>
      (slice_hasFDerivAt hU (h1.differentiableOn (by norm_num)) hz hq).hasFDerivWithinAt.fderivWithin
        (hU.uniqueDiffOn q hq)
    let L := (continuousMultilinearCurryRightEquiv' ℝ k E G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hi : IntervalIntegrable (fun z => iteratedFDerivWithin ℝ k
        (fun q => paramDeriv R U g (z,q)) U p) volume 0 y := by
      let Q := ContinuousMultilinearMap.compContinuousLinearMapL (F := E →L[ℝ] G)
        (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E)
      have hc : ContinuousOn (fun z => Q (iteratedFDerivWithin ℝ k (paramDeriv R U g) (Icc 0 R ×ˢ U) (z,p)))
          (Icc 0 R) := Q.continuous.comp_continuousOn (slice_continuous
          (hD.continuousOn_iteratedFDerivWithin le_rfl ((uniqueDiffOn_Icc hR).prod hU.uniqueDiffOn)) hp)
      refine (hc.mono hseg).intervalIntegrable.congr ?_
      intro z hz
      exact (iteratedFDerivWithin_slice hR hU hD (hseg (uIoc_subset_uIcc hz)) hp).symm
    rw [iteratedFDerivWithin_succ_eq_comp_right hU.uniqueDiffOn hp, Function.comp_apply,
      iteratedFDerivWithin_congr he hp, ih hD]
    change L (∫ z in 0..y, _) = _
    rw [← L.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [iteratedFDerivWithin_succ_eq_comp_right hU.uniqueDiffOn hp, Function.comp_apply,
      iteratedFDerivWithin_congr (he' (hseg hz)) hp]
    rfl

theorem contDiffOn_integral_unit [FiniteDimensional ℝ E] (r : ℕ) {U : Set E}
    {g : ℝ × E → G} (hU : IsOpen U) (hg : ContDiffOn ℝ r g (Icc 0 1 ×ˢ U)) :
    ContDiffOn ℝ r (fun p => ∫ z in (0 : ℝ)..1, g (z,p)) U :=
  contDiffOn_fixedIntegral r zero_lt_one (right_mem_Icc.2 zero_le_one) hU hg

/-- A periodic integrand has a periodic primitive for each fixed upper endpoint. -/
theorem periodic_upperIntegral {g : ℝ × ℝ → ℝ} {T : ℝ}
    (hg : ∀ z, Function.Periodic (fun t => g (z,t)) T) (y : ℝ) :
    Function.Periodic (fun t => upperIntegral g (y,t)) T := by
  intro t
  unfold upperIntegral
  exact intervalIntegral.integral_congr (fun z _ => hg z t)

end SingularPerturbation.Parametric
