/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.TailIntegral
import SingularPerturbation.Analysis.LinearODE
import SingularPerturbation.Analysis.HalfLineUniqueness

/-! Spatially continuous parameter jets for the scalar half-line response. -/

open Set Filter MeasureTheory SingularPerturbation.Parametric
open scoped Topology Interval

namespace SingularPerturbation.HalfLine

section Calculus
variable {E F G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : ℕ} {S : Set ℝ} {U : Set E}

private theorem ParamSmooth.add {f g : ℝ × E → F} (hU : IsOpen U)
    (hf : ParamSmooth r S U f) (hg : ParamSmooth r S U g) :
    ParamSmooth r S U (fun p => f p + g p) := by
  refine ⟨fun z hz => (hf.1 z hz).add (hg.1 z hz), fun k hk =>
    ((hf.2 k hk).add (hg.2 k hk)).congr ?_⟩
  intro p hp
  exact fun_iteratedFDerivWithin_add_apply
    ((hf.1 p.1 hp.1).contDiffWithinAt hp.2 |>.of_le (by exact_mod_cast hk))
    ((hg.1 p.1 hp.1).contDiffWithinAt hp.2 |>.of_le (by exact_mod_cast hk)) hU.uniqueDiffOn hp.2

private theorem ParamSmooth.prodMk {f : ℝ × E → F} {g : ℝ × E → G} (hU : IsOpen U)
    (hf : ParamSmooth r S U f) (hg : ParamSmooth r S U g) :
    ParamSmooth r S U (fun p => (f p,g p)) := by
  refine ⟨fun z hz => (hf.1 z hz).prodMk (hg.1 z hz), fun k hk => ?_⟩
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G
  refine (L.continuous.comp_continuousOn ((hf.2 k hk).prodMk (hg.2 k hk))).congr ?_
  intro p hp
  exact iteratedFDerivWithin_prodMk
    ((hf.1 p.1 hp.1).contDiffWithinAt hp.2 |>.of_le (by exact_mod_cast hk))
    ((hg.1 p.1 hp.1).contDiffWithinAt hp.2 |>.of_le (by exact_mod_cast hk)) hU.uniqueDiffOn hp.2 le_rfl

private theorem ParamSmooth.comp {f : ℝ × E → F} {a : F → G} (hU : IsOpen U)
    (ha : ContDiff ℝ r a) (hf : ParamSmooth r S U f) : ParamSmooth r S U (a ∘ f) := by
  refine ⟨fun z hz => ha.comp_contDiffOn (hf.1 z hz), fun k hk => ?_⟩
  let Q := fun p => (ftaylorSeriesWithin ℝ a univ (f p)).taylorComp (fun j => pjet j U f p) k
  have hQ : ContinuousOn Q (S ×ˢ U) := by
    unfold Q FormalMultilinearSeries.taylorComp
    apply continuousOn_finsetSum
    intro c _
    let L := c.compAlongOrderedFinpartitionL ℝ E F G
    have H₁ : ContinuousOn (fun p => L (ftaylorSeriesWithin ℝ a univ (f p) c.length)) (S ×ˢ U) :=
      L.continuous.comp_continuousOn (((ha.contDiffOn (s := univ)).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast c.length_le.trans hk) uniqueDiffOn_univ).comp hf.continuousOn (mapsTo_univ _ _))
    have H₂ : ContinuousOn (fun p i => pjet (c.partSize i) U f p) (S ×ˢ U) :=
      continuousOn_pi.2 (fun i => hf.2 _ ((c.partSize_le i).trans hk))
    exact H₁.eval H₂
  refine hQ.congr ?_
  intro p hp
  exact iteratedFDerivWithin_comp ha.contDiffAt.contDiffWithinAt ((hf.1 p.1 hp.1).contDiffWithinAt hp.2)
    uniqueDiffOn_univ hU.uniqueDiffOn hp.2 (mapsTo_univ _ _) (by exact_mod_cast hk)

private theorem ParamSmooth.smul {f : ℝ × E → ℝ} {g : ℝ × E → G} (hU : IsOpen U)
    (hf : ParamSmooth r S U f) (hg : ParamSmooth r S U g) :
    ParamSmooth r S U (fun p => f p • g p) :=
  (hf.prodMk hU hg).comp hU (by fun_prop : ContDiff ℝ r (fun q : ℝ × G => q.1 • q.2))

private theorem ParamSmooth.mul {f g : ℝ × E → ℝ} (hU : IsOpen U)
    (hf : ParamSmooth r S U f) (hg : ParamSmooth r S U g) :
    ParamSmooth r S U (fun p => f p * g p) := hf.smul hU hg

private theorem ParamSmooth.liftParam {d : E → G} (hU : IsOpen U) (hd : ContDiffOn ℝ r d U) :
    ParamSmooth r S U (fun p => d p.2) :=
  ⟨fun _ _ => hd, fun k hk => (hd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk)
    hU.uniqueDiffOn).comp continuous_snd.continuousOn (fun _ hp => hp.2)⟩

/-- Finite-segment parameter differentiation with only continuous spatial slices of the jets. -/
theorem paramSmooth_upperIntegral [FiniteDimensional ℝ E] [CompleteSpace G]
    {g : ℝ × E → G} (hU : IsOpen U) (hg : ParamSmooth r (Ici 0) U g) :
    ParamSmooth r (Ici 0) U (upperIntegral g) ∧
      ∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U, pjet k U (upperIntegral g) (x,w) =
        upperIntegral (pjet k U g) (x,w) := by
  have hint (x : ℝ) (hx : 0 ≤ x) := integral_paramJets r (μ := volume.restrict (Ioc 0 x))
    hU ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun z hz => hz.1.le :
      ∀ z ∈ Ioc 0 x, z ∈ Ici (0 : ℝ))) hg.1
    (fun k hk w hw => (((hg.2 k hk).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz.1.le,hw⟩)) : ContinuousOn (fun z => pjet k U g (z,w)) (Ioc 0 x)).aestronglyMeasurable
      measurableSet_Ioc) (fun k hk w hw => by
        obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hw)
        have hsub : Metric.closedBall w (ε/2) ⊆ U := fun v hv => hball (by
          rw [Metric.mem_closedBall] at hv
          exact Metric.mem_ball.2 (by linarith))
        have hK : IsCompact (Icc 0 x ×ˢ Metric.closedBall w (ε/2)) :=
          isCompact_Icc.prod (isCompact_closedBall _ _)
        obtain ⟨M,hM⟩ := (hK.image_of_continuousOn ((hg.2 k hk).mono
          (prod_mono Icc_subset_Ici_self hsub))).isBounded.exists_norm_le
        refine ⟨_, Metric.closedBall_mem_nhds _ (half_pos hε), fun _ => M, ?_, ?_⟩
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp intervalIntegrable_const
        · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz v hv
          exact hM _ ⟨(z,v),⟨⟨hz.1.le,hz.2⟩,hv⟩,rfl⟩)
  have he k (hk : k ≤ r) x (hx : 0 ≤ x) w (hw : w ∈ U) :
      pjet k U (upperIntegral g) (x,w) = upperIntegral (pjet k U g) (x,w) := by
    simpa only [pjet, upperIntegral, intervalIntegral.integral_of_le hx] using (hint x hx).2 k hk w hw
  refine ⟨⟨fun x hx => ?_, fun k hk => (continuousOn_primitive (hg.2 k hk)).congr
    (fun p hp => he k hk p.1 hp.1 p.2 hp.2)⟩, he⟩
  simpa only [upperIntegral, intervalIntegral.integral_of_le hx] using (hint x hx).1

end Calculus

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def outwardResponse (b H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  factorSolution b (outwardFlux H) d

noncomputable def outwardSlope (b H : ℝ × E → ℝ) (d : E → ℝ) (p : ℝ × E) : ℝ :=
  b p * outwardResponse b H d p + outwardFlux H p

noncomputable def outwardSecond (b bx H : ℝ × E → ℝ) (d : E → ℝ) (p : ℝ × E) : ℝ :=
  bx p * outwardResponse b H d p + b p * outwardSlope b H d p + H p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem outwardResponse_zero (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) :
    outwardResponse b H d (0,w) = d w := factorSolution_zero ..

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem outwardSlope_zero (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) :
    outwardSlope b H d (0,w) = b (0,w) * d w - ∫ z in Ici (0 : ℝ), H (z,w) := by
  simp [outwardSlope, outwardFlux, sub_eq_add_neg]

omit [NormedSpace ℝ E] in
private theorem real_slice {U : Set E} {f : ℝ × E → ℝ} (hf : ContinuousOn f (Ici 0 ×ˢ U))
    {w : E} (hw : w ∈ U) : ContinuousOn (fun x => f (x,w)) (Ici 0) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hw⟩)

omit [NormedSpace ℝ E] in
private theorem factor_hasDeriv {U : Set E} {b : ℝ × E → ℝ} {g : ℝ × E → ℝ} {d : E → ℝ}
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) (hg : ContinuousOn g (Ici 0 ×ˢ U))
    {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) :
    HasDerivWithinAt (fun y => factorSolution b g d (y,w))
      (b (x,w) * factorSolution b g d (x,w) + g (x,w)) (Ici 0) x := by
  let R : ℝ := x+1
  have hR : x < R := by dsimp [R]; linarith
  refine HasDerivWithinAt.congr_set (t := Ici 0) (s := Icc 0 R) ?_ ?_
  · filter_upwards [gt_mem_nhds hR] with y hy
    exact propext ⟨fun h => h.1,fun h => ⟨h,hy.le⟩⟩
  · exact hasDerivWithinAt_factorSolution (hb.mono (prod_mono_left Icc_subset_Ici_self))
      (hg.mono (prod_mono_left Icc_subset_Ici_self)) hw ⟨hx,hR.le⟩

omit [NormedSpace ℝ E] in
theorem outwardResponse_hasDeriv {U : Set E} {b H : ℝ × E → ℝ} {d : E → ℝ}
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) (hg : ContinuousOn (outwardFlux H) (Ici 0 ×ˢ U))
    {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) :
    HasDerivWithinAt (fun y => outwardResponse b H d (y,w)) (outwardSlope b H d (x,w))
      (Ici 0) x := factor_hasDeriv hb hg hx hw

omit [NormedSpace ℝ E] in
theorem outwardSlope_hasDeriv {U : Set E} {b bx H : ℝ × E → ℝ} {d : E → ℝ}
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) (hg : ContinuousOn (outwardFlux H) (Ici 0 ×ˢ U))
    {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U)
    (db : HasDerivWithinAt (fun y => b (y,w)) (bx (x,w)) (Ici 0) x)
    (dg : HasDerivWithinAt (fun y => outwardFlux H (y,w)) (H (x,w)) (Ici 0) x) :
    HasDerivWithinAt (fun y => outwardSlope b H d (y,w)) (outwardSecond b bx H d (x,w))
      (Ici 0) x := (db.mul (outwardResponse_hasDeriv hb hg hx hw)).add dg

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem outward_equation (b bx H : ℝ × E → ℝ) (d : E → ℝ) (p : ℝ × E) :
    outwardSecond b bx H d p - bx p * outwardResponse b H d p - b p * outwardSlope b H d p = H p := by
  unfold outwardSecond
  ring

variable [FiniteDimensional ℝ E]

theorem paramSmooth_factorSolution (r : ℕ) {U : Set E} {b g : ℝ × E → ℝ} {d : E → ℝ}
    (hU : IsOpen U) (hb : ParamSmooth r (Ici 0) U b) (hg : ParamSmooth r (Ici 0) U g)
    (hd : ContDiffOn ℝ r d U) : ParamSmooth r (Ici 0) U (factorSolution b g d) := by
  have hJ := (paramSmooth_upperIntegral hU hb).1
  have hI : ParamSmooth r (Ici 0) U (factorIntegrand b g) :=
    (hJ.comp hU (Real.contDiff_exp.comp (contDiff_id.neg))).smul hU hg
  exact (hJ.comp hU Real.contDiff_exp).smul hU
    ((ParamSmooth.liftParam hU hd).add hU (paramSmooth_upperIntegral hU hI).1)

/-- On slabs where the data also have joint regularity, the very same response is governed
by the frozen joint integral-factor theorem. The anisotropic theorem does not require this. -/
theorem outwardResponse_contDiffOn_slab (r : ℕ) {R : ℝ} {U : Set E}
    {b H : ℝ × E → ℝ} {d : E → ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hb : ContDiffOn ℝ r b (Icc 0 R ×ˢ U))
    (hg : ContDiffOn ℝ r (outwardFlux H) (Icc 0 R ×ˢ U)) (hd : ContDiffOn ℝ r d U) :
    ContDiffOn ℝ r (outwardResponse b H d) (Icc 0 R ×ˢ U) :=
  contDiffOn_factorSolution r hR hU hb hg hd

end Linear

section Variation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {r : ℕ}

private theorem mixed_of_spatial {f v : ℝ × E → ℝ} (hU : IsOpen U)
    (hf : ParamSmooth r (Ici 0) U f) (hv : ParamSmooth r (Ici 0) U v)
    (hd : ∀ x ≥ 0, ∀ w ∈ U, HasDerivWithinAt (fun y => f (y,w)) (v (x,w)) (Ici 0) x)
    {k : ℕ} (hk : k ≤ r) {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) :
    HasDerivWithinAt (fun y => pjet k U f (y,w)) (pjet k U v (x,w)) (Ici 0) x := by
  have hI := paramSmooth_upperIntegral hU hv
  have hFTC (y : ℝ) (hy : 0 ≤ y) (t : E) (ht : t ∈ U) :
      f (y,t) = f (0,t) + upperIntegral v (y,t) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
      ((real_slice hf.continuousOn ht).mono Icc_subset_Ici_self)
      (fun z hz => (hd z hz.1.le t ht).hasDerivAt
        (mem_of_superset (isOpen_Ioi.mem_nhds hz.1) Ioi_subset_Ici_self))
      (((real_slice hv.continuousOn ht).mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable)
    change (upperIntegral v (y,t)) = _ at H
    linarith
  have he (y : ℝ) (hy : 0 ≤ y) :
      pjet k U f (y,w) = pjet k U f (0,w) + upperIntegral (pjet k U v) (y,w) := by
    change iteratedFDerivWithin ℝ k (fun t => f (y,t)) U w = _
    rw [iteratedFDerivWithin_congr (fun t ht => hFTC y hy t ht) hw,
      fun_iteratedFDerivWithin_add_apply
        ((hf.1 0 (mem_Ici.mpr le_rfl)).contDiffWithinAt hw |>.of_le (by exact_mod_cast hk))
        ((hI.1.1 y hy).contDiffWithinAt hw |>.of_le (by exact_mod_cast hk)) hU.uniqueDiffOn hw]
    exact congrArg (pjet k U f (0,w) + ·) (hI.2 k hk y hy w hw)
  let R : ℝ := x+1
  have hR : x < R := by dsimp [R]; linarith
  have dI := hasDerivWithinAt_upperIntegral ((hv.2 k hk).mono (prod_mono_left Icc_subset_Ici_self))
    hw (show x ∈ Icc 0 R from ⟨hx,hR.le⟩)
  have H := (dI.const_add (pjet k U f (0,w))).congr
    (fun y hy => he y (Icc_subset_Ici_self hy)) (he x hx)
  apply H.congr_set
  filter_upwards [gt_mem_nhds hR] with y hy
  exact propext ⟨fun h => h.1,fun h => ⟨h,hy.le⟩⟩

/-- The non-leading Leibniz terms are encoded by differentiating the centered coefficient
against the response. In particular the term using the top jet of the response vanishes. -/
noncomputable def centeredLeibniz (U : Set E) (k : ℕ) (b Y : ℝ × E → ℝ) (p : ℝ × E) :
    E [×k]→L[ℝ] ℝ :=
  iteratedFDerivWithin ℝ k (fun w => (b (p.1,w) - b p) * Y (p.1,w)) U p.2

omit [FiniteDimensional ℝ E] in
/-- An explicit finite-partition formula for the Leibniz remainder. The product map is
bilinear and its first input has value zero at the base point. -/
theorem centeredLeibniz_terms {b Y : ℝ × E → ℝ} (hU : IsOpen U)
    {x : ℝ} {w : E} (hw : w ∈ U) {k : ℕ}
    (hb : ContDiffOn ℝ k (fun t => b (x,t)) U) (hY : ContDiffOn ℝ k (fun t => Y (x,t)) U) :
    let F : E → ℝ × ℝ := fun t => (b (x,t) - b (x,w), Y (x,t))
    centeredLeibniz U k b Y (x,w) = ∑ c : OrderedFinpartition k,
      c.compAlongOrderedFinpartition
        (ftaylorSeriesWithin ℝ (fun a : ℝ × ℝ => a.1 * a.2) univ (0,Y (x,w)) c.length)
        (fun i => iteratedFDerivWithin ℝ (c.partSize i) F U w) := by
  dsimp only
  let F : E → ℝ × ℝ := fun t => (b (x,t) - b (x,w), Y (x,t))
  have hf : ContDiffOn ℝ k F U := (hb.sub contDiffOn_const).prodMk hY
  have hm : ContDiff ℝ k (fun a : ℝ × ℝ => a.1 * a.2) := by fun_prop
  have he : F w = (0,Y (x,w)) := by simp [F]
  have hh := iteratedFDerivWithin_comp hm.contDiffAt.contDiffWithinAt (hf.contDiffWithinAt hw)
    uniqueDiffOn_univ hU.uniqueDiffOn hw (mapsTo_univ _ _) (i := k) (by exact_mod_cast (le_rfl : k ≤ k))
  rw [he] at hh
  exact hh

omit [FiniteDimensional ℝ E] in
private theorem jet_add {f g : ℝ × E → ℝ} (hU : IsOpen U) (hf : ParamSmooth r (Ici 0) U f)
    (hg : ParamSmooth r (Ici 0) U g) {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) {k : ℕ}
    (hk : k ≤ r) : pjet k U (fun p => f p + g p) (x,w) = pjet k U f (x,w) + pjet k U g (x,w) :=
  fun_iteratedFDerivWithin_add_apply
    ((hf.1 x hx).contDiffWithinAt hw |>.of_le (by exact_mod_cast hk))
    ((hg.1 x hx).contDiffWithinAt hw |>.of_le (by exact_mod_cast hk)) hU.uniqueDiffOn hw

omit [FiniteDimensional ℝ E] in
private theorem jet_mul_split {b Y : ℝ × E → ℝ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hY : ParamSmooth r (Ici 0) U Y)
    {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) {k : ℕ} (hk : k ≤ r) :
    pjet k U (fun p => b p * Y p) (x,w) =
      b (x,w) • pjet k U Y (x,w) + centeredLeibniz U k b Y (x,w) := by
  have hf := (hb.1 x hx).of_le (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ r)
  have hg := (hY.1 x hx).of_le (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ r)
  change iteratedFDerivWithin ℝ k (fun t => b (x,t) * Y (x,t)) U w = _
  rw [show (fun t => b (x,t) * Y (x,t)) =
      (fun t => b (x,w) • Y (x,t) + (b (x,t) - b (x,w)) * Y (x,t)) from by
        funext t; simp only [smul_eq_mul]; ring,
    fun_iteratedFDerivWithin_add_apply ((hg.const_smul _).contDiffWithinAt hw)
      (((hf.sub contDiffOn_const).mul hg).contDiffWithinAt hw) hU.uniqueDiffOn hw]
  change iteratedFDerivWithin ℝ k (b (x,w) • (fun t => Y (x,t))) U w + _ = _
  rw [iteratedFDerivWithin_const_smul_apply (hg.contDiffWithinAt hw) hU.uniqueDiffOn hw]
  rfl

/-- The precise variational forcing is the flux jet plus the non-leading Leibniz terms. -/
noncomputable def variationForce (U : Set E) (k : ℕ) (b g Y : ℝ × E → ℝ) (p : ℝ × E) :
    E [×k]→L[ℝ] ℝ := centeredLeibniz U k b Y p + pjet k U g p

omit [FiniteDimensional ℝ E] in
private theorem force_eq {b g Y : ℝ × E → ℝ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hg : ParamSmooth r (Ici 0) U g)
    (hY : ParamSmooth r (Ici 0) U Y) {k : ℕ} (hk : k ≤ r) {p : ℝ × E} (hp : p ∈ Ici 0 ×ˢ U) :
    variationForce U k b g Y p = pjet k U (fun p => b p * Y p + g p) p - b p • pjet k U Y p := by
  rcases p with ⟨x,w⟩
  rw [jet_add hU (hb.mul hU hY) hg hp.1 hp.2 hk, jet_mul_split hU hb hY hp.1 hp.2 hk]
  unfold variationForce
  abel

/-- The jet solves the variational IVP on the closed half-line and is the frozen
integration-factor solution in its space of continuous multilinear maps. -/
theorem factorSolution_variation {b g : ℝ × E → ℝ} {d : E → ℝ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hg : ParamSmooth r (Ici 0) U g)
    (hd : ContDiffOn ℝ r d U) {k : ℕ} (hk : k ≤ r) :
    let Y := factorSolution b g d
    let N := variationForce U k b g Y
    ContinuousOn N (Ici 0 ×ˢ U) ∧
    ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => pjet k U Y (y,w))
        (b (x,w) • pjet k U Y (x,w) + N (x,w)) (Ici 0) x ∧
      pjet k U Y (x,w) = factorSolution b N (iteratedFDerivWithin ℝ k d U) (x,w) := by
  dsimp only
  let Y := factorSolution b g d
  let N := variationForce U k b g Y
  have hY := paramSmooth_factorSolution r hU hb hg hd
  have hV := (hb.mul hU hY).add hU hg
  have hN : ContinuousOn N (Ici 0 ×ˢ U) :=
    ((hV.2 k hk).sub (hb.continuousOn.smul (hY.2 k hk))).congr
      (fun _ hp => force_eq hU hb hg hY hk hp)
  have hder (x : ℝ) (hx : 0 ≤ x) (w : E) (hw : w ∈ U) :
      HasDerivWithinAt (fun y => pjet k U Y (y,w))
        (b (x,w) • pjet k U Y (x,w) + N (x,w)) (Ici 0) x := by
    have H := mixed_of_spatial hU hY hV (fun y hy t ht =>
      factor_hasDeriv hb.continuousOn hg.continuousOn hy ht) hk hx hw
    convert H using 1
    dsimp only [N, Y]
    rw [force_eq hU hb hg hY hk (show (x,w) ∈ Ici 0 ×ˢ U from ⟨hx,hw⟩)]
    abel
  refine ⟨hN, fun x hx w hw => ⟨hder x hx w hw, ?_⟩⟩
  have h0 : pjet k U Y (0,w) = iteratedFDerivWithin ℝ k d U w := by
    unfold pjet
    simp only [Y, factorSolution_zero]
  exact factorSolution_unique (hb.continuousOn.mono (prod_mono_left Icc_subset_Ici_self))
    (hN.mono (prod_mono_left Icc_subset_Ici_self)) hw
    ((hY.2 k hk).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨Icc_subset_Ici_self hz,hw⟩)) h0
    (fun y hy => (hder y hy.1.le w hw).hasDerivAt
      (mem_of_superset (isOpen_Ioi.mem_nhds hy.1) Ioi_subset_Ici_self)) x ⟨hx,le_rfl⟩

end Variation


section Decay
open DiplomPhysical.Pullback.HalfLineResponse (kernel kernel_bound convolution_bound)
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {U : Set E} {r : ℕ}

omit [NormedSpace ℝ E] in
/-- The frozen kernel bound, written at a fixed parameter. -/
theorem outward_kernel_bound {b : ℝ × E → ℝ} {w : E} (hw : w ∈ U)
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) {A μ R s x : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) (hR : 0 ≤ R)
    (hcap : ∀ z ≥ 0, ∀ t ∈ U, |b (z,t)| ≤ A) (htail : ∀ z ≥ R, ∀ t ∈ U, b (z,t) ≤ -μ)
    (hs : 0 ≤ s) (hx : s ≤ x) :
    Real.exp (∫ z in s..x, b (z,w)) ≤ Real.exp ((A+μ)*R) * Real.exp (-μ*(x-s)) :=
  kernel_bound (real_slice hb hw) hA hμ.le hR
    (fun z hz => (le_abs_self _).trans (hcap z hz w hw)) (fun z hz => htail z hz w hw) hs hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] in
theorem outward_convolution_bound {x μ κ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) (hκ : 0 < κ) :
    let l := min μ κ / 2
    0 < l ∧ (∫ z in (0:ℝ)..x, Real.exp (-μ*(x-z)) * Real.exp (-κ*z)) ≤
      Real.exp (-l*x)/(μ-l) := by
  have h := half_lt_self (lt_min hμ hκ)
  exact ⟨half_pos (lt_min hμ hκ), convolution_bound hx (h.trans_le (min_le_left _ _))
    (h.le.trans (min_le_right _ _))⟩

omit [NormedSpace ℝ E] [CompleteSpace G] in
private theorem factor_duhamel {b : ℝ × E → ℝ} {g : ℝ × E → G} {d : E → G}
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) {w : E} (hw : w ∈ U) {x : ℝ} (hx : 0 ≤ x) :
    factorSolution b g d (x,w) = kernel (fun z => b (z,w)) 0 x • d w +
      ∫ z in (0:ℝ)..x, kernel (fun y => b (y,w)) z x • g (z,w) := by
  unfold factorSolution
  rw [smul_add]
  congr 1
  unfold upperIntegral
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hx] at hz
  have hb' := real_slice hb hw
  have int {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) :=
    (hb'.mono (show uIcc a c ⊆ Ici 0 by rw [uIcc_of_le hc]; exact fun _ ht => ha.trans ht.1)).intervalIntegrable (μ := volume)
  have hs := intervalIntegral.integral_add_adjacent_intervals (int le_rfl hz.1) (int hz.1 hz.2)
  dsimp only [factorIntegrand, upperIntegral, kernel]
  rw [smul_smul, ← Real.exp_add]
  congr 2
  linarith

omit [NormedSpace ℝ E] [CompleteSpace G] in
private theorem factor_decay {b : ℝ × E → ℝ} {g : ℝ × E → G} {d : E → G}
    {A μ R D M κ l : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hμl : l < μ) (hκl : l ≤ κ)
    (hb : ContinuousOn b (Ici 0 ×ˢ U))
    (hcap : ∀ z ≥ 0, ∀ w ∈ U, |b (z,w)| ≤ A) (htail : ∀ z ≥ R, ∀ w ∈ U, b (z,w) ≤ -μ)
    (hd : ∀ w ∈ U, ‖d w‖ ≤ D) (hg : ∀ z ≥ 0, ∀ w ∈ U, ‖g (z,w)‖ ≤ M * Real.exp (-κ*z))
    {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) :
    ‖factorSolution b g d (x,w)‖ ≤ Real.exp ((A+μ)*R) * (D + M/(μ-l)) * Real.exp (-l*x) := by
  let K := kernel (fun z => b (z,w))
  let C := Real.exp ((A+μ)*R)
  let W := fun z : ℝ => Real.exp (-μ*(x-z)) * Real.exp (-κ*z)
  have cap {z : ℝ} (hz : 0 ≤ z) (hzx : z ≤ x) : K z x ≤ C * Real.exp (-μ*(x-z)) :=
    outward_kernel_bound hw hb hA hμ hR hcap htail hz hzx
  have h₀ : ‖K 0 x • d w‖ ≤ C*D*Real.exp (-l*x) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < K 0 x from Real.exp_pos _)]
    calc
      _ ≤ (C * Real.exp (-μ*x)) * D := mul_le_mul (by simpa only [sub_zero] using cap le_rfl hx)
        (hd w hw) (norm_nonneg _) (by positivity)
      _ ≤ (C * Real.exp (-l*x)) * D := by
        gcongr
      _ = _ := by ring
  have hc : Continuous (fun z => C*M*W z) := by dsimp [W]; fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun z => K z x • g (z,w))
    hx (g := fun z => C*M*W z) (Eventually.of_forall (fun z hz => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < K z x from Real.exp_pos _)]
      calc
        _ ≤ (C * Real.exp (-μ*(x-z))) * (M * Real.exp (-κ*z)) :=
          mul_le_mul (cap hz.1.le hz.2) (hg z hz.1.le w hw) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [W]; ring)) (hc.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at hi
  have hW : (∫ z in 0..x, W z) ≤ Real.exp (-l*x)/(μ-l) := convolution_bound hx hμl hκl
  rw [factor_duhamel hb hw hx]
  exact (norm_add_le ..).trans ((add_le_add h₀
    (hi.trans (mul_le_mul_of_nonneg_left hW (by positivity)))).trans_eq (by dsimp [C]; ring))

/-- A common rate and amplitude bound every available parameter jet. -/
def ExpJets (r : ℕ) (U : Set E) (g : ℝ × E → ℝ) (M l : ℝ) : Prop :=
  ∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U, ‖pjet k U g (x,w)‖ ≤ M * Real.exp (-l*x)

def BoundedJets (r : ℕ) (U : Set E) (g : ℝ × E → ℝ) (B : ℝ) : Prop :=
  ∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U, ‖pjet k U g (x,w)‖ ≤ B

private theorem poly_to_exp {g : ℝ × E → ℝ} {C : ℕ → ℝ} {q : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hC : ∀ k ≤ r, 0 ≤ C k) (h : PolyTail r U g C q κ) :
    ∃ M ≥ 0, ExpJets r U g M (κ/2) := by
  let M := ∑ k ∈ Finset.range (r+1), C k * absorbConst κ (q k)
  have hM k (hk : k ∈ Finset.range (r+1)) : 0 ≤ C k * absorbConst κ (q k) :=
    mul_nonneg (hC k (by simpa using hk)) (absorbConst_pos hκ _).le
  refine ⟨M, Finset.sum_nonneg hM, fun k hk x hx w hw => ?_⟩
  have H := h k hk x hx w hw
  have hMk : C k * absorbConst κ (q k) ≤ M :=
    Finset.single_le_sum (f := fun j => C j * absorbConst κ (q j)) hM (by simpa)
  exact H.trans ((mul_le_mul_of_nonneg_left (polyExp_absorb hκ hx (q k)) (hC k hk)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hMk (Real.exp_pos _).le))

private theorem exp_mono {g : ℝ × E → ℝ} {l l' M M' : ℝ}
    (h : ExpJets r U g M l) (hM : 0 ≤ M) (hMM : M ≤ M') (hl : l' ≤ l) : ExpJets r U g M' l' := by
  intro k hk x hx w hw
  refine (h k hk x hx w hw).trans (mul_le_mul hMM ?_ (Real.exp_pos _).le (hM.trans hMM))
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hx]

private theorem mul_expJets {b g : ℝ × E → ℝ} {B M l : ℝ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hg : ParamSmooth r (Ici 0) U g)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hbb : BoundedJets r U b B) (hgg : ExpJets r U g M l) :
    ExpJets r U (fun p => b p * g p) ((2 : ℝ)^r * B * M) l := by
  intro k hk x hx w hw
  have H := norm_iteratedFDerivWithin_smul_le (hb.1 x hx) (hg.1 x hx) hU.uniqueDiffOn hw
    (by exact_mod_cast hk)
  refine H.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (B * (M * Real.exp (-l*x))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := by simpa using hj
      rw [mul_assoc]
      gcongr
      · exact hbb j (hj'.trans hk) x hx w hw
      · exact hgg (k-j) ((Nat.sub_le ..).trans hk) x hx w hw
    _ = (2 : ℝ)^k * (B * (M * Real.exp (-l*x))) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      rw [show (2 : ℝ)^r * B * M * Real.exp (-l*x) = (2 : ℝ)^r * (B * (M * Real.exp (-l*x))) by ring]
      gcongr
      norm_num

private theorem add_expJets {f g : ℝ × E → ℝ} {M N l : ℝ} (hU : IsOpen U)
    (hf : ParamSmooth r (Ici 0) U f) (hg : ParamSmooth r (Ici 0) U g)
    (hF : ExpJets r U f M l) (hG : ExpJets r U g N l) :
    ExpJets r U (fun p => f p + g p) (M+N) l := by
  intro k hk x hx w hw
  rw [jet_add hU hf hg hx hw hk, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hF k hk x hx w hw) (hG k hk x hx w hw))

private theorem centered_bound {b Y : ℝ × E → ℝ} {B M l : ℝ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hY : ParamSmooth r (Ici 0) U Y)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hbb : BoundedJets r U b B)
    {k : ℕ} (hk : k ≤ r) (hYb : ∀ j < k, ∀ x ≥ 0, ∀ w ∈ U,
      ‖pjet j U Y (x,w)‖ ≤ M * Real.exp (-l*x)) {x : ℝ} (hx : 0 ≤ x) {w : E} (hw : w ∈ U) :
    ‖centeredLeibniz U k b Y (x,w)‖ ≤ (2 : ℝ)^k * B * M * Real.exp (-l*x) := by
  let b₀ : E → ℝ := fun t => b (x,t) - b (x,w)
  have hb₀ : ContDiffOn ℝ r b₀ U := (hb.1 x hx).sub contDiffOn_const
  have H := norm_iteratedFDerivWithin_mul_le hb₀ (hY.1 x hx) hU.uniqueDiffOn hw
    (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ r)
  refine H.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (B * (M * Real.exp (-l*x))) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        simp only [norm_iteratedFDerivWithin_zero, b₀, sub_self, norm_zero, mul_zero, zero_mul]
        positivity
      · have hj' : j ≤ k := by simpa using hj
        have he : iteratedFDerivWithin ℝ j b₀ U w = pjet j U b (x,w) := by
          dsimp only [b₀]
          rw [fun_iteratedFDerivWithin_sub_apply
            ((hb.1 x hx).contDiffWithinAt hw |>.of_le (by exact_mod_cast hj'.trans hk))
            (contDiffWithinAt_const (c := b (x,w))) hU.uniqueDiffOn hw]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          rw [iteratedFDerivWithin_succ_const, Pi.zero_apply, sub_zero]
          rfl
        rw [he, mul_assoc]
        gcongr
        · exact hbb j (hj'.trans hk) x hx w hw
        · exact hYb _ (by omega) x hx w hw
    _ = (2 : ℝ)^k * B * M * Real.exp (-l*x) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      push_cast
      ring

end Decay


section Estimates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {r : ℕ}

private theorem factor_decay_all {b g : ℝ × E → ℝ} {d : E → ℝ}
    {A μ R B D G κ : ℝ} (hU : IsOpen U) (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : 0 ≤ G) (hκ : 0 < κ)
    (hb : ParamSmooth r (Ici 0) U b) (hg : ParamSmooth r (Ici 0) U g) (hd : ContDiffOn ℝ r d U)
    (hcap : ∀ z ≥ 0, ∀ w ∈ U, |b (z,w)| ≤ A) (htail : ∀ z ≥ R, ∀ w ∈ U, b (z,w) ≤ -μ)
    (hbb : BoundedJets r U b B) (hgg : ExpJets r U g G κ)
    (hdd : ∀ k ≤ r, ∀ w ∈ U, ‖iteratedFDerivWithin ℝ k d U w‖ ≤ D) :
    ∃ l > 0, ∃ M ≥ 0, ExpJets r U (factorSolution b g d) M l := by
  let Y := factorSolution b g d
  have hY := paramSmooth_factorSolution r hU hb hg hd
  have inductionClaim (k : ℕ) (hk : k ≤ r) : ∃ l > 0, ∃ M ≥ 0, ExpJets k U Y M l := by
    induction k with
    | zero =>
      let l := min μ κ / 2
      have hl := half_pos (lt_min hμ hκ)
      have hm : l < μ := (half_lt_self (lt_min hμ hκ)).trans_le (min_le_left _ _)
      have hc : l ≤ κ := (half_lt_self (lt_min hμ hκ)).le.trans (min_le_right _ _)
      refine ⟨l,hl,Real.exp ((A+μ)*R) * (D + G/(μ-l)), by positivity, ?_⟩
      intro j hj x hx w hw
      have hj' : j = 0 := by omega
      subst j
      change ‖iteratedFDerivWithin ℝ 0 (fun t => Y (x,t)) U w‖ ≤ _
      rw [norm_iteratedFDerivWithin_zero]
      apply factor_decay hA hR hμ hD hG hm hc hb.continuousOn hcap htail _ _ hx hw
      · intro w hw
        simpa only [norm_iteratedFDerivWithin_zero] using hdd 0 (Nat.zero_le r) w hw
      · intro z hz t ht
        simpa only [pjet, norm_iteratedFDerivWithin_zero] using hgg 0 (Nat.zero_le r) z hz t ht
    | succ k ih =>
      obtain ⟨lOld,hlOld,MOld,hMOld,hOld⟩ := ih (by omega)
      let c := min lOld κ
      let l := min μ c / 2
      let N := variationForce U (k+1) b g Y
      let F := (2 : ℝ)^(k+1) * B * MOld + G
      let M := Real.exp ((A+μ)*R) * (D + F/(μ-l))
      have hc : 0 < c := lt_min hlOld hκ
      have hl : 0 < l := half_pos (lt_min hμ hc)
      have hμl : l < μ := (half_lt_self (lt_min hμ hc)).trans_le (min_le_left _ _)
      have hcl : l ≤ c := (half_lt_self (lt_min hμ hc)).le.trans (min_le_right _ _)
      have hF : 0 ≤ F := by dsimp [F]; positivity
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hOld' : ExpJets k U Y MOld c := exp_mono hOld hMOld le_rfl (min_le_left _ _)
      have hg' := exp_mono hgg hG le_rfl (min_le_right lOld κ)
      have hN : ∀ z ≥ 0, ∀ w ∈ U, ‖N (z,w)‖ ≤ F * Real.exp (-c*z) := by
        intro z hz w hw
        exact (norm_add_le ..).trans ((add_le_add
          (centered_bound hU hb hY hB hMOld hbb hk (fun j hj => hOld' j (by omega)) hz hw)
          (hg' (k+1) hk z hz w hw)).trans_eq (by dsimp only [F]; ring))
      refine ⟨l,hl,max MOld M, hMOld.trans (le_max_left _ _), ?_⟩
      intro j hj x hx w hw
      by_cases hj' : j ≤ k
      · exact exp_mono hOld hMOld (le_max_left _ _) (hcl.trans (min_le_left _ _)) j hj' x hx w hw
      · have he : j = k+1 := by omega
        subst j
        have hv : pjet (k+1) U Y (x,w) = factorSolution b N
            (iteratedFDerivWithin ℝ (k+1) d U) (x,w) :=
          ((factorSolution_variation hU hb hg hd hk).2 x hx w hw).2
        rw [hv]
        exact (factor_decay hA hR hμ hD hF hμl hcl hb.continuousOn hcap htail (hdd (k+1) hk)
          hN hx hw).trans (mul_le_mul_of_nonneg_right (le_max_right MOld M) (Real.exp_pos _).le)
  exact inductionClaim r le_rfl

/-- The value and slope have `r` continuous parameter jets, including true spatial
traces of those jets, all with a common strictly positive exponential rate. -/
theorem outwardResponse_paramReg {b H : ℝ × E → ℝ} {d : E → ℝ} {A μ R B D κ : ℝ}
    {C : ℕ → ℝ} {q : ℕ → ℕ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hH : ParamSmooth r (Ici 0) U H) (hd : ContDiffOn ℝ r d U)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hC : ∀ k ≤ r, 0 ≤ C k)
    (hcap : ∀ z ≥ 0, ∀ w ∈ U, |b (z,w)| ≤ A) (htail : ∀ z ≥ R, ∀ w ∈ U, b (z,w) ≤ -μ)
    (hbb : BoundedJets r U b B) (hHH : PolyTail r U H C q κ)
    (hdd : ∀ k ≤ r, ∀ w ∈ U, ‖iteratedFDerivWithin ℝ k d U w‖ ≤ D) :
    let Y := outwardResponse b H d
    let V := outwardSlope b H d
    ParamSmooth r (Ici 0) U Y ∧ ParamSmooth r (Ici 0) U V ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => pjet k U Y (y,w)) (pjet k U V (x,w)) (Ici 0) x) ∧
    ∃ l > 0, ∃ M ≥ 0, ExpJets r U Y M l ∧ ExpJets r U V M l := by
  have ⟨hg,_,hgt,_⟩ := outwardFlux_paramReg r hU hH hκ hC hHH
  have hG0 k (hk : k ≤ r) : 0 ≤ C k * ∫ z in Ici (0 : ℝ), polyExp κ (q k) z := by
    apply mul_nonneg (hC k hk) (setIntegral_nonneg measurableSet_Ici ?_)
    intro z hz
    unfold polyExp
    have hz' : 0 ≤ z := hz
    positivity
  obtain ⟨G,hG,hGd⟩ := poly_to_exp hκ hG0 hgt
  have hY := paramSmooth_factorSolution r hU hb hg hd
  have hV := (hb.mul hU hY).add hU hg
  obtain ⟨l,hl,M,hM,hYM⟩ := factor_decay_all hU hA hR hμ hB hD hG (half_pos hκ) hb hg hd
    hcap htail hbb hGd hdd
  let l' := min l (κ/2)
  have hY' := exp_mono hYM hM le_rfl (min_le_left l (κ/2))
  have hV' := add_expJets hU (hb.mul hU hY) hg (mul_expJets hU hb hY hB hM hbb hY')
    (exp_mono hGd hG le_rfl (min_le_right l (κ/2)))
  refine ⟨hY,hV,fun k hk x hx w hw => ?_,l',lt_min hl (half_pos hκ),_,
    hM.trans (le_max_left M ((2 : ℝ)^r*B*M+G)), ?_, ?_⟩
  · exact mixed_of_spatial hU hY hV (fun z hz t ht =>
      outwardResponse_hasDeriv hb.continuousOn hg.continuousOn hz ht) hk hx hw
  · exact exp_mono hY' hM (le_max_left _ _) le_rfl
  · exact exp_mono hV' (by positivity) (le_max_right _ _) le_rfl

/-- Two genuine relative spatial derivatives and common decay for all three jet families.
Only one spatial derivative of the coefficient is an input. -/
theorem outwardSecond_paramReg {b bx H : ℝ × E → ℝ} {d : E → ℝ} {A μ R B Bx D κ : ℝ}
    {C : ℕ → ℝ} {q : ℕ → ℕ} (hU : IsOpen U)
    (hb : ParamSmooth r (Ici 0) U b) (hH : ParamSmooth r (Ici 0) U H) (hd : ContDiffOn ℝ r d U)
    (hbx : ParamSmooth r (Ici 0) U bx)
    (db : ∀ z ≥ 0, ∀ w ∈ U, HasDerivWithinAt (fun x => b (x,w)) (bx (z,w)) (Ici 0) z)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ) (hB : 0 ≤ B) (hBx : 0 ≤ Bx) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hC : ∀ k ≤ r, 0 ≤ C k)
    (hcap : ∀ z ≥ 0, ∀ w ∈ U, |b (z,w)| ≤ A) (htail : ∀ z ≥ R, ∀ w ∈ U, b (z,w) ≤ -μ)
    (hbb : BoundedJets r U b B) (hbxb : BoundedJets r U bx Bx) (hHH : PolyTail r U H C q κ)
    (hdd : ∀ k ≤ r, ∀ w ∈ U, ‖iteratedFDerivWithin ℝ k d U w‖ ≤ D) :
    let Y := outwardResponse b H d
    let V := outwardSlope b H d
    let W := outwardSecond b bx H d
    ParamSmooth r (Ici 0) U Y ∧ ParamSmooth r (Ici 0) U V ∧ ParamSmooth r (Ici 0) U W ∧
    (∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => Y (y,w)) (V (x,w)) (Ici 0) x ∧
      HasDerivWithinAt (fun y => V (y,w)) (W (x,w)) (Ici 0) x) ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => pjet k U Y (y,w)) (pjet k U V (x,w)) (Ici 0) x ∧
      HasDerivWithinAt (fun y => pjet k U V (y,w)) (pjet k U W (x,w)) (Ici 0) x) ∧
    ∃ l > 0, ∃ M ≥ 0, ExpJets r U Y M l ∧ ExpJets r U V M l ∧ ExpJets r U W M l := by
  obtain ⟨hY,hV,hYk,l,hl,M,hM,hYM,hVM⟩ :=
    outwardResponse_paramReg hU hb hH hd hA hR hμ hB hD hκ hC hcap htail hbb hHH hdd
  have ⟨hg,_,_,dg⟩ := outwardFlux_paramReg r hU hH hκ hC hHH
  have hYZ := hbx.mul hU hY
  have hVZ := hb.mul hU hV
  have hW := (hYZ.add hU hVZ).add hU hH
  have hdY (z : ℝ) (hz : 0 ≤ z) (w : E) (hw : w ∈ U) :=
    outwardResponse_hasDeriv (d := d) hb.continuousOn hg.continuousOn hz hw
  have hdV (z : ℝ) (hz : 0 ≤ z) (w : E) (hw : w ∈ U) :=
    outwardSlope_hasDeriv (d := d) hb.continuousOn hg.continuousOn hz hw (db z hz w hw) (dg z hz w hw)
  obtain ⟨J,hJ,hHd⟩ := poly_to_exp hκ hC hHH
  let l' := min l (κ/2)
  let MW := (2 : ℝ)^r * Bx * M + (2 : ℝ)^r * B * M + J
  have hYW := exp_mono hYM hM le_rfl (min_le_left l (κ/2))
  have hVW := exp_mono hVM hM le_rfl (min_le_left l (κ/2))
  have hWW : ExpJets r U (outwardSecond b bx H d) MW l' :=
    add_expJets hU (hYZ.add hU hVZ) hH (add_expJets hU hYZ hVZ
      (mul_expJets hU hbx hY hBx hM hbxb hYW) (mul_expJets hU hb hV hB hM hbb hVW))
      (exp_mono hHd hJ le_rfl (min_le_right l (κ/2)))
  exact ⟨hY,hV,hW,fun x hx w hw => ⟨hdY x hx w hw,hdV x hx w hw⟩,
    fun k hk x hx w hw => ⟨hYk k hk x hx w hw,mixed_of_spatial hU hV hW hdV hk hx hw⟩,
    l',lt_min hl (half_pos hκ),max M MW,hM.trans (le_max_left _ _),
    exp_mono hYW hM (le_max_left _ _) le_rfl,exp_mono hVW hM (le_max_left _ _) le_rfl,
    exp_mono hWW (by dsimp [MW]; positivity) (le_max_right _ _) le_rfl⟩

end Estimates


section Reflection
open DiplomPhysical.Pullback.HalfLineResponse (outwardY outwardV leftY leftV tailFlux response anti)
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {r : ℕ}

def reflect (f : ℝ × E → F) (p : ℝ × E) : F := f (-p.1,p.2)

noncomputable def leftResponse (b H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  reflect (outwardResponse (fun p => -reflect b p) (reflect H) d)

noncomputable def leftSlope (b H : ℝ × E → ℝ) (d : E → ℝ) (p : ℝ × E) : ℝ :=
  -reflect (outwardSlope (fun q => -reflect b q) (reflect H) d) p

noncomputable def leftSecond (b bx H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  reflect (outwardSecond (fun p => -reflect b p) (reflect bx) (reflect H) d)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem leftResponse_zero (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) :
    leftResponse b H d (0,w) = d w := by simp [leftResponse, reflect]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem leftSlope_zero (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) :
    leftSlope b H d (0,w) = b (0,w) * d w + ∫ z in Iic (0 : ℝ), H (z,w) := by
  have he : (∫ z in Ici (0 : ℝ), H (-z,w)) = ∫ z in Iic (0 : ℝ), H (z,w) := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) (fun z => H (z,w))
  unfold leftSlope reflect
  simp only [neg_zero, outwardSlope_zero, he]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem left_equation (b bx H : ℝ × E → ℝ) (d : E → ℝ) (p : ℝ × E) :
    leftSecond b bx H d p - bx p * leftResponse b H d p - b p * leftSlope b H d p = H p := by
  simpa only [leftSecond, leftResponse, leftSlope, reflect, neg_neg, neg_mul, mul_neg] using
    outward_equation (fun p => -reflect b p) (reflect bx) (reflect H) d (-p.1,p.2)

private theorem reflect_smooth {S T : Set ℝ} {f : ℝ × E → F}
    (hm : MapsTo (fun z : ℝ => -z) T S) (hf : ParamSmooth r S U f) :
    ParamSmooth r T U (reflect f) :=
  ⟨fun _ hz => hf.1 _ (hm hz), fun k hk => (hf.2 k hk).comp
    (continuous_fst.neg.prodMk continuous_snd).continuousOn (fun _ hp => ⟨hm hp.1,hp.2⟩)⟩

private theorem neg_smooth {S : Set ℝ} {f : ℝ × E → F} (hU : IsOpen U) (hf : ParamSmooth r S U f) :
    ParamSmooth r S U (fun p => -f p) := hf.comp hU (contDiff_id.neg)

private theorem pjet_neg {g : ℝ × E → F} (hU : IsOpen U) {k : ℕ} {p : ℝ × E} (hw : p.2 ∈ U) :
    pjet k U (fun q => -g q) p = -pjet k U g p :=
  iteratedFDerivWithin_neg_apply hU.uniqueDiffOn hw

private theorem rightToLeft : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) :=
  fun _ hz => neg_nonpos.mpr (mem_Ici.mp hz)

private theorem leftToRight : MapsTo (fun z : ℝ => -z) (Iic 0) (Ici 0) :=
  fun _ hz => neg_nonneg.mpr (mem_Iic.mp hz)

/-- The left decay estimate uses the outward distance, `-ξ`, in the native coordinate. -/
def LeftExpJets (r : ℕ) (U : Set E) (g : ℝ × E → ℝ) (M l : ℝ) : Prop :=
  ∀ k ≤ r, ∀ ξ ≤ 0, ∀ w ∈ U, ‖pjet k U g (ξ,w)‖ ≤ M * Real.exp (-l*(-ξ))

variable [FiniteDimensional ℝ E]

/-- Native left half-line result. The source and second derivative are reflected without
sign change; the coefficient and slope change sign under reflection. -/
theorem leftSecond_paramReg {b bx H : ℝ × E → ℝ} {d : E → ℝ} {A μ R B Bx D κ : ℝ}
    {C : ℕ → ℝ} {q : ℕ → ℕ} (hU : IsOpen U)
    (hb : ParamSmooth r (Iic 0) U b) (hH : ParamSmooth r (Iic 0) U H) (hd : ContDiffOn ℝ r d U)
    (hbx : ParamSmooth r (Iic 0) U bx)
    (db : ∀ ξ ≤ 0, ∀ w ∈ U, HasDerivWithinAt (fun x => b (x,w)) (bx (ξ,w)) (Iic 0) ξ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ) (hB : 0 ≤ B) (hBx : 0 ≤ Bx) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hC : ∀ k ≤ r, 0 ≤ C k)
    (hcap : ∀ ξ ≤ 0, ∀ w ∈ U, |b (ξ,w)| ≤ A) (htail : ∀ ξ ≤ -R, ∀ w ∈ U, μ ≤ b (ξ,w))
    (hbb : ∀ k ≤ r, ∀ ξ ≤ 0, ∀ w ∈ U, ‖pjet k U b (ξ,w)‖ ≤ B)
    (hbxb : ∀ k ≤ r, ∀ ξ ≤ 0, ∀ w ∈ U, ‖pjet k U bx (ξ,w)‖ ≤ Bx)
    (hHH : ∀ k ≤ r, ∀ ξ ≤ 0, ∀ w ∈ U, ‖pjet k U H (ξ,w)‖ ≤ C k * polyExp κ (q k) (-ξ))
    (hdd : ∀ k ≤ r, ∀ w ∈ U, ‖iteratedFDerivWithin ℝ k d U w‖ ≤ D) :
    let Y := leftResponse b H d
    let V := leftSlope b H d
    let W := leftSecond b bx H d
    ParamSmooth r (Iic 0) U Y ∧ ParamSmooth r (Iic 0) U V ∧ ParamSmooth r (Iic 0) U W ∧
    (∀ ξ ≤ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun z => Y (z,w)) (V (ξ,w)) (Iic 0) ξ ∧
      HasDerivWithinAt (fun z => V (z,w)) (W (ξ,w)) (Iic 0) ξ) ∧
    (∀ k ≤ r, ∀ ξ ≤ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun z => pjet k U Y (z,w)) (pjet k U V (ξ,w)) (Iic 0) ξ ∧
      HasDerivWithinAt (fun z => pjet k U V (z,w)) (pjet k U W (ξ,w)) (Iic 0) ξ) ∧
    ∃ l > 0, ∃ M ≥ 0, LeftExpJets r U Y M l ∧ LeftExpJets r U V M l ∧ LeftExpJets r U W M l := by
  let P := fun p => -reflect b p
  let N := reflect H
  let Q := reflect bx
  have hP : ParamSmooth r (Ici 0) U P := neg_smooth hU (reflect_smooth rightToLeft hb)
  have db' (x : ℝ) (hx : 0 ≤ x) (w : E) (hw : w ∈ U) :
      HasDerivWithinAt (fun z => P (z,w)) (Q (x,w)) (Ici 0) x := by
    simpa only [P,Q,reflect,Function.comp_def,Pi.neg_def,mul_neg,mul_one,neg_neg] using
      ((db (-x) (neg_nonpos.mpr hx) w hw).comp x (hasDerivAt_id x).neg.hasDerivWithinAt rightToLeft).neg
  obtain ⟨hY,hV,hW,hD1,hDk,l,hl,M,hM,hYM,hVM,hWM⟩ :=
    outwardSecond_paramReg hU hP (reflect_smooth rightToLeft hH) hd (reflect_smooth rightToLeft hbx) db'
      hA hR hμ hB hBx hD hκ hC
      (fun z hz w hw => by simpa only [P,reflect,abs_neg] using hcap (-z) (neg_nonpos.mpr hz) w hw)
      (fun z hz w hw => neg_le_neg (htail (-z) (neg_le_neg hz) w hw))
      (fun k hk z hz w hw => by
        change ‖pjet k U (fun p => -reflect b p) (z,w)‖ ≤ B
        rw [pjet_neg hU (p := (z,w)) hw, norm_neg]
        exact hbb k hk (-z) (neg_nonpos.mpr hz) w hw)
      (fun k hk z hz w hw => hbxb k hk (-z) (neg_nonpos.mpr hz) w hw)
      (fun k hk z hz w hw => by
        change ‖pjet k U H (-z,w)‖ ≤ C k * polyExp κ (q k) z
        simpa only [neg_neg] using hHH k hk (-z) (neg_nonpos.mpr hz) w hw) hdd
  refine ⟨reflect_smooth leftToRight hY,neg_smooth hU (reflect_smooth leftToRight hV),
    reflect_smooth leftToRight hW,?_,?_,l,hl,M,hM,?_,?_,?_⟩
  · intro ξ hξ w hw
    obtain ⟨h₁,h₂⟩ := hD1 (-ξ) (neg_nonneg.mpr hξ) w hw
    have dn := (hasDerivAt_id ξ).neg.hasDerivWithinAt (s := Iic 0)
    refine ⟨?_,?_⟩
    · simpa only [leftResponse,leftSlope,reflect,Function.comp_def,mul_neg,mul_one,P,N] using
        h₁.comp ξ dn leftToRight
    · simpa only [leftSlope,leftSecond,reflect,Function.comp_def,mul_neg,mul_one,neg_neg,Pi.neg_def,P,N,Q] using
        (h₂.comp ξ dn leftToRight).neg
  · intro k hk ξ hξ w hw
    obtain ⟨h₁,h₂⟩ := hDk k hk (-ξ) (neg_nonneg.mpr hξ) w hw
    have dn := (hasDerivAt_id ξ).neg.hasDerivWithinAt (s := Iic 0)
    have he (z : ℝ) : pjet k U (leftSlope b H d) (z,w) =
        -pjet k U (outwardSlope P N d) (-z,w) := pjet_neg hU (p := (z,w)) hw
    refine ⟨?_,?_⟩
    · rw [he]
      change HasDerivWithinAt (fun z => pjet k U (outwardResponse P N d) (-z,w)) _ _ _
      simpa only [smul_neg,one_smul,neg_smul,Function.comp_def] using h₁.scomp ξ dn leftToRight
    · simp_rw [he]
      change HasDerivWithinAt _ (pjet k U (outwardSecond P Q N d) (-ξ,w)) _ _
      simpa only [smul_neg,one_smul,neg_smul,neg_neg,Function.comp_def,Pi.neg_def] using
        (h₂.scomp ξ dn leftToRight).neg
  · exact fun k hk ξ hξ w hw => hYM k hk (-ξ) (neg_nonneg.mpr hξ) w hw
  · intro k hk ξ hξ w hw
    change ‖pjet k U (fun p => -reflect (outwardSlope P N d) p) (ξ,w)‖ ≤ _
    rw [pjet_neg hU (p := (ξ,w)) hw, norm_neg]
    exact hVM k hk (-ξ) (neg_nonneg.mpr hξ) w hw
  · exact fun k hk ξ hξ w hw => hWM k hk (-ξ) (neg_nonneg.mpr hξ) w hw

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A fixed parameter may be embedded as a constant virtual time in the frozen response. -/
theorem outward_eq_frozen (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) (x t : ℝ) :
    outwardResponse b H d (x,w) = outwardY (fun z _ => b (z,w)) (fun z _ => H (z,w)) (fun _ => d w) x t ∧
    outwardSlope b H d (x,w) = outwardV (fun z _ => b (z,w)) (fun z _ => H (z,w)) (fun _ => d w) x t := by
  simp only [outwardResponse, outwardSlope, factorSolution, factorIntegrand, outwardY, outwardV,
    response, anti, upperIntegral, outwardFlux, tailFlux, integral_Ici_eq_integral_Ioi, smul_eq_mul, and_self]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem left_eq_frozen (b H : ℝ × E → ℝ) (d : E → ℝ) (w : E) (ξ t : ℝ) :
    leftResponse b H d (ξ,w) = leftY (fun z _ => b (z,w)) (fun z _ => H (z,w)) (fun _ => d w) ξ t ∧
    leftSlope b H d (ξ,w) = leftV (fun z _ => b (z,w)) (fun z _ => H (z,w)) (fun _ => d w) ξ t := by
  obtain ⟨hy,hv⟩ := outward_eq_frozen (fun p => -reflect b p) (reflect H) d w (-ξ) t
  exact ⟨hy, congrArg Neg.neg hv⟩

end Reflection


section Compatibility
variable {E : Type} [NormedAddCommGroup E] {U : Set E}

/-- Frozen uniqueness requires both the value and the true slope to tend to zero. -/
theorem outward_unique_at {b bx H : ℝ × E → ℝ} {d : E → ℝ} {y v : ℝ → ℝ}
    {w : E} (hw : w ∈ U) (hH : ContinuousOn H (Ici 0 ×ˢ U)) {A B κ : ℝ} (hκ : 0 < κ)
    (src : ∀ x ≥ 0, |H (x,w)| ≤ B * Real.exp (-κ*x)) (cap : ∀ x ≥ 0, |b (x,w)| ≤ A)
    (db : ∀ x ≥ 0, HasDerivWithinAt (fun z => b (z,w)) (bx (x,w)) (Ici 0) x)
    (h : SingularPerturbation.HalfLine.HasHalfLineJets (Ici 0) (fun x => b (x,w)) (fun x => bx (x,w))
      (fun x => H (x,w)) (d w) y v) (hy : Tendsto y atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    ∀ x ≥ 0, y x = outwardResponse b H d (x,w) ∧ v x = outwardSlope b H d (x,w) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := SingularPerturbation.HalfLine.outward_response_unique_at (t := 0)
    (b := fun z _ => b (z,w)) (bx := fun z _ => bx (z,w)) (H := fun z _ => H (z,w)) (d := fun _ => d w)
    (real_slice hH hw) hκ src cap db h hy hv x hx
  obtain ⟨e₁,e₂⟩ := outward_eq_frozen b H d w x 0
  exact ⟨h₁.trans e₁.symm,h₂.trans e₂.symm⟩

/-- Native left uniqueness, using the same two decay hypotheses in the native coordinate. -/
theorem left_unique_at {b bx H : ℝ × E → ℝ} {d : E → ℝ} {y v : ℝ → ℝ}
    {w : E} (hw : w ∈ U) (hH : ContinuousOn H (Iic 0 ×ˢ U)) {A B κ : ℝ} (hκ : 0 < κ)
    (src : ∀ x ≤ 0, |H (x,w)| ≤ B * Real.exp (-κ*|x|)) (cap : ∀ x ≤ 0, |b (x,w)| ≤ A)
    (db : ∀ x ≤ 0, HasDerivWithinAt (fun z => b (z,w)) (bx (x,w)) (Iic 0) x)
    (h : SingularPerturbation.HalfLine.HasHalfLineJets (Iic 0) (fun x => b (x,w)) (fun x => bx (x,w))
      (fun x => H (x,w)) (d w) y v) (hy : Tendsto y atBot (𝓝 0)) (hv : Tendsto v atBot (𝓝 0)) :
    ∀ x ≤ 0, y x = leftResponse b H d (x,w) ∧ v x = leftSlope b H d (x,w) := by
  have ch : ContinuousOn (fun x => H (x,w)) (Iic 0) :=
    hH.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hw⟩)
  intro x hx
  obtain ⟨h₁,h₂⟩ := SingularPerturbation.HalfLine.left_response_unique_at (t := 0)
    (a := fun z _ => b (z,w)) (ax := fun z _ => bx (z,w)) (H := fun z _ => H (z,w)) (d := fun _ => d w)
    ch hκ src cap db h hy hv x hx
  obtain ⟨e₁,e₂⟩ := left_eq_frozen b H d w x 0
  exact ⟨h₁.trans e₁.symm,h₂.trans e₂.symm⟩

end Compatibility

end SingularPerturbation.HalfLine
