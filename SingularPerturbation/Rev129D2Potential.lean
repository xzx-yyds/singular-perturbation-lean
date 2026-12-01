import SingularPerturbation.Rev129D2Positivity
import SingularPerturbation.Rev129D2Contract

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

theorem Ioi_exp_neg_mul_integrable {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r)) (Ioi 0) := by
  let g : ℝ → ℝ := fun r => -Real.exp (-lam * r) / lam
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-lam * r)) r := fun r _ => by
    have h1 : HasDerivAt (fun s : ℝ => -lam * s) (-lam) r := by
      simpa using (hasDerivAt_id r).const_mul (-lam)
    have h2 := (h1.exp.neg).div_const lam
    convert h2 using 1
    field_simp
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hneg : Tendsto (fun r : ℝ => -lam * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have hexp : Tendsto (fun r : ℝ => Real.exp (-lam * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have h3 : Tendsto (fun r : ℝ => -Real.exp (-lam * r) / lam) atTop (𝓝 (-0 / lam)) :=
      (hexp.neg).div_const lam
    simpa [g] using h3
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun r _ => (Real.exp_pos _).le) hlim

theorem Ioi_exp_neg_mul_integral {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) = 1 / lam := by
  let g : ℝ → ℝ := fun r => -Real.exp (-lam * r) / lam
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-lam * r)) r := fun r _ => by
    have h1 : HasDerivAt (fun s : ℝ => -lam * s) (-lam) r := by
      simpa using (hasDerivAt_id r).const_mul (-lam)
    have h2 := (h1.exp.neg).div_const lam
    convert h2 using 1
    field_simp
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hneg : Tendsto (fun r : ℝ => -lam * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have hexp : Tendsto (fun r : ℝ => Real.exp (-lam * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [g] using (hexp.neg).div_const lam
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun r _ => (Real.exp_pos _).le) hlim
  rw [heq]
  simp only [g, mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg, one_div]

private lemma gaussian_Ioi_zero_eq :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
  have hfull : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
    simpa [one_mul, neg_mul] using integral_gaussian (1 : ℝ)
  have hint_sq : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa [one_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_sq
  have hleft : ∫ u in (Ioi (0 : ℝ))ᶜ, Real.exp (-u ^ 2) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) := by
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
    rw [hcompl, setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u : ℝ => Real.exp (-u ^ 2)) (Ioi 0)
    rw [hpre] at hs
    have h_eq : ∫ u in Iio (0 : ℝ), Real.exp (-u ^ 2) =
        ∫ x in Iio (0 : ℝ), Real.exp (-(-x) ^ 2) :=
      setIntegral_congr_fun measurableSet_Iio fun u _ => by simp
    exact h_eq.trans hs
  linarith

private lemma half_kernel_integral_helper {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) / Real.sqrt (Real.pi * r) = 1 / Real.sqrt lam := by
  let c : ℝ := 2 / Real.sqrt (Real.pi * lam)
  let F : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..Real.sqrt (lam * r), c * Real.exp (-u ^ 2)
  have hcont_exp : Continuous (fun u : ℝ => c * Real.exp (-u ^ 2)) :=
    continuous_const.mul (continuous_id.pow 2).neg.rexp
  have hcont_F : ContinuousWithinAt F (Ici 0) 0 := by
    have hcomp : Continuous (fun r : ℝ => Real.sqrt (lam * r)) :=
      (continuous_const.mul continuous_id).sqrt
    have h_int : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, c * Real.exp (-u ^ 2)) :=
      intervalIntegral.continuous_primitive (fun a b => hcont_exp.intervalIntegrable a b) 0
    exact (h_int.comp hcomp).continuousAt.continuousWithinAt
  have hderiv_F : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) r := fun r hr => by
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hlr : 0 < lam * r := mul_pos hlam hrpos
    have hsq : HasDerivAt (fun s => Real.sqrt (lam * s)) (lam / (2 * Real.sqrt (lam * r))) r := by
      have hm : HasDerivAt (fun s => lam * s) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      have hs := hm.sqrt hlr.ne'
      convert hs using 1
    have hprim : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, c * Real.exp (-u ^ 2))
        (c * Real.exp (-(Real.sqrt (lam * r)) ^ 2)) (Real.sqrt (lam * r)) :=
      intervalIntegral.integral_hasDerivAt_right (hcont_exp.intervalIntegrable _ _)
        (hcont_exp.stronglyMeasurableAtFilter _ _) hcont_exp.continuousAt
    have hcomp := hprim.comp r hsq
    convert hcomp using 1
    · rfl
    · rw [Real.sq_sqrt hlr.le]
      have hsqrt_lr : Real.sqrt (lam * r) = Real.sqrt lam * Real.sqrt r :=
        Real.sqrt_mul hlam.le r
      have hsqrt_pl : Real.sqrt (Real.pi * lam) = Real.sqrt Real.pi * Real.sqrt lam :=
        Real.sqrt_mul Real.pi_pos.le lam
      have hsqrt_pr : Real.sqrt (Real.pi * r) = Real.sqrt Real.pi * Real.sqrt r :=
        Real.sqrt_mul Real.pi_pos.le r
      have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
      simp only [c]
      rw [hsqrt_lr, hsqrt_pl, hsqrt_pr]
      field_simp
      rw [Real.sq_sqrt hlam.le]
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-lam * r) / Real.sqrt (Real.pi * r) := fun r _ => by
    positivity
  have hlim_F : Tendsto F atTop (𝓝 (1 / Real.sqrt lam)) := by
    have h_int_u : IntegrableOn (fun u : ℝ => c * Real.exp (-u ^ 2)) (Ioi 0) := by
      have hint_sq : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
        simpa [one_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact hint_sq.integrableOn.const_mul c
    have h_sqrt_top : Tendsto (fun r : ℝ => Real.sqrt (lam * r)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hlam)
    have ht := intervalIntegral_tendsto_integral_Ioi 0 h_int_u h_sqrt_top
    have hval : ∫ u in Ioi (0 : ℝ), c * Real.exp (-u ^ 2) = 1 / Real.sqrt lam := by
      rw [integral_const_mul, gaussian_Ioi_zero_eq]
      simp only [c]
      rw [Real.sqrt_mul Real.pi_pos.le lam]
      have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      field_simp
    rwa [hval] at ht
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont_F hderiv_F hnn hlim_F, ?_⟩
  have h_eq := integral_Ioi_of_hasDerivAt_of_nonneg hcont_F hderiv_F hnn hlim_F
  have hF0 : F 0 = 0 := by simp [F]
  linarith

theorem Ioi_exp_div_sqrt_integrable {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) (Ioi 0) :=
  (half_kernel_integral_helper hlam).1

theorem Ioi_exp_div_sqrt_integral {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) / Real.sqrt (Real.pi * r) = 1 / Real.sqrt lam :=
  (half_kernel_integral_helper hlam).2

structure MeasBounded (g : Field) (G0 : ℝ) : Prop where
  nonneg : 0 ≤ G0
  meas : AEStronglyMeasurable (Function.uncurry g) (volume.restrict closedStrip)
  bound : ∀ p ∈ closedStrip, |g p.1 p.2| ≤ G0

theorem MeasBounded.add {g₁ g₂ : Field} {M₁ M₂ : ℝ}
    (h₁ : MeasBounded g₁ M₁) (h₂ : MeasBounded g₂ M₂) :
    MeasBounded (fun x t => g₁ x t + g₂ x t) (M₁ + M₂) where
  nonneg := add_nonneg h₁.nonneg h₂.nonneg
  meas := h₁.meas.add h₂.meas
  bound := fun p hp => (abs_add_le _ _).trans (add_le_add (h₁.bound p hp) (h₂.bound p hp))

theorem MeasBounded.sub {g₁ g₂ : Field} {M₁ M₂ : ℝ}
    (h₁ : MeasBounded g₁ M₁) (h₂ : MeasBounded g₂ M₂) :
    MeasBounded (fun x t => g₁ x t - g₂ x t) (M₁ + M₂) where
  nonneg := add_nonneg h₁.nonneg h₂.nonneg
  meas := h₁.meas.sub h₂.meas
  bound := fun p hp => (abs_sub _ _).trans (add_le_add (h₁.bound p hp) (h₂.bound p hp))

theorem MeasBounded.const_mul {g : Field} {M : ℝ} (c : ℝ) (h : MeasBounded g M) :
    MeasBounded (fun x t => c * g x t) (|c| * M) where
  nonneg := mul_nonneg (abs_nonneg c) h.nonneg
  meas := h.meas.const_mul c
  bound := fun p hp => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound p hp) (abs_nonneg c)

noncomputable def Rlam (lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, G r x y * g y (t - r)

noncomputable def Plam (lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX 1 r x y * g y (t - r)

lemma aestronglyMeasurable_slice_sub {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (t : ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 (t - q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  let g_ind : ℝ × ℝ → ℝ := closedStrip.indicator (Function.uncurry g)
  have hm_closed : MeasurableSet closedStrip :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hg_ind : AEStronglyMeasurable g_ind (volume : Measure (ℝ × ℝ)) :=
    (aestronglyMeasurable_indicator_iff hm_closed).mpr hg.meas
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, t - q.1)
  have hΦ_mp : MeasurePreserving Φ ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (volume : Measure (ℝ × ℝ)) := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving (Prod.map id (fun r : ℝ => t - r))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (MeasurePreserving.id volume).prod (volume.measurePreserving_sub_left t)
    exact h2.comp h1
  have hg_comp : AEStronglyMeasurable (fun q : ℝ × ℝ => g_ind (Φ q))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hg_ind.comp_quasiMeasurePreserving hΦ_mp.quasiMeasurePreserving
  have hg_rest : AEStronglyMeasurable (fun q : ℝ × ℝ => g_ind (Φ q))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hg_comp.mono_measure Measure.restrict_le_self
  refine hg_rest.congr ?_
  rw [Measure.prod_restrict]
  refine Eventually.mono (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)) fun q hq => ?_
  have hmem : Φ q ∈ closedStrip := ⟨hq.2, trivial⟩
  simp [g_ind, Φ, Set.indicator_of_mem hmem]

private lemma GderivX_prod_aestronglyMeasurable (m : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => GderivX m q.1 x q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have h1 : Continuous (fun q : ℝ × ℝ => (q.1, x, q.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hcont : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2) ∘
      fun q : ℝ × ℝ => (q.1, x, q.2)) (Ioi 0 ×ˢ Icc (-1 : ℝ) 1) :=
    (GderivX_continuousOn m).comp h1.continuousOn fun q hq => ⟨hq.1, trivial⟩
  rw [Measure.prod_restrict]
  exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Icc)

lemma GderivX_prod_integrable {m : ℕ} (hm : m ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    Integrable (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hm_exp : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-lam * q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    ((continuous_const.mul (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))).rexp).aestronglyMeasurable
  have hm_G : AEStronglyMeasurable (fun q : ℝ × ℝ => GderivX m q.1 x q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    GderivX_prod_aestronglyMeasurable m x
  have hm_g : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 (t - q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    aestronglyMeasurable_slice_sub hg t
  have hm_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    (hm_exp.mul hm_G).mul hm_g
  rw [integrable_prod_iff hm_prod]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hm_g.prodMk_left] with r hr_mem hgr
    have hr : 0 < r := mem_Ioi.mp hr_mem
    have hGm : AEStronglyMeasurable (fun y => Real.exp (-lam * r) * GderivX m r x y)
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      have h1 : Continuous (fun y : ℝ => (r, x, y)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hc : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2) ∘
          fun y : ℝ => (r, x, y)) (Icc (-1 : ℝ) 1) :=
        (GderivX_continuousOn m).comp h1.continuousOn fun _ _ => ⟨hr, trivial⟩
      exact (continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Icc
    refine ((GderivX_integrable_y m hr x).abs.const_mul (Real.exp (-lam * r) * G0)).mono'
      (hGm.mul hgr) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgb : |g y (t - r)| ≤ G0 := hg.bound (y, t - r) ⟨hy, trivial⟩
    have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
    calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
        ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 := mul_le_mul_of_nonneg_left hgb h0
      _ = Real.exp (-lam * r) * G0 * |GderivX m r x y| := by ring
  · have h_r_dom : Integrable (fun r : ℝ =>
        if m = 0 then G0 * Real.exp (-lam * r)
        else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (volume.restrict (Ioi 0)) := by
      by_cases hm0 : m = 0
      · subst hm0; simpa using (Ioi_exp_neg_mul_integrable hlam).const_mul G0
      · simp only [hm0, ↓reduceIte]
        exact (Ioi_exp_div_sqrt_integrable hlam).const_mul G0
    have h_meas_norm : AEStronglyMeasurable (fun r => ∫ y in Icc (-1 : ℝ) 1,
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖) (volume.restrict (Ioi 0)) :=
      hm_prod.norm.integral_prod_right'
    refine h_r_dom.mono' h_meas_norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hm_prod.norm.prodMk_left] with r hr_mem h_ms
    have hr : 0 < r := mem_Ioi.mp hr_mem
    have hpt : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
          (G0 * Real.exp (-lam * r)) * |GderivX m r x y| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgb : |g y (t - r)| ≤ G0 := hg.bound (y, t - r) ⟨hy, trivial⟩
      have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
      calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
          ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 := mul_le_mul_of_nonneg_left hgb h0
        _ = G0 * Real.exp (-lam * r) * |GderivX m r x y| := by ring
    have h_int_dom : IntegrableOn (fun y => (G0 * Real.exp (-lam * r)) * |GderivX m r x y|)
        (Icc (-1 : ℝ) 1) :=
      (GderivX_integrable_y m hr x).abs.const_mul (G0 * Real.exp (-lam * r))
    have h_int_norm : IntegrableOn (fun y =>
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖) (Icc (-1 : ℝ) 1) :=
      h_int_dom.mono' h_ms (by
        filter_upwards [hpt] with y hy
        rw [Real.norm_eq_abs, abs_norm]
        exact hy)
    have h_mono : ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
        (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := by
      calc ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖
          ≤ ∫ y in Icc (-1 : ℝ) 1, (G0 * Real.exp (-lam * r)) * |GderivX m r x y| :=
            integral_mono_ae h_int_norm h_int_dom hpt
        _ = (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| :=
            integral_const_mul _ _
    have hnn_int : 0 ≤ ∫ y in Icc (-1 : ℝ) 1,
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_int]
    refine h_mono.trans ?_
    have hG0exp : 0 ≤ G0 * Real.exp (-lam * r) := mul_nonneg hg.nonneg (Real.exp_pos _).le
    have h_r_pos : 0 < lam := hlam
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [↓reduceIte]
      have hG0 : ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y| ≤ 1 := by
        calc ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|
            = ∫ y in Icc (-1 : ℝ) 1, |G r x y| := by
              congr 1 with y; rw [G_eq_GderivX_zero hr]
          _ ≤ 1 := G_L1_le hr x
      calc (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|
          ≤ (G0 * Real.exp (-lam * r)) * 1 := mul_le_mul_of_nonneg_left hG0 hG0exp
        _ = G0 * Real.exp (-lam * r) := mul_one _
    · simp only [Nat.one_ne_zero, ↓reduceIte]
      have hG1 : ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y| ≤ 1 / Real.sqrt (Real.pi * r) :=
        G_dx_L1_le hr x
      calc (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y|
          ≤ (G0 * Real.exp (-lam * r)) * (1 / Real.sqrt (Real.pi * r)) :=
            mul_le_mul_of_nonneg_left hG1 hG0exp
        _ = G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by ring

noncomputable def GderivXPot (m : ℕ) (lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)

theorem Rlam_eq_GderivXPot_zero (lam : ℝ) (g : Field) (x t : ℝ) :
    Rlam lam g x t = GderivXPot 0 lam g x t := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [G_eq_GderivX_zero (mem_Ioi.mp hr)]

theorem Plam_eq_GderivXPot_one (lam : ℝ) (g : Field) (x t : ℝ) :
    Plam lam g x t = GderivXPot 1 lam g x t := rfl

theorem GderivXPot_eq_integral_prod (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (hm : m ≤ 1)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    GderivXPot m lam g x t =
      ∫ q : ℝ × ℝ, Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hint := GderivX_prod_integrable hm hlam hg x t
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  ring

theorem GderivXPot_abs_le {m : ℕ} (hm : m ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    |GderivXPot m lam g x t| ≤
      if m = 0 then G0 / lam else G0 / Real.sqrt lam := by
  have hint := GderivX_prod_integrable hm hlam hg x t
  rw [GderivXPot_eq_integral_prod m hlam hm hg x t]
  have h1 : |∫ q : ℝ × ℝ, Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1)))| ≤
      ∫ q : ℝ × ℝ, ‖Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)‖
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
  have h_prod : ∫ q : ℝ × ℝ, ‖Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)‖
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) =
      ∫ r in Ioi (0 : ℝ), ∫ y in Icc (-1 : ℝ) 1,
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ :=
    integral_prod _ hint.norm
  have h_dom : IntegrableOn (fun r : ℝ =>
      if m = 0 then G0 * Real.exp (-lam * r)
      else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (Ioi 0) := by
    by_cases hm0 : m = 0
    · subst hm0; exact (Ioi_exp_neg_mul_integrable hlam).const_mul G0
    · simp only [hm0, ↓reduceIte]
      exact (Ioi_exp_div_sqrt_integrable hlam).const_mul G0
  have h_inner_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
        if m = 0 then G0 * Real.exp (-lam * r)
        else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hint.norm.aestronglyMeasurable.prodMk_left]
      with r hr_mem h_ms
    have hr : 0 < r := mem_Ioi.mp hr_mem
    have hpt : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
          (G0 * Real.exp (-lam * r)) * |GderivX m r x y| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgb : |g y (t - r)| ≤ G0 := hg.bound (y, t - r) ⟨hy, trivial⟩
      have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
      calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
          ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 := mul_le_mul_of_nonneg_left hgb h0
        _ = G0 * Real.exp (-lam * r) * |GderivX m r x y| := by ring
    have h_int_dom : IntegrableOn (fun y => (G0 * Real.exp (-lam * r)) * |GderivX m r x y|)
        (Icc (-1 : ℝ) 1) :=
      (GderivX_integrable_y m hr x).abs.const_mul (G0 * Real.exp (-lam * r))
    have h_int_norm : IntegrableOn (fun y =>
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖) (Icc (-1 : ℝ) 1) :=
      h_int_dom.mono' h_ms (by
        filter_upwards [hpt] with y hy
        rw [Real.norm_eq_abs, abs_norm]
        exact hy)
    have h_mono : ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
        (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := by
      calc ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖
          ≤ ∫ y in Icc (-1 : ℝ) 1, (G0 * Real.exp (-lam * r)) * |GderivX m r x y| :=
            integral_mono_ae h_int_norm h_int_dom hpt
        _ = (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| :=
            integral_const_mul _ _
    refine h_mono.trans ?_
    have hG0exp : 0 ≤ G0 * Real.exp (-lam * r) := mul_nonneg hg.nonneg (Real.exp_pos _).le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [↓reduceIte]
      have hG0 : ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y| ≤ 1 := by
        calc ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|
            = ∫ y in Icc (-1 : ℝ) 1, |G r x y| := by
              congr 1 with y; rw [G_eq_GderivX_zero hr]
          _ ≤ 1 := G_L1_le hr x
      calc (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|
          ≤ (G0 * Real.exp (-lam * r)) * 1 := mul_le_mul_of_nonneg_left hG0 hG0exp
        _ = G0 * Real.exp (-lam * r) := mul_one _
    · simp only [Nat.one_ne_zero, ↓reduceIte]
      have hG1 := G_dx_L1_le hr x
      calc (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y|
          ≤ (G0 * Real.exp (-lam * r)) * (1 / Real.sqrt (Real.pi * r)) :=
            mul_le_mul_of_nonneg_left hG1 hG0exp
        _ = G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by ring
  have h_r_le := integral_mono_ae hint.integral_norm_prod_left h_dom h_inner_ae
  refine h1.trans (h_prod ▸ (h_r_le.trans_eq ?_))
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte]
    rw [integral_const_mul, Ioi_exp_neg_mul_integral hlam]
    ring
  · simp only [hm0, ↓reduceIte]
    rw [integral_const_mul, Ioi_exp_div_sqrt_integral hlam]
    ring

theorem Rlam_abs_le {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t : ℝ) :
    |Rlam lam g x t| ≤ G0 / lam := by
  rw [Rlam_eq_GderivXPot_zero]
  simpa using GderivXPot_abs_le (m := 0) (by norm_num) hlam hg x t

theorem Plam_abs_le {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t : ℝ) :
    |Plam lam g x t| ≤ G0 / Real.sqrt lam := by
  rw [Plam_eq_GderivXPot_one]
  simpa using GderivXPot_abs_le (m := 1) (by norm_num) hlam hg x t

theorem Rlam_boundary_left {lam : ℝ} (_hlam : 0 < lam) (g : Field) (t : ℝ) :
    Rlam lam g (-1) t = 0 := by
  unfold Rlam
  have : ∀ r ∈ Ioi (0 : ℝ),
      Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, G r (-1) y * g y (t - r) = 0 := fun r hr => by
    have h0 : ∫ y in Icc (-1 : ℝ) 1, G r (-1) y * g y (t - r) = 0 := by
      calc ∫ y in Icc (-1 : ℝ) 1, G r (-1) y * g y (t - r)
          = ∫ _y in Icc (-1 : ℝ) 1, (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Icc fun y _ => by
              rw [G_boundary_left (mem_Ioi.mp hr), zero_mul]
        _ = 0 := by simp
    rw [h0, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi this]
  simp

theorem Rlam_boundary_right {lam : ℝ} (_hlam : 0 < lam) (g : Field) (t : ℝ) :
    Rlam lam g 1 t = 0 := by
  unfold Rlam
  have : ∀ r ∈ Ioi (0 : ℝ),
      Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, G r 1 y * g y (t - r) = 0 := fun r hr => by
    have h0 : ∫ y in Icc (-1 : ℝ) 1, G r 1 y * g y (t - r) = 0 := by
      calc ∫ y in Icc (-1 : ℝ) 1, G r 1 y * g y (t - r)
          = ∫ _y in Icc (-1 : ℝ) 1, (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Icc fun y _ => by
              rw [G_boundary_right (mem_Ioi.mp hr), zero_mul]
        _ = 0 := by simp
    rw [h0, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi this]
  simp

theorem Rlam_nonneg_of_nonneg {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (hgnn : ∀ p ∈ closedStrip, 0 ≤ g p.1 p.2)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    0 ≤ Rlam lam g x t := by
  rw [Rlam_eq_GderivXPot_zero, GderivXPot_eq_integral_prod 0 hlam (by norm_num) hg x t]
  refine integral_nonneg_of_ae ?_
  rw [Measure.prod_restrict]
  refine Eventually.mono (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)) fun q hq => ?_
  have h1 : 0 ≤ Real.exp (-lam * q.1) := (Real.exp_pos _).le
  have h2 : 0 ≤ GderivX 0 q.1 x q.2 := by
    rw [← G_eq_GderivX_zero hq.1]
    exact G_nonneg hq.1 hx hq.2
  have h3 : 0 ≤ g q.2 (t - q.1) := hgnn (q.2, t - q.1) ⟨hq.2, trivial⟩
  positivity

theorem GderivXPot_periodic (m : ℕ) {lam T : ℝ}
    (g : Field) (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    GderivXPot m lam g x (t + T) = GderivXPot m lam g x t := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [show t + T - r = (t - r) + T by ring, hg_per (y, t - r) ⟨hy, trivial⟩]

theorem GderivXPot_sub (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (hm : m ≤ 1)
    {g₁ g₂ : Field} {M₁ M₂ : ℝ} (h₁ : MeasBounded g₁ M₁) (h₂ : MeasBounded g₂ M₂) (x t : ℝ) :
    GderivXPot m lam (fun y s => g₁ y s - g₂ y s) x t =
      GderivXPot m lam g₁ x t - GderivXPot m lam g₂ x t := by
  have hi1 := GderivX_prod_integrable hm hlam h₁ x t
  have hi2 := GderivX_prod_integrable hm hlam h₂ x t
  rw [GderivXPot_eq_integral_prod m hlam hm (h₁.sub h₂) x t,
    GderivXPot_eq_integral_prod m hlam hm h₁ x t,
    GderivXPot_eq_integral_prod m hlam hm h₂ x t, ← integral_sub hi1 hi2]
  congr 1 with q
  ring

theorem GderivXPot_add (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (hm : m ≤ 1)
    {g₁ g₂ : Field} {M₁ M₂ : ℝ} (h₁ : MeasBounded g₁ M₁) (h₂ : MeasBounded g₂ M₂) (x t : ℝ) :
    GderivXPot m lam (fun y s => g₁ y s + g₂ y s) x t =
      GderivXPot m lam g₁ x t + GderivXPot m lam g₂ x t := by
  have hi1 := GderivX_prod_integrable hm hlam h₁ x t
  have hi2 := GderivX_prod_integrable hm hlam h₂ x t
  rw [GderivXPot_eq_integral_prod m hlam hm (h₁.add h₂) x t,
    GderivXPot_eq_integral_prod m hlam hm h₁ x t,
    GderivXPot_eq_integral_prod m hlam hm h₂ x t, ← integral_add hi1 hi2]
  congr 1 with q
  ring

theorem GderivXPot_const_mul (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (hm : m ≤ 1)
    (c : ℝ) {g : Field} {M : ℝ} (hg : MeasBounded g M) (x t : ℝ) :
    GderivXPot m lam (fun y s => c * g y s) x t = c * GderivXPot m lam g x t := by
  rw [GderivXPot_eq_integral_prod m hlam hm (hg.const_mul c) x t,
    GderivXPot_eq_integral_prod m hlam hm hg x t, ← integral_const_mul]
  congr 1 with q
  ring

end Rev129PeriodicTransmission
