import SingularPerturbation.SecondOrder.Rev128SecOuterTime

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
noncomputable def quotDrift (A B : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  tDeriv B z t - B z t * ∫ w in (0 : ℝ)..z, tDeriv A w t
noncomputable def chartQuot (A B : ℝ → ℝ → ℝ) (z r : ℝ) : ℝ :=
  B z r / factor (fun y => A y r) z
theorem chart_quot_hasDerivAt_time {A B : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 (Function.uncurry A) strip)
    (hB : ContDiffOn ℝ 1 (Function.uncurry B) strip)
    {z r : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => chartQuot A B z r)
      (quotDrift A B z r / factor (fun y => A y r) z) r := by
  have hzI : z ∈ spatialInterval := Ioo_subset_Icc_self hz
  have hBd : HasDerivAt (fun r => B z r) (tDeriv B z r) r := hasDerivAt_tDeriv hB hz
  have hPd : HasDerivAt (fun r => factor (fun y => A y r) z)
      (factor (fun y => A y r) z * ∫ w in (0 : ℝ)..z, tDeriv A w r) r :=
    factor_hasDerivAt_time hA hzI
  have hne : factor (fun y => A y r) z ≠ 0 := (factor_pos _ z).ne'
  have hdiv := hBd.div hPd hne
  refine hdiv.congr_deriv ?_
  simp only [quotDrift]
  field_simp
theorem exists_bound_chartQuotDrift (A B : ℝ → ℝ → ℝ) (t : ℝ)
    (hA : ContinuousOn (Function.uncurry A) strip)
    (hB : ContinuousOn (Function.uncurry B) strip)
    (htA : ContinuousOn (Function.uncurry (tDeriv A)) strip)
    (htB : ContinuousOn (Function.uncurry (tDeriv B)) strip) :
    ∃ M, 0 < M ∧ ∀ z ∈ spatialInterval, ∀ r ∈ Ioo (t - 1) (t + 1),
      ‖quotDrift A B z r / factor (fun y => A y r) z‖ ≤ M := by
  have hK : IsCompact (spatialInterval ×ˢ Icc (t - 1) (t + 1)) := isCompact_Icc.prod isCompact_Icc
  have hsub : (spatialInterval ×ˢ Icc (t - 1) (t + 1)) ⊆ strip := fun p hp => ⟨hp.1, trivial⟩
  obtain ⟨MA0, hMA0⟩ := hK.exists_bound_of_continuousOn (htA.mono hsub)
  obtain ⟨MB0, hMB0⟩ := hK.exists_bound_of_continuousOn (hB.mono hsub)
  obtain ⟨MtB0, hMtB0⟩ := hK.exists_bound_of_continuousOn (htB.mono hsub)
  obtain ⟨Mf0, hMf0⟩ := hK.exists_bound_of_continuousOn (hA.mono hsub)
  have hMA : (0 : ℝ) < max MA0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMB : (0 : ℝ) < max MB0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMtB : (0 : ℝ) < max MtB0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMf : (0 : ℝ) < max Mf0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(max MtB0 1 + max MB0 1 * max MA0 1) * Real.exp (max Mf0 1), ?_, ?_⟩
  · refine mul_pos ?_ (Real.exp_pos _)
    have : (0 : ℝ) < max MB0 1 * max MA0 1 := mul_pos hMB hMA
    linarith
  intro z hz r hr
  have hmem : ∀ w ∈ spatialInterval, (w, r) ∈ spatialInterval ×ˢ Icc (t - 1) (t + 1) :=
    fun w hw => ⟨hw, ⟨le_of_lt hr.1, le_of_lt hr.2⟩⟩

  have hstep : ∀ w ∈ spatialInterval, w ∈ Ι (0 : ℝ) z → ‖tDeriv A w r‖ ≤ max MA0 1 := by
    intro w hw _
    have h1 : ‖tDeriv A w r‖ ≤ MA0 := by
      simpa only [Function.uncurry_apply_pair] using hMA0 (w, r) (hmem w hw)
    exact h1.trans (le_max_left _ _)
  have hstepf : ∀ w ∈ spatialInterval, w ∈ Ι (0 : ℝ) z → ‖A w r‖ ≤ max Mf0 1 := by
    intro w hw _
    have h1 : ‖A w r‖ ≤ Mf0 := by
      simpa only [Function.uncurry_apply_pair] using hMf0 (w, r) (hmem w hw)
    exact h1.trans (le_max_left _ _)
  have hleA : ‖∫ w in (0 : ℝ)..z, tDeriv A w r‖ ≤ max MA0 1 * |z - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun w hw => by
      have hwI : w ∈ spatialInterval := by
        rw [uIoc_of_le hz.1] at hw
        exact ⟨hw.1.le, le_trans hw.2 hz.2⟩
      exact hstep w hwI hw)
  have hlef : ‖∫ w in (0 : ℝ)..z, A w r‖ ≤ max Mf0 1 * |z - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun w hw => by
      have hwI : w ∈ spatialInterval := by
        rw [uIoc_of_le hz.1] at hw
        exact ⟨hw.1.le, le_trans hw.2 hz.2⟩
      exact hstepf w hwI hw)
  have hint_abs : |∫ w in (0 : ℝ)..z, tDeriv A w r| ≤ max MA0 1 := by
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at hleA
    nlinarith [hMA, hz.2]

  have hA_abs : |∫ w in (0 : ℝ)..z, A w r| ≤ max Mf0 1 := by
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at hlef
    nlinarith [hMf, hz.2]
  have hfac_lb : Real.exp (-(max Mf0 1)) ≤ factor (fun y => A y r) z := by
    refine Real.exp_le_exp.mpr ?_
    have := (abs_le.mp hA_abs).1
    linarith
  have hfac_pos : 0 < factor (fun y => A y r) z := factor_pos _ z
  have hfac_inv : ‖(factor (fun y => A y r) z)⁻¹‖ ≤ Real.exp (max Mf0 1) := by
    have h1 : ‖(factor (fun y => A y r) z)⁻¹‖ = (factor (fun y => A y r) z)⁻¹ := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos hfac_pos]
    rw [h1, inv_le_comm₀ hfac_pos (Real.exp_pos _), ← Real.exp_neg]
    exact hfac_lb
  have hB_le : ‖B z r‖ ≤ max MB0 1 := by
    have h1 : ‖B z r‖ ≤ MB0 := by
      simpa only [Function.uncurry_apply_pair] using hMB0 (z, r) (hmem z hz)
    exact h1.trans (le_max_left _ _)
  have htB_le : ‖tDeriv B z r‖ ≤ max MtB0 1 := by
    have h1 : ‖tDeriv B z r‖ ≤ MtB0 := by
      simpa only [Function.uncurry_apply_pair] using hMtB0 (z, r) (hmem z hz)
    exact h1.trans (le_max_left _ _)
  have hint_le : ‖∫ w in (0 : ℝ)..z, tDeriv A w r‖ ≤ max MA0 1 := by
    rw [Real.norm_eq_abs]; exact hint_abs
  have hquot_le : ‖quotDrift A B z r‖ ≤ max MtB0 1 + max MB0 1 * max MA0 1 := by
    have hmul : ‖B z r * ∫ w in (0 : ℝ)..z, tDeriv A w r‖ ≤ max MB0 1 * max MA0 1 := by
      rw [norm_mul]
      exact mul_le_mul hB_le hint_le (norm_nonneg _) hMB.le
    simp only [quotDrift]
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiv : quotDrift A B z r / factor (fun y => A y r) z
      = quotDrift A B z r * (factor (fun y => A y r) z)⁻¹ := div_eq_mul_inv _ _
  rw [hdiv, norm_mul]
  have hpos : (0 : ℝ) < max MtB0 1 + max MB0 1 * max MA0 1 := by
    have : (0 : ℝ) < max MB0 1 * max MA0 1 := mul_pos hMB hMA
    linarith
  exact mul_le_mul hquot_le hfac_inv (norm_nonneg _) hpos.le
noncomputable def varDrift (A B : ℝ → ℝ → ℝ) (d s t : ℝ) : ℝ :=
  factor (fun z => A z t) s * (∫ z in (0 : ℝ)..s, tDeriv A z t)
      * (d + ∫ z in (0 : ℝ)..s, chartQuot A B z t)
    + factor (fun z => A z t) s
      * ∫ z in (0 : ℝ)..s, quotDrift A B z t / factor (fun y => A y t) z
theorem variation_hasDerivAt_time {A B : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 (Function.uncurry A) strip)
    (hB : ContDiffOn ℝ 1 (Function.uncurry B) strip)
    (d : ℝ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => variation (fun z => A z r) (fun z => B z r) d s)
      (varDrift A B d s t) t := by
  have hsI : s ∈ spatialInterval := Ioo_subset_Icc_self hs
  obtain ⟨M, _hM0, hM⟩ :=
    exists_bound_chartQuotDrift A B t hA.continuousOn hB.continuousOn
      (tDeriv_continuousOn hA) (tDeriv_continuousOn hB)
  have hslice : ∀ r, ContinuousOn (fun z => chartQuot A B z r) spatialInterval := by
    intro r
    have hBc : ContinuousOn (fun z => B z r) spatialInterval := slice_continuousOn hB r
    have hfc : ContinuousOn (fun z => factor (fun y => A y r) z) spatialInterval :=
      factor_continuous (by simpa only [spatialInterval] using slice_continuousOn hA r)
    exact hBc.div hfc (fun z _ => (factor_pos _ z).ne')
  have hsubI : Ι (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    rw [uIoc_of_le hsI.1] at hz
    exact ⟨hz.1.le, le_trans hz.2 hsI.2⟩
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun z => chartQuot A B z r)
      (volume.restrict (Ι (0 : ℝ) s)) :=
    Filter.Eventually.of_forall (fun r =>
      ((hslice r).mono (fun z hz => hsubI hz)).aestronglyMeasurable measurableSet_uIoc)
  have hF_int : IntervalIntegrable (fun z => chartQuot A B z t) volume (0 : ℝ) s :=
    ((hslice t).mono (Icc_subset_Icc le_rfl hsI.2)).intervalIntegrable_of_Icc hsI.1
  have hF'_meas : AEStronglyMeasurable (fun z => quotDrift A B z t
      / factor (fun y => A y t) z) (volume.restrict (Ι (0 : ℝ) s)) := by
    have hc : ContinuousOn (fun z => quotDrift A B z t / factor (fun y => A y t) z)
        spatialInterval := by
      have htBc : ContinuousOn (fun z => tDeriv B z t) spatialInterval :=
        slice_continuousOn' (tDeriv_continuousOn hB) t
      have htAc : ContinuousOn (fun z => tDeriv A z t) spatialInterval :=
        slice_continuousOn' (tDeriv_continuousOn hA) t
      have hBc : ContinuousOn (fun z => B z t) spatialInterval := slice_continuousOn hB t
      have hint : ContinuousOn (fun z => ∫ w in (0 : ℝ)..z, tDeriv A w t) spatialInterval := by
        have hI : IntegrableOn (fun w => tDeriv A w t) (uIcc (0 : ℝ) 1) (volume : Measure ℝ) := by
          rw [uIcc_of_le zero_le_one]
          exact (htAc.mono (fun z hz => ⟨hz.1, hz.2⟩)).integrableOn_Icc
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (E := ℝ) (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun w => tDeriv A w t)
          (μ := (volume : Measure ℝ)) hI
        simpa only [spatialInterval, uIcc_of_le zero_le_one] using hprim
      have hq : ContinuousOn (fun z => quotDrift A B z t) spatialInterval :=
        htBc.sub (hBc.mul hint)
      have hfc : ContinuousOn (fun z => factor (fun y => A y t) z) spatialInterval :=
        factor_continuous (by simpa only [spatialInterval] using slice_continuousOn hA t)
      exact hq.div hfc (fun z _ => (factor_pos _ z).ne')
    exact (hc.mono (fun z hz => hsubI hz)).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s →
      ∀ r ∈ Ioo (t - 1) (t + 1),
        ‖quotDrift A B z r / factor (fun y => A y r) z‖ ≤ M :=
    Filter.Eventually.of_forall (fun z hz r hr => hM z (hsubI hz) r hr)
  have hbound_int : IntervalIntegrable (fun _ : ℝ => M) volume (0 : ℝ) s :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s →
      ∀ r ∈ Ioo (t - 1) (t + 1),
        HasDerivAt (fun r => chartQuot A B z r)
          (quotDrift A B z r / factor (fun y => A y r) z) r :=
    (ae_mem_Ioo_of_uIoc hsI).mono
      (fun z hz hzs r _ => chart_quot_hasDerivAt_time hA hB (hz hzs))
  have hprim := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := s) (μ := (volume : Measure ℝ))
    (F := fun r z => chartQuot A B z r)
    (F' := fun r z => quotDrift A B z r / factor (fun y => A y r) z)
    (x₀ := t) (s := Ioo (t - 1) (t + 1))
    (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2
  have hfact := factor_hasDerivAt_time (g := A) hA (s := s) (t := t) hsI
  have hsum : HasDerivAt (fun r => d + ∫ z in (0 : ℝ)..s, chartQuot A B z r)
      (∫ z in (0 : ℝ)..s, quotDrift A B z t / factor (fun y => A y t) z) t :=
    hprim.const_add d
  have hprod := hfact.mul hsum
  have hmain : HasDerivAt (fun r => factor (fun z => A z r) s
      * (d + ∫ z in (0 : ℝ)..s, chartQuot A B z r)) (varDrift A B d s t) t := hprod
  have hfun : (fun r => variation (fun z => A z r) (fun z => B z r) d s)
      = (fun r => factor (fun z => A z r) s
        * (d + ∫ z in (0 : ℝ)..s, chartQuot A B z r)) := by
    funext r
    simp only [variation, chartQuot]
  rw [hfun]
  exact hmain
noncomputable def solA (a W : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  -(x₀ t - b) * W z t / a z t
noncomputable def solB (a h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  (x₀ t - b) * h z t / a z t
theorem sol_eq_variation (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (s t : ℝ) :
    sol a W h b x₀ s t
      = variation (fun z => solA a W b x₀ z t) (fun z => solB a h b x₀ z t) 0 s := rfl
theorem solA_contDiffOn_one {a W : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) :
    ContDiffOn ℝ 1 (Function.uncurry (solA a W b x₀)) strip := by
  have hx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hW' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => W p.1 p.2) strip := hW
  have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -(x₀ p.2 - b) * W p.1 p.2) strip :=
    hx.neg.mul hW'
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a p.1 p.2) strip := ha
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  refine ContDiffOn.congr (hnum.div hden hnd) ?_
  rintro ⟨z, r⟩ _
  rfl
theorem solB_contDiffOn_one {a h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) :
    ContDiffOn ℝ 1 (Function.uncurry (solB a h b x₀)) strip := by
  have hx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hh' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h p.1 p.2) strip := hh
  have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (x₀ p.2 - b) * h p.1 p.2) strip :=
    hx.mul hh'
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a p.1 p.2) strip := ha
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  refine ContDiffOn.congr (hnum.div hden hnd) ?_
  rintro ⟨z, r⟩ _
  rfl
theorem sol_hasDerivAt_time {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => sol a W h b x₀ s r)
      (varDrift (solA a W b x₀) (solB a h b x₀) 0 s t) t := by
  have hvar := variation_hasDerivAt_time (A := solA a W b x₀) (B := solB a h b x₀)
    (solA_contDiffOn_one (b := b) ha hW hn hx0)
    (solB_contDiffOn_one (b := b) ha hh hn hx0) (d := 0) (s := s) (t := t) hs
  have hfun : (fun r => sol a W h b x₀ s r)
      = (fun r => variation (fun z => solA a W b x₀ z r) (fun z => solB a h b x₀ z r) 0 s) :=
    rfl
  rw [hfun]
  exact hvar
theorem intervalIntegrable_of_Icc_zero_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable g volume a b :=
  (hg.integrableOn_Icc.mono_set (by
    intro z hz
    exact ⟨(le_min ha.1 hb.1).trans hz.1, hz.2.trans (max_le ha.2 hb.2)⟩)).intervalIntegrable
theorem continuousOn_primitive_param {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) strip) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, f z p.2) strip := by
  intro p₀ hp₀
  have hboxsub : (Icc (0 : ℝ) 1 ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) ⊆ strip :=
    fun q hq => ⟨hq.1, trivial⟩
  have hfbox : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) := hf.mono hboxsub
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous hfbox
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfbox
  have hM1 : (0 : ℝ) < max M 0 + 1 := by positivity
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hA1 : (0 : ℝ) < 1 + |p₀.1| := by positivity
  obtain ⟨η, hηpos, hη⟩ := hUC (ε / 4 / (1 + |p₀.1|)) (by positivity)
  refine ⟨min (min η (ε / 4 / (max M 0 + 1))) 1, lt_min (lt_min hηpos (by positivity)) zero_lt_one, ?_⟩
  rintro ⟨s, t⟩ hp hdist
  have hdist1 : |s - p₀.1| ≤ dist (s, t) p₀ := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inl le_rfl
  have hdist2 : |t - p₀.2| ≤ dist (s, t) p₀ := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inr le_rfl
  have hsδ : |s - p₀.1| < min (min η (ε / 4 / (max M 0 + 1))) 1 := lt_of_le_of_lt hdist1 hdist
  have htδ : |t - p₀.2| < min (min η (ε / 4 / (max M 0 + 1))) 1 := lt_of_le_of_lt hdist2 hdist
  have hδη : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ η :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδM : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ ε / 4 / (max M 0 + 1) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ 1 := min_le_right _ _
  have hs1 : s ∈ Icc (0 : ℝ) 1 := hp.1
  have hs01 : p₀.1 ∈ Icc (0 : ℝ) 1 := hp₀.1
  have htcd : t ∈ Icc (p₀.2 - 1) (p₀.2 + 1) := by
    have h2 : |t - p₀.2| < 1 := lt_of_lt_of_le htδ hδ1
    rw [abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have ht0cd : p₀.2 ∈ Icc (p₀.2 - 1) (p₀.2 + 1) := ⟨by linarith, by linarith⟩
  have hcont1 : ContinuousOn (fun z => f z t) (Icc (0 : ℝ) 1) := by
    have := hfbox.comp (f := fun z : ℝ => (z, t))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, htcd⟩)
    simpa only [Function.comp_def] using this
  have hcont0 : ContinuousOn (fun z => f z p₀.2) (Icc (0 : ℝ) 1) := by
    have := hfbox.comp (f := fun z : ℝ => (z, p₀.2))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, ht0cd⟩)
    simpa only [Function.comp_def] using this
  have hmemS : ∀ z ∈ Ι p₀.1 s, z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rw [uIoc] at hz
    exact ⟨(le_min hs01.1 hs1.1).trans hz.1.le, hz.2.trans (max_le hs01.2 hs1.2)⟩
  have hmemV : ∀ z ∈ Ι (0 : ℝ) p₀.1, z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rw [uIoc] at hz
    exact ⟨(le_min le_rfl hs01.1).trans hz.1.le, hz.2.trans (max_le zero_le_one hs01.2)⟩
  have hslant : ‖∫ z in p₀.1..s, f z t‖ ≤ max M 0 * |s - p₀.1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := p₀.1) (b := s)
      (f := fun z => f z t) (fun z hz => ?_)
    exact (hM (z, t) ⟨hmemS z hz, htcd⟩).trans (le_max_left _ _)
  have hvert : ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖
      ≤ ε / 4 / (1 + |p₀.1|) * |p₀.1| := by
    have hCmaj : ∀ z ∈ Ι (0 : ℝ) p₀.1, ‖f z t - f z p₀.2‖ ≤ ε / 4 / (1 + |p₀.1|) := by
      intro z hz
      have hzI : z ∈ Icc (0 : ℝ) 1 := hmemV z hz
      have hd' : dist (z, t) (z, p₀.2) < η := by
        rw [dist_prod_same_left, Real.dist_eq]
        exact lt_of_lt_of_le htδ hδη
      exact le_of_lt (by
        simpa only [Real.dist_eq, Real.norm_eq_abs] using
          hη (z, t) ⟨hzI, htcd⟩ (z, p₀.2) ⟨hzI, ht0cd⟩ hd')
    simpa only [sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p₀.1)
        (f := fun z => f z t - f z p₀.2) hCmaj
  have hInt1 : IntervalIntegrable (fun z => f z t) volume (0 : ℝ) p₀.1 :=
    intervalIntegrable_of_Icc_zero_one hcont1 ⟨le_rfl, zero_le_one⟩ hs01
  have hInt2 : IntervalIntegrable (fun z => f z t) volume p₀.1 s :=
    intervalIntegrable_of_Icc_zero_one hcont1 hs01 hs1
  have hInt0 : IntervalIntegrable (fun z => f z p₀.2) volume (0 : ℝ) p₀.1 :=
    intervalIntegrable_of_Icc_zero_one hcont0 ⟨le_rfl, zero_le_one⟩ hs01
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := p₀.1) (c := s) hInt1 hInt2
  have hsub_int := intervalIntegral.integral_sub hInt1 hInt0
  have hsplit1 : (∫ z in (0 : ℝ)..s, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z t)
      = ∫ z in p₀.1..s, f z t := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact hadj.symm
  have hsplit2 : (∫ z in (0 : ℝ)..p₀.1, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z p₀.2)
      = ∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2) := hsub_int.symm
  have hkey : (∫ z in (0 : ℝ)..s, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z p₀.2)
      = (∫ z in p₀.1..s, f z t) + (∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)) := by
    rw [← hsplit1, ← hsplit2]; ring
  have hdelta : (max M 0 + 1) * min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ ε / 4 := by
    have h3 := mul_le_mul_of_nonneg_left hδM hM1.le
    refine h3.trans_eq ?_
    field_simp
  have hb1 : ‖∫ z in p₀.1..s, f z t‖ ≤ ε / 4 := by
    have h4 : max M 0 * |s - p₀.1|
        ≤ (max M 0 + 1) * min (min η (ε / 4 / (max M 0 + 1))) 1 := by
      have h5 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
      nlinarith [hsδ.le, abs_nonneg (s - p₀.1)]
    exact hslant.trans (h4.trans hdelta)
  have hb2 : ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖ ≤ ε / 4 := by
    have h3 : ε / 4 / (1 + |p₀.1|) * |p₀.1|
        ≤ ε / 4 / (1 + |p₀.1|) * (1 + |p₀.1|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg p₀.1]) (by positivity)
    have h4 : ε / 4 / (1 + |p₀.1|) * (1 + |p₀.1|) = ε / 4 := by field_simp
    exact hvert.trans (h3.trans_eq h4)
  rw [Real.dist_eq, hkey]
  calc |(∫ z in p₀.1..s, f z t) + ∫ z in (0 : ℝ)..p₀.1, f z t - f z p₀.2|
      ≤ ‖∫ z in p₀.1..s, f z t‖ + ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (∫ z in p₀.1..s, f z t) (∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2))
    _ ≤ ε / 4 + ε / 4 := add_le_add hb1 hb2
    _ = ε / 2 := by ring
    _ < ε := by linarith
theorem sol_continuousOn_strip {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) strip)
    (hW : ContinuousOn (Function.uncurry W) strip)
    (hh : ContinuousOn (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : Continuous x₀) :
    ContinuousOn (Function.uncurry (sol a W h b x₀)) strip := by
  have hx0c : ContinuousOn (fun p : ℝ × ℝ => x₀ p.2) strip :=
    ContinuousOn.comp hx0.continuousOn continuousOn_snd (fun p _ => Set.mem_univ _)
  have hx : ContinuousOn (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    hx0c.sub continuousOn_const
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  have hA : ContinuousOn (fun p : ℝ × ℝ => solA a W b x₀ p.1 p.2) strip := by
    have h := (hx.neg.mul hW).div ha hnd
    refine h.congr ?_
    rintro ⟨z, r⟩ _
    rfl
  have hfac : ContinuousOn (fun p : ℝ × ℝ => factor (fun y => solA a W b x₀ y p.2) p.1) strip := by
    have hprim := continuousOn_primitive_param (f := fun z r => solA a W b x₀ z r) hA
    have := Real.continuous_exp.comp_continuousOn hprim
    simpa only [factor, Function.comp_def] using this
  have hB : ContinuousOn (fun p : ℝ × ℝ => solB a h b x₀ p.1 p.2) strip := by
    have h := (hx.mul hh).div ha hnd
    refine h.congr ?_
    rintro ⟨z, r⟩ _
    rfl
  have hquot : ContinuousOn
      (fun p : ℝ × ℝ => solB a h b x₀ p.1 p.2 / factor (fun y => solA a W b x₀ y p.2) p.1)
      strip :=
    hB.div hfac (fun p _ => (factor_pos _ p.1).ne')
  have hInt : ContinuousOn
      (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1,
        solB a h b x₀ z p.2 / factor (fun y => solA a W b x₀ y p.2) z) strip :=
    continuousOn_primitive_param (f := fun z r =>
      solB a h b x₀ z r / factor (fun y => solA a W b x₀ y r) z) hquot
  have hmain : ContinuousOn (fun p : ℝ × ℝ =>
      factor (fun y => solA a W b x₀ y p.2) p.1
        * (0 + ∫ z in (0 : ℝ)..p.1,
            solB a h b x₀ z p.2 / factor (fun y => solA a W b x₀ y p.2) z)) strip :=
    hfac.mul (continuousOn_const.add hInt)
  refine hmain.congr ?_
  rintro ⟨z, r⟩ _
  simp only [Function.uncurry_apply_pair, sol, variation, solA, solB]
noncomputable def solSlope (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (z r : ℝ) : ℝ :=
  ((x₀ r - b) * (h z r - W z r * sol a W h b x₀ z r)) / a z r
theorem solSlope_continuousOn_strip {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) strip)
    (hW : ContinuousOn (Function.uncurry W) strip)
    (hh : ContinuousOn (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : Continuous x₀)
    (hsol : ContinuousOn (Function.uncurry (sol a W h b x₀)) strip) :
    ContinuousOn (fun p : ℝ × ℝ => solSlope a W h b x₀ p.1 p.2) strip := by
  have hx0c : ContinuousOn (fun p : ℝ × ℝ => x₀ p.2) strip :=
    ContinuousOn.comp hx0.continuousOn continuousOn_snd (fun p _ => Set.mem_univ _)
  have hx : ContinuousOn (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    hx0c.sub continuousOn_const
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  have hnum : ContinuousOn (fun p : ℝ × ℝ => (x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2))
      strip :=
    hx.mul (hh.sub (hW.mul hsol))
  have h := hnum.div ha hnd
  refine h.congr ?_
  rintro ⟨z, r⟩ _
  rfl
theorem varDrift_continuousOn_strip (A B : ℝ → ℝ → ℝ)
    (hA : ContinuousOn (Function.uncurry A) strip)
    (hB : ContinuousOn (Function.uncurry B) strip)
    (htA : ContinuousOn (Function.uncurry (tDeriv A)) strip)
    (htB : ContinuousOn (Function.uncurry (tDeriv B)) strip) (d : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => varDrift A B d p.1 p.2) strip := by
  have hfac : ContinuousOn (fun p : ℝ × ℝ => factor (fun y => A y p.2) p.1) strip := by
    have hprim := continuousOn_primitive_param (f := A) hA
    have := Real.continuous_exp.comp_continuousOn hprim
    simpa only [factor, Function.comp_def] using this
  have hntA : ContinuousOn (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, tDeriv A z p.2) strip :=
    continuousOn_primitive_param (f := tDeriv A) htA
  have hquot : ContinuousOn
      (fun p : ℝ × ℝ => B p.1 p.2 / factor (fun y => A y p.2) p.1) strip :=
    hB.div hfac (fun p _ => (factor_pos _ p.1).ne')
  have hntQ : ContinuousOn
      (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, B z p.2 / factor (fun y => A y p.2) z) strip :=
    continuousOn_primitive_param (f := fun z r => B z r / factor (fun y => A y r) z) hquot
  have hntB : ContinuousOn (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, tDeriv B z p.2) strip :=
    continuousOn_primitive_param (f := tDeriv B) htB
  have hqd : ContinuousOn (fun p : ℝ × ℝ =>
      (tDeriv B p.1 p.2 - B p.1 p.2 * ∫ w in (0 : ℝ)..p.1, tDeriv A w p.2)
        / factor (fun y => A y p.2) p.1) strip := by
    refine (htB.sub (hB.mul hntA)).div hfac (fun p _ => (factor_pos _ p.1).ne')
  have hqd' : ContinuousOn (fun p : ℝ × ℝ =>
      quotDrift A B p.1 p.2 / factor (fun y => A y p.2) p.1) strip := by
    refine hqd.congr ?_
    rintro ⟨z, r⟩ _
    rfl
  have hntQd : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ z in (0 : ℝ)..p.1, quotDrift A B z p.2 / factor (fun y => A y p.2) z) strip :=
    continuousOn_primitive_param (f := fun z r => quotDrift A B z r / factor (fun y => A y r) z) hqd'
  have hmain : ContinuousOn (fun p : ℝ × ℝ =>
      factor (fun y => A y p.2) p.1 * (∫ z in (0 : ℝ)..p.1, tDeriv A z p.2)
          * (d + ∫ z in (0 : ℝ)..p.1, B z p.2 / factor (fun y => A y p.2) z)
        + factor (fun y => A y p.2) p.1
          * ∫ z in (0 : ℝ)..p.1, quotDrift A B z p.2 / factor (fun y => A y p.2) z) strip :=
    (hfac.mul hntA).mul (continuousOn_const.add hntQ) |>.add (hfac.mul hntQd)
  refine hmain.congr ?_
  rintro ⟨z, r⟩ _
  simp only [varDrift, chartQuot]
end Rev128SecondOrderBarrier
