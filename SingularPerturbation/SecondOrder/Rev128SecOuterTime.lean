import SingularPerturbation.SecondOrder.Rev128SecOuterDeriv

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
noncomputable def tDeriv (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => Pullback.SideJets.direction strip (Function.uncurry g) (0, 1) (s, t)
theorem tDeriv_continuousOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) strip) :
    ContinuousOn (Function.uncurry (tDeriv g)) strip := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  exact (Pullback.SideJets.direction_smooth (n := 0) hu hg (0, 1)).continuousOn
theorem strip_mem_nhds (z t : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : strip ∈ 𝓝 (z, t) := by
  have h1 : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 (z, t) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Ioo_mem_nhds hz.1 hz.2) univ_mem
  refine Filter.mem_of_superset h1 ?_
  intro q hq
  exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩
theorem hasDerivAt_tDeriv {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) strip) {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => g z r) (tDeriv g z t) t := by
  have hnhds := strip_mem_nhds z t hz
  have hca : ContDiffAt ℝ 1 (Function.uncurry g) (z, t) := hg.contDiffAt hnhds
  have hd : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (z, t)) (z, t) :=
    (hca.differentiableAt (by norm_num)).hasFDerivAt
  have hcurve : HasDerivAt (fun r : ℝ => (z, r)) (0, 1) t := by
    simpa using (hasDerivAt_const (c := z) t).prodMk (hasDerivAt_id t)
  have key := hd.comp_hasDerivAt t hcurve
  have hfw : fderivWithin ℝ (Function.uncurry g) strip (z, t)
      = fderiv ℝ (Function.uncurry g) (z, t) := fderivWithin_of_mem_nhds hnhds
  have hval : fderiv ℝ (Function.uncurry g) (z, t) (0, 1) = tDeriv g z t := by
    simp only [tDeriv, Pullback.SideJets.direction, hfw]
  rw [hval] at key
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using key
theorem slice_continuousOn' {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) strip) (t : ℝ) :
    ContinuousOn (fun s => G s t) spatialInterval := by
  have := hG.comp (f := fun s : ℝ => (s, t)) (continuousOn_id.prodMk continuousOn_const)
    (fun s hs => ⟨hs, trivial⟩)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
theorem ae_mem_Ioo_of_uIoc {s : ℝ} (hs : s ∈ spatialInterval) :
    ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s → z ∈ Ioo (0 : ℝ) 1 := by
  have huIoc : Ι (0 : ℝ) s = Ioc 0 s := uIoc_of_le hs.1
  have hnull : volume {z : ℝ | z ∈ Ι (0 : ℝ) s ∧ z ∉ Ioo (0 : ℝ) 1} = 0 := by
    have hsub : {z : ℝ | z ∈ Ι (0 : ℝ) s ∧ z ∉ Ioo (0 : ℝ) 1} ⊆ ({0} : Set ℝ) ∪ {s} := by
      intro z hz
      by_contra hc
      simp only [mem_union, mem_singleton_iff, not_or] at hc
      obtain ⟨hz0, hzs⟩ := hc
      rw [huIoc] at hz
      have hz1 : 0 < z := hz.1.1
      have hz2 : z < 1 := lt_of_le_of_ne hz.1.2 hzs |>.trans_le hs.2
      exact hz.2 ⟨hz1, hz2⟩
    refine measure_mono_null hsub ?_
    refine nonpos_iff_eq_zero.mp (le_trans (measure_union_le ({0} : Set ℝ) {s}) ?_)
    simp
  rw [MeasureTheory.ae_iff]
  simpa only [not_imp] using hnull
theorem ae_interior_of_uIoc {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) strip) {s : ℝ} (hs : s ∈ spatialInterval) (t : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s →
      HasDerivAt (fun r => g z r) (tDeriv g z t) t :=
  (ae_mem_Ioo_of_uIoc hs).mono (fun _ hz hzs => hasDerivAt_tDeriv hg (hz hzs))
theorem primitive_hasDerivAt_time {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) strip) {s t : ℝ} (hs : s ∈ spatialInterval) :
    HasDerivAt (fun r => ∫ z in (0 : ℝ)..s, g z r)
      (∫ z in (0 : ℝ)..s, tDeriv g z t) t := by
  have huIoc : Ι (0 : ℝ) s = Ioc 0 s := uIoc_of_le hs.1
  have hsubI : Ι (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    rw [huIoc] at hz
    exact ⟨hz.1.le, le_trans hz.2 hs.2⟩

  have hK : IsCompact (spatialInterval ×ˢ Icc (t - 1) (t + 1)) := isCompact_Icc.prod isCompact_Icc
  have hcontK : ContinuousOn (Function.uncurry (tDeriv g))
      (spatialInterval ×ˢ Icc (t - 1) (t + 1)) :=
    (tDeriv_continuousOn hg).mono (fun q hq => ⟨hq.1, trivial⟩)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcontK
  have hF_meas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun z => g z r) (volume.restrict (Ι (0 : ℝ) s)) := by
    refine Filter.Eventually.of_forall (fun r => ?_)
    exact ((slice_continuousOn hg r).mono (fun z hz => hsubI hz)).aestronglyMeasurable
      measurableSet_uIoc
  have hF'_meas : AEStronglyMeasurable (fun z => tDeriv g z t)
      (volume.restrict (Ι (0 : ℝ) s)) :=
    ((slice_continuousOn' (tDeriv_continuousOn hg) t).mono
      (fun z hz => hsubI hz)).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun z => g z t) volume (0 : ℝ) s :=
    ((slice_continuousOn hg t).mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have h_bound : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s →
      ∀ r ∈ Ioo (t - 1) (t + 1), ‖tDeriv g z r‖ ≤ M := by
    refine Filter.Eventually.of_forall (fun z hz r hr => ?_)
    exact hM (z, r) ⟨hsubI hz, ⟨le_of_lt hr.1, le_of_lt hr.2⟩⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ => M) volume (0 : ℝ) s :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ι (0 : ℝ) s →
      ∀ r ∈ Ioo (t - 1) (t + 1), HasDerivAt (fun r => g z r) (tDeriv g z r) r :=
    (ae_mem_Ioo_of_uIoc hs).mono (fun z hz => fun _ r _ => hasDerivAt_tDeriv hg (hz ‹z ∈ Ι (0:ℝ) s›))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := s) (μ := (volume : Measure ℝ))
    (F := fun r z => g z r) (F' := fun r z => tDeriv g z r)
    (x₀ := t) (s := Ioo (t - 1) (t + 1))
    (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2
theorem factor_hasDerivAt_time {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) strip) {s t : ℝ} (hs : s ∈ spatialInterval) :
    HasDerivAt (fun r => DiplomPhysical.FiniteInterval.factor (fun z => g z r) s)
      (DiplomPhysical.FiniteInterval.factor (fun z => g z t) s
        * ∫ z in (0 : ℝ)..s, tDeriv g z t) t := by
  have h : HasDerivAt (fun r => Real.exp (∫ z in (0 : ℝ)..s, g z r))
      (Real.exp (∫ z in (0 : ℝ)..s, g z t) * ∫ z in (0 : ℝ)..s, tDeriv g z t) t :=
    (primitive_hasDerivAt_time hg hs).exp
  simpa only [DiplomPhysical.FiniteInterval.factor] using h
end Rev128SecondOrderBarrier
