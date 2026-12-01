import SingularPerturbation.SecondOrder.Rev128SecQ2HestenesC1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {h : ℝ → H → ℝ} {side : Side} {W : Set H}
theorem uniqueDiffOn_layerProd (hW : IsOpen W) :
    UniqueDiffOn ℝ (layerDomain side ×ˢ W) := by
  cases side with
  | minus => exact (uniqueDiffOn_Iic (0:ℝ)).prod hW.uniqueDiffOn
  | plus => exact (uniqueDiffOn_Ici (0:ℝ)).prod hW.uniqueDiffOn
theorem layer_fderiv_facts (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    DifferentiableOn ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) ∧
      ContinuousOn (fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
        (layerDomain side ×ˢ W) := by
  have h := (contDiffOn_succ_iff_fderivWithin (n := 0) (uniqueDiffOn_layerProd hW)).mp hh
  exact ⟨h.1, contDiffOn_zero.mp h.2.2⟩
noncomputable def hestD (h : ℝ → H → ℝ) (side : Side) (W : Set H) (z : ℝ × H) :
    (ℝ × H) →L[ℝ] ℝ := by
  classical
  exact if z.1 ∈ layerDomain side then
      fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) z
    else (3 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-z.1, z.2)).comp hExtL1)
      - (2 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-(2 * z.1), z.2)).comp hExtL2)
theorem hestD_of_mem {z : ℝ × H} (hz : z.1 ∈ layerDomain side) :
    hestD h side W z
      = fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) z := by
  rw [hestD]
  exact dite_eq_left hz
theorem hestD_of_notMem {z : ℝ × H} (hz : z.1 ∉ layerDomain side) :
    hestD h side W z
      = (3 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-z.1, z.2)).comp hExtL1)
        - (2 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-(2 * z.1), z.2)).comp hExtL2) := by
  rw [hestD]
  exact dite_eq_right hz
theorem hasFDerivWithinAt_refl_combo (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hφ1 : (-z.1, z.2) ∈ layerDomain side ×ˢ W)
    (hφ2 : (-(2 * z.1), z.2) ∈ layerDomain side ×ˢ W) :
    HasFDerivWithinAt (fun q : ℝ × H => 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2)
      ((3 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-z.1, z.2)).comp hExtL1)
        - (2 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-(2 * z.1), z.2)).comp hExtL2))
      ((layerDomain side)ᶜ ×ˢ W) z := by
  have hdiff := (layer_fderiv_facts hW hh).1
  have hmaps1 : MapsTo (fun q : ℝ × H => (-q.1, q.2)) ((layerDomain side)ᶜ ×ˢ W) (layerDomain side ×ˢ W) := by
    rintro ⟨x, w'⟩ ⟨hx, hw'⟩
    exact ⟨neg_mem_of_notMem side hx, hw'⟩
  have hmaps2 : MapsTo (fun q : ℝ × H => (-(2 * q.1), q.2)) ((layerDomain side)ᶜ ×ˢ W) (layerDomain side ×ˢ W) := by
    rintro ⟨x, w'⟩ ⟨hx, hw'⟩
    exact ⟨neg_two_mem_of_notMem side hx, hw'⟩
  have hcomp1 : HasFDerivWithinAt ((fun q : ℝ × H => h q.1 q.2) ∘ fun q : ℝ × H => (-q.1, q.2))
      ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-z.1, z.2)).comp hExtL1)
      ((layerDomain side)ᶜ ×ˢ W) z :=
    (hdiff _ hφ1).hasFDerivWithinAt.comp z (hasFDerivWithinAt_phi z _) hmaps1
  have hcomp2 : HasFDerivWithinAt ((fun q : ℝ × H => h q.1 q.2) ∘ fun q : ℝ × H => (-(2 * q.1), q.2))
      ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-(2 * z.1), z.2)).comp hExtL2)
      ((layerDomain side)ᶜ ×ˢ W) z :=
    (hdiff _ hφ2).hasFDerivWithinAt.comp z (hasFDerivWithinAt_phi2 z _) hmaps2
  exact (hcomp1.const_mul (3 : ℝ)).sub (hcomp2.const_mul (2 : ℝ))
theorem hasFDerivWithinAt_hestenes_off_zero (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hz1 : z.1 = 0) (hz2 : z.2 ∈ W) :
    HasFDerivWithinAt (fun q : ℝ × H => hestenesExt side h q) (hestD h side W z)
      ((layerDomain side)ᶜ ×ˢ W) z := by
  obtain ⟨x, w'⟩ := z
  have hx : x = 0 := hz1
  subst hx
  have hz0 : (((0 : ℝ), w') : ℝ × H) ∈ layerDomain side ×ˢ W :=
    ⟨zero_mem_layerDomain side, hz2⟩
  have hφ1 : (-((0 : ℝ)), w') ∈ layerDomain side ×ˢ W :=
    ⟨by simpa using zero_mem_layerDomain side, hz2⟩
  have hφ2 : (-(2 * (0 : ℝ)), w') ∈ layerDomain side ×ˢ W :=
    ⟨by simpa using zero_mem_layerDomain side, hz2⟩
  have hrefl := hasFDerivWithinAt_refl_combo (hW := hW) (hh := hh)
    (z := (((0 : ℝ), w') : ℝ × H)) hφ1 hφ2
  have hderiv : ((3 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-((0 : ℝ)), w')).comp hExtL1)
      - (2 : ℝ) • ((fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (-(2 * (0 : ℝ)), w')).comp hExtL2))
      = hestD h side W (((0 : ℝ), w') : ℝ × H) := by
    rw [hestD_of_mem (h := h) (side := side) (W := W) hz0.1]
    have h1 : (-((0 : ℝ))) = 0 := neg_zero
    have h2 : (-(2 * (0 : ℝ))) = 0 := by norm_num
    rw [h1, h2]
    exact hestenes_lin_id (fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) (((0 : ℝ), w') : ℝ × H))
  rw [hderiv] at hrefl
  refine hrefl.congr (fun q hq => hestenesExt_eq_off side h hq.1) ?_
  rw [hestenesExt_eq_on side h hz0.1]
  ring
theorem hasFDerivAt_hestenes_interface (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {w : H} (hw : w ∈ W) :
    HasFDerivAt (fun q : ℝ × H => hestenesExt side h q) (hestD h side W ((0 : ℝ), w)) ((0 : ℝ), w) := by
  have hz1 : (((0 : ℝ), w) : ℝ × H).1 = 0 := rfl
  have hdiff := (layer_fderiv_facts hW hh).1
  have hz0 : (((0 : ℝ), w) : ℝ × H) ∈ layerDomain side ×ˢ W :=
    ⟨zero_mem_layerDomain side, hw⟩
  have hLs : HasFDerivWithinAt (fun q : ℝ × H => hestenesExt side h q) (hestD h side W ((0 : ℝ), w))
      (layerDomain side ×ˢ W) ((0 : ℝ), w) := by
    rw [hestD_of_mem (h := h) (side := side) (W := W) hz0.1]
    exact ((hdiff _ hz0).hasFDerivWithinAt).congr (fun q hq => hestenesExt_eq_on side h hq.1)
      (hestenesExt_eq_on side h hz0.1)
  have hRt : HasFDerivWithinAt (fun q : ℝ × H => hestenesExt side h q) (hestD h side W ((0 : ℝ), w))
      ((layerDomain side)ᶜ ×ˢ W) ((0 : ℝ), w) :=
    hasFDerivWithinAt_hestenes_off_zero (hW := hW) (hh := hh) hz1 hw
  have hunion := hLs.union hRt
  have hst : (layerDomain side ×ˢ W) ∪ ((layerDomain side)ᶜ ×ˢ W) = (univ : Set ℝ) ×ˢ W := by
    ext x
    simp only [Set.mem_union, Set.mem_prod, mem_univ, true_and, mem_compl_iff]
    tauto
  have hmem : (univ : Set ℝ) ×ˢ W ∈ 𝓝 (((0 : ℝ), w) : ℝ × H) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod univ_mem (hW.mem_nhds hw)
  rw [hst] at hunion
  exact hunion.hasFDerivAt hmem
theorem continuousOn_hestD_left (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    ContinuousOn (hestD h side W) (layerDomain side ×ˢ W) := by
  exact (layer_fderiv_facts hW hh).2.congr (fun _ hz => hestD_of_mem hz.1)
theorem continuousOn_hestD_right (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    ContinuousOn (hestD h side W) ((layerDomain side)ᶜ ×ˢ W) := by
  let s := layerDomain side ×ˢ W
  let t := (layerDomain side)ᶜ ×ˢ W
  let fw := fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) s
  have hfwc : ContinuousOn fw s := (layer_fderiv_facts hW hh).2
  have hmaps1 : MapsTo (fun q : ℝ × H => (-q.1, q.2)) t s := by
    rintro ⟨x, w'⟩ ⟨hx, hw'⟩
    exact ⟨neg_mem_of_notMem side hx, hw'⟩
  have hmaps2 : MapsTo (fun q : ℝ × H => (-(2 * q.1), q.2)) t s := by
    rintro ⟨x, w'⟩ ⟨hx, hw'⟩
    exact ⟨neg_two_mem_of_notMem side hx, hw'⟩
  have hc1 : ContinuousOn (fun q : ℝ × H => fw (-q.1, q.2)) t :=
    hfwc.comp contDiff_phi.continuous.continuousOn hmaps1
  have hc2 : ContinuousOn (fun q : ℝ × H => fw (-(2 * q.1), q.2)) t :=
    hfwc.comp contDiff_phi2.continuous.continuousOn hmaps2
  have hcomp1 : ContinuousOn (fun q : ℝ × H => (fw (-q.1, q.2)).comp hExtL1) t :=
    hc1.clm_comp continuousOn_const
  have hcomp2 : ContinuousOn (fun q : ℝ × H => (fw (-(2 * q.1), q.2)).comp hExtL2) t :=
    hc2.clm_comp continuousOn_const
  exact ((hcomp1.const_smul (3 : ℝ)).sub (hcomp2.const_smul (2 : ℝ))).congr
    (fun _ hq => hestD_of_notMem hq.1)
theorem tendsto_hestD_left (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {w : H} (hw : w ∈ W) :
    Tendsto (hestD h side W) (𝓝[layerDomain side ×ˢ W] ((0 : ℝ), w))
      (𝓝 (fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) ((0 : ℝ), w))) := by
  have hz0 : (((0 : ℝ), w) : ℝ × H) ∈ layerDomain side ×ˢ W :=
    ⟨zero_mem_layerDomain side, hw⟩
  have h := (continuousOn_hestD_left hW hh).continuousWithinAt hz0
  simpa only [hestD_of_mem hz0.1] using h.tendsto
theorem tendsto_hestD_right (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {w : H} (hw : w ∈ W) :
    Tendsto (hestD h side W) (𝓝[(layerDomain side)ᶜ ×ˢ W] ((0 : ℝ), w))
      (𝓝 (fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W) ((0 : ℝ), w))) := by
  let s := layerDomain side ×ˢ W
  let t := (layerDomain side)ᶜ ×ˢ W
  let fw := fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2) s
  have hfwc : ContinuousOn fw s := (layer_fderiv_facts hW hh).2
  have hφ1 : Tendsto (fun q : ℝ × H => (-q.1, q.2)) (𝓝[t] ((0 : ℝ), w))
      (𝓝[s] ((0 : ℝ), w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (contDiff_phi.continuous.tendsto ((0 : ℝ), w)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨neg_mem_of_notMem side hq.1, hq.2⟩
  have hφ2 : Tendsto (fun q : ℝ × H => (-(2 * q.1), q.2)) (𝓝[t] ((0 : ℝ), w))
      (𝓝[s] ((0 : ℝ), w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (contDiff_phi2.continuous.tendsto ((0 : ℝ), w)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨neg_two_mem_of_notMem side hq.1, hq.2⟩
  have hcomp1 : Continuous (fun L : (ℝ × H) →L[ℝ] ℝ => L.comp hExtL1) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × H) (ℝ × H) ℝ).flip hExtL1).continuous
  have hcomp2 : Continuous (fun L : (ℝ × H) →L[ℝ] ℝ => L.comp hExtL2) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × H) (ℝ × H) ℝ).flip hExtL2).continuous
  have h1 : Tendsto (fun q : ℝ × H => (fw (-q.1, q.2)).comp hExtL1)
      (𝓝[t] ((0 : ℝ), w)) (𝓝 ((fw ((0 : ℝ), w)).comp hExtL1)) := by
    have hb := (hfwc ((0 : ℝ), w) ⟨zero_mem_layerDomain side, hw⟩).tendsto.comp hφ1
    have hc := (hcomp1.tendsto _).comp hb
    simpa only [Function.comp_def] using hc
  have h2 : Tendsto (fun q : ℝ × H => (fw (-(2 * q.1), q.2)).comp hExtL2)
      (𝓝[t] ((0 : ℝ), w)) (𝓝 ((fw ((0 : ℝ), w)).comp hExtL2)) := by
    have hb := (hfwc ((0 : ℝ), w) ⟨zero_mem_layerDomain side, hw⟩).tendsto.comp hφ2
    have hc := (hcomp2.tendsto _).comp hb
    simpa only [Function.comp_def] using hc
  have hcomb := (h1.const_smul (3 : ℝ)).sub (h2.const_smul (2 : ℝ))
  rw [hestenes_lin_id] at hcomb
  refine Tendsto.congr' ?_ hcomb
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (hestD_of_notMem hq.1).symm
theorem continuousOn_hestD (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    ContinuousOn (hestD h side W) ((univ : Set ℝ) ×ˢ W) := by
  rintro z ⟨-, hzW⟩
  by_cases hzJ : z.1 ∈ layerDomain side
  · by_cases hnh : layerDomain side ∈ 𝓝 z.1
    · have hmem : layerDomain side ×ˢ W ∈ 𝓝 z := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hnh (hW.mem_nhds hzW)
      exact (((continuousOn_hestD_left hW hh).continuousWithinAt ⟨hzJ, hzW⟩).continuousAt
        hmem).continuousWithinAt
    · have hz0 : z.1 = 0 := eq_zero_of_mem_not_nhds side hzJ hnh
      obtain ⟨x, w'⟩ := z
      have hx : x = 0 := hz0
      subst hx
      have hst : (layerDomain side ×ˢ W) ∪ ((layerDomain side)ᶜ ×ˢ W) =
          (univ : Set ℝ) ×ˢ W := by
        ext y
        simp only [Set.mem_union, Set.mem_prod, mem_univ, true_and, mem_compl_iff]
        tauto
      have hc : Tendsto (hestD h side W) (𝓝[(univ : Set ℝ) ×ˢ W] ((0 : ℝ), w'))
          (𝓝 (fderivWithin ℝ (fun q : ℝ × H => h q.1 q.2)
            (layerDomain side ×ˢ W) ((0 : ℝ), w'))) := by
        rw [← hst, nhdsWithin_union]
        exact (tendsto_hestD_left hW hh hzW).sup (tendsto_hestD_right hW hh hzW)
      have hzmem : (((0 : ℝ), w') : ℝ × H) ∈ layerDomain side ×ˢ W :=
        ⟨zero_mem_layerDomain side, hzW⟩
      change Tendsto (hestD h side W) (𝓝[(univ : Set ℝ) ×ˢ W] ((0 : ℝ), w'))
        (𝓝 (hestD h side W ((0 : ℝ), w')))
      rw [hestD_of_mem hzmem.1]
      exact hc
  · have hmem : (layerDomain side)ᶜ ×ˢ W ∈ 𝓝 z := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isClosed_layerDomain side).isOpen_compl.mem_nhds hzJ)
        (hW.mem_nhds hzW)
    exact (((continuousOn_hestD_right hW hh).continuousWithinAt ⟨hzJ, hzW⟩).continuousAt
      hmem).continuousWithinAt
theorem hasFDerivAt_hestenes_of_mem (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hz : z.2 ∈ W) :
    HasFDerivAt (fun q : ℝ × H => hestenesExt side h q) (hestD h side W z) z := by
  have hdiff := (layer_fderiv_facts hW hh).1
  by_cases hzJ : z.1 ∈ layerDomain side
  · by_cases hnh : layerDomain side ∈ 𝓝 z.1
    · have hmem : layerDomain side ×ˢ W ∈ 𝓝 z := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hnh (hW.mem_nhds hz)
      rw [hestD_of_mem hzJ]
      exact (((hdiff _ ⟨hzJ, hz⟩).hasFDerivWithinAt).congr
        (fun q hq => hestenesExt_eq_on side h hq.1)
        (hestenesExt_eq_on side h hzJ)).hasFDerivAt hmem
    · have hz0 : z.1 = 0 := eq_zero_of_mem_not_nhds side hzJ hnh
      obtain ⟨x, w'⟩ := z
      have hx : x = 0 := hz0
      subst hx
      exact hasFDerivAt_hestenes_interface hW hh hz
  · have hmem : (layerDomain side)ᶜ ×ˢ W ∈ 𝓝 z := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isClosed_layerDomain side).isOpen_compl.mem_nhds hzJ)
        (hW.mem_nhds hz)
    have hφ1 : (-z.1, z.2) ∈ layerDomain side ×ˢ W :=
      ⟨neg_mem_of_notMem side hzJ, hz⟩
    have hφ2 : (-(2 * z.1), z.2) ∈ layerDomain side ×ˢ W :=
      ⟨neg_two_mem_of_notMem side hzJ, hz⟩
    have hrefl := hasFDerivWithinAt_refl_combo hW hh hφ1 hφ2
    rw [← hestD_of_notMem hzJ] at hrefl
    exact (hrefl.congr (fun q hq => hestenesExt_eq_off side h hq.1)
      (hestenesExt_eq_off side h hzJ)).hasFDerivAt hmem
theorem contDiffAt_hestenesExt_zero (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {w : H} (hw : w ∈ W) :
    ContDiffAt ℝ 1 (fun q : ℝ × H => hestenesExt side h q) ((0 : ℝ), w) := by
  have hmem : (univ : Set ℝ) ×ˢ W ∈ 𝓝 (((0 : ℝ), w) : ℝ × H) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod univ_mem (hW.mem_nhds hw)
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    ⟨hestD h side W, ⟨(univ : Set ℝ) ×ˢ W, hmem,
      fun _ hz => hasFDerivAt_hestenes_of_mem hW hh hz.2⟩, ?_⟩
  exact contDiffAt_zero.mpr ⟨(univ : Set ℝ) ×ˢ W, hmem, continuousOn_hestD hW hh⟩
theorem contDiffAt_hestenesExt (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hz : z.2 ∈ W) :
    ContDiffAt ℝ 1 (fun q : ℝ × H => hestenesExt side h q) z := by
  by_cases hzJ : z.1 ∈ layerDomain side
  · by_cases hnh : layerDomain side ∈ 𝓝 z.1
    · exact contDiffAt_hestenesExt_interior hW hh hz hnh
    · have hz0 : z.1 = 0 := eq_zero_of_mem_not_nhds side hzJ hnh
      obtain ⟨x, w'⟩ := z
      have hx : x = 0 := hz0
      subst hx
      exact contDiffAt_hestenesExt_zero hW hh hz
  · exact contDiffAt_hestenesExt_exterior hW hh hz hzJ
theorem contDiffOn_hestenesExt (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    ContDiffOn ℝ 1 (fun q : ℝ × H => hestenesExt side h q) ((univ : Set ℝ) ×ˢ W) := by
  intro z hz
  exact (contDiffAt_hestenesExt hW hh hz.2).contDiffWithinAt
end Rev128SecondOrderBarrier
