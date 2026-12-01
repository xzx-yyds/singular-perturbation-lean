import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1R

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def coefPairUT (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPairU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (0, 1)
theorem coefPairUT_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (coefPairUT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 1
      (fderivWithin ℝ (coefPairU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (coefPairU_contDiffOn i side).fderivWithin hU (by norm_num)
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairUT_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairUT P side (u, t) = deriv (fun s => coefPairU P side (u, s)) t := by
  have hd : DifferentiableWithinAt ℝ (coefPairU P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPairU_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  have h := fderivWithin_prod_apply_zero_one (s := Icc P.stateLo P.stateHi)
    (S := (univ : Set ℝ)) hu (mem_univ t) uniqueDiffWithinAt_univ hd
  rw [derivWithin_univ] at h
  exact h.symm
theorem coefPairUT_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairUT P side (u, t + P.T) = coefPairUT P side (u, t) := by
  rw [coefPairUT_eq_deriv i side hu (t := t + P.T), coefPairUT_eq_deriv i side hu (t := t)]
  exact periodic_deriv (f := fun s => coefPairU P side (u, s))
    (fun s => coefPairU_periodic i side hu s) t
theorem exists_coef_ut_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairUT P side (u, t)| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairUT P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairUT_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [periodic_reduce (f := fun s => coefPairUT P side (u, s))
    (fun s => coefPairUT_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem coefSliceU_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' s : ℝ} (hw : w s ∈ Ioo P.stateLo P.stateHi) (hw' : HasDerivAt w w' s) :
    HasDerivAt (fun s' => coefPairU P side (w s', s'))
      (w' * coefPairUU P side (w s, s) + coefPairUT P side (w s, s)) s := by
  have hwIcc : w s ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hw
  have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝 (w s, s) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hw.1 hw.2) univ_mem
  have hcd : ContDiffAt ℝ 2 (coefPairU P side) (w s, s) :=
    (coefPairU_contDiffOn i side).contDiffAt hmem
  have hF : HasFDerivAt (coefPairU P side) (fderiv ℝ (coefPairU P side) (w s, s)) (w s, s) :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hcurve : HasDerivAt (fun s' => (w s', s')) (w', (1 : ℝ)) s :=
    hw'.prodMk (hasDerivAt_id s)
  have hcomp := hF.comp_hasDerivAt (f := fun s' => (w s', s')) (x := s) hcurve
  have hL0 : fderiv ℝ (coefPairU P side) (w s, s) (1, 0) = coefPairUU P side (w s, s) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  have hL1 : fderiv ℝ (coefPairU P side) (w s, s) (0, 1) = coefPairUT P side (w s, s) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  have hpair : (w', (1 : ℝ)) = w' • (1, 0) + (0, 1) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, smul_eq_mul, hL0, hL1] at hcomp
  exact hcomp
end Rev128SecondOrderBarrier
