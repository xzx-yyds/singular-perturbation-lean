import SingularPerturbation.SecondOrder.Rev128SecParamIntegralC3
import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1U
import SingularPerturbation.SecondOrder.Rev128SecQcandT2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def coefPairTT (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPairT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (0, 1)
theorem coefPairTT_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairTT P side (u, t) = deriv (fun s => coefPairT P side (u, s)) t := by
  have hd : DifferentiableWithinAt ℝ (coefPairT P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPairT_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  have h := fderivWithin_prod_apply_zero_one (s := Icc P.stateLo P.stateHi)
    (S := (univ : Set ℝ)) hu (mem_univ t) uniqueDiffWithinAt_univ hd
  rw [derivWithin_univ] at h
  exact h.symm
theorem coefPairTT_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (coefPairTT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 1
      (fderivWithin ℝ (coefPairT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (coefPairT_contDiffOn i side).fderivWithin hU (by norm_num)
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairTT_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairTT P side (u, t + P.T) = coefPairTT P side (u, t) := by
  rw [coefPairTT_eq_deriv i side hu (t := t + P.T), coefPairTT_eq_deriv i side hu (t := t)]
  exact periodic_deriv (f := fun s => coefPairT P side (u, s))
    (fun s => coefPairT_periodic i side hu s) t
theorem exists_coef_tt_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairTT P side (u, t)| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairTT P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairTT_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [periodic_reduce (f := fun s => coefPairTT P side (u, s))
    (fun s => coefPairTT_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem psiIntD_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q x t : ℝ} (hint : outer φm φp side (P.x0 t) t + q * x ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) => psiIntD P φm φp side p.2.1 p.2.2 p.1) (x, (q, t)) := by
  set φtr : ℝ → ℝ := fun s => outer φm φp side (P.x0 s) s with hφtr
  set U : ℝ × (ℝ × ℝ) → ℝ := fun p => φtr p.2.2 + p.2.1 * p.1 with hUdef
  have hu0 : U (x, (q, t)) = outer φm φp side (P.x0 t) t + q * x := by
    simp only [hUdef, hφtr]
  have hint' : U (x, (q, t)) ∈ Ioo P.stateLo P.stateHi := by rw [hu0]; exact hint
  have hφ3 : ContDiff ℝ 3 φtr := outer_trace_contDiff i side

  have hUC : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => U p) := by
    have h1 : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => φtr p.2.2) :=
      (hφ3.of_le (by norm_num)).comp (by fun_prop)
    have h2 : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => p.2.1 * p.1) := by fun_prop
    simpa only [hUdef] using h1.add h2
  have hmap : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) => (U p, p.2.2)) (x, (q, t)) :=
    (hUC.prodMk (by fun_prop : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => p.2.2))).contDiffAt

  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (U (x, (q, t)), t) := by
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨⟨hint'.1, hint'.2⟩, mem_univ t⟩) ?_
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1, mem_univ z.2⟩
  have hcU : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => coefPairU P side z) (U (x, (q, t)), t) :=
    (coefPairU_contDiffOn i side).contDiffAt hmem
  have hcT : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => coefPairT P side z) (U (x, (q, t)), t) :=
    (coefPairT_contDiffOn i side).contDiffAt hmem
  have hφ1 : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) => deriv φtr p.2.2) (x, (q, t)) :=
    ((ContDiff.deriv' (n := 2) hφ3).comp (by fun_prop : ContDiff ℝ 2
      (fun p : ℝ × (ℝ × ℝ) => p.2.2))).contDiffAt
  have hcomb : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) =>
      deriv φtr p.2.2 * coefPairU P side (U p, p.2.2) + coefPairT P side (U p, p.2.2))
      (x, (q, t)) := by
    have h1 : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) =>
        deriv φtr p.2.2 * coefPairU P side (U p, p.2.2)) (x, (q, t)) := by
      have := hφ1.mul (hcU.comp (x := (x, (q, t))) hmap)
      simpa only [Function.comp_def] using this
    have h2 : ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) =>
        coefPairT P side (U p, p.2.2)) (x, (q, t)) := by
      have := hcT.comp (x := (x, (q, t))) hmap
      simpa only [Function.comp_def] using this
    exact h1.add h2
  refine hcomb.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt U (x, (q, t)) := hUC.continuous.continuousAt
  have hopen : ∀ᶠ p in 𝓝 (x, (q, t)), U p ∈ Ioo P.stateLo P.stateHi :=
    hcont.eventually (isOpen_Ioo.mem_nhds hint')
  filter_upwards [hopen] with p hp
  simp only [psiIntD, phaseDrift, hφtr, hUdef]
  rw [← coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self hp) p.2.2]
noncomputable def Gint (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => ∫ x in (0 : ℝ)..1, psiIntD P φm φp side z.1 z.2 x
noncomputable def Gq (P : EquationData) (φm φp : Field) (side : Side) (q t : ℝ) : ℝ :=
  (fderiv ℝ (Gint P φm φp side) (q, t)) (1, 0)
noncomputable def Gt (P : EquationData) (φm φp : Field) (side : Side) (q t : ℝ) : ℝ :=
  (fderiv ℝ (Gint P φm φp side) (q, t)) (0, 1)
theorem psiIntD_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t x : ℝ} (hint : outer φm φp side (P.x0 t) t + q * x ∈ Icc P.stateLo P.stateHi) :
    psiIntD P φm φp side q (t + P.T) x = psiIntD P φm φp side q t x := by
  have hx0 : P.x0 (t + P.T) = P.x0 t := i.toInputs.h.geometry.interface_periodic t
  have hu : outer φm φp side (P.x0 (t + P.T)) (t + P.T) + q * x
      = outer φm φp side (P.x0 t) t + q * x := by
    rw [outer_trace_periodic i side t]
  have hder : deriv (fun s => outer φm φp side (P.x0 s) s) (t + P.T)
      = deriv (fun s => outer φm φp side (P.x0 s) s) t :=
    periodic_deriv (fun s => outer_trace_periodic i side s) t
  have hslice : ∀ y ∈ Icc P.stateLo P.stateHi,
      sideA P side y (P.x0 (t + P.T)) (t + P.T) 0 = sideA P side y (P.x0 t) t 0 := by
    intro y hy
    exact sideA_periodic i side (u := y) hy t
  have hpoint : (outer φm φp side (P.x0 (t + P.T)) (t + P.T) + q * x) ∈ Icc P.stateLo P.stateHi := by
    rw [hu]; exact hint
  simp only [psiIntD, phaseDrift, hder]
  rw [hu, coefPairT_periodic i side hint t,
    derivWithin_congr (s := Icc P.stateLo P.stateHi) hslice (hslice _ hint)]
theorem Gint_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {q t : ℝ}
    (hint : ∀ x ∈ Icc (0 : ℝ) 1,
      outer φm φp side (P.x0 t) t + q * x ∈ Icc P.stateLo P.stateHi) :
    Gint P φm φp side (q, t + P.T) = Gint P φm φp side (q, t) := by
  simp only [Gint]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact hx
  exact psiIntD_periodic i side (hint x hxI)
theorem Gint_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hint : ∀ x ∈ Icc (0 : ℝ) 1,
      outer φm φp side (P.x0 t) t + q * x ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 2 (Gint P φm φp side) (q, t) := by
  have hg : ∀ x ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (fun p : ℝ × (ℝ × ℝ) => psiIntD P φm φp side p.2.1 p.2.2 p.1)
        (x, (q, t)) := fun x hx => psiIntD_contDiffAt_two i side (hint x hx)
  have key := contDiffAt_unitIntegral (n := 2) (X := ℝ × ℝ)
    (g := fun x (z : ℝ × ℝ) => psiIntD P φm φp side z.1 z.2 x) (x₀ := (q, t)) hg
  exact key
theorem Gint_fderiv_contDiffAt_one (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hint : ∀ x ∈ Icc (0 : ℝ) 1,
      outer φm φp side (P.x0 t) t + q * x ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 1 (fderiv ℝ (Gint P φm φp side)) (q, t) :=
  (Gint_contDiffAt_two i side hint).fderiv_right (m := 1) (by norm_num)
theorem Gint_axis_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hint : ∀ x ∈ Icc (0 : ℝ) 1,
      outer φm φp side (P.x0 t) t + q * x ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun s => Gint P φm φp side (q, s)) (Gt P φm φp side q t) t := by
  have h := (Gint_contDiffAt_two i side hint).differentiableAt (by norm_num)
  have h2 := h.hasFDerivAt.comp_hasDerivAt (x := t)
    ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
  have hval : (fderiv ℝ (Gint P φm φp side) (q, t)) ((0 : ℝ), 1)
      = Gt P φm φp side q t := rfl
  simpa only [Function.comp_def, id_eq, hval] using h2
theorem Gint_axis_q_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hint : ∀ x ∈ Icc (0 : ℝ) 1,
      outer φm φp side (P.x0 t) t + q * x ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun s => Gint P φm φp side (s, t)) (Gq P φm φp side q t) q := by
  have h := (Gint_contDiffAt_two i side hint).differentiableAt (by norm_num)
  have h2 := h.hasFDerivAt.comp_hasDerivAt (x := q)
    ((hasDerivAt_id q).prodMk (hasDerivAt_const q t))
  have hval : (fderiv ℝ (Gint P φm φp side) (q, t)) ((1 : ℝ), 0)
      = Gq P φm φp side q t := rfl
  simpa only [Function.comp_def, id_eq, hval] using h2
end Rev128SecondOrderBarrier
