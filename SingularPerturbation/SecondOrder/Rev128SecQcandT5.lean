import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1
import SingularPerturbation.SecondOrder.Rev128SecQcandT4

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def coefPairTU (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPairT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (1, 0)
theorem coefPairTU_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (coefPairTU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 1
      (fderivWithin ℝ (coefPairT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
    have h2 : ContDiffOn ℝ 2 (coefPairT P side)
        (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := coefPairT_contDiffOn i side
    have := h2.fderivWithin hU (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    simpa only [show ((1 : ℕ) : ℕ∞ω) = 1 from rfl] using this
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairTU_eq_derivWithin (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairTU P side (u, t)
      = derivWithin (fun y => coefPairT P side (y, t)) (Icc P.stateLo P.stateHi) u := by
  have hd : DifferentiableWithinAt ℝ (coefPairT P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPairT_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  exact (fderivWithin_prod_apply_one_zero (s := Icc P.stateLo P.stateHi) (S := (univ : Set ℝ))
    hu (mem_univ t) (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu) hd).symm
theorem coefPairTU_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairTU P side (u, t + P.T) = coefPairTU P side (u, t) := by
  rw [coefPairTU_eq_derivWithin i side hu (t := t + P.T),
    coefPairTU_eq_derivWithin i side hu (t := t)]
  exact derivWithin_congr (fun y hy => coefPairT_periodic i side hy (t := t))
    (coefPairT_periodic i side hu (t := t))
theorem exists_coef_tu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairTU P side (u, t)| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairTU P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairTU_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [periodic_reduce (f := fun s => coefPairTU P side (u, s))
    (fun s => coefPairTU_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem coefSliceT_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' s : ℝ} (hw : w s ∈ Ioo P.stateLo P.stateHi) (hw' : HasDerivAt w w' s) :
    HasDerivAt (fun s' => coefPairT P side (w s', s'))
      (w' * coefPairTU P side (w s, s) + coefPairTT P side (w s, s)) s := by
  have hwIcc : w s ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hw
  have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝 (w s, s) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hw.1 hw.2) univ_mem
  have hcd : ContDiffAt ℝ 2 (coefPairT P side) (w s, s) :=
    (coefPairT_contDiffOn i side).contDiffAt hmem
  have hF : HasFDerivAt (coefPairT P side) (fderiv ℝ (coefPairT P side) (w s, s)) (w s, s) :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hcurve : HasDerivAt (fun s' => (w s', s')) (w', (1 : ℝ)) s :=
    hw'.prodMk (hasDerivAt_id s)
  have hcomp := hF.comp_hasDerivAt (f := fun s' => (w s', s')) (x := s) hcurve
  have hL0 : fderiv ℝ (coefPairT P side) (w s, s) (1, 0) = coefPairTU P side (w s, s) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  have hL1 : fderiv ℝ (coefPairT P side) (w s, s) (0, 1) = coefPairTT P side (w s, s) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  have hpair : (w', (1 : ℝ)) = w' • (1, 0) + (0, 1) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, smul_eq_mul, hL0, hL1] at hcomp
  exact hcomp
noncomputable def q0Phi2 (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ :=
  deriv (fun s => deriv (fun u => outer φm φp side (P.x0 u) u) s) t
theorem exists_outer_deriv2_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |q0Phi2 P φm φp side t| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have h3 := outer_trace_contDiff i side
  have h2 : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) (deriv (fun s => outer φm φp side (P.x0 s) s)) := by
    rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
    exact ContDiff.deriv' (h3.of_le (by norm_num))
  have hcont : Continuous (deriv (fun s => deriv (fun u => outer φm φp side (P.x0 u) u) s)) :=
    ContDiff.continuous_deriv h2 (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hper : Function.Periodic (fun s => deriv (fun u => outer φm φp side (P.x0 u) u) s) P.T :=
    periodic_deriv (outer_trace_periodic i side)
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rw [q0Phi2, periodic_reduce (f := fun s =>
    deriv (fun u => deriv (fun v => outer φm φp side (P.x0 v) v) u) s)
    (periodic_deriv hper) t]
  exact (hM _ (periodic_offset_mem hT t)).trans (le_max_left _ _)
noncomputable def gCurveDD (P : EquationData) (φm φp : Field) (side : Side)
    (qs qd : ℝ → ℝ) (s x : ℝ) : ℝ :=
  q0Phi2 P φm φp side s
      * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 s) s + qs s * x)
    + deriv (fun s' => outer φm φp side (P.x0 s') s') s
        * ((deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
            * coefPairUU P side (outer φm φp side (P.x0 s) s + qs s * x, s)
          + coefPairUT P side (outer φm φp side (P.x0 s) s + qs s * x, s))
    + ((deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
        * coefPairTU P side (outer φm φp side (P.x0 s) s + qs s * x, s)
      + coefPairTT P side (outer φm φp side (P.x0 s) s + qs s * x, s))
theorem psiIntD_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {qs qd : ℝ → ℝ} {s x : ℝ}
    (hw : outer φm φp side (P.x0 s) s + qs s * x ∈ Ioo P.stateLo P.stateHi)
    (hqs : HasDerivAt qs (qd s) s) :
    HasDerivAt (fun s' => psiIntD P φm φp side (qs s') s' x)
      (gCurveDD P φm φp side qs qd s x) s := by
  have hwfun : HasDerivAt (fun s' => outer φm φp side (P.x0 s') s' + qs s' * x)
      (deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x) s :=
    (((outer_trace_contDiff i side).differentiable (by norm_num) s).hasDerivAt).add
      (hqs.mul_const x)
  have hφ'der : HasDerivAt (fun s' => deriv (fun u => outer φm φp side (P.x0 u) u) s')
      (q0Phi2 P φm φp side s) s := by
    have h3 := outer_trace_contDiff i side
    have h2 : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1)
        (deriv (fun s => outer φm φp side (P.x0 s) s)) := by
      rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
      exact ContDiff.deriv' (h3.of_le (by norm_num))
    simpa only [q0Phi2] using (h2.differentiable (by norm_num) s).hasDerivAt
  have hU : HasDerivAt (fun s' => derivWithin (fun y => sideA P side y (P.x0 s') s' 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 s') s' + qs s' * x))
      ((deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
        * coefPairUU P side (outer φm φp side (P.x0 s) s + qs s * x, s)
        + coefPairUT P side (outer φm φp side (P.x0 s) s + qs s * x, s)) s := by
    refine (coefSliceU_hasDerivAt (p₀ := p₀) i side (w := fun s' =>
      outer φm φp side (P.x0 s') s' + qs s' * x) hw hwfun).congr_of_eventuallyEq ?_
    filter_upwards [hwfun.continuousAt.eventually (Icc_mem_nhds hw.1 hw.2)] with s' hs'
    exact (coefPairU_eq_derivWithin i side hs' s').symm
  have hT := coefSliceT_hasDerivAt (p₀ := p₀) i side (w := fun s' =>
    outer φm φp side (P.x0 s') s' + qs s' * x) hw hwfun
  have htot := (hφ'der.mul hU).add hT
  have hfun : (fun s' => deriv (fun u => outer φm φp side (P.x0 u) u) s'
        * derivWithin (fun y => sideA P side y (P.x0 s') s' 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 s') s' + qs s' * x)
      + coefPairT P side (outer φm φp side (P.x0 s') s' + qs s' * x, s'))
      = fun s' => psiIntD P φm φp side (qs s') s' x := by
    funext s'
    simp only [psiIntD, phaseDrift]
  rw [← hfun]
  exact htot
noncomputable def QcandCurve (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ : ℝ) : ℝ → ℝ :=
  fun s => QcandField P φm φp p₀ side ξ s
noncomputable def V1curve (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ : ℝ) : ℝ → ℝ :=
  fun s => V1fun P φm φp p₀ side (ξ, s)
theorem QcandCurve_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) (s : ℝ) :
    HasDerivAt (QcandCurve P φm φp p₀ side ξ) (V1curve P φm φp p₀ side ξ s) s :=
  QcandField_hasDerivAt_t i side hξ
theorem coefCurve_mapsTo (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hq : outer φm φp side (P.x0 t) t + q ∈ Ioo P.stateLo P.stateHi) :
    MapsTo (fun x : ℝ => (outer φm φp side (P.x0 t) t + q * x, t))
      ([[(0 : ℝ), 1]]) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hconv : (1 - x) * outer φm φp side (P.x0 t) t
      + x * (outer φm φp side (P.x0 t) t + q) = outer φm φp side (P.x0 t) t + q * x := by ring
  have ha := outer_mem_Icc i side t
  have hb : outer φm φp side (P.x0 t) t + q ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hq
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ x := by linarith [hx.1]
  have hmem : outer φm φp side (P.x0 t) t + q * x ∈ Icc P.stateLo P.stateHi := by
    rw [← hconv]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ha.1 h1, mul_le_mul_of_nonneg_left hb.1 h2],
      by nlinarith [mul_le_mul_of_nonneg_left ha.2 h1, mul_le_mul_of_nonneg_left hb.2 h2]⟩
  exact ⟨hmem, mem_univ t⟩
theorem exists_gCurveDD_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ξ t x : ℝ), ξ ∈ layerDomain side → x ∈ Ι (0 : ℝ) 1 →
      |gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
        (V1curve P φm φp p₀ side ξ) t x| ≤ M := by
  obtain ⟨M1, hM1, hb1⟩ := exists_coef_deriv_bound i side
  obtain ⟨M2, hM2, hb2⟩ := exists_coef_deriv2_bound i side
  obtain ⟨Mut, hMut, hbut⟩ := exists_coef_ut_bound i side
  obtain ⟨Mtu, hMtu, hbtu⟩ := exists_coef_tu_bound i side
  obtain ⟨Mtt, hMtt, hbtt⟩ := exists_coef_tt_bound i side
  obtain ⟨Mf, hMf, hbf⟩ := exists_outer_deriv_bound i side
  obtain ⟨Mf2, hMf2, hbf2⟩ := exists_outer_deriv2_bound i side
  obtain ⟨Cv, κv, hCv, hκv, hv1⟩ := exists_QcandField_t_tail (p₀ := p₀) i
  refine ⟨Mf2 * M1 + Mf * ((Mf + Cv) * M2 + Mut) + ((Mf + Cv) * Mtu + Mtt), by positivity, ?_⟩
  intro ξ t x hξ hx
  have ht := i.tr.in_interval t
  have hamp : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ
  have hIoo : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x
      ∈ Ioo P.stateLo P.stateHi := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hconv : (1 - x) * outer φm φp side (P.x0 t) t
        + x * (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t)
        = outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x := by ring
    rw [← hconv]
    exact convex_mem_Ioo (outer_mem_Icc i side t) hamp hx.1 hx.2
  have hIcc := Ioo_subset_Icc_self hIoo
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hv1b : |V1curve P φm φp p₀ side ξ t| ≤ Cv := by
    have h := hv1 side ξ t hξ
    have h2 : Real.exp (-κv * |ξ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg ξ; nlinarith [hκv])
    calc |V1curve P φm φp p₀ side ξ t|
        = |deriv (fun r => QcandField P φm φp p₀ side ξ r) t| := by
          rw [V1curve, V1fun_eq_deriv (p₀ := p₀) i side hξ]
      _ ≤ Cv * Real.exp (-κv * |ξ|) := h
      _ ≤ Cv * 1 := mul_le_mul_of_nonneg_left h2 hCv.le
      _ = Cv := mul_one Cv
  have hwp : |deriv (fun s' => outer φm φp side (P.x0 s') s') t
      + V1curve P φm φp p₀ side ξ t * x| ≤ Mf + Cv := by
    refine (abs_add_le _ _).trans (add_le_add (hbf t) ?_)
    calc |V1curve P φm φp p₀ side ξ t * x|
        = |V1curve P φm φp p₀ side ξ t| * |x| := abs_mul _ _
      _ ≤ Cv * 1 := mul_le_mul hv1b hx1 (abs_nonneg _) hCv.le
      _ = Cv := mul_one Cv
  have hnn : 0 ≤ Mf + Cv := by linarith
  have hAu := hb1 t _ hIcc
  have hUU : |coefPairUU P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)| ≤ M2 := by
    have h := hb2 t _ hIcc
    rwa [← coefPairUU_eq_derivWithin i side hIcc t] at h
  have hUT := hbut t _ hIcc
  have hTU := hbtu t _ hIcc
  have hTT := hbtt t _ hIcc
  have hφ' := hbf t
  have hφ'' := hbf2 t
  rw [gCurveDD]
  have h1 : |q0Phi2 P φm φp side t * derivWithin (fun y => sideA P side y (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi)
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x)| ≤ Mf2 * M1 := by
    rw [abs_mul]
    exact mul_le_mul hφ'' hAu (abs_nonneg _) hMf2
  have h2 : |deriv (fun s' => outer φm φp side (P.x0 s') s') t
      * ((deriv (fun s' => outer φm φp side (P.x0 s') s') t
          + V1curve P φm φp p₀ side ξ t * x)
          * coefPairUU P side
              (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)
        + coefPairUT P side
            (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t))|
      ≤ Mf * ((Mf + Cv) * M2 + Mut) := by
    rw [abs_mul]
    have hinner : |(deriv (fun s' => outer φm φp side (P.x0 s') s') t
          + V1curve P φm φp p₀ side ξ t * x)
          * coefPairUU P side
              (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)
        + coefPairUT P side
            (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)|
        ≤ (Mf + Cv) * M2 + Mut := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hUT)
      rw [abs_mul]
      exact mul_le_mul hwp hUU (abs_nonneg _) hnn
    exact mul_le_mul hφ' hinner (abs_nonneg _) hMf
  have h3 : |(deriv (fun s' => outer φm φp side (P.x0 s') s') t
        + V1curve P φm φp p₀ side ξ t * x)
        * coefPairTU P side
            (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)
      + coefPairTT P side
          (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)|
      ≤ (Mf + Cv) * Mtu + Mtt := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hTT)
    rw [abs_mul]
    exact mul_le_mul hwp hTU (abs_nonneg _) hnn
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _ |>.trans (add_le_add h1 h2)) h3)
theorem DGint_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..1,
        psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s) s x)
      (∫ x in (0 : ℝ)..1,
        gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ) (V1curve P φm φp p₀ side ξ) t x) t := by
  obtain ⟨Mbd, hMbd, hbdd⟩ := exists_gCurveDD_bound (p₀ := p₀) i side
  have ht := i.tr.in_interval t
  have hamp : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ

  have hqs_t : HasDerivAt (QcandCurve P φm φp p₀ side ξ) (V1curve P φm φp p₀ side ξ t) t :=
    QcandCurve_hasDerivAt (p₀ := p₀) i side hξ t
  have hqd_cont : ContinuousAt (V1curve P φm φp p₀ side ξ) t := by
    have h2 : ContDiffAt ℝ 2 (V1fun P φm φp p₀ side) (ξ, t) :=
      V1fun_contDiffAt_two (p₀ := p₀) i side hξ
    have hc : ContinuousAt (V1fun P φm φp p₀ side) (ξ, t) := h2.continuousAt
    have hcurve : ContinuousAt (fun s : ℝ => (ξ, s)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hc.comp (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
  have hpath_cont : ContinuousAt
      (fun s => outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s) t :=
    ((outer_trace_contDiff i side).continuous.continuousAt).add hqs_t.continuousAt
  have hev1 : ∀ᶠ s in 𝓝 t,
      outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s ∈ Ioo P.stateLo P.stateHi :=
    hpath_cont.eventually (Ioo_mem_nhds hamp.1 hamp.2)
  have hev2 : ∀ᶠ s in 𝓝 t,
      |V1curve P φm φp p₀ side ξ s| < |V1curve P φm φp p₀ side ξ t| + 1 :=
    hqd_cont.abs.eventually (Iio_mem_nhds (by
      have := abs_nonneg (V1curve P φm φp p₀ side ξ t); linarith))
  have hev : ∀ᶠ s in 𝓝 t,
      (outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s ∈ Ioo P.stateLo P.stateHi) ∧
      |V1curve P φm φp p₀ side ξ s| < |V1curve P φm φp p₀ side ξ t| + 1 := hev1.and hev2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hδball : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hpath : ∀ s ∈ Metric.ball t δ,
      outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s ∈ Ioo P.stateLo P.stateHi :=
    fun s hs => (hball hs).1
  have hint : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s * x ∈ Ioo P.stateLo P.stateHi := by
    intro x hx s hs
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hsq := hpath s hs
    have hconv : (1 - x) * outer φm φp side (P.x0 s) s
        + x * (outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s)
        = outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s * x := by ring
    rw [← hconv]
    exact convex_mem_Ioo (outer_mem_Icc i side s) hsq hx.1 hx.2

  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun s' => psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s') s' x)
        (gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
          (V1curve P φm φp p₀ side ξ) s x) s := by
    refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
    exact psiIntD_comp_hasDerivAt (p₀ := p₀) i side (hint x hx s hs)
      (QcandCurve_hasDerivAt (p₀ := p₀) i side hξ s)

  have hbound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ s ∈ Metric.ball t δ,
      ‖gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
        (V1curve P φm φp p₀ side ξ) s x‖ ≤ Mbd := by
    refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
    rw [Real.norm_eq_abs]
    exact hbdd ξ s x hξ hx

  have hcurveCont : ∀ s : ℝ, ContinuousOn (fun x : ℝ =>
      (outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s * x, s))
      ([[(0 : ℝ), 1]]) := fun s => by fun_prop
  have hmaps : ∀ s : ℝ, MapsTo (fun x : ℝ =>
      (outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s * x, s))
      ([[(0 : ℝ), 1]]) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := fun s =>
    coefCurve_mapsTo (p₀ := p₀) i side
      (Q0cand_amp_mem i (i.tr.in_interval s).1 (i.tr.in_interval s).2 hξ)
  have hval : ∀ s : ℝ, (fun x => psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s) s x)
      = fun x => (deriv (fun s' => outer φm φp side (P.x0 s') s') s
          * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 s) s + QcandCurve P φm φp p₀ side ξ s * x)
        + coefPairT P side (outer φm φp side (P.x0 s) s
            + QcandCurve P φm φp p₀ side ξ s * x, s)) := fun s => by
    funext x
    simp only [psiIntD, phaseDrift]
  have hmono : Ι (0 : ℝ) 1 ⊆ [[(0 : ℝ), 1]] := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hFcontOn : ∀ s : ℝ, ContinuousOn (fun x =>
      psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s) s x) ([[(0 : ℝ), 1]]) := by
    intro s
    rw [hval s]
    refine (continuousOn_const.mul ?_).add ?_
    · refine ((coefPairU_contDiffOn i side).continuousOn.comp
        (hcurveCont s) (hmaps s)).congr (fun x hx => ?_)
      exact (coefPairU_eq_derivWithin i side ((hmaps s) hx).1 s).symm
    · exact (coefPairT_contDiffOn i side).continuousOn.comp (hcurveCont s) (hmaps s)

  have hU_contOn : ContinuousOn
      (fun x => derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x)) ([[(0 : ℝ), 1]]) := by
    refine ((coefPairU_contDiffOn i side).continuousOn.comp
      (hcurveCont t) (hmaps t)).congr (fun x hx => ?_)
    exact (coefPairU_eq_derivWithin i side ((hmaps t) hx).1 t).symm
  have hUU_contOn : ContinuousOn (fun x => coefPairUU P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)) ([[(0 : ℝ), 1]]) :=
    (coefPairUU_contDiffOn i side).continuousOn.comp (hcurveCont t) (hmaps t)
  have hUT_contOn : ContinuousOn (fun x => coefPairUT P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)) ([[(0 : ℝ), 1]]) :=
    (coefPairUT_contDiffOn i side).continuousOn.comp (hcurveCont t) (hmaps t)
  have hTU_contOn : ContinuousOn (fun x => coefPairTU P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)) ([[(0 : ℝ), 1]]) :=
    (coefPairTU_contDiffOn i side).continuousOn.comp (hcurveCont t) (hmaps t)
  have hTT_contOn : ContinuousOn (fun x => coefPairTT P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)) ([[(0 : ℝ), 1]]) :=
    (coefPairTT_contDiffOn i side).continuousOn.comp (hcurveCont t) (hmaps t)
  have hwp_contOn : ContinuousOn (fun x => deriv (fun s' => outer φm φp side (P.x0 s') s') t
      + V1curve P φm φp p₀ side ξ t * x) ([[(0 : ℝ), 1]]) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hD_contOnIcc : ContinuousOn
      (gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
        (V1curve P φm φp p₀ side ξ) t) ([[(0 : ℝ), 1]]) := by
    have hA : ContinuousOn (fun x => q0Phi2 P φm φp side t
        * derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x))
        ([[(0 : ℝ), 1]]) := continuousOn_const.mul hU_contOn
    have hB : ContinuousOn (fun x => deriv (fun s' => outer φm φp side (P.x0 s') s') t
        * ((deriv (fun s' => outer φm φp side (P.x0 s') s') t
              + V1curve P φm φp p₀ side ξ t * x)
            * coefPairUU P side
                (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)
          + coefPairUT P side
              (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)))
        ([[(0 : ℝ), 1]]) :=
      continuousOn_const.mul ((hwp_contOn.mul hUU_contOn).add hUT_contOn)
    have hC : ContinuousOn (fun x => (deriv (fun s' => outer φm φp side (P.x0 s') s') t
          + V1curve P φm φp p₀ side ξ t * x)
        * coefPairTU P side
            (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t)
      + coefPairTT P side
          (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t))
        ([[(0 : ℝ), 1]]) := (hwp_contOn.mul hTU_contOn).add hTT_contOn
    exact (hA.add hB).add hC
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (x₀ := t) (s := Metric.ball t δ)
    (F := fun s x => psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s) s x)
    (F' := fun s x => gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
      (V1curve P φm φp p₀ side ξ) s x)
    (bound := fun _ => Mbd) hδball
    (Filter.Eventually.of_forall fun s =>
      ((hFcontOn s).mono hmono).aestronglyMeasurable measurableSet_uIoc)
    ((hFcontOn t).intervalIntegrable)
    ((hD_contOnIcc.mono hmono).aestronglyMeasurable measurableSet_uIoc)
    hbound
    intervalIntegrable_const
    hdiff
  exact hmain.2
theorem hint_amp (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {ξ t x : ℝ}
    (hamp : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi)
    (hx : x ∈ Ι (0 : ℝ) 1) :
    outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x ∈ Ioo P.stateLo P.stateHi := by
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hconv : (1 - x) * outer φm φp side (P.x0 t) t
      + x * (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t)
      = outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x := by ring
  rw [← hconv]
  exact convex_mem_Ioo (outer_mem_Icc i side t) hamp hx.1 hx.2
theorem exists_psiIntD_int_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ξ t : ℝ), ξ ∈ layerDomain side →
      |∫ x in (0 : ℝ)..1, psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x| ≤ M := by
  obtain ⟨M1, hM1, hb1⟩ := exists_coef_deriv_bound i side
  obtain ⟨Mf, hMf, hbf⟩ := exists_outer_deriv_bound i side
  obtain ⟨MT, hMT, hbT⟩ := exists_coef_t_bound i side
  refine ⟨Mf * M1 + MT, by positivity, fun ξ t hξ => ?_⟩
  have ht := i.tr.in_interval t
  have hamp : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ
  have hmap : MapsTo (fun x : ℝ =>
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t))
      (Ι (0 : ℝ) 1) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
    intro x hx
    exact ⟨Ioo_subset_Icc_self (hint_amp (p₀ := p₀) i side (ξ := ξ) hamp hx),
      mem_univ t⟩
  have hbd : ∀ x ∈ Ι (0 : ℝ) 1,
      ‖psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x‖ ≤ Mf * M1 + MT := by
    intro x hx
    have hIcc : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x
        ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self (hint_amp i side (ξ := ξ) hamp hx)
    rw [Real.norm_eq_abs]
    have he : psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x
        = deriv (fun s' => outer φm φp side (P.x0 s') s') t
          * derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x)
          + coefPairT P side
              (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t * x, t) := by
      simp only [psiIntD, phaseDrift]
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul (hbf t) (hb1 t _ hIcc) (abs_nonneg _) hMf)
      (hbT t _ hIcc))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t) (C := Mf * M1 + MT)
    (a := (0 : ℝ)) (b := 1) hbd
  calc |∫ x in (0 : ℝ)..1, psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x|
      = ‖∫ x in (0 : ℝ)..1, psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ (Mf * M1 + MT) * |(1 : ℝ) - 0| := h
    _ = Mf * M1 + MT := by norm_num
theorem q0R_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => q0R P φm φp side (p₀ s) ξ s)
      ((V1curve P φm φp p₀ side ξ t
            * ∫ x in (0 : ℝ)..1,
                psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x)
        + QcandCurve P φm φp p₀ side ξ t
          * ∫ x in (0 : ℝ)..1,
              gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
                (V1curve P φm φp p₀ side ξ) t x) t := by
  have hq : HasDerivAt (QcandCurve P φm φp p₀ side ξ) (V1curve P φm φp p₀ side ξ t) t :=
    QcandCurve_hasDerivAt (p₀ := p₀) i side hξ t
  have hG := DGint_hasDerivAt (p₀ := p₀) i side (t := t) hξ
  have h := hq.mul hG
  have hfun : (fun s => q0R P φm φp side (p₀ s) ξ s)
      = QcandCurve P φm φp p₀ side ξ * fun s => ∫ x in (0 : ℝ)..1,
          psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ s) s x := by
    funext s
    simp only [q0R, QcandCurve, QcandField, Pi.mul_apply]
  rw [hfun]
  exact h
theorem exists_q0R_t_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ MP MG : ℝ, 0 ≤ MP ∧ 0 ≤ MG ∧ ∀ (ξ t : ℝ), ξ ∈ layerDomain side →
      |deriv (fun s => q0R P φm φp side (p₀ s) ξ s) t|
        ≤ MP * |V1curve P φm φp p₀ side ξ t|
          + MG * |QcandCurve P φm φp p₀ side ξ t| := by
  obtain ⟨MI, hMI, hIb⟩ := exists_psiIntD_int_bound (p₀ := p₀) i side
  obtain ⟨MG, hMG, hGb⟩ := exists_gCurveDD_bound (p₀ := p₀) i side
  refine ⟨MI + 1, MG + 1, by positivity, by positivity, fun ξ t hξ => ?_⟩
  rw [(q0R_hasDerivAt_t (p₀ := p₀) i side hξ).deriv]
  have hI := hIb ξ t hξ
  have hD : |∫ x in (0 : ℝ)..1,
      gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
        (V1curve P φm φp p₀ side ξ) t x| ≤ MG := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
        (V1curve P φm φp p₀ side ξ) t) (C := MG) (a := (0 : ℝ)) (b := 1)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hGb ξ t x hξ hx)
    calc |∫ x in (0 : ℝ)..1, gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
          (V1curve P φm φp p₀ side ξ) t x|
        = ‖∫ x in (0 : ℝ)..1, gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
            (V1curve P φm φp p₀ side ξ) t x‖ := by rw [Real.norm_eq_abs]
      _ ≤ MG * |(1 : ℝ) - 0| := h
      _ = MG := by norm_num
  have h1 : |V1curve P φm φp p₀ side ξ t
      * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x|
      ≤ (MI + 1) * |V1curve P φm φp p₀ side ξ t| := by
    rw [abs_mul]
    calc |V1curve P φm φp p₀ side ξ t|
          * |∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (QcandCurve P φm φp p₀ side ξ t) t x|
        ≤ |V1curve P φm φp p₀ side ξ t| * MI :=
          mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ ≤ |V1curve P φm φp p₀ side ξ t| * (MI + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (MI + 1) * |V1curve P φm φp p₀ side ξ t| := by ring
  have h2 : |QcandCurve P φm φp p₀ side ξ t
      * ∫ x in (0 : ℝ)..1, gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
          (V1curve P φm φp p₀ side ξ) t x|
      ≤ (MG + 1) * |QcandCurve P φm φp p₀ side ξ t| := by
    rw [abs_mul]
    calc |QcandCurve P φm φp p₀ side ξ t|
          * |∫ x in (0 : ℝ)..1, gCurveDD P φm φp side (QcandCurve P φm φp p₀ side ξ)
              (V1curve P φm φp p₀ side ξ) t x|
        ≤ |QcandCurve P φm φp p₀ side ξ t| * MG :=
          mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _ ≤ |QcandCurve P φm φp p₀ side ξ t| * (MG + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (MG + 1) * |QcandCurve P φm φp p₀ side ξ t| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
theorem exists_V1fun_psi_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d) (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |V1fun P φm φp p₀ side (ξ, t)|
        ≤ (M₀ + M₁ * (1 + |ξ|))
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
  obtain ⟨MFm, hMFm0, hMFm⟩ := exists_outer_deriv_bound i .minus
  obtain ⟨MFp, hMFp0, hMFp⟩ := exists_outer_deriv_bound i .plus
  obtain ⟨MPm, hMPm0, hMPm⟩ := exists_psiTilde_t_bound i .minus
  obtain ⟨MPp, hMPp0, hMPp⟩ := exists_psiTilde_t_bound i .plus
  obtain ⟨Cm, hCm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨Cp, hCp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  obtain ⟨B, hB, hBd⟩ := p0_deriv_bound i (contDiff_p0 i)
  obtain ⟨Cv, κv, hCv, hκv, hvP⟩ := exists_familyP_Q0cand_tail i hq hq' hgap hd htube hPhi
  set κe : ℝ := min Cm Cp with hκedef
  have hκe0 : 0 < κe := lt_min hCm hCp
  set MF : ℝ := max MFm MFp with hMFdef
  set MP : ℝ := max MPm MPp with hMPdef
  have hMP0 : 0 ≤ MP := le_trans hMPm0 (le_max_left _ _)
  refine ⟨(MF + B * Cv) / d, MP / κe, by positivity, by positivity, ?_⟩
  have rot1 : ∀ (t u : ℝ), phiTrace P φm φp .minus t < u → u ≤ pmTrace P φm φp .minus t →
      κe * (u - phiTrace P φm φp .minus t)
        ≤ Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_left _ _) (hrm t u h1 h2) h1
  have rot2 : ∀ (t u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      κe * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_right _ _) (hrp t u h1 h2) h1
  have hMP1 : ∀ kk t' : ℝ, outer φm φp .minus (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s' => psiTilde P φm φp .minus kk s') t'| ≤ MP * |kk| := by
    intro kk t' hh
    refine (hMPm kk t' hh).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hMP2 : ∀ kk t' : ℝ, outer φm φp .plus (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s' => psiTilde P φm φp .plus kk s') t'| ≤ MP * |kk| := by
    intro kk t' hh
    refine (hMPp kk t' hh).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

  have hsideM : ∀ (ξ t : ℝ), ξ ∈ layerDomain .minus →
      |V1fun P φm φp p₀ .minus (ξ, t)|
        ≤ (((MF + B * Cv) / d) + (MP / κe) * (1 + |ξ|))
            * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) ξ t (p₀ t)| := by
    intro ξ t hξ
    have hpr : |p₀ t - p₀ t| < r := by simpa using hr
    have hzero : |p₀ t - p₀ t| < min r (min (q / 2) (q' / 2)) := by
      rw [sub_self, abs_zero]; exact lt_min hr (lt_min (by linarith) (by linarith))
    have hzero2 : |p₀ t - p₀ t| < min (q / 2) (q' / 2) := by
      rw [sub_self, abs_zero]; exact lt_min (by linarith) (by linarith)
    have hlo := (htube t (p₀ t) hpr).1
    have hhi := (htube t (p₀ t) hpr).2
    have habs := Q0cand_abs_le_of_ratio i .minus hκe0 rot1 hq hq' hgap htube
    have hψpos : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t) :=
      fun s hs => familyXi_Q0cand_pos i hq hq' hgap htube hzero .minus hs
    have hQle : ∀ s ∈ Iic (0 : ℝ),
        |Q0cand P φm φp .minus s t (p₀ t)|
          ≤ familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t) / κe := by
      intro s hs
      rw [le_div_iff₀ hκe0, mul_comm]
      exact habs t (p₀ t) hzero s hs
    have hRle : ∀ s ∈ Iic (0 : ℝ), |q0R P φm φp .minus (p₀ t) s t|
        ≤ (MP / κe) * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t)| := by
      intro s hs
      have hb := q0R_abs_le i .minus (MP := MP) hMP1
        (Q0cand_amp_mem i (side := .minus) hlo hhi hs)
      calc |q0R P φm φp .minus (p₀ t) s t|
          ≤ MP * |Q0cand P φm φp .minus s t (p₀ t)| := hb
        _ ≤ MP * (familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t) / κe) :=
            mul_le_mul_of_nonneg_left (hQle s hs) hMP0
        _ = (MP / κe) * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t)| := by
            rw [abs_of_pos (hψpos s hs)]; ring
    have hdv : ∀ s ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun y => V1fun P φm φp p₀ .minus (y, t))
          (coefPair P .minus (outer φm φp .minus (P.x0 t) t
              + Q0cand P φm φp .minus s t (p₀ t), t)
            * V1fun P φm φp p₀ .minus (s, t) + q0R P φm φp .minus (p₀ t) s t) (Iic 0) s :=
      fun s hs => V1fun_xi_ode (p₀ := p₀) i .minus hr htube hs
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .minus) (Q0cand P φm φp .minus) y t (p₀ t))
        (coefPair P .minus (outer φm φp .minus (P.x0 t) t
            + Q0cand P φm φp .minus s t (p₀ t), t)
          * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t)) (Iic 0) s := by
      intro s hs
      have hx := (Q0cand_familyClass i htube .minus).has_xixi s t (p₀ t) hs hpr
      have hode := Q0cand_ode i .minus s t (p₀ t) hs hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .minus) hlo hhi hs
      have hA : sideA P .minus (outer φm φp .minus (P.x0 t) t
            + Q0cand P φm φp .minus s t (p₀ t)) (P.x0 t) t 0
          = coefPair P .minus (outer φm φp .minus (P.x0 t) t
              + Q0cand P φm φp .minus s t (p₀ t), t) := by
        rw [coefPair_eq_sideCoeff P .minus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      exact hx
    have hM0' : |V1fun P φm φp p₀ .minus (0, t)|
        ≤ ((MF + B * Cv) / d)
            * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t)| := by
      have h1 : |deriv (fun s => outer φm φp .minus (P.x0 s) s) t| ≤ MF :=
        le_trans (hMFm t) (le_max_left _ _)
      have h2p : |deriv p₀ t * familyP (Q0cand P φm φp .minus) 0 t (p₀ t)| ≤ B * Cv := by
        rw [abs_mul]
        refine mul_le_mul (hBd t) ?_ (abs_nonneg _) hB
        have h := hvP .minus t 0 (p₀ t) (layerDomain_zero .minus) hpr hzero2 0 (by norm_num)
        simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
        have hfun : familyJet (layerDomain .minus) (familyP (Q0cand P φm φp .minus)) 0 0 0
            0 t (p₀ t) = familyP (Q0cand P φm φp .minus) 0 t (p₀ t) := by simp [familyJet]
        rwa [hfun] at h
      have hbq : |V1fun P φm φp p₀ .minus (0, t)| ≤ MF + B * Cv := by
        have hq0 := q0T_boundary i .minus hlo hhi
        have he : V1fun P φm φp p₀ .minus (0, t)
            = deriv p₀ t * familyP (Q0cand P φm φp .minus) 0 t (p₀ t)
              - deriv (fun s => outer φm φp .minus (P.x0 s) s) t := by
          simp only [V1fun, hq0]; ring
        rw [he]
        calc |deriv p₀ t * familyP (Q0cand P φm φp .minus) 0 t (p₀ t)
              - deriv (fun s => outer φm φp .minus (P.x0 s) s) t|
            ≤ |deriv p₀ t * familyP (Q0cand P φm φp .minus) 0 t (p₀ t)|
                + |deriv (fun s => outer φm φp .minus (P.x0 s) s) t| := abs_sub _ _
          _ ≤ B * Cv + MF := add_le_add h2p h1
          _ = MF + B * Cv := by ring
      have hΦ := hPhi .minus t (p₀ t) hpr
      have hψ0pos : 0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t) :=
        lt_of_lt_of_le hd hΦ
      have h2 : MF + B * Cv
          ≤ ((MF + B * Cv) / d)
              * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t) := by
        have h3 : (MF + B * Cv) / d * d = MF + B * Cv := by field_simp
        calc MF + B * Cv = (MF + B * Cv) / d * d := h3.symm
          _ ≤ (MF + B * Cv) / d
              * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t) :=
              mul_le_mul_of_nonneg_left hΦ (by positivity)
      rw [abs_of_pos hψ0pos]
      exact hbq.trans h2
    have hres := abs_ratio_le_of_ode_within (k := 0)
      (M₀ := (MF + B * Cv) / d) (M₁ := MP / κe) hdv hdψ
      (q0R_continuousOn i .minus (htube t (p₀ t) hpr))
      (ne_of_gt (hψpos 0 (mem_Iic.mpr le_rfl))) (fun s hs => ne_of_gt (hψpos s hs))
      hM0' (by positivity)
      (fun s hs => by simpa only [pow_zero, mul_one] using hRle s hs) ξ hξ
    simpa only [Nat.zero_add, pow_one] using hres

  have hsideP : ∀ (ξ t : ℝ), ξ ∈ layerDomain .plus →
      |V1fun P φm φp p₀ .plus (ξ, t)|
        ≤ (((MF + B * Cv) / d) + (MP / κe) * (1 + |ξ|))
            * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) ξ t (p₀ t)| := by
    intro ξ t hξ
    have hpr : |p₀ t - p₀ t| < r := by simpa using hr
    have hzero : |p₀ t - p₀ t| < min r (min (q / 2) (q' / 2)) := by
      rw [sub_self, abs_zero]; exact lt_min hr (lt_min (by linarith) (by linarith))
    have hzero2 : |p₀ t - p₀ t| < min (q / 2) (q' / 2) := by
      rw [sub_self, abs_zero]; exact lt_min (by linarith) (by linarith)
    have hlo := (htube t (p₀ t) hpr).1
    have hhi := (htube t (p₀ t) hpr).2
    have hs0 : (0 : ℝ) ≤ ξ := hξ
    have habs := Q0cand_abs_le_of_ratio i .plus hκe0 rot2 hq hq' hgap htube
    have hψpos' : ∀ s ∈ Ici (0 : ℝ),
        0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t) :=
      fun s hs => familyXi_Q0cand_pos i hq hq' hgap htube hzero .plus hs
    have hQle' : ∀ s ∈ Ici (0 : ℝ),
        |Q0cand P φm φp .plus s t (p₀ t)|
          ≤ familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t) / κe := by
      intro s hs
      rw [le_div_iff₀ hκe0, mul_comm]
      exact habs t (p₀ t) hzero s hs
    have hRle : ∀ s ∈ Ici (0 : ℝ), |q0R P φm φp .plus (p₀ t) s t|
        ≤ (MP / κe) * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t)| := by
      intro s hs
      have hb := q0R_abs_le i .plus (MP := MP) hMP2
        (Q0cand_amp_mem i (side := .plus) hlo hhi hs)
      calc |q0R P φm φp .plus (p₀ t) s t|
          ≤ MP * |Q0cand P φm φp .plus s t (p₀ t)| := hb
        _ ≤ MP * (familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t) / κe) :=
            mul_le_mul_of_nonneg_left (hQle' s hs) hMP0
        _ = (MP / κe) * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t)| := by
            rw [abs_of_pos (hψpos' s hs)]; ring
    have hdv : ∀ s ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun y => V1fun P φm φp p₀ .plus (-y, t))
          ((-coefPair P .plus (outer φm φp .plus (P.x0 t) t
              + Q0cand P φm φp .plus (-s) t (p₀ t), t))
            * V1fun P φm φp p₀ .plus (-s, t) + (-q0R P φm φp .plus (p₀ t) (-s) t)) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      have hbase := V1fun_xi_ode (p₀ := p₀) i .plus hr htube (t := t) hs'
      have hrefl := hasDerivWithinAt_neg_comp_neg hbase
      refine hrefl.congr_deriv ?_
      simp only [Acoef]
      ring
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-y) t (p₀ t))
        ((-coefPair P .plus (outer φm φp .plus (P.x0 t) t
            + Q0cand P φm φp .plus (-s) t (p₀ t), t))
          * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t)) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      have hx := (Q0cand_familyClass i htube .plus).has_xixi (-s) t (p₀ t) hs' hpr
      have hode := Q0cand_ode i .plus (-s) t (p₀ t) hs' hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .plus) hlo hhi hs'
      have hA : sideA P .plus (outer φm φp .plus (P.x0 t) t
            + Q0cand P φm φp .plus (-s) t (p₀ t)) (P.x0 t) t 0
          = coefPair P .plus (outer φm φp .plus (P.x0 t) t
              + Q0cand P φm φp .plus (-s) t (p₀ t), t) := by
        rw [coefPair_eq_sideCoeff P .plus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      have hrefl := hasDerivWithinAt_neg_comp_neg hx
      refine hrefl.congr_deriv ?_
      ring
    have hM0' : |V1fun P φm φp p₀ .plus (0, t)|
        ≤ ((MF + B * Cv) / d)
            * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t)| := by
      have h1 : |deriv (fun s => outer φm φp .plus (P.x0 s) s) t| ≤ MF :=
        le_trans (hMFp t) (le_max_right _ _)
      have h2p : |deriv p₀ t * familyP (Q0cand P φm φp .plus) 0 t (p₀ t)| ≤ B * Cv := by
        rw [abs_mul]
        refine mul_le_mul (hBd t) ?_ (abs_nonneg _) hB
        have h := hvP .plus t 0 (p₀ t) (layerDomain_zero .plus) hpr hzero2 0 (by norm_num)
        simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
        have hfun : familyJet (layerDomain .plus) (familyP (Q0cand P φm φp .plus)) 0 0 0
            0 t (p₀ t) = familyP (Q0cand P φm φp .plus) 0 t (p₀ t) := by simp [familyJet]
        rwa [hfun] at h
      have hbq : |V1fun P φm φp p₀ .plus (0, t)| ≤ MF + B * Cv := by
        have hq0 := q0T_boundary i .plus hlo hhi
        have he : V1fun P φm φp p₀ .plus (0, t)
            = deriv p₀ t * familyP (Q0cand P φm φp .plus) 0 t (p₀ t)
              - deriv (fun s => outer φm φp .plus (P.x0 s) s) t := by
          simp only [V1fun, hq0]; ring
        rw [he]
        calc |deriv p₀ t * familyP (Q0cand P φm φp .plus) 0 t (p₀ t)
              - deriv (fun s => outer φm φp .plus (P.x0 s) s) t|
            ≤ |deriv p₀ t * familyP (Q0cand P φm φp .plus) 0 t (p₀ t)|
                + |deriv (fun s => outer φm φp .plus (P.x0 s) s) t| := abs_sub _ _
          _ ≤ B * Cv + MF := add_le_add h2p h1
          _ = MF + B * Cv := by ring
      have hΦ := hPhi .plus t (p₀ t) hpr
      have hψ0pos : 0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t) :=
        lt_of_lt_of_le hd hΦ
      have h2 : MF + B * Cv
          ≤ ((MF + B * Cv) / d)
              * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t) := by
        have h3 : (MF + B * Cv) / d * d = MF + B * Cv := by field_simp
        calc MF + B * Cv = (MF + B * Cv) / d * d := h3.symm
          _ ≤ (MF + B * Cv) / d
              * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t) :=
              mul_le_mul_of_nonneg_left hΦ (by positivity)
      rw [abs_of_pos hψ0pos]
      exact hbq.trans h2
    have hRcP : ContinuousOn (fun s => -q0R P φm φp .plus (p₀ t) (-s) t) (Iic (0 : ℝ)) := by
      have h0 := q0R_continuousOn i .plus (htube t (p₀ t) hpr)
      have hmap : MapsTo (fun y : ℝ => -y) (Iic 0) (Ici 0) := fun y hy => by
        simp only [mem_Iic, mem_Ici] at hy ⊢; linarith
      exact (h0.comp continuous_neg.continuousOn hmap).neg
    have hRle' : ∀ s ∈ Iic (0 : ℝ),
        |(-q0R P φm φp .plus (p₀ t) (-s) t)|
        ≤ (MP / κe) * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t)| := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      rw [abs_neg]
      exact hRle (-s) hs'
    have hψposP : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t) := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      exact hψpos' (-s) hs'
    have hres := abs_ratio_le_of_ode_within (k := 0)
      (M₀ := (MF + B * Cv) / d) (M₁ := MP / κe) hdv hdψ hRcP
      (by simpa only [neg_zero] using ne_of_gt (hψposP 0 (mem_Iic.mpr le_rfl)))
      (fun s hs => by simpa only [neg_zero] using ne_of_gt (hψposP s hs))
      (by simpa only [neg_zero] using hM0') (by positivity)
      (fun s hs => by simpa only [pow_zero, mul_one] using hRle' s hs) (-ξ) (mem_Iic.mpr (by linarith))
    simpa only [Nat.zero_add, pow_one, neg_neg, abs_neg] using hres
  intro side ξ t hξ
  cases side
  · exact hsideM ξ t hξ
  · exact hsideP ξ t hξ
end Rev128SecondOrderBarrier
