import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1C

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def gCurveD (P : EquationData) (φm φp : Field) (side : Side)
    (qs qd : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
      * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 s) s + qs s * x)
    + coefPairT P side (outer φm φp side (P.x0 s) s + qs s * x, s)
theorem psiTilde_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {qs qd : ℝ → ℝ} {t : ℝ} {S : Set ℝ}
    (hS : S ∈ 𝓝 t)
    (hq : outer φm φp side (P.x0 t) t + qs t ∈ Ioo P.stateLo P.stateHi)
    (hqs : ∀ s ∈ S, HasDerivAt qs (qd s) s)
    (hqd : ContinuousAt qd t) :
    HasDerivAt (fun s => psiTilde P φm φp side (qs s) s)
      (qd t * coefPair P side (outer φm φp side (P.x0 t) t + qs t, t)
        + qs t * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side (qs t) t x) t := by
  obtain ⟨M1, hM1, hb1⟩ := exists_coef_deriv_bound i side
  obtain ⟨Mf, hMf, hbf⟩ := exists_outer_deriv_bound i side
  obtain ⟨MT, hMT, hbT⟩ := exists_coef_t_bound i side

  have htS : t ∈ S := mem_of_mem_nhds hS
  have hqs_t : HasDerivAt qs (qd t) t := hqs t htS
  have hpath_cont : ContinuousAt (fun s => outer φm φp side (P.x0 s) s + qs s) t :=
    ((outer_trace_contDiff i side).continuous.continuousAt).add hqs_t.continuousAt
  have hev1 : ∀ᶠ s in 𝓝 t,
      outer φm φp side (P.x0 s) s + qs s ∈ Ioo P.stateLo P.stateHi :=
    hpath_cont.eventually (Ioo_mem_nhds hq.1 hq.2)
  have hev2 : ∀ᶠ s in 𝓝 t, |qd s| < |qd t| + 1 :=
    hqd.abs.eventually (Iio_mem_nhds (by have := abs_nonneg (qd t); linarith))
  have hS' : ∀ᶠ s in 𝓝 t, s ∈ S := hS
  have hev : ∀ᶠ s in 𝓝 t,
      (s ∈ S ∧ outer φm φp side (P.x0 s) s + qs s ∈ Ioo P.stateLo P.stateHi)
        ∧ |qd s| < |qd t| + 1 := (hS'.and hev1).and hev2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hδball : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have htball : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hsub : ∀ s ∈ Metric.ball t δ, s ∈ S := fun s hs => (hball hs).1.1
  have hpath : ∀ s ∈ Metric.ball t δ,
      outer φm φp side (P.x0 s) s + qs s ∈ Ioo P.stateLo P.stateHi :=
    fun s hs => (hball hs).1.2
  have hqdb : ∀ s ∈ Metric.ball t δ, |qd s| < |qd t| + 1 := fun s hs => (hball hs).2

  have hint : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      outer φm φp side (P.x0 s) s + qs s * x ∈ Ioo P.stateLo P.stateHi := by
    intro x hx s hs
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hsq := hpath s hs
    have hconv : (1 - x) * outer φm φp side (P.x0 s) s
        + x * (outer φm φp side (P.x0 s) s + qs s)
        = outer φm φp side (P.x0 s) s + qs s * x := by ring
    rw [← hconv]
    exact convex_mem_Ioo (outer_mem_Icc i side s) hsq hx.1 hx.2

  have hFcont : ∀ s : ℝ, Continuous (psiInt P φm φp side (qs s) s) := by
    intro s
    have hc : Continuous (fun x : ℝ => outer φm φp side (P.x0 s) s + qs s * x) := by fun_prop
    exact (sideCoeff_continuous i side s).comp hc
  have hmono : Ι (0 : ℝ) 1 ⊆ [[(0 : ℝ), 1]] := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hintIcc : ∀ x ∈ [[(0 : ℝ), 1]],
      outer φm φp side (P.x0 t) t + qs t * x ∈ Icc P.stateLo P.stateHi := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hconv : (1 - x) * outer φm φp side (P.x0 t) t
        + x * (outer φm φp side (P.x0 t) t + qs t)
        = outer φm φp side (P.x0 t) t + qs t * x := by ring
    rw [← hconv]
    have ha := outer_mem_Icc i side t
    have hb : outer φm φp side (P.x0 t) t + qs t ∈ Icc P.stateLo P.stateHi :=
      Ioo_subset_Icc_self hq
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h2 : 0 ≤ x := by linarith [hx.1]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ha.1 h1,
        mul_le_mul_of_nonneg_left hb.1 h2],
      by nlinarith [mul_le_mul_of_nonneg_left ha.2 h1,
        mul_le_mul_of_nonneg_left hb.2 h2]⟩
  have hmap : MapsTo (fun x : ℝ => (outer φm φp side (P.x0 t) t + qs t * x, t))
      ([[(0 : ℝ), 1]]) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := fun x hx =>
    ⟨hintIcc x hx, mem_univ t⟩
  have hcurveCont : ContinuousOn
      (fun x : ℝ => (outer φm φp side (P.x0 t) t + qs t * x, t)) ([[(0 : ℝ), 1]]) := by
    fun_prop
  have hAu_contOn : ContinuousOn
      (fun x => derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + qs t * x)) ([[(0 : ℝ), 1]]) := by
    refine ((coefPairU_contDiffOn i side).continuousOn.comp hcurveCont hmap).congr
      (fun x hx => ?_)
    exact (coefPairU_eq_derivWithin i side (hintIcc x hx) t).symm
  have hT_contOn : ContinuousOn
      (fun x => coefPairT P side (outer φm φp side (P.x0 t) t + qs t * x, t))
      ([[(0 : ℝ), 1]]) :=
    (coefPairT_contDiffOn i side).continuousOn.comp hcurveCont hmap
  have hfac : ContinuousOn
      (fun x : ℝ => deriv (fun s' => outer φm φp side (P.x0 s') s') t + qd t * x)
      ([[(0 : ℝ), 1]]) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hD_contOnIcc : ContinuousOn (gCurveD P φm φp side qs qd t) ([[(0 : ℝ), 1]]) :=
    (hfac.mul hAu_contOn).add hT_contOn
  have hD_contOn : ContinuousOn (gCurveD P φm φp side qs qd t) (Ι (0 : ℝ) 1) :=
    hD_contOnIcc.mono hmono

  have hbd : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      ‖gCurveD P φm φp side qs qd s x‖ ≤ (Mf + (|qd t| + 1)) * M1 + MT := by
    intro x hx s hs
    have hIoo := hint x hx s hs
    have hIcc := Ioo_subset_Icc_self hIoo
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx1 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have hAu := hb1 s _ hIcc
    have hAT := hbT s _ hIcc
    have hqd' : |qd s| ≤ |qd t| + 1 := le_of_lt (hqdb s hs)
    have hsum : |deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x|
        ≤ Mf + (|qd t| + 1) := by
      refine (abs_add_le _ _).trans (add_le_add (hbf s) ?_)
      calc |qd s * x| = |qd s| * |x| := abs_mul _ _
        _ ≤ (|qd t| + 1) * 1 :=
            mul_le_mul hqd' hx1 (abs_nonneg _) (by linarith [abs_nonneg (qd t)])
        _ = |qd t| + 1 := by ring
    have hnn : 0 ≤ Mf + (|qd t| + 1) := by linarith [abs_nonneg (qd t)]
    rw [Real.norm_eq_abs]
    calc |(deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
            * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
                (outer φm φp side (P.x0 s) s + qs s * x)
          + coefPairT P side (outer φm φp side (P.x0 s) s + qs s * x, s)|
        ≤ |(deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
            * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
                (outer φm φp side (P.x0 s) s + qs s * x)|
          + |coefPairT P side (outer φm φp side (P.x0 s) s + qs s * x, s)| := abs_add_le _ _
      _ = |deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x|
            * |derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
                (outer φm φp side (P.x0 s) s + qs s * x)|
          + |coefPairT P side (outer φm φp side (P.x0 s) s + qs s * x, s)| := by rw [abs_mul]
      _ ≤ (Mf + (|qd t| + 1)) * M1 + MT :=
          add_le_add (mul_le_mul hsum hAu (abs_nonneg _) hnn) hAT

  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun s' => psiInt P φm φp side (qs s') s' x)
          (gCurveD P φm φp side qs qd s x) s := by
    refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
    have hIoo := hint x hx s hs
    have hφ : HasDerivAt (fun s' => outer φm φp side (P.x0 s') s')
        (deriv (fun s' => outer φm φp side (P.x0 s') s') s) s :=
      ((outer_trace_contDiff i side).differentiable (by norm_num) s).hasDerivAt
    exact coefSlice_hasDerivAt_gen i side
      (w := fun s' => outer φm φp side (P.x0 s') s' + qs s' * x)
      (w' := deriv (fun s' => outer φm φp side (P.x0 s') s') s + qd s * x)
      hIoo (hφ.add ((hqs s (hsub s hs)).mul_const x))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (x₀ := t) (s := Metric.ball t δ)
    (F := fun s x => psiInt P φm φp side (qs s) s x)
    (F' := fun s x => gCurveD P φm φp side qs qd s x)
    (bound := fun _ => (Mf + (|qd t| + 1)) * M1 + MT) hδball
    (Filter.Eventually.of_forall fun s => ((hFcont s).aestronglyMeasurable).restrict)
    ((hFcont t).intervalIntegrable 0 1)
    (hD_contOn.aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall hbd)
    intervalIntegrable_const
    hdiff

  have hprod : HasDerivAt
      (fun s => qs s * ∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs s) s x)
      (qd t * (∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs t) t x)
        + qs t * ∫ x in (0 : ℝ)..1, gCurveD P φm φp side qs qd t x) t :=
    hqs_t.mul hmain.2
  have hfun : (fun s => psiTilde P φm φp side (qs s) s)
      = fun s => qs s * ∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs s) s x := by
    funext s
    exact psiTilde_eq_mul (P := P) (φm := φm) (φp := φp) side (qs s) s
  have hprod' : HasDerivAt (fun s => psiTilde P φm φp side (qs s) s)
      (qd t * (∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs t) t x)
        + qs t * ∫ x in (0 : ℝ)..1, gCurveD P φm φp side qs qd t x) t :=
    hprod.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

  have hpsiD_contOn : ContinuousOn (psiIntD P φm φp side (qs t) t) ([[(0 : ℝ), 1]]) :=
    (continuousOn_const.mul hAu_contOn).add hT_contOn
  have hpsiD_int : IntervalIntegrable (psiIntD P φm φp side (qs t) t) volume 0 1 :=
    hpsiD_contOn.intervalIntegrable
  have hU_contOnIcc : ContinuousOn
      (fun x => coefPairU P side (outer φm φp side (P.x0 t) t + qs t * x, t))
      ([[(0 : ℝ), 1]]) :=
    (coefPairU_contDiffOn i side).continuousOn.comp hcurveCont hmap
  have hxU_int : IntervalIntegrable
      (fun x => qd t * (x * coefPairU P side
        (outer φm φp side (P.x0 t) t + qs t * x, t))) volume 0 1 :=
    ((continuous_id.continuousOn.mul hU_contOnIcc).intervalIntegrable).const_mul (qd t)
  have hpt : ∀ x : ℝ, gCurveD P φm φp side qs qd t x
      = psiIntD P φm φp side (qs t) t x
        + qd t * (x * derivWithin (fun y => sideA P side y (P.x0 t) t 0)
            (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + qs t * x)) := by
    intro x
    simp only [gCurveD, psiIntD, phaseDrift]
    ring
  have hJ : (∫ x in (0 : ℝ)..1, gCurveD P φm φp side qs qd t x)
      = (∫ x in (0 : ℝ)..1, psiIntD P φm φp side (qs t) t x)
        + qd t * ∫ x in (0 : ℝ)..1,
            x * coefPairU P side (outer φm φp side (P.x0 t) t + qs t * x, t) := by
    have hcongr : (∫ x in (0 : ℝ)..1, gCurveD P φm φp side qs qd t x)
        = ∫ x in (0 : ℝ)..1, (psiIntD P φm φp side (qs t) t x
            + qd t * (x * coefPairU P side
                (outer φm φp side (P.x0 t) t + qs t * x, t))) := by
      refine intervalIntegral.integral_congr_uIoo (fun x hx => ?_)
      have hx' : x ∈ Ι (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] at hx
        exact ⟨hx.1, hx.2.le⟩
      rw [hpt x]
      have hAU : derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + qs t * x)
          = coefPairU P side (outer φm φp side (P.x0 t) t + qs t * x, t) :=
        (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self (hint x hx' t htball)) t).symm
      rw [hAU]
    rw [hcongr, intervalIntegral.integral_add hpsiD_int hxU_int,
      intervalIntegral.integral_const_mul]
  have hI : (∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs t) t x)
      = ∫ x in (0 : ℝ)..1, coefPair P side
          (outer φm φp side (P.x0 t) t + qs t * x, t) := by
    refine intervalIntegral.integral_congr_uIoo (fun x hx => ?_)
    have hx' : x ∈ Ι (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] at hx
      exact ⟨hx.1, hx.2.le⟩
    exact (coefPair_eq_sideCoeff P side (Ioo_subset_Icc_self (hint x hx' t htball))).symm
  have hst : (∫ x in (0 : ℝ)..1, coefPair P side
        (outer φm φp side (P.x0 t) t + qs t * x, t))
      + qs t * ∫ x in (0 : ℝ)..1,
          x * coefPairU P side (outer φm φp side (P.x0 t) t + qs t * x, t)
      = coefPair P side (outer φm φp side (P.x0 t) t + qs t, t) :=
    coefStaircase i side hq
  have hval : qd t * (∫ x in (0 : ℝ)..1, psiInt P φm φp side (qs t) t x)
        + qs t * ∫ x in (0 : ℝ)..1, gCurveD P φm φp side qs qd t x
      = qd t * coefPair P side (outer φm φp side (P.x0 t) t + qs t, t)
        + qs t * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side (qs t) t x := by
    rw [hI, hJ]
    have hst' : (∫ x in (0 : ℝ)..1, coefPair P side
          (outer φm φp side (P.x0 t) t + qs t * x, t))
        = coefPair P side (outer φm φp side (P.x0 t) t + qs t, t)
          - qs t * ∫ x in (0 : ℝ)..1,
              x * coefPairU P side (outer φm φp side (P.x0 t) t + qs t * x, t) := by
      linarith
    rw [hst']
    ring
  rw [hval] at hprod'
  exact hprod'
end Rev128SecondOrderBarrier
