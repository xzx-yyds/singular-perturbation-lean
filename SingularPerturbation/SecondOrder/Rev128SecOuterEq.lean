import SingularPerturbation.SecondOrder.Rev128SecOuterDt

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem sol_sDeriv_within_of_continuous {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) strip)
    (hW : ContinuousOn (Function.uncurry W) strip)
    (hh : ContinuousOn (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) :
    HasDerivWithinAt (fun z => sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * sol a W h b x₀ s t)) / a s t)
      spatialInterval s := by
  have hac : ContinuousOn (fun z => a z t) spatialInterval := slice_continuousOn' ha t
  have hWc : ContinuousOn (fun z => W z t) spatialInterval := slice_continuousOn' hW t
  have hhc : ContinuousOn (fun z => h z t) spatialInterval := slice_continuousOn' hh t
  have hα : ContinuousOn (fun z => -(x₀ t - b) * W z t / a z t) spatialInterval := by
    refine ContinuousOn.div ?_ hac (fun z _ => hn z ‹z ∈ spatialInterval› t)
    exact ContinuousOn.mul (ContinuousOn.neg (continuousOn_const (c := x₀ t - b))) hWc
  have hβ : ContinuousOn (fun z => (x₀ t - b) * h z t / a z t) spatialInterval := by
    refine ContinuousOn.div ?_ hac (fun z _ => hn z ‹z ∈ spatialInterval› t)
    exact ContinuousOn.mul (continuousOn_const (c := x₀ t - b)) hhc
  have key : HasDerivWithinAt (fun z => sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * sol a W h b x₀ s t)) / a s t)
      (Icc (0 : ℝ) 1) s := by
    have h := DiplomPhysical.FiniteInterval.variation_hasDerivWithinAt hα hβ (0 : ℝ) s hs
    convert h using 1
    · simp only [sol]
    · simp only [sol]
      field_simp
      ring
  simpa only [spatialInterval] using key
theorem dx_physical_eq_rhs {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {x t : ℝ}
    (ha : ContinuousOn (Function.uncurry a) strip)
    (hW : ContinuousOn (Function.uncurry W) strip)
    (hh : ContinuousOn (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hxb : x₀ t - b ≠ 0) (hx : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1) :
    dx (physical a W h b x₀) x t
      = rhsOf a W h b x₀ ((x - b) / (x₀ t - b)) t := by
  have hs : ∀ s ∈ spatialInterval, HasDerivWithinAt (fun z => sol a W h b x₀ z t)
      ((x₀ t - b) * (h s t - W s t * sol a W h b x₀ s t) / a s t) spatialInterval s :=
    fun s hsmem => sol_sDeriv_within_of_continuous ha hW hh hn s hsmem t
  have hd := physical_deriv_value (a := a) (W := W) (h := h) (b := b) (x₀ := x₀) hxb hs hx
  have hd' : HasDerivAt (fun z => physical a W h b x₀ z t)
      (rhsOf a W h b x₀ ((x - b) / (x₀ t - b)) t) x := hd
  simp only [dx, hd'.deriv]
theorem physical_equation_chart {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {x t : ℝ}
    (ha : ContinuousOn (Function.uncurry a) strip)
    (hW : ContinuousOn (Function.uncurry W) strip)
    (hh : ContinuousOn (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hxb : x₀ t - b ≠ 0) (hx : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1) :
    a ((x - b) / (x₀ t - b)) t * dx (physical a W h b x₀) x t
        + W ((x - b) / (x₀ t - b)) t * physical a W h b x₀ x t
      = h ((x - b) / (x₀ t - b)) t := by
  have hne : a ((x - b) / (x₀ t - b)) t ≠ 0 :=
    hn ((x - b) / (x₀ t - b)) (Ioo_subset_Icc_self hx) t
  have hdx := dx_physical_eq_rhs ha hW hh hn hxb hx
  rw [hdx]
  have hsplit : a ((x - b) / (x₀ t - b)) t * rhsOf a W h b x₀ ((x - b) / (x₀ t - b)) t
      = h ((x - b) / (x₀ t - b)) t
        - W ((x - b) / (x₀ t - b)) t * physical a W h b x₀ x t := by
    simp only [rhsOf, physical]
    field_simp
  rw [hsplit]
  ring
theorem liftAM_eq_corrA (P : EquationData) (φm : Field) (E : ℝ) :
    liftAM P φm = corrA P φm E := by
  funext s t
  rfl
theorem liftAP_eq_corrAp (P : EquationData) (φp : Field) (E : ℝ) :
    liftAP P φp = corrAp P φp E := by
  funext s t
  rfl
theorem outer2_equation_frozen {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (h2 : Side → Field)
    (h2l : ContinuousOn (Function.uncurry (liftHM P (h2 Side.minus))) strip)
    (h2p : ContinuousOn (Function.uncurry (liftHP P (h2 Side.plus))) strip)
    (hWl : ContinuousOn (Function.uncurry (liftWM P φm)) strip)
    (hWp : ContinuousOn (Function.uncurry (liftWP P φp)) strip) :
    (∀ x t, (x, t) ∈ sideOpen P Side.minus →
      sideA P Side.minus (outer φm φp Side.minus x t) x t 0
          * dx (outer2 P φm φp h2 Side.minus) x t +
        (derivWithin (fun u => sideA P Side.minus u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp Side.minus x t) * dx (outer φm φp Side.minus) x t +
          derivWithin (fun u => sideF P Side.minus u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp Side.minus x t)) * outer2 P φm φp h2 Side.minus x t =
      h2 Side.minus x t) ∧
    (∀ x t, (x, t) ∈ sideOpen P Side.plus →
      sideA P Side.plus (outer φm φp Side.plus x t) x t 0
          * dx (outer2 P φm φp h2 Side.plus) x t +
        (derivWithin (fun u => sideA P Side.plus u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp Side.plus x t) * dx (outer φm φp Side.plus) x t +
          derivWithin (fun u => sideF P Side.plus u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp Side.plus x t)) * outer2 P φm φp h2 Side.plus x t =
      h2 Side.plus x t) := by
  have hgeo := i.toInputs.h.geometry
  constructor
  · intro x t hx
    obtain ⟨hAl, _hWl, _hhl, hne⟩ := corr_left_contDiffOn_one i
    have hxb : P.x0 t - (-1) ≠ 0 := x0_sub_neg_one_ne hgeo.interface_inside t
    have hxI : (x - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0 : ℝ) 1 :=
      chart_minus_open hgeo.interface_inside (x, t) hx
    have h := physical_equation_chart (a := liftAM P φm) (W := liftWM P φm)
      (h := liftHM P (h2 Side.minus)) (b := -1) (x₀ := P.x0) (x := x) (t := t)
      (by
        have hca := hAl.continuousOn
        rw [← liftAM_eq_corrA P φm E] at hca
        exact hca)
      hWl h2l (by
        have hn' : ∀ s ∈ spatialInterval, ∀ t, liftAM P φm s t ≠ 0 := by
          have hn0 := hne
          rw [← liftAM_eq_corrA P φm E] at hn0
          exact hn0
        exact hn') hxb hxI
    have e1 : liftAM P φm ((x - (-1)) / (P.x0 t - (-1))) t
        = sideA P Side.minus (outer φm φp Side.minus x t) x t 0 := by
      simp only [liftAM, outerA, outer_minus, coordinate_chart hxb]
    have e2 : liftWM P φm ((x - (-1)) / (P.x0 t - (-1))) t
        = derivWithin (fun u => sideA P Side.minus u x t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp Side.minus x t) * dx (outer φm φp Side.minus) x t +
            derivWithin (fun u => sideF P Side.minus u x t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp Side.minus x t) := by
      simp only [liftWM, outerW, outer_minus, coordinate_chart hxb]
    have e3 : liftHM P (h2 Side.minus) ((x - (-1)) / (P.x0 t - (-1))) t = h2 Side.minus x t := by
      simp only [liftHM, coordinate_chart hxb]
    rw [e1, e2, e3] at h
    rw [outer2_minus_eq]
    simpa only [Function.uncurry_apply_pair] using h
  · intro x t hx
    obtain ⟨hAp, _hWp, _hhp, hne⟩ := corr_right_contDiffOn_one i
    have hxb : P.x0 t - 1 ≠ 0 := x0_sub_one_ne hgeo.interface_inside t
    have hxI : (x - 1) / (P.x0 t - 1) ∈ Ioo (0 : ℝ) 1 :=
      chart_plus_open hgeo.interface_inside (x, t) hx
    have h := physical_equation_chart (a := liftAP P φp) (W := liftWP P φp)
      (h := liftHP P (h2 Side.plus)) (b := 1) (x₀ := P.x0) (x := x) (t := t)
      (by
        have hca := hAp.continuousOn
        rw [← liftAP_eq_corrAp P φp E] at hca
        exact hca)
      hWp h2p (by
        have hn' : ∀ s ∈ spatialInterval, ∀ t, liftAP P φp s t ≠ 0 := by
          have hn0 := hne
          rw [← liftAP_eq_corrAp P φp E] at hn0
          exact hn0
        exact hn') hxb hxI
    have e1 : liftAP P φp ((x - 1) / (P.x0 t - 1)) t
        = sideA P Side.plus (outer φm φp Side.plus x t) x t 0 := by
      simp only [liftAP, outerA, outer_plus, coordinate_chart hxb]
    have e2 : liftWP P φp ((x - 1) / (P.x0 t - 1)) t
        = derivWithin (fun u => sideA P Side.plus u x t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp Side.plus x t) * dx (outer φm φp Side.plus) x t +
            derivWithin (fun u => sideF P Side.plus u x t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp Side.plus x t) := by
      simp only [liftWP, outerW, outer_plus, coordinate_chart hxb]
    have e3 : liftHP P (h2 Side.plus) ((x - 1) / (P.x0 t - 1)) t = h2 Side.plus x t := by
      simp only [liftHP, coordinate_chart hxb]
    rw [e1, e2, e3] at h
    rw [outer2_plus_eq]
    simpa only [Function.uncurry_apply_pair] using h
theorem outer2_boundary_frozen {P : EquationData} (φm φp : Field) (h2 : Side → Field)
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ t, outer2 P φm φp h2 Side.minus (-1) t = 0 ∧
      outer2 P φm φp h2 Side.plus 1 t = 0 :=
  outer2_boundary φm φp h2 hgeo
theorem tendsto_div_sq_of_peano_within {f : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hf : ContDiffOn ℝ 2 f (Icc 0 E)) (h0 : f 0 = 0) (hd : HasDerivWithinAt f 0 (Icc 0 E) 0) :
    Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedDerivWithin 2 f (Icc 0 E) 0 / 2)) := by
  have hmem : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hI1 : iteratedDerivWithin 1 f (Icc 0 E) 0 = 0 := by
    rw [iteratedDerivWithin_one]
    rw [hd.derivWithin ((uniqueDiffOn_Icc hE).uniqueDiffWithinAt hmem)]
  have hbase := Real.taylor_tendsto (s := Icc 0 E) (convex_Icc 0 E) hmem hf
  have hrew : (fun x : ℝ => (f x - taylorWithinEval f 2 (Icc 0 E) 0 x) / (x - 0) ^ 2)
      = (fun x : ℝ => (f x - ((2 : ℝ)⁻¹ * x ^ 2)
          * iteratedDerivWithin 2 f (Icc 0 E) 0) / x ^ 2) := by
    funext x
    rw [taylorWithinEval_two_eq h0 hI1, sub_zero]
  rw [hrew] at hbase
  have hsplit := hbase.add_const
    ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0)
  simp only [zero_add] at hsplit
  have hfact : ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0)
      = iteratedDerivWithin 2 f (Icc 0 E) 0 / 2 := by ring
  rw [hfact] at hsplit
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 E] 0 := by
    rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hE))]
    refine nhdsWithin_mono _ ?_
    intro z hz
    exact ⟨le_of_lt hz.2, le_of_lt hz.1⟩
  refine (hsplit.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
  have h1 : (f x - 2⁻¹ * x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0) / x ^ 2
      = f x / x ^ 2 - 2⁻¹ * iteratedDerivWithin 2 f (Icc 0 E) 0 := by
    have hrew2 : 2⁻¹ * x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0
        = 2⁻¹ * (x ^ 2 * iteratedDerivWithin 2 f (Icc 0 E) 0) := by ring
    rw [hrew2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hx0]
  rw [h1]
  ring
theorem coeff_two_eq_of_peano_within {f : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hf : ContDiffOn ℝ 2 f (Icc 0 E)) (h0 : f 0 = 0) (hd : HasDerivWithinAt f 0 (Icc 0 E) 0) :
    coeff 2 f = iteratedDerivWithin 2 f (Icc 0 E) 0 / 2 :=
  coeff_eq_of_tendsto (tendsto_div_sq_of_peano_within hE hf h0 hd)
theorem outer2_source_limit_of_within {P : EquationData} {φm φp : Field} {E : ℝ}
    (side : Side) (x t : ℝ) (hred : ReducedOnSides P φm φp)
    (hx : (x, t) ∈ sideOpen P side) {δ : ℝ} (hδ : 0 < δ)
    (hcurve2 : ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ))
    (hcurved : HasDerivWithinAt (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 (Icc 0 δ) 0) :
    Tendsto (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) := by
  have h0 := outer2_curve_zero_of_reduced (E := E) side hred x t hx
  have h := tendsto_div_sq_of_peano_within hδ hcurve2 h0 hcurved
  rw [coeff_two_eq_of_peano_within hδ hcurve2 h0 hcurved]
  exact h
end Rev128SecondOrderBarrier
