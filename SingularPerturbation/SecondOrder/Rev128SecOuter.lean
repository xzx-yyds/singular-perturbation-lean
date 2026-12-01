import SingularPerturbation.SecondOrder.Rev128SecBase

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem coordinate_chart {b x t : ℝ} {x₀ : ℝ → ℝ} (h : x₀ t - b ≠ 0) :
    coordinate b x₀ ((x - b) / (x₀ t - b)) t = x := by
  unfold coordinate
  rw [div_mul_cancel₀ _ h]
  ring
theorem physical_chart_eq (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (x t : ℝ) :
    physical a W h b x₀ x t = sol a W h b x₀ ((x - b) / (x₀ t - b)) t := rfl
theorem x0_sub_neg_one_ne {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ t, P.x0 t - (-1) ≠ 0 := by
  intro t
  have := (hgeo t).1
  intro h
  linarith
theorem x0_sub_one_ne {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ t, P.x0 t - 1 ≠ 0 := by
  intro t
  have := (hgeo t).2
  intro h
  linarith
theorem chart_minus_closed {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ p ∈ sideDomain P Side.minus, (p.1 - (-1)) / (P.x0 p.2 - (-1)) ∈ spatialInterval := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hd : 0 < P.x0 p.2 - (-1) := by have := (hgeo p.2).1; linarith
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_le_one hd]
  linarith
theorem chart_plus_closed {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ p ∈ sideDomain P Side.plus, (p.1 - 1) / (P.x0 p.2 - 1) ∈ spatialInterval := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hd : P.x0 p.2 - 1 < 0 := by have := (hgeo p.2).2; linarith
  refine ⟨div_nonneg_of_nonpos (by linarith) hd.le, ?_⟩
  rw [div_le_one_of_neg hd]
  linarith
theorem chart_minus_open {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ p ∈ sideOpen P Side.minus, (p.1 - (-1)) / (P.x0 p.2 - (-1)) ∈ Ioo (0 : ℝ) 1 := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hd : 0 < P.x0 p.2 - (-1) := by have := (hgeo p.2).1; linarith
  exact ⟨div_pos (by linarith) hd, by rw [div_lt_one hd]; linarith⟩
theorem chart_plus_open {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ p ∈ sideOpen P Side.plus, (p.1 - 1) / (P.x0 p.2 - 1) ∈ Ioo (0 : ℝ) 1 := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hd : P.x0 p.2 - 1 < 0 := by have := (hgeo p.2).2; linarith
  exact ⟨div_pos_of_neg_of_neg (by linarith) hd, by rw [div_lt_one_of_neg hd]; linarith⟩
theorem bridge_minus {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ sideDomain P Side.minus := by
  intro s hs t
  exact coordinate_left_closed P.x0 s t (hgeo t).1 hs
theorem bridge_plus {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ sideDomain P Side.plus := by
  intro s hs t
  exact coordinate_right_closed P.x0 s t (hgeo t).2 hs
noncomputable def rhsOf (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (h s t - W s t * sol a W h b x₀ s t) / a s t
theorem physical_deriv_value {a W h : ℝ → ℝ → ℝ} {b t : ℝ} {x₀ : ℝ → ℝ} (hn : x₀ t - b ≠ 0)
    (hs : ∀ s ∈ spatialInterval, HasDerivWithinAt (fun z => sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * sol a W h b x₀ s t)) / a s t) spatialInterval s)
    {x : ℝ} (hx : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => physical a W h b x₀ z t) (rhsOf a W h b x₀ ((x - b) / (x₀ t - b)) t) x := by
  have h := physical_equation (a := a) (W := W) (h := h) (b := b) (x₀ := x₀) hn hs hx
  refine h.congr_deriv ?_
  unfold rhsOf
  rw [physical_chart_eq]
structure OuterChartData (a W h aX WX hX : ℝ → ℝ → ℝ) (T : ℝ) : Prop where
  ca : ContinuousOn (Function.uncurry a) strip
  cw : ContinuousOn (Function.uncurry W) strip
  ch : ContinuousOn (Function.uncurry h) strip
  hna : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0
  per : ∀ s ∈ spatialInterval,
    Function.Periodic (a s) T ∧ Function.Periodic (W s) T ∧ Function.Periodic (h s) T
  da : ∀ s ∈ spatialInterval, ∀ t,
    HasDerivWithinAt (fun z => a z t) (aX s t) spatialInterval s
  dW : ∀ s ∈ spatialInterval, ∀ t,
    HasDerivWithinAt (fun z => W z t) (WX s t) spatialInterval s
  caX : ContinuousOn (Function.uncurry aX) strip
  cWX : ContinuousOn (Function.uncurry WX) strip
theorem outer_chart_facts {a W h aX WX hX : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)}
    (hT : 0 < T) (hx : Continuous x₀) (xp : ∀ t, x₀ (t + T) = x₀ t)
    (hn : ∀ t, x₀ t - b ≠ 0)
    (_bridge : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D)
    (chartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval)
    (d : OuterChartData a W h aX WX hX T) :
    (∀ t, physical a W h b x₀ b t = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => physical a W h b x₀ p.1 p.2) D ∧
    (∀ p ∈ D, physical a W h b x₀ p.1 (p.2 + T) = physical a W h b x₀ p.1 p.2) ∧
    (∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => physical a W h b x₀ z p.2)
        (rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) p.1) ∧
    (∃ C, 0 ≤ C ∧ ∀ p ∈ D, |physical a W h b x₀ p.1 p.2| ≤ C) ∧
    (∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      a ((p.1 - b) / (x₀ p.2 - b)) p.2 * dx (physical a W h b x₀) p.1 p.2 +
        W ((p.1 - b) / (x₀ p.2 - b)) p.2 * physical a W h b x₀ p.1 p.2 =
        h ((p.1 - b) / (x₀ p.2 - b)) p.2) ∧
    ContinuousOn (fun p : ℝ × ℝ => rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) D := by
  have key := solve_on_strip (a := a) (W := W) (h := h) (b := b) (T := T) (x₀ := x₀)
    hT hx xp d.ca d.cw d.ch d.hna d.per
  dsimp only at key
  obtain ⟨h0, cu, zper, ode, C, hC, hb⟩ := key
  have hchartc : Continuous (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) :=
    (((continuous_fst.sub continuous_const).div ((hx.comp continuous_snd).sub continuous_const)
      (fun p => hn p.2))).prodMk continuous_snd

  have hbnd : ∀ t, physical a W h b x₀ b t = 0 := by
    intro t
    simpa only [physical, sub_self, zero_div] using h0 t

  have hcont : ContinuousOn (fun p : ℝ × ℝ => physical a W h b x₀ p.1 p.2) D := by
    have hcomp := cu.comp hchartc.continuousOn
      (fun p hp => ⟨chartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, physical] using hcomp

  have hper : ∀ p ∈ D, physical a W h b x₀ p.1 (p.2 + T) = physical a W h b x₀ p.1 p.2 := by
    intro p hp
    have hs := chartD p hp
    have e : (p.1 - b) / (x₀ (p.2 + T) - b) = (p.1 - b) / (x₀ p.2 - b) := by rw [xp p.2]
    simp only [physical]
    rw [e]
    exact (zper _ hs) p.2

  have hderiv : ∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => physical a W h b x₀ z p.2)
        (rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) p.1 := by
    intro p hp
    exact physical_deriv_value (hn p.2) (fun s hs => ode p.2 s hs) hp

  have hbound : ∃ C, 0 ≤ C ∧ ∀ p ∈ D, |physical a W h b x₀ p.1 p.2| ≤ C := by
    refine ⟨C, hC, ?_⟩
    intro p hp
    have hs := chartD p hp
    simpa only [physical] using hb p.2 _ hs

  have heq : ∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      a ((p.1 - b) / (x₀ p.2 - b)) p.2 * dx (physical a W h b x₀) p.1 p.2 +
        W ((p.1 - b) / (x₀ p.2 - b)) p.2 * physical a W h b x₀ p.1 p.2 =
        h ((p.1 - b) / (x₀ p.2 - b)) p.2 := by
    intro p hp
    have hH := hderiv p hp
    have hane : a ((p.1 - b) / (x₀ p.2 - b)) p.2 ≠ 0 :=
      d.hna _ ⟨hp.1.le, hp.2.le⟩ p.2
    have hdx : dx (physical a W h b x₀) p.1 p.2 =
        rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2 := hH.deriv
    rw [hdx]
    unfold rhsOf
    rw [physical_chart_eq]
    field_simp [hane]
    ring

  have hcrhs : ContinuousOn (fun p : ℝ × ℝ => rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) D := by
    have hrhs : ContinuousOn (fun q : ℝ × ℝ => rhsOf a W h b x₀ q.1 q.2) strip := by
      have hsub : ContinuousOn
          (fun q : ℝ × ℝ => h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2) strip :=
        d.ch.sub (d.cw.mul cu)
      exact hsub.div d.ca (fun q hq => d.hna q.1 hq.1 q.2)
    have hcomp := hrhs.comp hchartc.continuousOn (fun p hp => ⟨chartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
  exact ⟨hbnd, hcont, hper, hderiv, hbound, heq, hcrhs⟩
theorem outer_chart_dxx {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (R : ℝ → ℝ → ℝ)
    (chartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval)
    (hval : ∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => physical a W h b x₀ z p.2)
        (rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) p.1)
    (hR : ∀ s ∈ spatialInterval, ∀ t,
      HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t) (R s t) spatialInterval s) :
    ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      dx (physical a W h b x₀) p.1 p.2 = rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2 ∧
      dxx (physical a W h b x₀) p.1 p.2 =
        R ((p.1 - b) / (x₀ p.2 - b)) p.2 / (x₀ p.2 - b) ∧
      HasDerivAt (fun y => dx (physical a W h b x₀) y p.2)
        (dxx (physical a W h b x₀) p.1 p.2) p.1 := by
  intro p hpD hp
  set s := (p.1 - b) / (x₀ p.2 - b) with hsdef
  have hs : s ∈ spatialInterval := chartD p hpD
  have hfirst : dx (physical a W h b x₀) p.1 p.2 = rhsOf a W h b x₀ s p.2 := (hval p hp).deriv
  refine ⟨hfirst, ?_⟩

  have hchart : HasDerivAt (fun y : ℝ => (y - b) / (x₀ p.2 - b)) (1 / (x₀ p.2 - b)) p.1 := by
    have h1 : HasDerivAt (fun y : ℝ => y - b) 1 p.1 := (hasDerivAt_id p.1).sub_const b
    simpa using h1.div_const (x₀ p.2 - b)
  have hcomp : HasDerivAt (fun y : ℝ => rhsOf a W h b x₀ ((y - b) / (x₀ p.2 - b)) p.2)
      (R s p.2 * (1 / (x₀ p.2 - b))) p.1 := by
    have h' : HasDerivAt
        ((fun z : ℝ => rhsOf a W h b x₀ z p.2) ∘ fun y : ℝ => (y - b) / (x₀ p.2 - b))
        (R s p.2 * (1 / (x₀ p.2 - b))) p.1 :=
      HasDerivAt.comp p.1 ((hR s hs p.2).hasDerivAt (Icc_mem_nhds hp.1 hp.2)) hchart
    simpa only [Function.comp_def] using h'

  have hnear : (fun y : ℝ => dx (physical a W h b x₀) y p.2)
      =ᶠ[𝓝 p.1] (fun y : ℝ => rhsOf a W h b x₀ ((y - b) / (x₀ p.2 - b)) p.2) := by
    have hcontchart : ContinuousAt (fun y : ℝ => (y - b) / (x₀ p.2 - b)) p.1 :=
      ((continuous_id.sub continuous_const).div_const (x₀ p.2 - b)).continuousAt
    filter_upwards [hcontchart.preimage_mem_nhds (Ioo_mem_nhds hp.1 hp.2)] with y hy
    exact (hval ⟨y, p.2⟩ hy).deriv
  have hmain : HasDerivAt (fun y : ℝ => dx (physical a W h b x₀) y p.2)
      (R s p.2 * (1 / (x₀ p.2 - b))) p.1 := hcomp.congr_of_eventuallyEq hnear
  have heq : dxx (physical a W h b x₀) p.1 p.2 = R s p.2 / (x₀ p.2 - b) := by
    have h := hmain.deriv
    simp only [dxx]
    rw [h]
    ring
  refine ⟨heq, hmain.congr_deriv ?_⟩
  rw [heq]
  ring
theorem outer_chart_dxx_continuous {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (R : ℝ → ℝ → ℝ)
    (hx : Continuous x₀) (hn : ∀ t, x₀ t - b ≠ 0)
    (chartOpen : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1)
    (hval : ∀ p : ℝ × ℝ, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => physical a W h b x₀ z p.2)
        (rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) p.1)
    (hR : ∀ s ∈ spatialInterval, ∀ t,
      HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t) (R s t) spatialInterval s)
    (hcR : ContinuousOn (fun p : ℝ × ℝ => R ((p.1 - b) / (x₀ p.2 - b)) p.2) D) :
    ContinuousOn (fun p : ℝ × ℝ => dxx (physical a W h b x₀) p.1 p.2) D := by
  have hchartc : Continuous (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) :=
    (((continuous_fst.sub continuous_const).div ((hx.comp continuous_snd).sub continuous_const)
      (fun p => hn p.2))).prodMk continuous_snd
  have htarget : ContinuousOn
      (fun p : ℝ × ℝ => R ((p.1 - b) / (x₀ p.2 - b)) p.2 / (x₀ p.2 - b)) D :=
    hcR.div ((hx.comp continuous_snd).sub continuous_const).continuousOn (fun p _ => hn p.2)
  refine htarget.congr ?_
  intro p hp
  have h := (outer_chart_dxx (a := a) (W := W) (h := h) (b := b) (x₀ := x₀) (D := D)
    R (fun q hq => ⟨(chartOpen q hq).1.le, (chartOpen q hq).2.le⟩) hval hR p hp (chartOpen p hp)).2.1
  simpa only using h
noncomputable def outerA (P : EquationData) (φ : Field) (side : Side) (x t : ℝ) : ℝ :=
  sideA P side (φ x t) x t 0
noncomputable def outerW (P : EquationData) (φ : Field) (side : Side) (x t : ℝ) : ℝ :=
  derivWithin (fun u => sideA P side u x t 0) (Icc P.stateLo P.stateHi) (φ x t) * dx φ x t +
    derivWithin (fun u => sideF P side u x t 0) (Icc P.stateLo P.stateHi) (φ x t)
noncomputable def outer2 (P : EquationData) (φm φp : Field) (h2 : Side → Field)
    (side : Side) : Field :=
  fun x t =>
    physical
      (fun s t => outerA P (outer φm φp side) side (coordinate (outerEndpoint side) P.x0 s t) t)
      (fun s t => outerW P (outer φm φp side) side (coordinate (outerEndpoint side) P.x0 s t) t)
      (fun s t => h2 side (coordinate (outerEndpoint side) P.x0 s t) t)
      (outerEndpoint side) P.x0 x t
noncomputable def liftAM (P : EquationData) (φm : Field) : ℝ → ℝ → ℝ :=
  fun s t => outerA P φm Side.minus (coordinate (-1) P.x0 s t) t
noncomputable def liftWM (P : EquationData) (φm : Field) : ℝ → ℝ → ℝ :=
  fun s t => outerW P φm Side.minus (coordinate (-1) P.x0 s t) t
noncomputable def liftHM (P : EquationData) (h2 : Field) : ℝ → ℝ → ℝ :=
  fun s t => h2 (coordinate (-1) P.x0 s t) t
noncomputable def liftAP (P : EquationData) (φp : Field) : ℝ → ℝ → ℝ :=
  fun s t => outerA P φp Side.plus (coordinate 1 P.x0 s t) t
noncomputable def liftWP (P : EquationData) (φp : Field) : ℝ → ℝ → ℝ :=
  fun s t => outerW P φp Side.plus (coordinate 1 P.x0 s t) t
noncomputable def liftHP (P : EquationData) (h2 : Field) : ℝ → ℝ → ℝ :=
  fun s t => h2 (coordinate 1 P.x0 s t) t
theorem outer2_minus_eq (P : EquationData) (φm φp : Field) (h2 : Side → Field) :
    outer2 P φm φp h2 Side.minus =
      fun x t => physical (liftAM P φm) (liftWM P φm) (liftHM P (h2 Side.minus)) (-1) P.x0 x t :=
  rfl
theorem outer2_plus_eq (P : EquationData) (φm φp : Field) (h2 : Side → Field) :
    outer2 P φm φp h2 Side.plus =
      fun x t => physical (liftAP P φp) (liftWP P φp) (liftHP P (h2 Side.plus)) 1 P.x0 x t :=
  rfl
theorem outer2_boundary {P : EquationData} (φm φp : Field) (h2 : Side → Field)
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ t, outer2 P φm φp h2 Side.minus (-1) t = 0 ∧
      outer2 P φm φp h2 Side.plus 1 t = 0 := by
  intro t
  constructor
  · rw [outer2_minus_eq]
    exact (physical_anchors (liftAM P φm) (liftWM P φm) (liftHM P (h2 Side.minus)) (-1) P.x0 t
      (x0_sub_neg_one_ne hgeo t)).1
  · rw [outer2_plus_eq]
    exact (physical_anchors (liftAP P φp) (liftWP P φp) (liftHP P (h2 Side.plus)) 1 P.x0 t
      (x0_sub_one_ne hgeo t)).1
theorem outer2_minus_fields {P : EquationData} {φm φp : Field} {h2 : Side → Field}
    (hT : 0 < P.T) (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) (hx0 : Continuous P.x0)
    (xp : ∀ t, P.x0 (t + P.T) = P.x0 t)
    {aX WX hX : ℝ → ℝ → ℝ}
    (d : OuterChartData (liftAM P φm) (liftWM P φm) (liftHM P (h2 Side.minus)) aX WX hX P.T) :
    (∀ x t, (x, t) ∈ sideOpen P Side.minus →
      outerA P φm Side.minus x t * dx (outer2 P φm φp h2 Side.minus) x t +
        outerW P φm Side.minus x t * outer2 P φm φp h2 Side.minus x t = h2 Side.minus x t) ∧
    ContinuousOn (fun p : ℝ × ℝ => outer2 P φm φp h2 Side.minus p.1 p.2) (sideDomain P Side.minus) ∧
    (∀ p ∈ sideDomain P Side.minus,
      outer2 P φm φp h2 Side.minus p.1 (p.2 + P.T) = outer2 P φm φp h2 Side.minus p.1 p.2) ∧
    (∀ p : ℝ × ℝ, (p.1 - (-1)) / (P.x0 p.2 - (-1)) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => outer2 P φm φp h2 Side.minus z p.2)
        (rhsOf (liftAM P φm) (liftWM P φm) (liftHM P (h2 Side.minus)) (-1) P.x0
          ((p.1 - (-1)) / (P.x0 p.2 - (-1))) p.2) p.1) := by
  rw [outer2_minus_eq]
  obtain ⟨hb, hc, hp, hd, _hbound, heq, _hrhs⟩ :=
    outer_chart_facts (a := liftAM P φm) (W := liftWM P φm) (h := liftHM P (h2 Side.minus))
      (aX := aX) (WX := WX) (hX := hX) (b := -1) (T := P.T) (x₀ := P.x0)
      (D := sideDomain P Side.minus) hT hx0 xp (x0_sub_neg_one_ne hgeo)
      (bridge_minus hgeo) (chart_minus_closed hgeo) d
  refine ⟨?_, hc, hp, hd⟩
  intro x t hx
  have h := heq (x, t) (chart_minus_open hgeo (x, t) hx)
  simpa only [liftAM, liftWM, liftHM, coordinate_chart (x0_sub_neg_one_ne hgeo t)] using h
theorem outer2_plus_fields {P : EquationData} {φm φp : Field} {h2 : Side → Field}
    (hT : 0 < P.T) (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) (hx0 : Continuous P.x0)
    (xp : ∀ t, P.x0 (t + P.T) = P.x0 t)
    {aX WX hX : ℝ → ℝ → ℝ}
    (d : OuterChartData (liftAP P φp) (liftWP P φp) (liftHP P (h2 Side.plus)) aX WX hX P.T) :
    (∀ x t, (x, t) ∈ sideOpen P Side.plus →
      outerA P φp Side.plus x t * dx (outer2 P φm φp h2 Side.plus) x t +
        outerW P φp Side.plus x t * outer2 P φm φp h2 Side.plus x t = h2 Side.plus x t) ∧
    ContinuousOn (fun p : ℝ × ℝ => outer2 P φm φp h2 Side.plus p.1 p.2) (sideDomain P Side.plus) ∧
    (∀ p ∈ sideDomain P Side.plus,
      outer2 P φm φp h2 Side.plus p.1 (p.2 + P.T) = outer2 P φm φp h2 Side.plus p.1 p.2) ∧
    (∀ p : ℝ × ℝ, (p.1 - 1) / (P.x0 p.2 - 1) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun z => outer2 P φm φp h2 Side.plus z p.2)
        (rhsOf (liftAP P φp) (liftWP P φp) (liftHP P (h2 Side.plus)) 1 P.x0
          ((p.1 - 1) / (P.x0 p.2 - 1)) p.2) p.1) := by
  rw [outer2_plus_eq]
  obtain ⟨hb, hc, hp, hd, _hbound, heq, _hrhs⟩ :=
    outer_chart_facts (a := liftAP P φp) (W := liftWP P φp) (h := liftHP P (h2 Side.plus))
      (aX := aX) (WX := WX) (hX := hX) (b := 1) (T := P.T) (x₀ := P.x0)
      (D := sideDomain P Side.plus) hT hx0 xp (x0_sub_one_ne hgeo)
      (bridge_plus hgeo) (chart_plus_closed hgeo) d
  refine ⟨?_, hc, hp, hd⟩
  intro x t hx
  have h := heq (x, t) (chart_plus_open hgeo (x, t) hx)
  simpa only [liftAP, liftWP, liftHP, coordinate_chart (x0_sub_one_ne hgeo t)] using h
theorem parabolicC21_of_parts {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) S)
    (hdx : ∀ p ∈ S, HasDerivAt (fun x => u x p.2) (dx u p.1 p.2) p.1)
    (hcdx : ContinuousOn (fun p : ℝ × ℝ => dx u p.1 p.2) S)
    (hdxx : ∀ p ∈ S, HasDerivAt (fun x => dx u x p.2) (dxx u p.1 p.2) p.1)
    (hcdxx : ContinuousOn (fun p : ℝ × ℝ => dxx u p.1 p.2) S)
    (hdt : ∀ p ∈ S, HasDerivAt (fun t => u p.1 t) (dt u p.1 p.2) p.2)
    (hcdt : ContinuousOn (fun p : ℝ × ℝ => dt u p.1 p.2) S) :
    ParabolicC21On u S :=
  { continuous := hcont
    has_dx := hdx
    continuous_dx := hcdx
    has_dxx := hdxx
    continuous_dxx := hcdxx
    has_dt := hdt
    continuous_dt := hcdt }
theorem outer_chart_parabolicC21 {a W h aX WX hX : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (R : ℝ → ℝ → ℝ)
    (hT : 0 < T) (hx : Continuous x₀) (xp : ∀ t, x₀ (t + T) = x₀ t)
    (hn : ∀ t, x₀ t - b ≠ 0)
    (_bridge : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D)
    (chartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval)
    (chartOpen : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1)
    (d : OuterChartData a W h aX WX hX T)
    (hR : ∀ s ∈ spatialInterval, ∀ t,
      HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t) (R s t) spatialInterval s)
    (hcR : ContinuousOn (fun p : ℝ × ℝ => R ((p.1 - b) / (x₀ p.2 - b)) p.2) D)
    (hdt : ∀ p : ℝ × ℝ, p ∈ D →
      HasDerivAt (fun t => physical a W h b x₀ p.1 t) (dt (physical a W h b x₀) p.1 p.2) p.2)
    (hcdt : ContinuousOn (fun p : ℝ × ℝ => dt (physical a W h b x₀) p.1 p.2) D) :
    ParabolicC21On (physical a W h b x₀) D := by
  obtain ⟨_, hcont, _, hval, _, _, _⟩ :=
    outer_chart_facts (a := a) (W := W) (h := h) (aX := aX) (WX := WX) (hX := hX)
      (b := b) (T := T) (x₀ := x₀) (D := D) hT hx xp hn _bridge chartD d
  have hdx : ∀ p ∈ D, HasDerivAt (fun x => physical a W h b x₀ x p.2)
      (dx (physical a W h b x₀) p.1 p.2) p.1 := by
    intro p hp
    have hdata := hval p (chartOpen p hp)
    have hdxeq : dx (physical a W h b x₀) p.1 p.2 =
        rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2 := hdata.deriv
    rw [hdxeq]
    exact hdata
  have hcdx : ContinuousOn (fun p : ℝ × ℝ => dx (physical a W h b x₀) p.1 p.2) D := by
    have htarget : ContinuousOn
        (fun p : ℝ × ℝ => rhsOf a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) D := by
      have hrhs : ContinuousOn (fun q : ℝ × ℝ => rhsOf a W h b x₀ q.1 q.2) strip := by
        refine (d.ch.sub (d.cw.mul ?_)).div d.ca (fun q hq => d.hna q.1 hq.1 q.2)
        exact (solve_on_strip (a := a) (W := W) (h := h) (b := b) (T := T) (x₀ := x₀)
          hT hx xp d.ca d.cw d.ch d.hna d.per).2.1
      have hchartc : Continuous (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) :=
        (((continuous_fst.sub continuous_const).div
          ((hx.comp continuous_snd).sub continuous_const) (fun p => hn p.2))).prodMk continuous_snd
      have hcomp := hrhs.comp hchartc.continuousOn (fun p hp => ⟨chartD p hp, trivial⟩)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
    refine htarget.congr ?_
    intro p hp
    have hder := (hval p (chartOpen p hp)).deriv
    simpa only [dx] using hder
  have hdxx : ∀ p ∈ D, HasDerivAt (fun x => dx (physical a W h b x₀) x p.2)
      (dxx (physical a W h b x₀) p.1 p.2) p.1 := by
    intro p hp
    exact (outer_chart_dxx (a := a) (W := W) (h := h) (b := b) (x₀ := x₀) (D := D)
      R chartD hval hR p hp (chartOpen p hp)).2.2
  have hcdxx : ContinuousOn (fun p : ℝ × ℝ => dxx (physical a W h b x₀) p.1 p.2) D :=
    outer_chart_dxx_continuous (a := a) (W := W) (h := h) (b := b) (x₀ := x₀) (D := D)
      R hx hn chartOpen hval hR hcR
  exact parabolicC21_of_parts hcont hdx hcdx hdxx hcdxx hdt hcdt
end Rev128SecondOrderBarrier
