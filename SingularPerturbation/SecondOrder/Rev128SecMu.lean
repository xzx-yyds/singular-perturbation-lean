import SingularPerturbation.SecondOrder.Rev128SecU2Fields

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def muSource (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => 1 - u1W P φm φp E side s t
noncomputable def muSourceS (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => Pullback.SideJets.direction strip
    (Function.uncurry (muSource P φm φp E side)) (1, 0) (s, t)
noncomputable def muU (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
    (outerEndpoint side) P.x0
noncomputable def muSide (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => muU P φm φp E side x t + 1
theorem mu_A_pos {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {x t : ℝ} (hx : (x, t) ∈ leftClosed P.x0) :
    0 < outerA P φm Side.minus x t :=
  i.h.sign_m (x, t) hx
theorem mu_A_neg {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {x t : ℝ} (hx : (x, t) ∈ rightClosed P.x0) :
    outerA P φp Side.plus x t < 0 :=
  i.h.sign_p (x, t) hx
theorem muSource_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (muSource P φm φp E side)) strip := by
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry (u1W P φm φp E side)) strip :=
    (frozen_triple_c1 i side).2.1
  have hfun : Function.uncurry (muSource P φm φp E side)
      = fun q : ℝ × ℝ => (1 : ℝ) - Function.uncurry (u1W P φm φp E side) q := by
    funext q
    rfl
  rw [hfun]
  exact contDiffOn_const.sub hW1
theorem muSourceS_continuousOn {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContinuousOn (Function.uncurry (muSourceS P φm φp E side)) strip := by
  have h := Pullback.SideJets.direction_smooth (n := 0)
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) (v := ((1, 0) : ℝ × ℝ))
    (by simpa only [Nat.cast_zero, zero_add, strip, spatialInterval] using
      muSource_contDiffOn_one i side)
  exact contDiffOn_zero.mp h
theorem mu_boundary {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ t, muSide P φm φp E .minus (-1) t = 1 ∧ muSide P φm φp E .plus 1 t = 1 := by
  have hgeo := i.toInputs.h.geometry
  intro t
  constructor
  · show physical (u1A P φm φp E .minus) (u1W P φm φp E .minus) (muSource P φm φp E .minus)
      (-1) P.x0 (-1) t + 1 = 1
    rw [(physical_anchors _ _ _ (-1) P.x0 t (x0_sub_neg_one_ne hgeo.interface_inside t)).1]
    ring
  · show physical (u1A P φm φp E .plus) (u1W P φm φp E .plus) (muSource P φm φp E .plus)
      1 P.x0 1 t + 1 = 1
    rw [(physical_anchors _ _ _ 1 P.x0 t (x0_sub_one_ne hgeo.interface_inside t)).1]
    ring
theorem dx_muSide (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) (x t : ℝ) :
    dx (muSide P φm φp E side) x t = dx (muU P φm φp E side) x t := by
  simp only [dx, muSide]
  exact deriv_add_const 1
theorem dt_muSide (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) (x t : ℝ) :
    dt (muSide P φm φp E side) x t = dt (muU P φm φp E side) x t := by
  simp only [dt, muSide]
  exact deriv_add_const 1
theorem dxx_muSide (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) (x t : ℝ) :
    dxx (muSide P φm φp E side) x t = dxx (muU P φm φp E side) x t := by
  have h1 : (fun x => dx (muSide P φm φp E side) x t)
      = (fun x => dx (muU P φm φp E side) x t) := by
    funext x
    exact dx_muSide P φm φp E side x t
  simp only [dxx, h1]
theorem mu_equation {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ side x t, (x, t) ∈ sideOpen P side →
      outerA P (outer φm φp side) side x t * dx (muSide P φm φp E side) x t +
        outerW P (outer φm φp side) side x t * muSide P φm φp E side x t = 1 := by
  intro side x t hx
  have hgeo := i.toInputs.h.geometry
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side t
  have hS : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 :=
    chart_of_sideOpen hgeo.interface_inside hx
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := muSource_contDiffOn_one i side

  have heq := physical_equation_chart
    (a := u1A P φm φp E side) (W := u1W P φm φp E side) (h := muSource P φm φp E side)
    (b := outerEndpoint side) (x₀ := P.x0) (x := x) (t := t)
    hA1.continuousOn hW1.continuousOn hH1.continuousOn (u1A_ne i side) hne hS
  have hAchart := u1A_chart_eq_outerA P φm φp E side (x := x) (t := t) hne
  have hWchart := u1W_chart_eq_outerW (p₀ := p₀) i side (x := x) (t := t) hx
  simp only [u2S] at hAchart hWchart
  rw [hAchart, hWchart] at heq
  have hsrc : muSource P φm φp E side ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t
      = 1 - outerW P (outer φm φp side) side x t := by
    show 1 - u1W P φm φp E side ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t
      = 1 - outerW P (outer φm φp side) side x t
    exact congrArg (fun z => 1 - z) hWchart
  rw [hsrc] at heq

  have hmain : outerA P (outer φm φp side) side x t
      * dx (physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0) x t
      + outerW P (outer φm φp side) side x t
        * (physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0 x t + 1) = 1 := by
    linear_combination heq
  rw [dx_muSide P φm φp E side x t]
  show outerA P (outer φm φp side) side x t
      * dx (physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0) x t
      + outerW P (outer φm φp side) side x t
        * (physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0 x t + 1) = 1
  exact hmain
theorem parabolicC21On_add_const {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {c : ℝ}
    (h : ParabolicC21On u S) : ParabolicC21On (fun x t => u x t + c) S := by
  have hdx : ∀ x t, dx (fun x t => u x t + c) x t = dx u x t := fun x t => deriv_add_const c
  have hdxx : ∀ x t, dxx (fun x t => u x t + c) x t = dxx u x t := by
    intro x t
    have hfun : (fun y => dx (fun x t => u x t + c) y t) = (fun y => dx u y t) :=
      funext (fun y => hdx y t)
    simp only [dxx, hfun]
  have hdt : ∀ x t, dt (fun x t => u x t + c) x t = dt u x t := fun x t => deriv_add_const c
  refine
  { continuous := h.continuous.add continuousOn_const
    has_dx := ?_
    continuous_dx := ?_
    has_dxx := ?_
    has_dt := ?_
    continuous_dxx := ?_
    continuous_dt := ?_ }
  · intro p hp
    rw [hdx p.1 p.2]
    simpa using (h.has_dx p hp).add_const c
  · have heq : (fun p : ℝ × ℝ => dx (fun x t => u x t + c) p.1 p.2)
        = (fun p : ℝ × ℝ => dx u p.1 p.2) := funext (fun p => hdx p.1 p.2)
    rw [heq]
    exact h.continuous_dx
  · intro p hp
    have hfun : (fun x => dx (fun x t => u x t + c) x p.2) = (fun x => dx u x p.2) :=
      funext (fun x => hdx x p.2)
    rw [hfun, hdxx p.1 p.2]
    exact h.has_dxx p hp
  · intro p hp
    rw [hdt p.1 p.2]
    simpa using (h.has_dt p hp).add_const c
  · have heq : (fun p : ℝ × ℝ => dxx (fun x t => u x t + c) p.1 p.2)
        = (fun p : ℝ × ℝ => dxx u p.1 p.2) := funext (fun p => hdxx p.1 p.2)
    rw [heq]
    exact h.continuous_dxx
  · have heq : (fun p : ℝ × ℝ => dt (fun x t => u x t + c) p.1 p.2)
        = (fun p : ℝ × ℝ => dt u p.1 p.2) := funext (fun p => hdt p.1 p.2)
    rw [heq]
    exact h.continuous_dt
theorem muU_regular {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ParabolicC21On (muU P φm φp E side) (sideOpen P side) := by
  have hgeo := i.toInputs.h.geometry
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := muSource_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ t, u1A P φm φp E side s t ≠ 0 := u1A_ne i side
  have hx0 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hnb : ∀ t, P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side
  have hnzp : ∀ p ∈ sideOpen P side, P.x0 p.2 - outerEndpoint side ≠ 0 :=
    fun p _ => hnb p.2
  have hchartD : ∀ p ∈ sideOpen P side,
      (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ spatialInterval :=
    fun p hp => chart_of_sideDomain hgeo.interface_inside
      (sideOpen_subset_sideDomain P side hp)
  have hchartOpen : ∀ p ∈ sideOpen P side,
      (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => chart_of_sideOpen hgeo.interface_inside hp

  have hR : ∀ s ∈ spatialInterval, ∀ τ,
      HasDerivWithinAt
        (fun z => rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0 z τ)
        (rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
          (muSourceS P φm φp E side) s τ) spatialInterval s := by
    intro s hs τ
    exact rhsOf_hasDerivWithinAt (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0) hs (hn s hs τ)
      (chart_sDeriv_of_contDiffOn_one hA1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hW1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hH1 s hs τ)
      (sol_sDeriv_within hA1 hW1 hH1 hn s hs τ)

  have hcu : ContinuousOn
      (fun p : ℝ × ℝ => sol (u1A P φm φp E side) (u1W P φm φp E side)
        (muSource P φm φp E side) (outerEndpoint side) P.x0 p.1 p.2) strip :=
    sol_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      i.toInputs.hx.continuous

  have hcR : ContinuousOn
      (fun p : ℝ × ℝ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (muSource P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) (muSourceS P φm φp E side)
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2)
      (sideOpen P side) := by
    have hcs : ContinuousOn (fun q : ℝ × ℝ => P.x0 q.2 - outerEndpoint side) strip :=
      ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const).continuousOn
    have hcas : ContinuousOn (Function.uncurry (u1AS P φm φp E side)) strip := by
      have h := Pullback.SideJets.direction_smooth (n := 0)
        (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) (v := ((1, 0) : ℝ × ℝ))
        (by simpa only [Nat.cast_zero, zero_add, strip, spatialInterval] using hA1)
      exact contDiffOn_zero.mp h
    have hcws : ContinuousOn (Function.uncurry (u1WS P φm φp E side)) strip := by
      have h := Pullback.SideJets.direction_smooth (n := 0)
        (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) (v := ((1, 0) : ℝ × ℝ))
        (by simpa only [Nat.cast_zero, zero_add, strip, spatialInterval] using hW1)
      exact contDiffOn_zero.mp h
    have hRstrip : ContinuousOn
        (fun q : ℝ × ℝ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
          (muSource P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
          (u1WS P φm φp E side) (muSourceS P φm φp E side) q.1 q.2) strip :=
      rhsSlope_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn
        hcu hcas hcws (muSourceS_continuousOn i side) hn hcs
    have hchartc : Continuous (fun p : ℝ × ℝ =>
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side), p.2)) :=
      (((continuous_fst.sub continuous_const).div
        ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const)
        (fun p => hnb p.2))).prodMk continuous_snd
    have := hRstrip.comp hchartc.continuousOn (fun p hp => ⟨hchartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this

  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => muU P φm φp E side p.1 p.2) (sideOpen P side) := by
    have hchartc : Continuous (fun p : ℝ × ℝ =>
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side), p.2)) :=
      (((continuous_fst.sub continuous_const).div
        ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const)
        (fun p => hnb p.2))).prodMk continuous_snd
    have := hcu.comp hchartc.continuousOn (fun p hp => ⟨hchartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, muU, physical] using this
  refine parabolicC21_of_parts hcont ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := physical_deriv_value (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (hnb p.2) (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) (hchartOpen p hp)
    have hdx : dx (muU P φm φp E side) p.1 p.2
        = rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0
            ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2 := h.deriv
    rw [hdx]
    show HasDerivAt (fun x => physical (u1A P φm φp E side) (u1W P φm φp E side)
      (muSource P φm φp E side) (outerEndpoint side) P.x0 x p.2) _ p.1
    exact h
  · have hrhs : ContinuousOn
        (fun p : ℝ × ℝ => rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
          (muSource P φm φp E side) (outerEndpoint side) P.x0
          ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2)
        (sideOpen P side) := by
      have hrstrip : ContinuousOn
          (fun q : ℝ × ℝ => rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
            (muSource P φm φp E side) (outerEndpoint side) P.x0 q.1 q.2) strip := by
        have hsub : ContinuousOn
            (fun q : ℝ × ℝ => muSource P φm φp E side q.1 q.2
              - u1W P φm φp E side q.1 q.2 *
                sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
                  (outerEndpoint side) P.x0 q.1 q.2) strip :=
          hH1.continuousOn.sub (hW1.continuousOn.mul hcu)
        exact hsub.div hA1.continuousOn (fun q hq => hn q.1 hq.1 q.2)
      have hchartc : Continuous (fun p : ℝ × ℝ =>
          ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side), p.2)) :=
        (((continuous_fst.sub continuous_const).div
          ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const)
          (fun p => hnb p.2))).prodMk continuous_snd
      have := hrstrip.comp hchartc.continuousOn (fun p hp => ⟨hchartD p hp, trivial⟩)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
    refine hrhs.congr ?_
    intro p hp
    have h := physical_deriv_value (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (hnb p.2) (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) (hchartOpen p hp)
    simp only [dx]
    rw [show (fun y => muU P φm φp E side y p.2)
        = (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side)
            (muSource P φm φp E side) (outerEndpoint side) P.x0 y p.2) from rfl]
    exact h.deriv
  · intro p hp
    exact (outer_chart_dxx (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (D := sideOpen P side)
      (fun s τ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (muSource P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) (muSourceS P φm φp E side) s τ)
      hchartD (fun p hp => physical_deriv_value (a := u1A P φm φp E side)
        (W := u1W P φm φp E side) (h := muSource P φm φp E side)
        (b := outerEndpoint side) (x₀ := P.x0) (hnb p.2)
        (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) hp)
      hR p hp (hchartOpen p hp)).2.2
  · exact outer_chart_dxx_continuous (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (D := sideOpen P side)
      (fun s τ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (muSource P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) (muSourceS P φm φp E side) s τ)
      i.toInputs.hx.continuous hnb hchartOpen
      (fun p hp => physical_deriv_value (a := u1A P φm φp E side)
        (W := u1W P φm φp E side) (h := muSource P φm φp E side)
        (b := outerEndpoint side) (x₀ := P.x0) (hnb p.2)
        (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) hp)
      hR hcR
  · intro p hp
    have h := physical_hasDerivAt_time (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      hA1 hW1 hH1 hn hx0 (hchartOpen p hp)
    have hdt : dt (muU P φm φp E side) p.1 p.2
        = physicalTimeValue (u1A P φm φp E side) (u1W P φm φp E side)
            (muSource P φm φp E side) (outerEndpoint side) P.x0 p.1 p.2 := by
      simp only [dt]
      exact h.deriv
    rw [hdt]
    exact h
  · have hcont' := physicalTimeValue_continuousOn (a := u1A P φm φp E side)
      (W := u1W P φm φp E side) (h := muSource P φm φp E side)
      (b := outerEndpoint side) (x₀ := P.x0) (D := sideOpen P side)
      hA1 hW1 hH1 hn hx0 hnzp hchartD
    refine hcont'.congr ?_
    intro p hp
    simp only [dt]
    exact (physical_hasDerivAt_time (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      hA1 hW1 hH1 hn hx0 (hchartOpen p hp)).deriv
theorem mu_regular {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ParabolicC21On (muSide P φm φp E side) (sideOpen P side) := by
  have h := muU_regular i side
  have hfun : muSide P φm φp E side = fun x t => muU P φm φp E side x t + 1 := rfl
  rw [hfun]
  exact parabolicC21On_add_const h
theorem mu_periodic {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ x t, (x, t) ∈ sideDomain P side →
      muSide P φm φp E side x (t + P.T) = muSide P φm φp E side x t := by
  have hgeo := i.toInputs.h.geometry
  have hT : 0 < P.T := hgeo.period_pos
  have hx : Continuous P.x0 := i.toInputs.hx.continuous
  have xp : ∀ t, P.x0 (t + P.T) = P.x0 t := fun t => i.toInputs.h.geometry.interface_periodic t
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := muSource_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ t, u1A P φm φp E side s t ≠ 0 := u1A_ne i side
  have hperA := u1A_periodicT i side
  have hperW := u1W_periodicT i side
  have hper : ∀ s ∈ spatialInterval,
      Function.Periodic (u1A P φm φp E side s) P.T ∧
        Function.Periodic (u1W P φm φp E side s) P.T ∧
        Function.Periodic (muSource P φm φp E side s) P.T := by
    intro s hs
    refine ⟨hperA s hs, hperW s hs, ?_⟩
    intro t
    show 1 - u1W P φm φp E side s (t + P.T) = 1 - u1W P φm φp E side s t
    rw [hperW s hs t]
  obtain ⟨-, -, hup, -, -⟩ :=
    solve_on_strip (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := muSource P φm φp E side) (b := outerEndpoint side) (T := P.T) (x₀ := P.x0)
      hT hx xp hA1.continuousOn hW1.continuousOn hH1.continuousOn hn hper
  intro x t hx'
  have hsD : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ spatialInterval :=
    chart_of_sideDomain hgeo.interface_inside hx'
  show muU P φm φp E side x (t + P.T) + 1 = muU P φm φp E side x t + 1
  simp only [muU, physical]
  have hxp : (x - outerEndpoint side) / (P.x0 (t + P.T) - outerEndpoint side)
      = (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) := by rw [xp t]
  rw [hxp]
  rw [hup _ hsD t]
end Rev128SecondOrderBarrier
