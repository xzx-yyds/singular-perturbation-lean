import SingularPerturbation.SecondOrder.Rev128SecOuterDt
import SingularPerturbation.SecondOrder.Rev128SecOuterEq
import SingularPerturbation.SecondOrder.Rev128SecOuterLimit
import SingularPerturbation.SecondOrder.Rev128SecOuterSource2
import SingularPerturbation.SecondOrder.Rev128SecU2Val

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
noncomputable def outer2Frozen (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  physical (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
    (outerEndpoint side) P.x0
theorem u1A_chart_eq_outerA (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) {x t : ℝ}
    (hne : P.x0 t - outerEndpoint side ≠ 0) :
    u1A P φm φp E side (u2S P side x t) t = outerA P (outer φm φp side) side x t := by
  have hcoord : coordinate (outerEndpoint side) P.x0 (u2S P side x t) t = x :=
    coordinate_u2S hne
  cases side with
  | minus =>
    show weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 (u2S P Side.minus x t) t, t)
      = weightA P.Am (Function.uncurry φm) (x, t)
    rw [show coordinate (-1) P.x0 (u2S P Side.minus x t) t = x from hcoord]
  | plus =>
    show weightA P.Ap (Function.uncurry φp) (coordinate 1 P.x0 (u2S P Side.plus x t) t, t)
      = weightA P.Ap (Function.uncurry φp) (x, t)
    rw [show coordinate 1 P.x0 (u2S P Side.plus x t) t = x from hcoord]
theorem u1W_chart_eq_outerW {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    u1W P φm φp E side (u2S P side x t) t = outerW P (outer φm φp side) side x t := by
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  have hcoord : coordinate (outerEndpoint side) P.x0 (u2S P side x t) t = x :=
    coordinate_u2S hne
  rw [outerW_eq_weightW i side hx]
  cases side with
  | minus =>
    show weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (coordinate (-1) P.x0 (u2S P Side.minus x t) t, t)
      = weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (x, t)
    rw [show coordinate (-1) P.x0 (u2S P Side.minus x t) t = x from hcoord]
  | plus =>
    show weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (coordinate 1 P.x0 (u2S P Side.plus x t) t, t)
      = weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (x, t)
    rw [show coordinate 1 P.x0 (u2S P Side.plus x t) t = x from hcoord]
theorem h2Chart_chart_eq_coeff2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    h2Chart P φm φp E side (u2S P side x t) t
      = coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
          (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) := by
  have hdef : h2Chart P φm φp E side (u2S P side x t) t = h2dir P φm φp E side x t := rfl
  rw [hdef, h2dir_eq_explicitSource2_uncond i side hx,
    ← coeff_two_frozen_eq_explicitSource2 i m side hx]
theorem outer2Frozen_boundary {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ t, outer2Frozen P φm φp E .minus (-1) t = 0 ∧
      outer2Frozen P φm φp E .plus 1 t = 0 := by
  have hgeo := i.toInputs.h.geometry
  intro t
  constructor
  · show physical (u1A P φm φp E .minus) (u1W P φm φp E .minus) (h2Chart P φm φp E .minus)
      (-1) P.x0 (-1) t = 0
    exact (physical_anchors _ _ _ (-1) P.x0 t
      (x0_sub_neg_one_ne hgeo.interface_inside t)).1
  · show physical (u1A P φm φp E .plus) (u1W P φm φp E .plus) (h2Chart P φm φp E .plus)
      1 P.x0 1 t = 0
    exact (physical_anchors _ _ _ 1 P.x0 t
      (x0_sub_one_ne hgeo.interface_inside t)).1
theorem outer2Frozen_equation {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∀ side x t, (x, t) ∈ sideOpen P side →
      sideA P side (outer φm φp side x t) x t 0 * dx (outer2Frozen P φm φp E side) x t +
        (derivWithin (fun u => sideA P side u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side x t) * dx (outer φm φp side) x t +
          derivWithin (fun u => sideF P side u x t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side x t)) * outer2Frozen P φm φp E side x t =
        coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
          (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) := by
  intro side x t hx
  have hgeo := i.toInputs.h.geometry
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side t
  have hS : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 :=
    chart_of_sideOpen hgeo.interface_inside hx
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
  have heq := physical_equation_chart
    (a := u1A P φm φp E side) (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
    (b := outerEndpoint side) (x₀ := P.x0) (x := x) (t := t)
    hA1.continuousOn hW1.continuousOn hH1.continuousOn (u1A_ne i side) hne hS
  have heq' : u1A P φm φp E side (u2S P side x t) t * dx (outer2Frozen P φm φp E side) x t
      + u1W P φm φp E side (u2S P side x t) t * outer2Frozen P φm φp E side x t
      = h2Chart P φm φp E side (u2S P side x t) t := heq
  rw [u1A_chart_eq_outerA P φm φp E side hne, u1W_chart_eq_outerW i side hx,
    h2Chart_chart_eq_coeff2 i m side hx] at heq'
  exact heq'
theorem outer2Frozen_source_limit {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∀ side x t, (x, t) ∈ sideOpen P side → Tendsto
      (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) :=
  outer2_source_limit_frozen i m
theorem rhsSlope_continuousOn_strip {a W h aS WS hS : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ca : ContinuousOn (Function.uncurry a) strip)
    (cw : ContinuousOn (Function.uncurry W) strip)
    (ch : ContinuousOn (Function.uncurry h) strip)
    (cu : ContinuousOn (Function.uncurry (sol a W h b x₀)) strip)
    (cas : ContinuousOn (Function.uncurry aS) strip)
    (cws : ContinuousOn (Function.uncurry WS) strip)
    (chs : ContinuousOn (Function.uncurry hS) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (cs : ContinuousOn (fun q : ℝ × ℝ => x₀ q.2 - b) strip) :
    ContinuousOn (fun q : ℝ × ℝ => rhsSlope a W h b x₀ aS WS hS q.1 q.2) strip := by
  have hnd : ∀ q ∈ strip, a q.1 q.2 ≠ 0 := fun q hq => hn q.1 hq.1 q.2
  have hs2 : ∀ q ∈ strip, a q.1 q.2 ^ 2 ≠ 0 := fun q hq => pow_ne_zero 2 (hnd q hq)
  have hu : ContinuousOn (fun q : ℝ × ℝ => h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2) strip :=
    ch.sub (cw.mul cu)
  have hnum : ContinuousOn (fun q : ℝ × ℝ =>
      (x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2)) strip := cs.mul hu
  have hquo : ContinuousOn (fun q : ℝ × ℝ =>
      ((x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2)) / a q.1 q.2) strip :=
    hnum.div ca hnd
  have hmid : ContinuousOn (fun q : ℝ × ℝ =>
      WS q.1 q.2 * sol a W h b x₀ q.1 q.2 + W q.1 q.2 *
        (((x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2)) / a q.1 q.2)) strip :=
    (cws.mul cu).add (cw.mul hquo)
  have hpre : ContinuousOn (fun q : ℝ × ℝ => hS q.1 q.2 - (WS q.1 q.2 * sol a W h b x₀ q.1 q.2
      + W q.1 q.2 * (((x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2))
        / a q.1 q.2))) strip :=
    chs.sub hmid
  have hmul1 : ContinuousOn (fun q : ℝ × ℝ => (hS q.1 q.2 - (WS q.1 q.2 * sol a W h b x₀ q.1 q.2
      + W q.1 q.2 * (((x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2))
        / a q.1 q.2))) * a q.1 q.2) strip :=
    hpre.mul ca
  have hmul2 : ContinuousOn (fun q : ℝ × ℝ =>
      (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2) * aS q.1 q.2) strip := hu.mul cas
  have hsub : ContinuousOn (fun q : ℝ × ℝ => (hS q.1 q.2 - (WS q.1 q.2 * sol a W h b x₀ q.1 q.2
      + W q.1 q.2 * (((x₀ q.2 - b) * (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2))
        / a q.1 q.2))) * a q.1 q.2
      - (h q.1 q.2 - W q.1 q.2 * sol a W h b x₀ q.1 q.2) * aS q.1 q.2) strip :=
    hmul1.sub hmul2
  have hden : ContinuousOn (fun q : ℝ × ℝ => a q.1 q.2 ^ 2) strip := ca.pow 2
  refine (hsub.div hden hs2).congr ?_
  rintro ⟨s, t⟩ _
  simp only [rhsSlope, Pi.div_apply]
theorem outer2Frozen_regular {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ParabolicC21On (outer2Frozen P φm φp E side) (sideOpen P side) := by
  have hgeo := i.toInputs.h.geometry
  have hb : outerEndpoint side = outerEndpoint side := rfl
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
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

  let h2S : ℝ → ℝ → ℝ :=
    fun s t => direction strip (Function.uncurry (h2Chart P φm φp E side)) (1, 0) (s, t)
  have ch2S : ContinuousOn (Function.uncurry h2S) strip := by
    have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
    have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0)) (by simpa only [Nat.cast_zero, zero_add] using hH1)
    exact contDiffOn_zero.mp h

  have hR : ∀ s ∈ spatialInterval, ∀ τ,
      HasDerivWithinAt
        (fun z => rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
          (outerEndpoint side) P.x0 z τ)
        (rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
          (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
          h2S s τ) spatialInterval s := by
    intro s hs τ
    exact rhsOf_hasDerivWithinAt hs (hn s hs τ)
      (chart_sDeriv_of_contDiffOn_one hA1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hW1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hH1 s hs τ)
      (sol_sDeriv_within hA1 hW1 hH1 hn s hs τ)

  have hcu : ContinuousOn
      (fun p : ℝ × ℝ => sol (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 p.1 p.2) strip :=
    sol_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      i.toInputs.hx.continuous
  have hcR : ContinuousOn
      (fun p : ℝ × ℝ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) h2S
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2)
      (sideOpen P side) := by
    have hcs : ContinuousOn (fun q : ℝ × ℝ => P.x0 q.2 - outerEndpoint side) strip :=
      ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const).continuousOn
    have hcas : ContinuousOn (Function.uncurry (u1AS P φm φp E side)) strip := by
      have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
      have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0))
        (by simpa only [Nat.cast_zero, zero_add] using hA1)
      exact contDiffOn_zero.mp h
    have hcws : ContinuousOn (Function.uncurry (u1WS P φm φp E side)) strip := by
      have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
      have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0))
        (by simpa only [Nat.cast_zero, zero_add] using hW1)
      exact contDiffOn_zero.mp h
    have hRstrip : ContinuousOn
        (fun q : ℝ × ℝ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
          (h2Chart P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
          (u1WS P φm φp E side) h2S q.1 q.2) strip :=
      rhsSlope_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn
        hcu hcas hcws ch2S hn hcs
    have hchartc : Continuous (fun p : ℝ × ℝ =>
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side), p.2)) :=
      (((continuous_fst.sub continuous_const).div
        ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const)
        (fun p => hnb p.2))).prodMk continuous_snd
    have := hRstrip.comp hchartc.continuousOn (fun p hp => ⟨hchartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => outer2Frozen P φm φp E side p.1 p.2) (sideOpen P side) := by
    have hchartc : Continuous (fun p : ℝ × ℝ =>
        ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side), p.2)) :=
      (((continuous_fst.sub continuous_const).div
        ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const)
        (fun p => hnb p.2))).prodMk continuous_snd
    have := hcu.comp hchartc.continuousOn (fun p hp => ⟨hchartD p hp, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, outer2Frozen, physical] using this
  refine parabolicC21_of_parts hcont ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := physical_deriv_value (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (hnb p.2) (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) (hchartOpen p hp)
    have hdx : dx (outer2Frozen P φm φp E side) p.1 p.2
        = rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
            (outerEndpoint side) P.x0
            ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2 := h.deriv
    rw [hdx]
    show HasDerivAt (fun x => physical (u1A P φm φp E side) (u1W P φm φp E side)
      (h2Chart P φm φp E side) (outerEndpoint side) P.x0 x p.2) _ p.1
    exact h
  ·
    have hrhs : ContinuousOn
        (fun p : ℝ × ℝ => rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
          (h2Chart P φm φp E side) (outerEndpoint side) P.x0
          ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2)
        (sideOpen P side) := by
      have hrstrip : ContinuousOn
          (fun q : ℝ × ℝ => rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
            (h2Chart P φm φp E side) (outerEndpoint side) P.x0 q.1 q.2) strip := by
        have hsub : ContinuousOn
            (fun q : ℝ × ℝ => h2Chart P φm φp E side q.1 q.2
              - u1W P φm φp E side q.1 q.2 *
                sol (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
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
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (hnb p.2) (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) (hchartOpen p hp)
    simp only [dx]
    rw [show (fun y => outer2Frozen P φm φp E side y p.2)
        = (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side)
            (h2Chart P φm φp E side) (outerEndpoint side) P.x0 y p.2) from rfl]
    exact h.deriv
  · intro p hp
    exact (outer_chart_dxx (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (D := sideOpen P side)
      (fun s τ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) h2S s τ)
      hchartD (fun p hp => physical_deriv_value (a := u1A P φm φp E side)
        (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
        (b := outerEndpoint side) (x₀ := P.x0) (hnb p.2)
        (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) hp)
      hR p hp (hchartOpen p hp)).2.2
  · exact outer_chart_dxx_continuous (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (D := sideOpen P side)
      (fun s τ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) h2S s τ)
      i.toInputs.hx.continuous hnb hchartOpen
      (fun p hp => physical_deriv_value (a := u1A P φm φp E side)
        (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
        (b := outerEndpoint side) (x₀ := P.x0) (hnb p.2)
        (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs p.2) hp)
      hR hcR
  · intro p hp
    have h := physical_hasDerivAt_time (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      hA1 hW1 hH1 hn hx0 (hchartOpen p hp)
    have hdt : dt (outer2Frozen P φm φp E side) p.1 p.2
        = physicalTimeValue (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
            (outerEndpoint side) P.x0 p.1 p.2 := by
      simp only [dt]
      exact h.deriv
    rw [hdt]
    exact h
  · have hcont := physicalTimeValue_continuousOn (a := u1A P φm φp E side)
      (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
      (b := outerEndpoint side) (x₀ := P.x0) (D := sideOpen P side)
      hA1 hW1 hH1 hn hx0 hnzp hchartD
    refine hcont.congr ?_
    intro p hp
    simp only [dt]
    exact (physical_hasDerivAt_time (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      hA1 hW1 hH1 hn hx0 (hchartOpen p hp)).deriv
theorem outer2Frozen_periodic_of_per {P : EquationData} {φm φp : Field} {E : ℝ}
    {side : Side}
    (hper : ∀ s ∈ spatialInterval,
      Function.Periodic (u1A P φm φp E side s) P.T ∧
        Function.Periodic (u1W P φm φp E side s) P.T ∧
        Function.Periodic (h2Chart P φm φp E side s) P.T)
    (hT : 0 < P.T) (hx : Continuous P.x0) (xp : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (ca : ContinuousOn (Function.uncurry (u1A P φm φp E side)) strip)
    (cw : ContinuousOn (Function.uncurry (u1W P φm φp E side)) strip)
    (ch : ContinuousOn (Function.uncurry (h2Chart P φm φp E side)) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, u1A P φm φp E side s t ≠ 0)
    (chartD : ∀ p ∈ sideDomain P side,
      (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ spatialInterval) :
    ∀ x t, (x, t) ∈ sideDomain P side →
      outer2Frozen P φm φp E side x (t + P.T) = outer2Frozen P φm φp E side x t := by
  obtain ⟨-, -, hup, -, -⟩ :=
    solve_on_strip (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := h2Chart P φm φp E side) (b := outerEndpoint side) (T := P.T) (x₀ := P.x0)
      hT hx xp ca cw ch hn hper
  intro x t hx'
  have hsD := chartD (x, t) hx'
  simp only [outer2Frozen, physical]
  have hxp : (x - outerEndpoint side) / (P.x0 (t + P.T) - outerEndpoint side)
      = (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) := by rw [xp t]
  rw [hxp]
  exact hup _ hsD t
theorem u1A_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1A P φm φp E side s) P.T := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 ≤ E := i.toInputs.hE.le
  intro s hs t
  cases side with
  | minus =>
    have hdp := data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
      (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm) hE
      (fun p => by simp only [leftClosed, mem_ofPred_eq, hgeo.interface_periodic])
      (fun p hp => i.toInputs.h.periodic_m p hp)
      (fun p hp => i.toInputs.h.range_m p hp) i.toInputs.pAm i.toInputs.pfm
    have hpD : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
      coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
    have hcoord : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, hgeo.interface_periodic]
    have h := (hdp (coordinate (-1) P.x0 s t, t) hpD).1
    show weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 s (t + P.T), t + P.T)
      = weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
    rw [hcoord]
    exact h
  | plus =>
    have hdp := data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
      (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp) hE
      (fun p => by simp only [rightClosed, mem_ofPred_eq, hgeo.interface_periodic])
      (fun p hp => i.toInputs.h.periodic_p p hp)
      (fun p hp => i.toInputs.h.range_p p hp) i.toInputs.pAp i.toInputs.pfp
    have hpD : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
      coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
    have hcoord : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, hgeo.interface_periodic]
    have h := (hdp (coordinate 1 P.x0 s t, t) hpD).1
    show weightA P.Ap (Function.uncurry φp) (coordinate 1 P.x0 s (t + P.T), t + P.T)
      = weightA P.Ap (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
    rw [hcoord]
    exact h
theorem u1W_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1W P φm φp E side s) P.T := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 ≤ E := i.toInputs.hE.le
  intro s hs t
  cases side with
  | minus =>
    have hdp := data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
      (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm) hE
      (fun p => by simp only [leftClosed, mem_ofPred_eq, hgeo.interface_periodic])
      (fun p hp => i.toInputs.h.periodic_m p hp)
      (fun p hp => i.toInputs.h.range_m p hp) i.toInputs.pAm i.toInputs.pfm
    have hpD : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
      coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
    have hcoord : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, hgeo.interface_periodic]
    have h := (hdp (coordinate (-1) P.x0 s t, t) hpD).2.1
    show weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (coordinate (-1) P.x0 s (t + P.T), t + P.T)
      = weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
    rw [hcoord]
    exact h
  | plus =>
    have hdp := data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
      (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp) hE
      (fun p => by simp only [rightClosed, mem_ofPred_eq, hgeo.interface_periodic])
      (fun p hp => i.toInputs.h.periodic_p p hp)
      (fun p hp => i.toInputs.h.range_p p hp) i.toInputs.pAp i.toInputs.pfp
    have hpD : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
      coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
    have hcoord : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, hgeo.interface_periodic]
    have h := (hdp (coordinate 1 P.x0 s t, t) hpD).2.1
    show weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (coordinate 1 P.x0 s (t + P.T), t + P.T)
      = weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
    rw [hcoord]
    exact h
structure Outer2FrozenFields (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (E : ℝ) : Prop where
  boundary : ∀ t, outer2Frozen P φm φp E .minus (-1) t = 0 ∧
    outer2Frozen P φm φp E .plus 1 t = 0
  equation : ∀ side x t, (x, t) ∈ sideOpen P side →
    sideA P side (outer φm φp side x t) x t 0 * dx (outer2Frozen P φm φp E side) x t +
      (derivWithin (fun u => sideA P side u x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t) * dx (outer φm φp side) x t +
        derivWithin (fun u => sideF P side u x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t)) * outer2Frozen P φm φp E side x t =
      coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)
  source_limit : ∀ side x t, (x, t) ∈ sideOpen P side → Tendsto
    (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
    (𝓝[>] (0 : ℝ))
    (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)))
  regular : ∀ side, ParabolicC21On (outer2Frozen P φm φp E side) (sideOpen P side)
  periodic : ∀ side x t, (x, t) ∈ sideDomain P side →
    outer2Frozen P φm φp E side x (t + P.T) = outer2Frozen P φm φp E side x t
end Rev128SecondOrderBarrier
