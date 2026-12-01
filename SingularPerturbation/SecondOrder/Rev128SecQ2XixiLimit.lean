import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecQ2Xixi

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem derivWithin_Icc_eq_field {f g : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ContinuousOn f (Icc α β))
    (hfg : ∀ x ∈ Ioo α β, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc α β)) :
    EqOn (derivWithin f (Icc α β)) g (Icc α β) :=
  fun x hx =>
    (hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hαβ hf hfg hg x hx).derivWithin
      ((uniqueDiffOn_Icc hαβ) x hx)
theorem derivWithin_Icc_eq_field_two {f h : ℝ → ℝ} (g : ℝ → ℝ) {α β : ℝ} (hαβ : α < β)
    (hf : ContinuousOn f (Icc α β))
    (hfg : ∀ x ∈ Ioo α β, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc α β))
    (hgh : ∀ x ∈ Ioo α β, HasDerivAt g (h x) x)
    (hh : ContinuousOn h (Icc α β)) :
    EqOn (fun x => derivWithin (derivWithin f (Icc α β)) (Icc α β) x) h (Icc α β) := by
  have h1 : EqOn (derivWithin f (Icc α β)) g (Icc α β) :=
    derivWithin_Icc_eq_field hαβ hf hfg hg
  have h2 : EqOn (derivWithin g (Icc α β)) h (Icc α β) :=
    derivWithin_Icc_eq_field hαβ hg hgh hh
  intro x hx
  show derivWithin (derivWithin f (Icc α β)) (Icc α β) x = h x
  rw [derivWithin_congr h1 (h1 hx)]
  exact h2 hx
noncomputable def chartSlope (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  fun x => rhsOf a W h b x₀ ((x - b) / (x₀ t - b)) t
noncomputable def chartSlope2 (a W h aS WS hS : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ)
    (t : ℝ) : ℝ → ℝ :=
  fun x => rhsSlope a W h b x₀ aS WS hS ((x - b) / (x₀ t - b)) t / (x₀ t - b)
noncomputable def h2ChartS (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => Pullback.SideJets.direction strip (Function.uncurry (h2Chart P φm φp E side)) (1, 0) (s, t)
theorem chartSlope_contDiffOn_of_chart {a W h : ℝ → ℝ → ℝ} {side : Side} {t : ℝ} {n : ℕ}
    (hn : n ≤ 3) (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ n (Function.uncurry (rhsOf a W h (outerEndpoint side) P.x0)) strip) :
    ContDiffOn ℝ n (chartSlope a W h (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hcomp : ContDiffOn ℝ n
      (fun p : ℝ × ℝ => Function.uncurry (rhsOf a W h (outerEndpoint side) P.x0)
        (chartInv (outerEndpoint side) P.x0 p)) (sideDomain P side) :=
    chartComp_contDiffOn (P := P) (side := side) (n := n) hn i hG
  have hcomp' : ContDiffOn ℝ n
      (Function.uncurry (fun x τ => chartSlope a W h (outerEndpoint side) P.x0 τ x))
      (sideDomain P side) := by
    refine hcomp.congr ?_
    intro p _
    rfl
  exact slice_contDiffOn (P := P) (side := side) (t := t)
    (F := fun x τ => chartSlope a W h (outerEndpoint side) P.x0 τ x) hcomp'
theorem chartSlope2_contDiffOn_of_chart {a W h aS WS hS : ℝ → ℝ → ℝ} {side : Side} {t : ℝ}
    {n : ℕ} (hn : n ≤ 3) (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ n
      (Function.uncurry (rhsSlope a W h (outerEndpoint side) P.x0 aS WS hS)) strip) :
    ContDiffOn ℝ n (chartSlope2 a W h aS WS hS (outerEndpoint side) P.x0 t)
      (sideInterval P side t) := by
  have hden : ContDiffOn ℝ n (fun p : ℝ × ℝ => P.x0 p.2 - outerEndpoint side)
      (sideDomain P side) := by
    have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ => P.x0 p.2 - outerEndpoint side) :=
      (i.toInputs.hx.sub contDiff_const).comp contDiff_snd
    exact (h1.of_le (by exact_mod_cast hn)).contDiffOn
  have hmap := chartComp_contDiffOn (P := P) (side := side) (n := n) hn i hG
  have hdiv : ContDiffOn ℝ n
      (fun p : ℝ × ℝ => Function.uncurry (rhsSlope a W h (outerEndpoint side) P.x0 aS WS hS)
        (chartInv (outerEndpoint side) P.x0 p) / (P.x0 p.2 - outerEndpoint side))
      (sideDomain P side) :=
    hmap.div hden (fun p _ => x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side p.2)
  have hdiv' : ContDiffOn ℝ n
      (Function.uncurry (fun x τ => chartSlope2 a W h aS WS hS (outerEndpoint side) P.x0 τ x))
      (sideDomain P side) := by
    refine hdiv.congr ?_
    intro p _
    rfl
  exact slice_contDiffOn (P := P) (side := side) (t := t)
    (F := fun x τ => chartSlope2 a W h aS WS hS (outerEndpoint side) P.x0 τ x) hdiv'
theorem chartSlope_hasDerivAt_chartSlope2 {a W h aS WS hS : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {t x : ℝ} (_hne : x₀ t - b ≠ 0)
    (hx : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1)
    (hane : a ((x - b) / (x₀ t - b)) t ≠ 0)
    (haS : HasDerivWithinAt (fun z => a z t) (aS ((x - b) / (x₀ t - b)) t) spatialInterval
      ((x - b) / (x₀ t - b)))
    (hWS : HasDerivWithinAt (fun z => W z t) (WS ((x - b) / (x₀ t - b)) t) spatialInterval
      ((x - b) / (x₀ t - b)))
    (hHS : HasDerivWithinAt (fun z => h z t) (hS ((x - b) / (x₀ t - b)) t) spatialInterval
      ((x - b) / (x₀ t - b)))
    (hu : HasDerivWithinAt (fun z => sol a W h b x₀ z t)
      (((x₀ t - b) * (h ((x - b) / (x₀ t - b)) t
        - W ((x - b) / (x₀ t - b)) t * sol a W h b x₀ ((x - b) / (x₀ t - b)) t))
        / a ((x - b) / (x₀ t - b)) t) spatialInterval ((x - b) / (x₀ t - b))) :
    HasDerivAt (chartSlope a W h b x₀ t)
      (chartSlope2 a W h aS WS hS b x₀ t x) x := by
  have hchart : HasDerivAt (fun y : ℝ => (y - b) / (x₀ t - b)) (1 / (x₀ t - b)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y - b) 1 x := (hasDerivAt_id x).sub_const b
    simpa only [one_div] using h1.div_const (x₀ t - b)
  have hs : (x - b) / (x₀ t - b) ∈ spatialInterval := ⟨hx.1.le, hx.2.le⟩
  have hR : HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t)
      (rhsSlope a W h b x₀ aS WS hS ((x - b) / (x₀ t - b)) t) spatialInterval
      ((x - b) / (x₀ t - b)) :=
    rhsOf_hasDerivWithinAt hs hane haS hWS hHS hu
  have hcomp : HasDerivAt (fun y => rhsOf a W h b x₀ ((y - b) / (x₀ t - b)) t)
      (rhsSlope a W h b x₀ aS WS hS ((x - b) / (x₀ t - b)) t / (x₀ t - b)) x := by
    have h0 := HasDerivAt.comp x (hR.hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hchart
    have h1 : (fun y => rhsOf a W h b x₀ ((y - b) / (x₀ t - b)) t)
        = ((fun z => rhsOf a W h b x₀ z t) ∘ fun y => (y - b) / (x₀ t - b)) := rfl
    rw [h1]
    refine h0.congr_deriv ?_
    simp only [mul_one_div]
  exact hcomp
theorem sideDx_eq_chartSlope_of_sideData {F : Field} {a W h : ℝ → ℝ → ℝ} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hfg : ∀ x, (x, t) ∈ sideOpen P side →
      HasDerivAt (fun y => F y t) (chartSlope a W h (outerEndpoint side) P.x0 t x) x)
    (hg : ContinuousOn (chartSlope a W h (outerEndpoint side) P.x0 t) (sideInterval P side t)) :
    EqOn (sideDx P side F t) (chartSlope a W h (outerEndpoint side) P.x0 t)
      (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  cases side with
  | minus =>
    have hlt : (-1 : ℝ) < P.x0 t := (hgeo.interface_inside t).1
    refine derivWithin_Icc_eq_field hlt ?_ ?_ hg
    · exact (slice_contDiffOn (P := P) (side := .minus) (t := t) hF).continuousOn
    · intro x hx
      exact hfg x (show (x, t) ∈ sideOpen P .minus from hx)
  | plus =>
    have hlt : P.x0 t < (1 : ℝ) := (hgeo.interface_inside t).2
    refine derivWithin_Icc_eq_field hlt ?_ ?_ hg
    · exact (slice_contDiffOn (P := P) (side := .plus) (t := t) hF).continuousOn
    · intro x hx
      exact hfg x (show (x, t) ∈ sideOpen P .plus from hx)
theorem sideDx_eq_chartSlope_regular1 {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    EqOn (sideDx P side (regular1 P φm φp E side) t)
      (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  have hne : ∀ τ, P.x0 τ - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side
  refine sideDx_eq_chartSlope_of_sideData (P := P) (side := side) (t := t)
    (F := regular1 P φm φp E side) (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) i (regular1_contDiffOn_one_closed (side := side) i) ?_ ?_
  · intro x hx
    have hphys : HasDerivAt
        (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 y t)
        (rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t) x :=
      physical_deriv_value (hn := hne t)
        (fun s hs => sol_sDeriv_within (a := u1A P φm φp E side) (W := u1W P φm φp E side)
          (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
          ((u1A_contDiffOn_two i side).of_le (by norm_num))
          ((u1W_contDiffOn_two i side).of_le (by norm_num))
          ((u1H_contDiffOn_two i side).of_le (by norm_num)) (u1A_ne i side) s hs t)
        (chart_of_sideOpen hgeo.interface_inside hx)
    exact hphys.congr_of_eventuallyEq (eventually_physical_eq_regular1 i side hx).symm
  · exact (chartSlope_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 1)
      (by norm_num) i
      (rhsOf_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
        (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
        (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
        (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num)))).continuousOn
theorem sideDx_contDiffOn_one_regular1 {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (sideDx P side (regular1 P φm φp E side) t) (sideInterval P side t) := by
  have h := chartSlope_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 1)
    (by norm_num) i
    (rhsOf_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
      (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
      (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
      (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num)))
  exact h.congr
    (fun x hx => sideDx_eq_chartSlope_regular1 (P := P) (side := side) (t := t) i hx)
theorem sideDx2_continuousOn_regular1 {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (sideDx2 P side (regular1 P φm φp E side) t) (sideInterval P side t) :=
  (sideDx_contDiffOn_one_regular1 (P := P) (side := side) (t := t) i).continuousOn_derivWithin
    (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t) (by norm_num)
theorem chartSlope_continuousOn_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
      (h2Chart P φm φp E side) (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  have hsol : ContinuousOn
      (Function.uncurry (sol (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    sol_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      i.toInputs.hx.continuous
  have hrhs : ContinuousOn
      (fun p : ℝ × ℝ => rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 p.1 p.2) strip :=
    (hH1.continuousOn.sub (hW1.continuousOn.mul hsol)).div hA1.continuousOn
      (fun p hp => hn p.1 hp.1 p.2)
  have hG0 : ContDiffOn ℝ 0
      (Function.uncurry (rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    contDiffOn_zero.mpr hrhs
  exact (chartSlope_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 0)
    (by norm_num) i hG0).continuousOn
theorem sideDx_eq_chartSlope_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    EqOn (sideDx P side (outer2Frozen P φm φp E side) t)
      (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
        (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  have hne : ∀ τ, P.x0 τ - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  refine sideDx_eq_chartSlope_of_sideData (P := P) (side := side) (t := t)
    (F := outer2Frozen P φm φp E side) (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := h2Chart P φm φp E side) i (outer2Frozen_contDiffOn_one_closed (side := side) i) ?_ ?_
  · intro x hx
    exact physical_deriv_value (hn := hne t)
      (fun s hs => sol_sDeriv_within hA1 hW1 hH1 hn s hs t)
      (chart_of_sideOpen hgeo.interface_inside hx)
  · exact chartSlope_continuousOn_outer2Frozen i
theorem h2ChartS_continuousOn {side : Side} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (Function.uncurry (h2ChartS P φm φp E side)) strip := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0))
    (by simpa only [Nat.cast_zero, zero_add] using h2Chart_contDiffOn_one i side)
  exact contDiffOn_zero.mp h
theorem chartSlope2_continuousOn_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side)
      (h2Chart P φm φp E side) (u1AS P φm φp E side) (u1WS P φm φp E side)
      (h2ChartS P φm φp E side) (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  have hsol : ContinuousOn
      (Function.uncurry (sol (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    sol_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      i.toInputs.hx.continuous
  have cas : ContinuousOn (Function.uncurry (u1AS P φm φp E side)) strip := by
    have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
    have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0))
      (by simpa only [Nat.cast_zero, zero_add] using (u1A_contDiffOn_two i side).of_le (by norm_num))
    exact contDiffOn_zero.mp h
  have cws : ContinuousOn (Function.uncurry (u1WS P φm φp E side)) strip := by
    have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
    have h := Pullback.SideJets.direction_smooth (n := 0) hu (v := (1, 0))
      (by simpa only [Nat.cast_zero, zero_add] using (u1W_contDiffOn_two i side).of_le (by norm_num))
    exact contDiffOn_zero.mp h
  have chs : ContinuousOn (Function.uncurry (h2ChartS P φm φp E side)) strip :=
    h2ChartS_continuousOn i
  have cs : ContinuousOn (fun q : ℝ × ℝ => P.x0 q.2 - outerEndpoint side) strip :=
    ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const).continuousOn
  have hR : ContDiffOn ℝ 0
      (Function.uncurry (rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
        (u1WS P φm φp E side) (h2ChartS P φm φp E side))) strip :=
    contDiffOn_zero.mpr (rhsSlope_continuousOn_strip (a := u1A P φm φp E side)
      (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
      (b := outerEndpoint side) (x₀ := P.x0) (aS := u1AS P φm φp E side)
      (WS := u1WS P φm φp E side) (hS := h2ChartS P φm φp E side)
      hA1.continuousOn hW1.continuousOn hH1.continuousOn hsol cas cws chs hn cs)
  exact (chartSlope2_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 0)
    (by norm_num) i hR).continuousOn
theorem chartSlope_hasDerivAt_chartSlope2_outer2Frozen {side : Side} {t x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hx : (x, t) ∈ sideOpen P side) :
    HasDerivAt (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
        (outerEndpoint side) P.x0 t)
      (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
        (u1AS P φm φp E side) (u1WS P φm φp E side) (h2ChartS P φm φp E side)
        (outerEndpoint side) P.x0 t x) x := by
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  have hH1 := h2Chart_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  obtain ⟨hs1, hs2⟩ := chart_of_sideOpen i.toInputs.h.geometry.interface_inside hx
  have hs : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ spatialInterval :=
    ⟨hs1.le, hs2.le⟩
  exact chartSlope_hasDerivAt_chartSlope2 (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := h2Chart P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0) (t := t) (x := x)
    (x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t)
    ⟨hs1, hs2⟩ (hn _ hs t)
    (chart_sDeriv_of_contDiffOn_one hA1 _ hs t)
    (chart_sDeriv_of_contDiffOn_one hW1 _ hs t)
    (chart_sDeriv_of_contDiffOn_one hH1 _ hs t)
    (sol_sDeriv_within hA1 hW1 hH1 hn _ hs t)
theorem sideDx2_eq_chartSlope2_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    EqOn (sideDx2 P side (outer2Frozen P φm φp E side) t)
      (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
        (u1AS P φm φp E side) (u1WS P φm φp E side) (h2ChartS P φm φp E side)
        (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  have hg := chartSlope_continuousOn_outer2Frozen (P := P) (side := side) (t := t) (i := i)
  have hH := chartSlope2_continuousOn_outer2Frozen (P := P) (side := side) (t := t) (i := i)
  have hne : ∀ τ, P.x0 τ - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side
  cases side with
  | minus =>
    have hlt : (-1 : ℝ) < P.x0 t := (hgeo.interface_inside t).1
    have hf : ContinuousOn (fun y => outer2Frozen P φm φp E .minus y t)
        (Icc (-1) (P.x0 t)) :=
      (slice_contDiffOn (P := P) (side := .minus) (t := t)
        (outer2Frozen_contDiffOn_one_closed (side := .minus) i)).continuousOn
    refine derivWithin_Icc_eq_field_two (f := fun y => outer2Frozen P φm φp E .minus y t)
      (g := chartSlope (u1A P φm φp E Side.minus) (u1W P φm φp E Side.minus) (h2Chart P φm φp E Side.minus)
        (-1) P.x0 t) (h := chartSlope2 (u1A P φm φp E Side.minus) (u1W P φm φp E Side.minus)
        (h2Chart P φm φp E Side.minus) (u1AS P φm φp E Side.minus) (u1WS P φm φp E Side.minus)
        (h2ChartS P φm φp E Side.minus) (-1) P.x0 t) hlt hf ?_ hg ?_ hH
    · intro x hx
      exact physical_deriv_value (hn := hne t)
        (fun s hs => sol_sDeriv_within (frozen_triple_c1 i Side.minus).1 (frozen_triple_c1 i Side.minus).2.1
          (h2Chart_contDiffOn_one i .minus) (u1A_ne i .minus) s hs t)
        (chart_of_sideOpen hgeo.interface_inside (show (x, t) ∈ sideOpen P .minus from hx))
    · intro x hx
      exact chartSlope_hasDerivAt_chartSlope2_outer2Frozen (P := P) (i := i)
        (show (x, t) ∈ sideOpen P .minus from hx)
  | plus =>
    have hlt : P.x0 t < (1 : ℝ) := (hgeo.interface_inside t).2
    have hf : ContinuousOn (fun y => outer2Frozen P φm φp E .plus y t)
        (Icc (P.x0 t) 1) :=
      (slice_contDiffOn (P := P) (side := .plus) (t := t)
        (outer2Frozen_contDiffOn_one_closed (side := .plus) i)).continuousOn
    refine derivWithin_Icc_eq_field_two (f := fun y => outer2Frozen P φm φp E .plus y t)
      (g := chartSlope (u1A P φm φp E Side.plus) (u1W P φm φp E Side.plus) (h2Chart P φm φp E Side.plus)
        (1 : ℝ) P.x0 t) (h := chartSlope2 (u1A P φm φp E Side.plus) (u1W P φm φp E Side.plus)
        (h2Chart P φm φp E Side.plus) (u1AS P φm φp E Side.plus) (u1WS P φm φp E Side.plus)
        (h2ChartS P φm φp E Side.plus) (1 : ℝ) P.x0 t) hlt hf ?_ hg ?_ hH
    · intro x hx
      exact physical_deriv_value (hn := hne t)
        (fun s hs => sol_sDeriv_within (frozen_triple_c1 i Side.plus).1 (frozen_triple_c1 i Side.plus).2.1
          (h2Chart_contDiffOn_one i .plus) (u1A_ne i .plus) s hs t)
        (chart_of_sideOpen hgeo.interface_inside (show (x, t) ∈ sideOpen P .plus from hx))
    · intro x hx
      exact chartSlope_hasDerivAt_chartSlope2_outer2Frozen (P := P) (i := i)
        (show (x, t) ∈ sideOpen P .plus from hx)
theorem sideDx2_continuousOn_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (sideDx2 P side (outer2Frozen P φm φp E side) t) (sideInterval P side t) :=
  (chartSlope2_continuousOn_outer2Frozen (P := P) (side := side) (t := t) i).congr
    (fun _ hx => sideDx2_eq_chartSlope2_outer2Frozen (P := P) (side := side) (t := t) i hx)
theorem sideDx2_continuousOn_outer {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContinuousOn (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) :=
  (sideDx_contDiffOn (P := P) (F := outer φm φp side) (side := side) (t := t) (n := 3) (m := 2)
    i.toInputs.h.geometry.interface_inside (outer_contDiffOn_three i side) (by norm_num)
  ).continuousOn_derivWithin (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t) (by norm_num)
theorem eventually_segment_mem_sideDomain {side : Side} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1),
      (P.x0 t + s * z, t) ∈ sideDomain P side := by
  have hgeo := i.toInputs.h.geometry
  have hx0 : P.x0 t ∈ Ioo (-1 : ℝ) 1 := hgeo.interface_inside t
  have hMpos : (0 : ℝ) < |ξ| + 2 := by positivity
  cases side with
  | minus =>
    have hm : (0 : ℝ) < (P.x0 t + 1) / 2 := by linarith [hx0.1]
    have hδ : (0 : ℝ) < (P.x0 t + 1) / 2 / (|ξ| + 2) := div_pos hm hMpos
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs z hz
    have hzle : z ≤ 0 := hz.1
    have hzabs : |z| < |ξ| + 2 := by
      have h2 : -z < 1 - ξ := by linarith [hz.2.1]
      rw [abs_of_nonpos hzle]
      linarith [neg_abs_le ξ]
    have hsz : s * |z| < (P.x0 t + 1) / 2 := by
      have h1 : s * |z| < s * (|ξ| + 2) := mul_lt_mul_of_pos_left hzabs hs.1
      have h2 : s * (|ξ| + 2) < ((P.x0 t + 1) / 2 / (|ξ| + 2)) * (|ξ| + 2) :=
        mul_lt_mul_of_pos_right hs.2 hMpos
      have h3 : ((P.x0 t + 1) / 2 / (|ξ| + 2)) * (|ξ| + 2) = (P.x0 t + 1) / 2 := by
        field_simp
      linarith
    have hzupper : s * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1.le hzle
    have hzlower : -(s * |z|) ≤ s * z := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le z) hs.1.le
      simpa only [mul_neg] using h
    exact ⟨by linarith, by linarith⟩
  | plus =>
    have hm : (0 : ℝ) < (1 - P.x0 t) / 2 := by linarith [hx0.2]
    have hδ : (0 : ℝ) < (1 - P.x0 t) / 2 / (|ξ| + 2) := div_pos hm hMpos
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs z hz
    have hzge : 0 ≤ z := hz.1
    have hzabs : |z| < |ξ| + 2 := by
      have h2 : z < ξ + 1 := hz.2.2
      rw [abs_of_nonneg hzge]
      linarith [le_abs_self ξ]
    have hsz : s * |z| < (1 - P.x0 t) / 2 := by
      have h1 : s * |z| < s * (|ξ| + 2) := mul_lt_mul_of_pos_left hzabs hs.1
      have h2 : s * (|ξ| + 2) < ((1 - P.x0 t) / 2 / (|ξ| + 2)) * (|ξ| + 2) :=
        mul_lt_mul_of_pos_right hs.2 hMpos
      have h3 : ((1 - P.x0 t) / 2 / (|ξ| + 2)) * (|ξ| + 2) = (1 - P.x0 t) / 2 := by
        field_simp
      linarith
    have hzlower : 0 ≤ s * z := mul_nonneg hs.1.le hzge
    have hzupper : s * z ≤ s * |z| := by
      have h := mul_le_mul_of_nonneg_left (le_abs_self z) hs.1.le
      exact h
    exact ⟨by linarith, by linarith⟩
theorem centerBase_xixi_limit {side : Side} {D : Pieces} {ξ t p r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    Tendsto (fun s => (familyXiXi (layerDomain side) (centerBase P φm φp E D side s) ξ t p
        - familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        - s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (outer φm φp side) t (P.x0 t))) := by

  have hKmem : ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1),
      layerDomain side ∩ Ioo (ξ - 1) (ξ + 1) ∈ 𝓝[layerDomain side] z := by
    intro z hz
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (ξ - 1) (ξ + 1), Ioo_mem_nhds hz.2.1 hz.2.2, ?_⟩
    intro w hw
    exact ⟨hw.2, hw.1⟩
  have hseg : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1), (P.x0 t + s * z, t) ∈ sideDomain P side :=
    eventually_segment_mem_sideDomain (P := P) (side := side) (t := t) (ξ := ξ) i

  have hsplit : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (familyXiXi (layerDomain side) (centerBase P φm φp E D side s) ξ t p
          - familyXiXi (layerDomain side) (D.Q0 side) ξ t p
          - s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p) / s ^ 2
        = sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)
          + s ^ 2 * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ) := by
    filter_upwards [hseg, self_mem_nhdsWithin, eventually_ne_zero_gt] with s hKs hs hne
    rw [centerBase_xixi_full (P := P) (side := side) (D := D)
      (K := layerDomain side ∩ Ioo (ξ - 1) (ξ + 1)) (s := s) (ξ := ξ) (t := t) (p := p)
      (r := r) i hO hQ0 hQ1
      (sideDx_contDiffOn_one_regular1 (P := P) (side := side) (t := t) i) hS2
      hKs (fun z hz => hz.1) ⟨hξ, by constructor <;> linarith⟩ hKmem hp]
    field_simp
    ring

  have hD0 : ContinuousOn (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) :=
    sideDx2_continuousOn_outer (P := P) (i := i)
  have hD1 : ContinuousOn (sideDx2 P side (regular1 P φm φp E side) t) (sideInterval P side t) :=
    sideDx2_continuousOn_regular1 (P := P) (i := i)
  have hD2 : ContinuousOn (sideDx2 P side (D.outer2 side) t) (sideInterval P side t) :=
    hS2.continuousOn_derivWithin (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t) (by norm_num)
  have hx0mem : P.x0 t ∈ sideInterval P side t := by
    cases side with
    | minus => exact right_mem_Icc.mpr (le_of_lt (i.toInputs.h.geometry.interface_inside t).1)
    | plus => exact left_mem_Icc.mpr (le_of_lt (i.toInputs.h.geometry.interface_inside t).2)

  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) := by
    have h1 : Tendsto (fun s : ℝ => s * ξ) (𝓝 (0 : ℝ)) (𝓝 (0 * ξ)) :=
      tendsto_id.mul_const ξ
    have h2 : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝 (0 : ℝ)) (𝓝 (P.x0 t + 0 * ξ)) :=
      tendsto_const_nhds.add h1
    have h3 : P.x0 t + 0 * ξ = P.x0 t := by ring
    rw [h3] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hmemξ : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t := by
    filter_upwards [hseg] with s hs
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hs ξ ⟨hξ, by constructor <;> linarith⟩
  have hphi : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
      (𝓝[sideInterval P side t] (P.x0 t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbase, hmemξ⟩
  have hT0 : Tendsto (fun s => sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (outer φm φp side) t (P.x0 t))) :=
    Filter.Tendsto.comp (hD0 (P.x0 t) hx0mem) hphi
  have hT1 : Tendsto (fun s => sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (regular1 P φm φp E side) t (P.x0 t))) :=
    Filter.Tendsto.comp (hD1 (P.x0 t) hx0mem) hphi
  have hT2 : Tendsto (fun s => sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (D.outer2 side) t (P.x0 t))) :=
    Filter.Tendsto.comp (hD2 (P.x0 t) hx0mem) hphi
  have hs1 : Tendsto (fun s => s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hid.mul hT1
    simpa using h
  have hs2 : Tendsto (fun s => s ^ 2 * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hid.pow 2).mul hT2
    simpa using h
  have hsum : Tendsto (fun s => sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
        + s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)
        + s ^ 2 * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (outer φm φp side) t (P.x0 t) + 0 + 0)) :=
    (hT0.add hs1).add hs2
  have key := Tendsto.congr' (hsplit.mono (fun s hs => hs.symm)) hsum
  simpa using key
end Rev128SecondOrderBarrier
