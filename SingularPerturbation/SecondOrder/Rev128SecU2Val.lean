import SingularPerturbation.SecondOrder.Rev128SecU2Dir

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
theorem eventually_physical_eq_regular1 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 y t)
      =ᶠ[𝓝 x] (fun y => regular1 P φm φp E side y t) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_horizontal_ball_in_sideOpen (P := P) side hx
  filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
  exact u1_physical_eq_regular1 i side
    (hball y (by simpa only [Metric.mem_ball, Real.dist_eq] using hy))
theorem exists_vertical_ball_in_sideOpen {P : EquationData} (hx0 : Continuous P.x0) (side : Side)
    {x t : ℝ} (hx : (x, t) ∈ sideOpen P side) :
    ∃ ρ > 0, ∀ r, |r - t| < ρ → (x, r) ∈ sideOpen P side := by
  cases side with
  | minus =>
    have h1 : -1 < x := hx.1
    have h2 : x < P.x0 t := hx.2
    have hpos : 0 < P.x0 t - x := by linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hx0.continuousAt (P.x0 t - x) hpos
    refine ⟨δ, hδpos, ?_⟩
    intro r hr
    have hdist : dist r t < δ := by rwa [Real.dist_eq]
    have hb := hδ hdist
    rw [Real.dist_eq] at hb
    obtain ⟨hlo, _⟩ := abs_lt.mp hb
    exact ⟨h1, by linarith⟩
  | plus =>
    have h1 : P.x0 t < x := hx.1
    have h2 : x < 1 := hx.2
    have hpos : 0 < x - P.x0 t := by linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hx0.continuousAt (x - P.x0 t) hpos
    refine ⟨δ, hδpos, ?_⟩
    intro r hr
    have hdist : dist r t < δ := by rwa [Real.dist_eq]
    have hb := hδ hdist
    rw [Real.dist_eq] at hb
    obtain ⟨_, hhi⟩ := abs_lt.mp hb
    exact ⟨by linarith, h2⟩
theorem chart_of_sideOpen {P : EquationData} {side : Side} {p : ℝ × ℝ}
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) (hp : p ∈ sideOpen P side) :
    (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 := by
  cases side with
  | minus => exact chart_minus_open hgeo p hp
  | plus => exact chart_plus_open hgeo p hp
theorem chart_of_sideDomain {P : EquationData} {side : Side} {p : ℝ × ℝ}
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) (hp : p ∈ sideDomain P side) :
    (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ spatialInterval := by
  cases side with
  | minus => exact chart_minus_closed hgeo p hp
  | plus => exact chart_plus_closed hgeo p hp
theorem frozen_triple_c1 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (u1A P φm φp E side)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (u1W P φm φp E side)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (u1H P φm φp E side)) strip :=
  ⟨(u1A_contDiffOn_two i side).of_le (by norm_num),
   (u1W_contDiffOn_two i side).of_le (by norm_num),
   (u1H_contDiffOn_two i side).of_le (by norm_num)⟩
theorem outer_chart_dxx_frozen {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    dx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0) x t
        = rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
            (outerEndpoint side) P.x0 (u2S P side x t) t ∧
      dxx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0) x t
        = rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
            (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
            (u1HS P φm φp E side) (u2S P side x t) t
          / (P.x0 t - outerEndpoint side) ∧
      HasDerivAt
        (fun y => dx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0) y t)
        (dxx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0) x t) x := by
  have hgeo := i.toInputs.h.geometry
  obtain ⟨hA1, hW1, hH1⟩ := frozen_triple_c1 i side
  have hval : ∀ p : ℝ × ℝ,
      (p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt
        (fun z => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 z p.2)
        (rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0
          ((p.1 - outerEndpoint side) / (P.x0 p.2 - outerEndpoint side)) p.2) p.1 := by
    intro p hp
    exact physical_deriv_value (x0_sub_endpoint_ne hgeo.interface_inside side p.2)
      (fun s hs => sol_sDeriv_within hA1 hW1 hH1 (u1A_ne i side) s hs p.2) hp
  have hR : ∀ s ∈ spatialInterval, ∀ τ,
      HasDerivWithinAt
        (fun z => rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 z τ)
        (rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
          (u1HS P φm φp E side) s τ) spatialInterval s := by
    intro s hs τ
    exact rhsOf_hasDerivWithinAt hs (u1A_ne i side s hs τ)
      (chart_sDeriv_of_contDiffOn_one hA1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hW1 s hs τ)
      (chart_sDeriv_of_contDiffOn_one hH1 s hs τ)
      (sol_sDeriv_within hA1 hW1 hH1 (u1A_ne i side) s hs τ)
  exact outer_chart_dxx (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (D := sideOpen P side)
    (fun s τ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
      (u1HS P φm φp E side) s τ)
    (fun p hp => chart_of_sideDomain hgeo.interface_inside (sideOpen_subset_sideDomain P side hp))
    hval hR (x, t) hx (chart_of_sideOpen hgeo.interface_inside hx)
theorem h2cUx_eq_dx {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    h2cUx P φm φp E side (u2S P side x t) t = dx (regular1 P φm φp E side) x t := by
  obtain ⟨hdx, -, -⟩ := outer_chart_dxx_frozen i side hx
  have heq : (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 y t)
      =ᶠ[𝓝 x] (fun y => regular1 P φm φp E side y t) :=
    eventually_physical_eq_regular1 i side hx
  have hdereq : deriv (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0 y t) x
      = deriv (fun y => regular1 P φm φp E side y t) x :=
    heq.deriv_eq
  have hdx2 : deriv (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0 y t) x
      = rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 (u2S P side x t) t := by
    simpa only [dx] using hdx
  simp only [h2cUx, dx]
  exact hdx2.symm.trans hdereq
theorem h2cDxx_eq_dxx {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    h2cDxx P φm φp E side (u2S P side x t) t = dxx (regular1 P φm φp E side) x t := by
  have hgeo := i.toInputs.h.geometry
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side t
  obtain ⟨-, hdxxval, hthird⟩ := outer_chart_dxx_frozen i side hx

  have heq : (fun y => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 y t)
      =ᶠ[𝓝 x] (fun y => regular1 P φm φp E side y t) :=
    eventually_physical_eq_regular1 i side hx
  have hderfun : (fun y => dx (physical (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0) y t)
      =ᶠ[𝓝 x] (fun y => dx (regular1 P φm φp E side) y t) := by
    have h := heq.deriv
    simpa only [dx] using h
  have hreg : HasDerivAt (fun y => dx (regular1 P φm φp E side) y t)
      (dxx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0) x t) x :=
    hthird.congr_of_eventuallyEq hderfun.symm
  have hdxxeq : dxx (regular1 P φm φp E side) x t
      = dxx (physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0) x t := by
    simp only [dxx]
    exact hreg.deriv

  have hwidth : h2cDxx P φm φp E side (u2S P side x t) t
      = rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
          (u1HS P φm φp E side) (u2S P side x t) t / (P.x0 t - outerEndpoint side) := by
    simp only [h2cDxx, rhsSlopeWidth]
    field_simp
  rw [hdxxeq, hdxxval, ← hwidth]
theorem h2cDt_eq_dt {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    h2cDt P φm φp E side (u2S P side x t) t = dt (regular1 P φm φp E side) x t := by
  have hgeo := i.toInputs.h.geometry
  obtain ⟨hA1, hW1, hH1⟩ := frozen_triple_c1 i side
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side t
  have hS : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ Ioo (0 : ℝ) 1 :=
    chart_of_sideOpen hgeo.interface_inside hx

  have hphys : HasDerivAt
      (fun r => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 x r)
      (physicalTimeValue (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 x t) t :=
    physical_hasDerivAt_time hA1 hW1 hH1 (u1A_ne i side)
      (i.toInputs.hx.of_le (by norm_num)) hS

  obtain ⟨ρ, hρ, hball⟩ :=
    exists_vertical_ball_in_sideOpen hgeo.interface_continuous side hx
  have heq : (fun r => physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 x r)
      =ᶠ[𝓝 t] (fun r => regular1 P φm φp E side x r) := by
    filter_upwards [Metric.ball_mem_nhds t hρ] with r hr
    exact u1_physical_eq_regular1 i side
      (hball r (by simpa only [Metric.mem_ball, Real.dist_eq] using hr))
  have hreg : HasDerivAt (fun r => regular1 P φm φp E side x r)
      (physicalTimeValue (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 x t) t :=
    hphys.congr_of_eventuallyEq heq.symm

  have hdt : HasDerivAt (fun r => regular1 P φm φp E side x r)
      (dt (regular1 P φm φp E side) x t) t := outer2_u1_dt_partials i side hx
  have huniq : dt (regular1 P φm φp E side) x t
      = physicalTimeValue (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 x t :=
    hdt.unique hreg

  rw [h2cDt, physicalTimeStrip_eq (u1A P φm φp E side) (u1W P φm φp E side)
    (u1H P φm φp E side) (outerEndpoint side) P.x0 hne, coordinate_u2S hne]
  exact huniq.symm
theorem h2dir_eq_explicitSource2_uncond {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    h2dir P φm φp E side x t
      = explicitSource2 (sideA P side) (sideF P side) P.stateLo P.stateHi E
          (outer φm φp side) (regular1 P φm φp E side) x t :=
  h2dir_eq_explicitSource2 i side hx
    ⟨(h2cDxx_eq_dxx i side hx).symm, (h2cUx_eq_dx i side hx).symm, (h2cDt_eq_dt i side hx).symm⟩
end Rev128SecondOrderBarrier
namespace Rev128SecondOrderBarrier
