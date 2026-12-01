import SingularPerturbation.SecondOrder.Rev128SecStagePackQ2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def p2Q0Slope (D : Pieces) (side : Side) : ℝ → ℝ → ℝ :=
  fun t p => familyXi (layerDomain side) (D.Q0 side) 0 t p
noncomputable def p2Q1Slope (D : Pieces) (side : Side) : ℝ → ℝ → ℝ :=
  fun t p => familyXi (layerDomain side) (D.Q1 side) 0 t p
noncomputable def p2Q2Slope (D : Pieces) (side : Side) : ℝ → ℝ → ℝ :=
  fun t p => familyXi (layerDomain side) (D.Q2 side) 0 t p
noncomputable def p2Au (_i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) : ℝ → ℝ :=
  fun t => coefPairU P side (p₀ t, t)
noncomputable def p2RegularSlope (side : Side) : ℝ → ℝ :=
  fun t => Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t
theorem levelDen_eq_sideA (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    levelDen P φm φp Qm Qp t =
      sideA P .plus (p₀ t) (P.x0 t) t 0 - sideA P .minus (p₀ t) (P.x0 t) t 0 := by
  rw [levelDen_eq_deriv_H0 (p₀ := p₀) i fixed t, deriv_H0_at_p0 (p₀ := p₀) i t]
  rfl
theorem levelDen_c2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) :
    ContDiff ℝ 2 (levelDen P φm φp Qm Qp) := by
  have htube : ∀ t, φm (P.x0 t) t < p₀ t ∧ p₀ t < φp (P.x0 t) t := i.tr.in_interval
  exact levelDen_c2_of_parts P φm φp Qm Qp
    (layerA_zero_contDiff_plus (p₀ := p₀) i (Qp_zero_eq i fixed) htube)
    (layerA_zero_contDiff_minus (p₀ := p₀) i (Qm_zero_eq i fixed) htube)
theorem levelDen_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) :
    Function.Periodic (levelDen P φm φp Qm Qp) P.T := by
  intro t
  have hu : p₀ t ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self (p0_mem_Ioo i t)
  rw [levelDen_eq_sideA (p₀ := p₀) i fixed, i.tr.periodic t,
    levelDen_eq_sideA (p₀ := p₀) i fixed, sideA_periodic i .plus hu t,
    sideA_periodic i .minus hu t]
theorem p2Au_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 2 (p2Au i side) := by
  have hc : ContDiff ℝ 2 (fun t : ℝ => (p₀ t, t)) :=
    ((contDiff_p0 i).of_le (by norm_num)).prodMk contDiff_id
  have hm : ∀ t, (p₀ t, t) ∈ Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) :=
    fun t => ⟨Ioo_subset_Icc_self (p0_mem_Ioo i t), mem_univ t⟩
  exact (coefPairU_contDiffOn i side).comp_contDiff hc hm
theorem p2Au_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (p2Au i side) P.T := by
  intro t
  have hu : p₀ t ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self (p0_mem_Ioo i t)
  simp only [p2Au, i.tr.periodic t]
  exact coefPairU_periodic i side hu t
theorem p2Q0Slope_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 2 (fun w : ℝ × ℝ => p2Q0Slope (instPieces i4 fixed remaining) side w.1 w.2)
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hF := (instLaws i4 fixed remaining).Q0_parameter_regular side
  have hxi := contDiffOn_familyXi (J := layerDomain side) (p₀ := p₀)
    (r := (c4StagePack i4 fixed).r_com) (Q := (instPieces i4 fixed remaining).Q0 side)
    (n := 3) (by norm_num) hF (uniqueDiffOn_layerProd hU)
    (fun _ hx => layerDomain_uniqueDiff side hx)
  have hmap : ContDiffOn ℝ 2 (fun w : ℝ × ℝ => ((0 : ℝ), w))
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := contDiffOn_const.prodMk contDiffOn_id
  have hmem : MapsTo (fun w : ℝ × ℝ => ((0 : ℝ), w))
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com)
      (parDom (layerDomain side) p₀ (c4StagePack i4 fixed).r_com) := by
    intro w hw
    exact ⟨by cases side <;> simp [layerDomain], hw⟩
  exact hxi.comp hmap hmem
theorem p2Q0Slope_hasDerivAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivAt (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q)
      (sideA P side p (P.x0 t) t 0) p := by
  have ht := (instLaws i4 fixed remaining).tube_inside t p hp
  have hu : p ∈ Icc P.stateLo P.stateHi := phase_mem_state i4.toSimple ht.1 ht.2
  have hFF := Diplom.FF_hasDerivAt (sideCoeff P side t)
    (outer φm φp side (P.x0 t) t) p (sideCoeff_continuous i4.toSimple side t)
  have hev : (fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q) =ᶠ[𝓝 p]
      fun q => Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) q := by
    have hopen : Ioo (traceM P φm t) (traceP P φp t) ∈ 𝓝 p := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hopen] with q hq
    cases side with
    | minus => exact familyXi_zero_minus i4.toSimple hq
    | plus => exact familyXi_zero_plus i4.toSimple hq
  rw [sideCoeff_eq_sideA hu] at hFF
  exact hFF.congr_of_eventuallyEq hev
theorem p2Q0Slope_deriv_hasDerivAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (_fixed : Fixed P φm φp p₀ Qm Qp)
    (_remaining : Pieces) (side : Side) (t : ℝ) :
    HasDerivAt (fun p => sideA P side p (P.x0 t) t 0) (p2Au i4.toSimple side t) (p₀ t) := by
  unfold p2Au
  rw [coefPairU_eq_derivWithin i4.toSimple side
    (Ioo_subset_Icc_self (p0_mem_Ioo i4.toSimple t)) t]
  exact sideA_hasDerivAt_interior i4.toSimple side (p0_mem_Ioo i4.toSimple t)
theorem p2RegularSlope_eq_chartSlope
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    EqOn (fun x => Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) x t)
      (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  have hne : ∀ τ, P.x0 τ - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side
  have hF := regular1_contDiffOn_one_closed (P := P) (p₀ := p₀) (E := E) (side := side) i
  have hfg : ∀ x, (x, t) ∈ sideOpen P side →
      HasDerivAt (fun y => regular1 P φm φp E side y t)
        (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
          (outerEndpoint side) P.x0 t x) x := by
    intro x hx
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
  have hg : ContinuousOn (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
      (u1H P φm φp E side) (outerEndpoint side) P.x0 t) (sideInterval P side t) :=
    (chartSlope_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 1)
      (by norm_num) i
      (rhsOf_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
        (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
        (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
        (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num)))).continuousOn
  cases side with
  | minus =>
    have hlt : (-1 : ℝ) < P.x0 t := (hgeo.interface_inside t).1
    simp only [Rev127ReviewPlanSecondOrder.sideDx, sideInterval]
    change EqOn (fun x => derivWithin (fun y => regular1 P φm φp E .minus y t)
      (Icc (-1) (P.x0 t)) x) _ (Icc (-1) (P.x0 t))
    refine derivWithin_Icc_eq_field hlt ?_ ?_ hg
    · exact (slice_contDiffOn (P := P) (side := .minus) (t := t) hF).continuousOn
    · intro x hx
      exact hfg x hx
  | plus =>
    have hlt : P.x0 t < (1 : ℝ) := (hgeo.interface_inside t).2
    simp only [Rev127ReviewPlanSecondOrder.sideDx, sideInterval]
    change EqOn (fun x => derivWithin (fun y => regular1 P φm φp E .plus y t)
      (Icc (P.x0 t) 1) x) _ (Icc (P.x0 t) 1)
    refine derivWithin_Icc_eq_field hlt ?_ ?_ hg
    · exact (slice_contDiffOn (P := P) (side := .plus) (t := t) hF).continuousOn
    · intro x hx
      exact hfg x hx
theorem p2RegularSlope_eq_rhsOf
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side t =
      rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 1 t := by
  have h := p2RegularSlope_eq_chartSlope (P := P) (p₀ := p₀) (E := E) i side t
    (x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t))
  simpa only [p2RegularSlope, chartSlope, chart_interface i side] using h
theorem p2RegularSlope_contDiff
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side) := by
  have h := rhsOf_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((1 : ℝ), t)) := by fun_prop
  have hm : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := by
    intro t
    exact ⟨by norm_num [spatialInterval], mem_univ t⟩
  have ht := h.comp_contDiff hc hm
  rw [show p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side =
    fun t => rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 1 t from funext (fun t => p2RegularSlope_eq_rhsOf i side t)]
  exact ht
theorem p2RegularSlope_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (p2RegularSlope (P := P) (φm := φm) (φp := φp) (E := E) side) P.T := by
  intro t
  have hs : (1 : ℝ) ∈ spatialInterval := by norm_num [spatialInterval]
  rw [p2RegularSlope_eq_rhsOf i side, p2RegularSlope_eq_rhsOf i side]
  have hU : sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 1 (t + P.T) = sol (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0 1 t := h2cU_periodicT i side 1 hs t
  simp only [rhsOf, u1A_periodicT i side 1 hs t, u1W_periodicT i side 1 hs t,
    u1H_periodicT i side 1 hs t, hU]
theorem p2OuterSlope_eq_traceS
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t = traceS (sideA P side) (sideF P side) P.x0
      (outer φm φp side) t := by
  have hgeo := i.toInputs.h.geometry
  have hslope : HasDerivWithinAt (fun x => outer φm φp side x t)
      (traceS (sideA P side) (sideF P side) P.x0 (outer φm φp side) t)
      (sideInterval P side t) (P.x0 t) := by
    cases side with
    | minus =>
      change HasDerivWithinAt (fun x => φm x t)
        (DiplomPhysical.Pullback.LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
        (Icc (-1) (P.x0 t)) (P.x0 t)
      exact DiplomPhysical.Pullback.LayerSourceJet.left_trace_slope i.toInputs.h
        (i.toInputs.sAm.of_le (by norm_num)) (i.toInputs.sfm.of_le (by norm_num)) t
    | plus =>
      change HasDerivWithinAt (fun x => φp x t)
        (DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)
        (Icc (P.x0 t) 1) (P.x0 t)
      exact DiplomPhysical.Pullback.LayerSourceJet.right_trace_slope i.toInputs.h
        (i.toInputs.sAp.of_le (by norm_num)) (i.toInputs.sfp.of_le (by norm_num)) t
  simpa only [Rev127ReviewPlanSecondOrder.sideDx] using
    hslope.derivWithin (sideInterval_uniqueDiff hgeo.interface_inside side t _
      (x0_mem_sideInterval (hgeo.interface_inside t)))
end Rev128SecondOrderBarrier
