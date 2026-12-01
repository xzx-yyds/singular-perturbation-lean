import SingularPerturbation.SecondOrder.Rev128SecFinalMatch

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.JointVariation ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem direction_side_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {F : ℝ × ℝ → ℝ}
    (hF : ∀ z ∈ sideDomain P side, F (z.1, z.2 + P.T) = F z) (v : ℝ × ℝ) :
    ∀ z ∈ sideDomain P side, direction (sideDomain P side) F v (z.1, z.2 + P.T) =
      direction (sideDomain P side) F v z := by
  intro z hz
  have hd : ∀ p : ℝ × ℝ, p + (0, P.T) ∈ sideDomain P side ↔ p ∈ sideDomain P side := by
    intro p
    rw [show p + (0, P.T) = (p.1, p.2 + P.T) from Prod.ext (by simp) (by simp)]
    exact sideDomain_shift i.toInputs.h.geometry.interface_periodic side p
  have hF' : ∀ w ∈ sideDomain P side, F (w + (0, P.T)) = F w := by
    intro w hw
    rw [show w + (0, P.T) = (w.1, w.2 + P.T) from Prod.ext (by simp) (by simp)]
    exact hF w hw
  have h := direction_shift (D := sideDomain P side) (f := F) (a := (0, P.T))
    hd hF' v z hz
  rw [show z + (0, P.T) = (z.1, z.2 + P.T) from Prod.ext (by simp) (by simp)] at h
  exact h
theorem directionT_periodic_of_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {F : Field}
    (hF : ∀ z ∈ sideDomain P side, F z.1 (z.2 + P.T) = F z.1 z.2) :
    ∀ z ∈ sideDomain P side, directionT (P := P) side F (z.1, z.2 + P.T) =
      directionT (P := P) side F z := by
  intro z hz
  exact direction_side_periodic i side (fun w hw => hF w hw) (0, 1) z hz
theorem exists_abs_bound_on_closedSide_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {F : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn F (sideDomain P side))
    (hper : ∀ z ∈ sideDomain P side, F (z.1, z.2 + P.T) = F z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ sideDomain P side, |F z| ≤ B := by
  let K := spatialInterval ×ˢ Icc (0 : ℝ) P.T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcoord : Continuous (fun z : ℝ × ℝ => coordinate (outerEndpoint side) P.x0 z.1 z.2) := by
    simp only [coordinate]
    exact continuous_const.add (continuous_fst.mul
      ((i.toInputs.hx.continuous.comp continuous_snd).sub continuous_const))
  have hmaps : MapsTo (fun z : ℝ × ℝ => (coordinate (outerEndpoint side) P.x0 z.1 z.2, z.2)) K
      (sideDomain P side) := by
    intro z hz
    cases side with
    | minus => exact chart_mem_minus i hz.1
    | plus => exact chart_mem_plus i hz.1
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hcont.comp (hcoord.prodMk continuous_snd).continuousOn hmaps)
  refine ⟨max B 0, le_max_right _ _, fun ⟨x, t⟩ hz => ?_⟩
  let t₀ := t - ⌊t / P.T⌋ * P.T
  let s := (x - outerEndpoint side) / (P.x0 t₀ - outerEndpoint side)
  have hx0 : P.x0 t₀ = P.x0 t := by
    symm
    exact periodic_reduce i.toInputs.h.geometry.interface_periodic t
  have hz' : (x, t₀) ∈ sideDomain P side := by
    cases side with
    | minus => exact ⟨hz.1, by simpa only [hx0] using hz.2⟩
    | plus => exact ⟨by simpa only [hx0] using hz.1, hz.2⟩
  have hs : s ∈ spatialInterval := chart_of_sideDomain i.toInputs.h.geometry.interface_inside hz'
  have hcoord : coordinate (outerEndpoint side) P.x0 s t₀ = x := coordinate_u2S
    (x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t₀)
  classical
  let g := fun τ => if (x, τ) ∈ sideDomain P side then F (x, τ) else 0
  have hg : Function.Periodic g P.T := by
    intro τ
    by_cases hmem : (x, τ) ∈ sideDomain P side
    · have hmemT := (sideDomain_shift i.toInputs.h.geometry.interface_periodic side (x, τ)).2 hmem
      simp [g, hmem, hmemT]
      exact hper (x, τ) hmem
    · have hmemT : ¬(x, τ + P.T) ∈ sideDomain P side := by
        intro h
        exact hmem ((sideDomain_shift i.toInputs.h.geometry.interface_periodic side (x, τ)).1 h)
      simp [g, hmem, hmemT]
  have htg : g t = F (x, t) := by simp [g, hz]
  have hog : g t₀ = F (x, t₀) := by simp [g, hz']
  have hred := periodic_reduce hg t
  have hmem : (s, t₀) ∈ K := ⟨hs, rep_mem i t⟩
  have hb := hB (s, t₀) hmem
  rw [Real.norm_eq_abs] at hb
  change |F (coordinate (outerEndpoint side) P.x0 s t₀, t₀)| ≤ B at hb
  rw [hcoord] at hb
  rw [← htg, hred, hog]
  exact hb.trans (le_max_left _ _)
theorem finalRegularSlope_contDiffOn_two
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (h2cUx P φm φp E side)) strip := by
  have hsol := sol_contDiffOn_two (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
  exact (u1H_contDiffOn_two i side).sub
    ((u1W_contDiffOn_two i side).mul hsol) |>.div (u1A_contDiffOn_two i side)
      (fun z hz => u1A_ne i side z.1 hz.1 z.2)
theorem finalRegular1_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ z ∈ sideDomain P side, regular1 P φm φp E side z.1 (z.2 + P.T) = regular1 P φm φp E side z.1 z.2 := by
  intro z hz
  have hs := chart_of_sideDomain i.toInputs.h.geometry.interface_inside hz
  cases side with
  | minus =>
    change DiplomPhysical.Pullback.ProtoR23.regM P φm E z.1 (z.2 + P.T) =
      DiplomPhysical.Pullback.ProtoR23.regM P φm E z.1 z.2
    rw [regM_eq_physical, physical_chart_eq, physical_chart_eq]
    obtain ⟨hA, hW, hh, hne⟩ := corr_left_contDiffOn_one i
    have hper : ∀ s ∈ spatialInterval, Function.Periodic (corrH P φm E s) P.T := by
      intro s hs' t
      convert (data_periodic i.toInputs.hE.le
        (sideDomain_shift i.toInputs.h.geometry.interface_periodic .minus)
        (outer_periodicT i .minus) (range_of_side i .minus) (sideA_periodicData i .minus)
        (sideF_periodicData i .minus) (coordinate (outerEndpoint .minus) P.x0 s t, t)
        (coordinate_mem_sideDomain i.toInputs.h.geometry.interface_inside .minus hs' t)).2.2 <;>
      simp [corrH, sideDomain, sideA, sideF, outer, outerEndpoint,
        coordinate_periodicT (T := P.T) i.toInputs.h.geometry.interface_periodic]
    have key := solve_on_strip (a := corrA P φm E) (W := corrW P φm E) (h := corrH P φm E)
      (b := outerEndpoint .minus) (T := P.T) (x₀ := P.x0)
      i.toInputs.h.geometry.period_pos i.toInputs.hx.continuous
      i.toInputs.h.geometry.interface_periodic hA.continuousOn hW.continuousOn hh.continuousOn hne
      (fun s hs' => ⟨u1A_periodicT i .minus s hs', u1W_periodicT i .minus s hs', hper s hs'⟩)
    rw [i.toInputs.h.geometry.interface_periodic z.2]
    exact key.2.2.1 _ hs z.2
  | plus =>
    change DiplomPhysical.Pullback.ProtoR23.regP P φp E z.1 (z.2 + P.T) =
      DiplomPhysical.Pullback.ProtoR23.regP P φp E z.1 z.2
    rw [regP_eq_physical, physical_chart_eq, physical_chart_eq]
    obtain ⟨hA, hW, hh, hne⟩ := corr_right_contDiffOn_one i
    have hper : ∀ s ∈ spatialInterval, Function.Periodic (corrHp P φp E s) P.T := by
      intro s hs' t
      convert (data_periodic i.toInputs.hE.le
        (sideDomain_shift i.toInputs.h.geometry.interface_periodic .plus)
        (outer_periodicT i .plus) (range_of_side i .plus) (sideA_periodicData i .plus)
        (sideF_periodicData i .plus) (coordinate (outerEndpoint .plus) P.x0 s t, t)
        (coordinate_mem_sideDomain i.toInputs.h.geometry.interface_inside .plus hs' t)).2.2 <;>
      simp [corrHp, sideDomain, sideA, sideF, outer, outerEndpoint,
        coordinate_periodicT (T := P.T) i.toInputs.h.geometry.interface_periodic]
    have key := solve_on_strip (a := corrAp P φp E) (W := corrWp P φp E) (h := corrHp P φp E)
      (b := outerEndpoint .plus) (T := P.T) (x₀ := P.x0)
      i.toInputs.h.geometry.period_pos i.toInputs.hx.continuous
      i.toInputs.h.geometry.interface_periodic hA.continuousOn hW.continuousOn hh.continuousOn hne
      (fun s hs' => ⟨u1A_periodicT i .plus s hs', u1W_periodicT i .plus s hs', hper s hs'⟩)
    rw [i.toInputs.h.geometry.interface_periodic z.2]
    exact key.2.2.1 _ hs z.2
theorem finalSpaceFx_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ z ∈ sideDomain P side, spaceFx (sideDomain P side) (sideA P side) (sideF P side)
      (outer φm φp side) z.1 (z.2 + P.T) =
        spaceFx (sideDomain P side) (sideA P side) (sideF P side) (outer φm φp side) z.1 z.2 := by
  apply direction_side_periodic i side _ (1, 0)
  exact spaceField_periodicT i.toInputs.hE.le
    (sideDomain_shift i.toInputs.h.geometry.interface_periodic side)
    (outer_periodicT i side) (range_of_side i side) (sideA_periodicData i side)
    (sideF_periodicData i side)
theorem finalRegularSlope_periodic
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ z ∈ sideDomain P side, Function.uncurry (h2cUx P φm φp E side)
      (chartInv (outerEndpoint side) P.x0 (z.1, z.2 + P.T)) =
        Function.uncurry (h2cUx P φm φp E side) (chartInv (outerEndpoint side) P.x0 z) := by
  intro z hz
  have hs := chart_of_sideDomain i.toInputs.h.geometry.interface_inside hz
  simp only [chartInv, i.toInputs.h.geometry.interface_periodic z.2]
  exact h2cUx_periodicT i side _ hs z.2
noncomputable def finalV2X2 (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side)
    (h2Chart P φm φp E side) (u1AS P φm φp E side) (u1WS P φm φp E side)
    (h2ChartS P φm φp E side) (outerEndpoint side) P.x0 t x
noncomputable def finalPhiX3 (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  fun x t => direction (sideDomain P side)
    (Function.uncurry (spaceFx (sideDomain P side) (sideA P side) (sideF P side)
      (outer φm φp side))) (1, 0) (x, t)
noncomputable def finalPhiX4 (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  fun x t => direction (sideDomain P side) (Function.uncurry (finalPhiX3 P φm φp side)) (1, 0) (x, t)
noncomputable def finalV1X3 (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => direction (sideDomain P side)
    (fun z : ℝ × ℝ => direction (sideDomain P side)
      (fun w : ℝ × ℝ => Function.uncurry (h2cUx P φm φp E side)
        (chartInv (outerEndpoint side) P.x0 w)) (1, 0) z)
    (1, 0) (x, t)
noncomputable def finalMuX2 (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => direction (sideDomain P side)
    (direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side)) (1, 0))
    (1, 0) (x, t)
noncomputable def finalPhiT (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  fun x t => directionT (P := P) side (outer φm φp side) (x, t)
noncomputable def finalPhiXT (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  fun x t => directionT (P := P) side (spaceField (sideA P side) (sideF P side)
    (outer φm φp side)) (x, t)
noncomputable def finalPhiXXT (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  fun x t => directionT (P := P) side (spaceFx (sideDomain P side) (sideA P side) (sideF P side)
    (outer φm φp side)) (x, t)
noncomputable def finalV1T (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => directionT (P := P) side (regular1 P φm φp E side) (x, t)
noncomputable def finalV2T (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => directionT (P := P) side (outer2Frozen P φm φp E side) (x, t)
noncomputable def finalMuT (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => directionT (P := P) side (muSide P φm φp E side) (x, t)
theorem finalSideDx2_eq_dxx
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {F : Field}
    (hreg : ParabolicC21On F (sideOpen P side)) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    Rev127ReviewPlanSecondOrder.sideDx P side
      (fun y _ => Rev127ReviewPlanSecondOrder.sideDx P side F y t) x t = dxx F x t := by
  have hopen : {y : ℝ | (y, t) ∈ sideOpen P side} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun y : ℝ => (y, t)) x := by fun_prop
    exact hc.preimage_mem_nhds ((isOpen_sideOpen i.toInputs.hx.continuous side).mem_nhds hx)
  have heq : (fun y => Rev127ReviewPlanSecondOrder.sideDx P side F y t) =ᶠ[𝓝 x]
      (fun y => dx F y t) := by
    filter_upwards [hopen] with y hy
    have hy' : y ∈ interior (sideInterval P side t) := by
      cases side <;> simpa only [sideOpen, leftOpen, rightOpen, mem_ofPred_eq,
        sideInterval, interior_Icc, mem_Ioo] using hy
    exact sideDx_eq_deriv (P := P) (F := F) (side := side) (t := t) hy'
  have hd : HasDerivAt (fun y => Rev127ReviewPlanSecondOrder.sideDx P side F y t)
      (dxx F x t) x := (hreg.has_dxx (x, t) hx).congr_of_eventuallyEq heq
  have hxI : x ∈ sideInterval P side t := by
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact sideOpen_subset_sideDomain P side hx
  exact hd.hasDerivWithinAt.derivWithin
    (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t x hxI)
theorem finalV2X2_eq_sideDx2
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideDomain P side) :
    finalV2X2 P φm φp E side x t = Rev127ReviewPlanSecondOrder.sideDx P side
      (fun y _ => Rev127ReviewPlanSecondOrder.sideDx P side (outer2Frozen P φm φp E side) y t) x t := by
  have hxI : x ∈ sideInterval P side t := by
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hx
  symm
  exact sideDx2_eq_chartSlope2_outer2Frozen (P := P) (side := side) (t := t) i hxI
theorem finalV2X2_eq_dxx
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    finalV2X2 P φm φp E side x t = dxx (outer2Frozen P φm φp E side) x t := by
  rw [finalV2X2_eq_sideDx2 i side (sideOpen_subset_sideDomain P side hx)]
  exact finalSideDx2_eq_dxx i side (outer2Frozen_regular i side) hx
theorem finalMuX2_eq_dxx
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    finalMuX2 P φm φp E side x t = dxx (muSide P φm φp E side) x t := by
  have hxD := sideOpen_subset_sideDomain P side hx
  have hxI : x ∈ sideInterval P side t := by
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hxD
  rw [show finalMuX2 P φm φp E side x t = Rev127ReviewPlanSecondOrder.sideDx P side
      (fun y _ => Rev127ReviewPlanSecondOrder.sideDx P side (muSide P φm φp E side) y t) x t from
    sideDx2_eq_dir2 i (muSide_contDiffOn_two_closed i side) hxI]
  exact finalSideDx2_eq_dxx i side (mu_regular i side) hx
theorem finalOuterJets_continuous_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    (ContinuousOn (Function.uncurry (finalPhiX3 P φm φp side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalPhiX4 P φm φp side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalV1X3 P φm φp E side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalV2X2 P φm φp E side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalMuX2 P φm φp E side)) (sideDomain P side)) ∧
    (ContinuousOn (Function.uncurry (finalPhiT P φm φp side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalPhiXT P φm φp side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalPhiXXT P φm φp side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalV1T P φm φp E side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalV2T P φm φp E side)) (sideDomain P side) ∧
      ContinuousOn (Function.uncurry (finalMuT P φm φp E side)) (sideDomain P side)) := by
  have hu := uniqueDiff_sideDomain i4.toSimple side
  have hspace := spaceField_contDiffOn_three i4.toSimple side
  have hfx := spaceFx_contDiffOn_two i4.toSimple side
  have hreg := chartComp_contDiffOn (P := P) (side := side) (n := 2) (by norm_num)
    i4.toSimple (finalRegularSlope_contDiffOn_two i4.toSimple side)
  have ho2 := outer2Frozen_contDiffOn_one_closed i4.toSimple (side := side)
  have hmu := muSide_contDiffOn_two_closed i4.toSimple side
  have hA1 := (frozen_triple_c1 i4.toSimple side).1
  have hW1 := (frozen_triple_c1 i4.toSimple side).2.1
  have hH1 := h2Chart_contDiffOn_one i4.toSimple side
  have hn := u1A_ne i4.toSimple side
  have hcu : ContinuousOn (Function.uncurry (sol (u1A P φm φp E side)
      (u1W P φm φp E side) (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    sol_continuousOn_strip hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      i4.toInputs.hx.continuous
  have hcas : ContinuousOn (Function.uncurry (u1AS P φm φp E side)) strip :=
    (direction_smooth (n := 0) (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
      (hA1.of_le (by norm_num)) (1, 0)).continuousOn
  have hcws : ContinuousOn (Function.uncurry (u1WS P φm φp E side)) strip :=
    (direction_smooth (n := 0) (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
      (hW1.of_le (by norm_num)) (1, 0)).continuousOn
  have hchs := h2ChartS_continuousOn (side := side) i4.toSimple
  have hcs : ContinuousOn (fun q : ℝ × ℝ => P.x0 q.2 - outerEndpoint side) strip :=
    ((i4.toInputs.hx.continuous.comp continuous_snd).sub continuous_const).continuousOn
  have hRstrip := rhsSlope_continuousOn_strip hA1.continuousOn hW1.continuousOn
    hH1.continuousOn hcu hcas hcws hchs hn hcs
  have hv2joint : ContinuousOn (Function.uncurry (finalV2X2 P φm φp E side))
      (sideDomain P side) := by
    have hcomp := hRstrip.comp
      (chartInv_contDiffOn (P := P) (side := side) (n := 0) (by norm_num) i4.toSimple).continuousOn
      (chartInv_mapsTo (P := P) (side := side) i4.toSimple)
    have hden : ContinuousOn (fun z : ℝ × ℝ => P.x0 z.2 - outerEndpoint side)
        (sideDomain P side) :=
      ((i4.toInputs.hx.continuous.comp continuous_snd).sub continuous_const).continuousOn
    exact (hcomp.div hden (fun z _ =>
      x0_sub_endpoint_ne i4.toInputs.h.geometry.interface_inside side z.2))
  have hout := outer_contDiffOn_three i4.toSimple side
  have hreg1 := regular1_contDiffOn_one_closed i4.toSimple (side := side)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (direction_smooth (n := 1) hu hfx (1, 0)).continuousOn
  · exact (direction_smooth (n := 0) hu
      (direction_smooth (n := 1) hu (hfx.of_le (by norm_num)) (1, 0)) (1, 0)).continuousOn
  · exact (direction_smooth (n := 0) hu
      (direction_smooth (n := 1) hu hreg (1, 0)) (1, 0)).continuousOn
  · exact hv2joint
  · exact (direction_smooth (n := 0) hu
      (direction_smooth (n := 1) hu hmu (1, 0)) (1, 0)).continuousOn
  · exact (directionT_contDiffOn hu (hout.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).continuousOn
  · exact (directionT_contDiffOn hu (hspace.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).continuousOn
  · exact (directionT_contDiffOn hu hfx).continuousOn
  · exact (direction_smooth hu hreg1 (0, 1)).continuousOn
  · exact (direction_smooth hu ho2 (0, 1)).continuousOn
  · exact (directionT_contDiffOn hu hmu).continuousOn
theorem finalOuterJets_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    (∀ z ∈ sideDomain P side, finalPhiX3 P φm φp side z.1 (z.2 + P.T) = finalPhiX3 P φm φp side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalPhiX4 P φm φp side z.1 (z.2 + P.T) = finalPhiX4 P φm φp side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalV1X3 P φm φp E side z.1 (z.2 + P.T) = finalV1X3 P φm φp E side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalV2X2 P φm φp E side z.1 (z.2 + P.T) = finalV2X2 P φm φp E side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalMuX2 P φm φp E side z.1 (z.2 + P.T) = finalMuX2 P φm φp E side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalPhiT P φm φp side z.1 (z.2 + P.T) = finalPhiT P φm φp side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalPhiXT P φm φp side z.1 (z.2 + P.T) = finalPhiXT P φm φp side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalPhiXXT P φm φp side z.1 (z.2 + P.T) = finalPhiXXT P φm φp side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalV1T P φm φp E side z.1 (z.2 + P.T) = finalV1T P φm φp E side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalV2T P φm φp E side z.1 (z.2 + P.T) = finalV2T P φm φp E side z.1 z.2) ∧
    (∀ z ∈ sideDomain P side, finalMuT P φm φp E side z.1 (z.2 + P.T) = finalMuT P φm φp E side z.1 z.2) := by
  have hfx := finalSpaceFx_periodic i4.toSimple side
  have hr1 := finalRegular1_periodic i4.toSimple side
  have hrs := finalRegularSlope_periodic i4.toSimple side
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact direction_side_periodic i4.toSimple side hfx (1, 0)
  · exact direction_side_periodic i4.toSimple side
      (fun z hz => direction_side_periodic i4.toSimple side hfx (1, 0) z hz) (1, 0)
  · exact direction_side_periodic i4.toSimple side
      (fun z hz => direction_side_periodic i4.toSimple side hrs (1, 0) z hz) (1, 0)
  · intro z hz
    have hs := chart_of_sideDomain i4.toInputs.h.geometry.interface_inside hz
    have hA := u1A_periodicT i4.toSimple side _ hs z.2
    have hW := u1W_periodicT i4.toSimple side _ hs z.2
    have hH := h2Chart_periodicT i4.toSimple side _ hs z.2
    have hAS := u1AS_periodicT i4.toSimple side _ hs z.2
    have hWS := u1WS_periodicT i4.toSimple side _ hs z.2
    have hHS := field_direction_strip_periodicT (h2Chart_periodicT i4.toSimple side) (1, 0) _ hs z.2
    have hA1 := (frozen_triple_c1 i4.toSimple side).1
    have hW1 := (frozen_triple_c1 i4.toSimple side).2.1
    have hH1 := h2Chart_contDiffOn_one i4.toSimple side
    have hn := u1A_ne i4.toSimple side
    obtain ⟨-, -, hup, -, -⟩ := solve_on_strip
      (a := u1A P φm φp E side) (W := u1W P φm φp E side) (h := h2Chart P φm φp E side)
      (b := outerEndpoint side) (T := P.T) (x₀ := P.x0)
      i4.toInputs.h.geometry.period_pos i4.toInputs.hx.continuous
      i4.toInputs.h.geometry.interface_periodic hA1.continuousOn hW1.continuousOn hH1.continuousOn hn
      (fun s hs' => ⟨u1A_periodicT i4.toSimple side s hs', u1W_periodicT i4.toSimple side s hs',
        h2Chart_periodicT i4.toSimple side s hs'⟩)
    have hU := hup _ hs z.2
    simp only [finalV2X2, chartSlope2, rhsSlope, h2ChartS,
      i4.toInputs.h.geometry.interface_periodic z.2, hA, hW, hH, hAS, hWS, hHS]
    rw [hU]
  · exact direction_side_periodic i4.toSimple side
      (fun z hz => direction_side_periodic i4.toSimple side
        (fun w hw => mu_periodic i4.toSimple side w.1 w.2 hw) (1, 0) z hz) (1, 0)
  · exact directionT_periodic_of_periodic i4.toSimple side (outer_periodicT i4.toSimple side)
  · exact directionT_periodic_of_periodic i4.toSimple side
      (spaceField_periodicT i4.toSimple.hE.le
        (sideDomain_shift i4.toSimple.h.geometry.interface_periodic side)
        (outer_periodicT i4.toSimple side) (range_of_side i4.toSimple side)
        (sideA_periodicData i4.toSimple side) (sideF_periodicData i4.toSimple side))
  · exact directionT_periodic_of_periodic i4.toSimple side hfx
  · exact directionT_periodic_of_periodic i4.toSimple side hr1
  · exact directionT_periodic_of_periodic i4.toSimple side
      (fun z hz => outer2Frozen_periodic i4.toSimple side z.1 z.2 hz)
  · exact directionT_periodic_of_periodic i4.toSimple side
      (fun z hz => mu_periodic i4.toSimple side z.1 z.2 hz)
noncomputable def finalOuterJetSum (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (z : ℝ × ℝ) : ℝ :=
  |finalPhiX4 P φm φp side z.1 z.2| + |finalV1X3 P φm φp E side z.1 z.2| +
    |finalV2X2 P φm φp E side z.1 z.2| + |finalMuX2 P φm φp E side z.1 z.2| +
    |finalPhiT P φm φp side z.1 z.2| + |finalPhiXT P φm φp side z.1 z.2| +
    |finalPhiXXT P φm φp side z.1 z.2| + |finalV1T P φm φp E side z.1 z.2| +
    |finalV2T P φm φp E side z.1 z.2| + |finalMuT P φm φp E side z.1 z.2|
theorem finalOuterJetSum_continuous_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ContinuousOn (finalOuterJetSum P φm φp E side) (sideDomain P side) ∧
      ∀ z ∈ sideDomain P side, finalOuterJetSum P φm φp E side (z.1, z.2 + P.T) = finalOuterJetSum P φm φp E side z := by
  rcases finalOuterJets_continuous_periodic i4 side with
    ⟨⟨h3, h4, hv1, hv2, hmu⟩, ⟨hpt, hpxt, hpxxt, hv1t, hv2t, hmut⟩⟩
  rcases finalOuterJets_periodic i4 side with
    ⟨p3, p4, pv1, pv2, pmu, ppt, ppxt, ppxxt, pv1t, pv2t, pmut⟩
  refine ⟨?_, ?_⟩
  · unfold finalOuterJetSum
    exact ((((((((h4.abs.add hv1.abs).add hv2.abs).add hmu.abs).add hpt.abs).add hpxt.abs).add
      hpxxt.abs).add hv1t.abs).add hv2t.abs).add hmut.abs
  · intro z hz
    simp only [finalOuterJetSum]
    rw [p4 z hz, pv1 z hz, pv2 z hz, pmu z hz, ppt z hz, ppxt z hz, ppxxt z hz,
      pv1t z hz, pv2t z hz, pmut z hz]
theorem finalOuterJetSum_bounded
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ sideDomain P side, finalOuterJetSum P φm φp E side z ≤ B := by
  rcases finalOuterJetSum_continuous_periodic i4 side with ⟨hc, hp⟩
  obtain ⟨B, hB, hb⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple side hc hp
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun z hz =>
    (le_abs_self _).trans ((hb z hz).trans (le_max_left _ _))⟩
end Rev128SecondOrderBarrier
