import SingularPerturbation.SecondOrder.Rev128SecFinalNearRem

set_option autoImplicit false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem finalSlice_hasDerivAt_interior
    {F : Field} {side : Side} {t x : ℝ}
    (hF : ContDiffOn ℝ 1 (fun y => F y t) (sideInterval P side t))
    (hx : x ∈ interior (sideInterval P side t)) :
    HasDerivAt (fun y => F y t) (Rev127ReviewPlanSecondOrder.sideDx P side F x t) x := by
  have hnhds : sideInterval P side t ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have hd := (hF.contDiffAt hnhds).differentiableAt (by norm_num) |>.hasDerivAt
  have heq : Rev127ReviewPlanSecondOrder.sideDx P side F x t = deriv (fun y => F y t) x := by
    simpa only [Rev127ReviewPlanSecondOrder.sideDx] using derivWithin_of_mem_nhds hnhds
  rwa [heq]
theorem finalSide_sub_abs_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E)
    {F₀ F₁ : Field} {side : Side} {t s ξ C : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (hC : ∀ x ∈ sideInterval P side t, |F₁ x t| ≤ C)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) :
    |F₀ (P.x0 t + s * ξ) t - F₀ (P.x0 t) t| ≤ C * |s * ξ| := by
  let p := P.x0 t
  let q := P.x0 t + s * ξ
  have hp : p ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  by_cases hpq : p = q
  · have hz : s * ξ = 0 := by dsimp [q] at hpq; linarith
    simp [hz]
  have hsub : Icc (min p q) (max p q) ⊆ sideInterval P side t := by
    have h := (sideInterval_convex (P := P) side t).segment_subset hp hq
    rw [segment_eq_uIcc] at h
    exact h
  have hcont : ContinuousOn (fun x => F₀ x t) (Icc (min p q) (max p q)) := h0c.mono hsub
  have hd : ∀ x ∈ Ioo (min p q) (max p q),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x := by
    intro x hx
    apply h01 x
    apply interior_mono hsub
    rwa [interior_Icc]
  have hbound : ∀ x ∈ Ioo (min p q) (max p q), |F₁ x t| ≤ C :=
    fun x hx => hC x (hsub (Ioo_subset_Icc_self hx))
  have h := abs_sub_le_of_abs_deriv_le (min_lt_max.mpr hpq) hcont hd hbound
  rcases le_total p q with hpq' | hpq'
  · rw [min_eq_left hpq', max_eq_right hpq'] at h
    simpa only [p, q, add_sub_cancel_left,
      abs_of_nonneg (show 0 ≤ s * ξ by linarith)] using h
  · rw [min_eq_right hpq', max_eq_left hpq'] at h
    rw [abs_sub_comm]
    have habs : |s * ξ| = p - q := by
      rw [abs_of_nonpos (show s * ξ ≤ 0 by linarith)]
      dsimp [p, q]
      ring
    rw [habs]
    simpa only [p, q, add_sub_cancel_left] using h
theorem finalV2X2_abs_le_jetSum {side : Side} (z : ℝ × ℝ) :
    |finalV2X2 P φm φp E side z.1 z.2| ≤ finalOuterJetSum P φm φp E side z := by
  unfold finalOuterJetSum
  nlinarith [abs_nonneg (finalPhiX4 P φm φp side z.1 z.2),
    abs_nonneg (finalV1X3 P φm φp E side z.1 z.2),
    abs_nonneg (finalMuX2 P φm φp E side z.1 z.2),
    abs_nonneg (finalPhiT P φm φp side z.1 z.2),
    abs_nonneg (finalPhiXT P φm φp side z.1 z.2),
    abs_nonneg (finalPhiXXT P φm φp side z.1 z.2),
    abs_nonneg (finalV1T P φm φp E side z.1 z.2),
    abs_nonneg (finalV2T P φm φp E side z.1 z.2),
    abs_nonneg (finalMuT P φm φp E side z.1 z.2)]
theorem finalMuX2_abs_le_jetSum {side : Side} (z : ℝ × ℝ) :
    |finalMuX2 P φm φp E side z.1 z.2| ≤ finalOuterJetSum P φm φp E side z := by
  unfold finalOuterJetSum
  nlinarith [abs_nonneg (finalPhiX4 P φm φp side z.1 z.2),
    abs_nonneg (finalV1X3 P φm φp E side z.1 z.2),
    abs_nonneg (finalV2X2 P φm φp E side z.1 z.2),
    abs_nonneg (finalPhiT P φm φp side z.1 z.2),
    abs_nonneg (finalPhiXT P φm φp side z.1 z.2),
    abs_nonneg (finalPhiXXT P φm φp side z.1 z.2),
    abs_nonneg (finalV1T P φm φp E side z.1 z.2),
    abs_nonneg (finalV2T P φm φp E side z.1 z.2),
    abs_nonneg (finalMuT P φm φp E side z.1 z.2)]
theorem finalV2X2_bounded
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ sideDomain P side, |finalV2X2 P φm φp E side z.1 z.2| ≤ B := by
  obtain ⟨B, hB, hb⟩ := finalOuterJetSum_bounded i4 side
  exact ⟨B, hB, fun z hz => (finalV2X2_abs_le_jetSum (P := P) z).trans (hb z hz)⟩
theorem finalMuX2_bounded
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ sideDomain P side, |finalMuX2 P φm φp E side z.1 z.2| ≤ B := by
  obtain ⟨B, hB, hb⟩ := finalOuterJetSum_bounded i4 side
  exact ⟨B, hB, fun z hz => (finalMuX2_abs_le_jetSum (P := P) z).trans (hb z hz)⟩
theorem finalOuter2_slope_hasDerivAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side} {t x : ℝ}
    (hx : x ∈ interior (sideInterval P side t)) :
    HasDerivAt (fun y => Rev127ReviewPlanSecondOrder.sideDx P side
      (outer2Frozen P φm φp E side) y t) (finalV2X2 P φm φp E side x t) x := by
  have hnhds : sideInterval P side t ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have hxOpen : (x, t) ∈ sideOpen P side := by
    cases side <;> simpa only [sideOpen, leftOpen, rightOpen, sideInterval, interior_Icc,
      mem_ofPred_eq, mem_Ioo] using hx
  have hchart := chartSlope_hasDerivAt_chartSlope2_outer2Frozen i4.toSimple hxOpen
  apply hchart.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact sideDx_eq_chartSlope_outer2Frozen i4.toSimple hy
theorem finalMu_slope_hasDerivAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side} {t x : ℝ}
    (hx : x ∈ interior (sideInterval P side t)) :
    HasDerivAt (fun y => Rev127ReviewPlanSecondOrder.sideDx P side
      (muSide P φm φp E side) y t) (finalMuX2 P φm φp E side x t) x := by
  have hxI : x ∈ sideInterval P side t := interior_subset hx
  have hmu := muSide_contDiffOn_two_closed i4.toSimple side
  have hdir₁ : ContDiffOn ℝ 1 (Function.uncurry (fun x τ =>
      Rev127ReviewPlanSecondOrder.sideDx P side (muSide P φm φp E side) x τ))
      (sideDomain P side) := by
    have hdir := direction_smooth (n := 1) (uniqueDiff_sideDomain i4.toSimple side) hmu (1, 0)
    apply hdir.congr
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple (hmu.of_le (by norm_num)) hzI).symm
  have h := finalSlice_hasDerivAt_interior (slice_contDiffOn hdir₁) hx
  have hdir₂ := sideDx2_eq_dir2 i4.toSimple hmu hxI
  change HasDerivAt _ (direction (sideDomain P side)
    (direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side))
      (1, 0)) (1, 0) (x, t)) x
  rw [hdir₂]
  exact h
end Rev128SecondOrderBarrier
