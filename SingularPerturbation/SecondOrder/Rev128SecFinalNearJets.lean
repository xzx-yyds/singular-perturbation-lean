import SingularPerturbation.SecondOrder.Rev128SecFinalNearJetBase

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
theorem finalOuter2_taylor1_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ t s ξ : ℝ,
      P.x0 t + s * ξ ∈ sideInterval P side t →
      |outer2Frozen P φm φp E side (P.x0 t + s * ξ) t -
        (outer2Frozen P φm φp E side (P.x0 t) t +
          (s * ξ) * Rev127ReviewPlanSecondOrder.sideDx P side
            (outer2Frozen P φm φp E side) (P.x0 t) t)| ≤ B * |s * ξ| ^ 2 / 2 := by
  obtain ⟨B, hB, hb⟩ := finalV2X2_bounded i4 side
  refine ⟨B, hB, ?_⟩
  intro t s ξ hq
  let F₀ := outer2Frozen P φm φp E side
  let F₁ : Field := fun x τ => Rev127ReviewPlanSecondOrder.sideDx P side F₀ x τ
  let F₂ := finalV2X2 P φm φp E side
  have h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t) :=
    (slice_contDiffOn (outer2Frozen_contDiffOn_one_closed i4.toSimple)).continuousOn
  have h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t) :=
    (sideDx_contDiffOn_one_outer2Frozen i4.toSimple).continuousOn
  have h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t) :=
    finalField_continuousOn_slice (finalOuterJets_continuous_periodic i4 side).1.2.2.2.1
  have h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (outer2Frozen_contDiffOn_one_closed i4.toSimple) hx
  have h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x := by
    intro x hx
    exact finalOuter2_slope_hasDerivAt i4 hx
  have hC : ∀ x ∈ sideInterval P side t, |F₂ x t| ≤ B := by
    intro x hx
    apply hb (x, t)
    change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
    rw [slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hx
  exact finalSide_taylor1_primitive (F₀ := F₀) (F₁ := F₁) (F₂ := F₂)
    i4 h0c h1c h2c h01 h12 hC hq
theorem finalMu_taylor1_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ t s ξ : ℝ,
      P.x0 t + s * ξ ∈ sideInterval P side t →
      |muSide P φm φp E side (P.x0 t + s * ξ) t -
        (muSide P φm φp E side (P.x0 t) t +
          (s * ξ) * Rev127ReviewPlanSecondOrder.sideDx P side
            (muSide P φm φp E side) (P.x0 t) t)| ≤ B * |s * ξ| ^ 2 / 2 := by
  obtain ⟨B, hB, hb⟩ := finalMuX2_bounded i4 side
  refine ⟨B, hB, ?_⟩
  intro t s ξ hq
  let F₀ := muSide P φm φp E side
  let F₁ : Field := fun x τ => Rev127ReviewPlanSecondOrder.sideDx P side F₀ x τ
  let F₂ := finalMuX2 P φm φp E side
  have hmu : ContDiffOn ℝ 2 (Function.uncurry F₀) (sideDomain P side) :=
    muSide_contDiffOn_two_closed i4.toSimple side
  have hF₁ : ContDiffOn ℝ 1 (Function.uncurry F₁) (sideDomain P side) := by
    have hdir := direction_smooth (n := 1) (uniqueDiff_sideDomain i4.toSimple side) hmu (1, 0)
    apply hdir.congr
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple (hmu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hzI).symm
  have h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t) :=
    (slice_contDiffOn (hmu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).continuousOn
  have h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t) :=
    (slice_contDiffOn hF₁).continuousOn
  have h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t) :=
    finalField_continuousOn_slice (finalOuterJets_continuous_periodic i4 side).1.2.2.2.2
  have h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (hmu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hx
  have h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x := by
    intro x hx
    exact finalMu_slope_hasDerivAt i4 hx
  have hC : ∀ x ∈ sideInterval P side t, |F₂ x t| ≤ B := by
    intro x hx
    apply hb (x, t)
    change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
    rw [slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hx
  exact finalSide_taylor1_primitive (F₀ := F₀) (F₁ := F₁) (F₂ := F₂)
    i4 h0c h1c h2c h01 h12 hC hq
noncomputable def finalNearB1 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  ξ * Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
    regular1 P φm φp E side (P.x0 t) t
noncomputable def finalNearB2 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ξ ^ 2 * Rev128SecondOrderBarrier.sideDx2 P side (outer φm φp side) t (P.x0 t) +
    ξ * Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
    D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t
noncomputable def finalNearB3 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  q1OuterB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
noncomputable def finalNearK0 (side : Side) (t : ℝ) : ℝ :=
  Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t
noncomputable def finalNearK1 (side : Side) (ξ t : ℝ) : ℝ :=
  ξ * Rev128SecondOrderBarrier.sideDx2 P side (outer φm φp side) t (P.x0 t) +
    Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t
noncomputable def finalNearK2 (D : Pieces) (side : Side) (σ ξ t : ℝ) : ℝ :=
  q1OuterD2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t
theorem finalOuterBarrierBase_value_jet
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ s ξ t q : ℝ, σ ∈ ({-1, 1} : Set ℝ) → 0 < s →
      P.x0 t + s * ξ ∈ sideInterval P side t →
      |outerBarrierBase P φm φp E (finalPieces i4 fixed remaining) side σ s ξ t q -
        (outer φm φp side (P.x0 t) t + s * finalNearB1 (P := P) (φm := φm) (φp := φp) (E := E)
            (finalPieces i4 fixed remaining) side σ ξ t +
          s ^ 2 * finalNearB2 (P := P) (φm := φm) (φp := φp) (E := E)
            (finalPieces i4 fixed remaining) side σ ξ t +
          s ^ 3 * finalNearB3 (P := P) (φm := φm) (φp := φp) (E := E)
            (finalPieces i4 fixed remaining) side σ ξ t)| ≤
        C * s ^ 4 * (|ξ| ^ 4 + |ξ| ^ 3 + |ξ| ^ 2) := by
  obtain ⟨C₀, hC₀, hφ⟩ := finalOuter_taylor3_bound i4 side
  obtain ⟨C₁, hC₁, hv1⟩ := finalRegular1_taylor2_bound i4 side
  obtain ⟨C₂, hC₂, hv2⟩ := finalOuter2_taylor1_bound i4 side
  obtain ⟨C₃, hC₃, hμ⟩ := finalMu_taylor1_bound i4 side
  let C := C₀ / 24 + C₁ / 6 + C₂ / 2 + C₃ / 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro σ s ξ t q hσ hs hq
  let D := finalPieces i4 fixed remaining
  let h := s * ξ
  let e := outer φm φp side (P.x0 t) t
  let v := D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t
  let vx := Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t +
    σ * Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t
  have hφ' := hφ t s ξ hq
  have hv1' := hv1 t s ξ hq
  have hv2' := hv2 t s ξ hq
  have hμ' := hμ t s ξ hq
  have hcomp : |(D.outer2 side (P.x0 t + s * ξ) t + σ * D.mu side (P.x0 t + s * ξ) t) -
      (v + h * vx)| ≤ (C₂ + C₃) * |h| ^ 2 / 2 := by
    have hadd : (D.outer2 side (P.x0 t + s * ξ) t + σ * D.mu side (P.x0 t + s * ξ) t) -
        (v + h * vx) =
        (D.outer2 side (P.x0 t + s * ξ) t - (D.outer2 side (P.x0 t) t + h *
          Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t)) +
        σ * (D.mu side (P.x0 t + s * ξ) t - (D.mu side (P.x0 t) t + h *
          Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t)) := by
      dsimp [v, vx]
      ring
    rw [hadd]
    calc
      _ ≤ |D.outer2 side (P.x0 t + s * ξ) t - (D.outer2 side (P.x0 t) t + h *
          Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t)| +
        |σ * (D.mu side (P.x0 t + s * ξ) t - (D.mu side (P.x0 t) t + h *
          Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t))| := abs_add_le _ _
      _ ≤ C₂ * |h| ^ 2 / 2 + C₃ * |h| ^ 2 / 2 := by
        apply add_le_add hv2'
        rw [abs_mul, abs_of_mem_sign hσ, one_mul]
        exact hμ'
      _ = (C₂ + C₃) * |h| ^ 2 / 2 := by ring
  have hphi3 : derivWithin (fun x => Rev128SecondOrderBarrier.sideDx2 P side
      (outer φm φp side) t x) (sideInterval P side t) (P.x0 t) =
      finalPhiX3 P φm φp side (P.x0 t) t := by
    have hxI := x0_mem_sideInterval (side := side) (t := t)
      (i4.toInputs.h.geometry.interface_inside t)
    have hspace := spaceFx_contDiffOn_two i4.toSimple side
    calc
      _ = derivWithin (fun x => spaceFx (sideDomain P side) (sideA P side) (sideF P side)
          (outer φm φp side) x t) (sideInterval P side t) (P.x0 t) :=
        derivWithin_congr (fun x hx => sideDx2_outer_eq_spaceFx i4.toSimple side t hx)
          (sideDx2_outer_eq_spaceFx i4.toSimple side t hxI)
      _ = finalPhiX3 P φm φp side (P.x0 t) t := by
        simpa only [finalPhiX3, Rev128SecondOrderBarrier.sideDx] using
          (sideDx_eq_dir2 i4.toSimple (hspace.of_le (by norm_num)) hxI).symm
  have h2x : Rev128SecondOrderBarrier.sideDx P side (D.outer2 side) t (P.x0 t) =
      Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t := rfl
  have hμx : Rev128SecondOrderBarrier.sideDx P side (D.mu side) t (P.x0 t) =
      Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t := rfl
  have hid : outerBarrierBase P φm φp E D side σ s ξ t q -
      (e + s * finalNearB1 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t +
        s ^ 2 * finalNearB2 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t +
        s ^ 3 * finalNearB3 (P := P) (φm := φm) (φp := φp) (E := E) D side σ ξ t) =
      (outer φm φp side (P.x0 t + s * ξ) t -
        (e + h * Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
          h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (outer φm φp side) t (P.x0 t) +
          h ^ 3 / 6 * finalPhiX3 P φm φp side (P.x0 t) t)) +
      s * (regular1 P φm φp E side (P.x0 t + s * ξ) t -
        (regular1 P φm φp E side (P.x0 t) t + h *
          Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
          h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (regular1 P φm φp E side) t (P.x0 t))) +
      s ^ 2 * ((D.outer2 side (P.x0 t + s * ξ) t + σ * D.mu side (P.x0 t + s * ξ) t) -
        (v + h * vx)) := by
    simp only [outerBarrierBase, regPoly, finalNearB1, finalNearB2, finalNearB3,
      q1OuterB3, e, v, vx, h, hphi3, h2x, hμx]
    ring
  rw [hid]
  have h1s : |s * (regular1 P φm φp E side (P.x0 t + s * ξ) t -
      (regular1 P φm φp E side (P.x0 t) t + h *
        Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
        h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)))| ≤
      (C₁ / 6) * s ^ 4 * |ξ| ^ 3 := by
    rw [abs_mul, abs_of_pos hs]
    calc
      s * _ ≤ s * (C₁ * |h| ^ 3 / 6) := mul_le_mul_of_nonneg_left hv1' hs.le
      _ = (C₁ / 6) * s ^ 4 * |ξ| ^ 3 := by
        dsimp [h]
        simp only [abs_mul, abs_of_pos hs]
        ring
  have h2s : |s ^ 2 * ((D.outer2 side (P.x0 t + s * ξ) t + σ * D.mu side (P.x0 t + s * ξ) t) -
      (v + h * vx))| ≤ ((C₂ + C₃) / 2) * s ^ 4 * |ξ| ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    calc
      s ^ 2 * _ ≤ s ^ 2 * ((C₂ + C₃) * |h| ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = ((C₂ + C₃) / 2) * s ^ 4 * |ξ| ^ 2 := by
        dsimp [h]
        simp only [abs_mul, abs_of_pos hs]
        ring
  calc
    _ ≤ |outer φm φp side (P.x0 t + s * ξ) t -
        (e + h * Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
          h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (outer φm φp side) t (P.x0 t) +
          h ^ 3 / 6 * finalPhiX3 P φm φp side (P.x0 t) t)| +
        |s * (regular1 P φm φp E side (P.x0 t + s * ξ) t -
          (regular1 P φm φp E side (P.x0 t) t + h *
            Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
            h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)))| +
        |s ^ 2 * ((D.outer2 side (P.x0 t + s * ξ) t + σ * D.mu side (P.x0 t + s * ξ) t) -
          (v + h * vx))| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (C₀ / 24) * s ^ 4 * |ξ| ^ 4 + (C₁ / 6) * s ^ 4 * |ξ| ^ 3 +
        ((C₂ + C₃) / 2) * s ^ 4 * |ξ| ^ 2 := by
      have hφ'' : |outer φm φp side (P.x0 t + s * ξ) t -
          (e + h * Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
            h ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side (outer φm φp side) t (P.x0 t) +
            h ^ 3 / 6 * finalPhiX3 P φm φp side (P.x0 t) t)| ≤
          (C₀ / 24) * s ^ 4 * |ξ| ^ 4 := by
        calc
          _ ≤ C₀ * |h| ^ 4 / 24 := hφ'
          _ = (C₀ / 24) * s ^ 4 * |ξ| ^ 4 := by
            dsimp [h]
            simp only [abs_mul, abs_of_pos hs]
            ring
      exact add_le_add (add_le_add hφ'' h1s) h2s
    _ ≤ C * s ^ 4 * (|ξ| ^ 4 + |ξ| ^ 3 + |ξ| ^ 2) := by
      have hs4 : 0 < s ^ 4 := by positivity
      have h4 : 0 ≤ s ^ 4 * |ξ| ^ 4 := by positivity
      have h3 : 0 ≤ s ^ 4 * |ξ| ^ 3 := by positivity
      have h2 : 0 ≤ s ^ 4 * |ξ| ^ 2 := by positivity
      dsimp [C]
      nlinarith
end Rev128SecondOrderBarrier
