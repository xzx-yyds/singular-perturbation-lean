import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecFinalTraces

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
theorem finalSide_hasDerivAt_interior
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {F : Field} {side : Side} {t x : ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hx : x ∈ interior (sideInterval P side t)) :
    HasDerivAt (fun y => F y t) (Rev127ReviewPlanSecondOrder.sideDx P side F x t) x := by
  have hnhds : sideInterval P side t ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have hd := ((slice_contDiffOn hF).contDiffAt hnhds).differentiableAt (by norm_num) |>.hasDerivAt
  have heq : Rev127ReviewPlanSecondOrder.sideDx P side F x t = deriv (fun y => F y t) x := by
    simpa only [Rev127ReviewPlanSecondOrder.sideDx] using derivWithin_of_mem_nhds hnhds
  rwa [heq]
theorem finalSide_taylor2_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ F₃ F₄ : Field} {t s ξ C₃ C₄ d : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t))
    (h4c : ContinuousOn (fun x => F₄ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x)
    (h34 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₃ y t) (F₄ x t) x)
    (hC₃ : |F₃ (P.x0 t) t| ≤ C₃)
    (hC₄ : ∀ x ∈ sideInterval P side t, |F₄ x t| ≤ C₄)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) (hd : |s * ξ| ≤ d) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t +
      (s * ξ) ^ 2 / 2 * F₂ (P.x0 t) t)| ≤ (C₃ / 6 + C₄ * d / 24) * |s * ξ| ^ 3 := by
  let h := s * ξ
  have hp : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hC₃0 : 0 ≤ C₃ := (abs_nonneg _).trans hC₃
  have hC₄0 : 0 ≤ C₄ := (abs_nonneg _).trans (hC₄ _ hp)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hmain := finalSide_taylor3_bound i4 h0c h1c h2c h3c h4c h01 h12 h23 h34 hC₄ hq
  have hid : F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
      h ^ 2 / 2 * F₂ (P.x0 t) t) =
      (F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t + h ^ 3 / 6 * F₃ (P.x0 t) t)) +
        h ^ 3 / 6 * F₃ (P.x0 t) t := by ring
  rw [hid]
  have hcubic : |h ^ 3 / 6 * F₃ (P.x0 t) t| ≤ (C₃ / 6) * |h| ^ 3 := by
    calc
      |h ^ 3 / 6 * F₃ (P.x0 t) t| = (|h| ^ 3 / 6) * |F₃ (P.x0 t) t| := by
        rw [abs_mul, abs_div, abs_pow]
        norm_num
      _ ≤ (|h| ^ 3 / 6) * C₃ :=
        mul_le_mul_of_nonneg_left hC₃ (by positivity)
      _ = (C₃ / 6) * |h| ^ 3 := by ring
  have hpow : |h| ^ 4 ≤ d * |h| ^ 3 := by
    calc
      |h| ^ 4 = |h| ^ 3 * |h| := by ring
      _ ≤ |h| ^ 3 * d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = d * |h| ^ 3 := by ring
  calc
    _ ≤ |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t + h ^ 3 / 6 * F₃ (P.x0 t) t)| +
        |h ^ 3 / 6 * F₃ (P.x0 t) t| := abs_add_le _ _
    _ ≤ C₄ * |h| ^ 4 / 24 + (C₃ / 6) * |h| ^ 3 := add_le_add hmain hcubic
    _ ≤ C₄ * (d * |h| ^ 3) / 24 + (C₃ / 6) * |h| ^ 3 := by
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC₄0) (by norm_num)) le_rfl
    _ = (C₃ / 6 + C₄ * d / 24) * |h| ^ 3 := by ring
theorem finalSide_taylor1_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ F₃ F₄ : Field} {t s ξ C₂ C₃ C₄ d : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t))
    (h4c : ContinuousOn (fun x => F₄ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x)
    (h34 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₃ y t) (F₄ x t) x)
    (hC₂ : |F₂ (P.x0 t) t| ≤ C₂) (hC₃ : |F₃ (P.x0 t) t| ≤ C₃)
    (hC₄ : ∀ x ∈ sideInterval P side t, |F₄ x t| ≤ C₄)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) (hd : |s * ξ| ≤ d) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t)| ≤
      (C₂ / 2 + (C₃ / 6 + C₄ * d / 24) * d) * |s * ξ| ^ 2 := by
  let h := s * ξ
  let K := C₃ / 6 + C₄ * d / 24
  have hp : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans hC₂
  have hC₃0 : 0 ≤ C₃ := (abs_nonneg _).trans hC₃
  have hC₄0 : 0 ≤ C₄ := (abs_nonneg _).trans (hC₄ _ hp)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hmain := finalSide_taylor2_bound i4 h0c h1c h2c h3c h4c h01 h12 h23 h34 hC₃ hC₄ hq hd
  have hid : F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t) =
      (F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t)) + h ^ 2 / 2 * F₂ (P.x0 t) t := by ring
  rw [hid]
  have hquad : |h ^ 2 / 2 * F₂ (P.x0 t) t| ≤ (C₂ / 2) * |h| ^ 2 := by
    calc
      |h ^ 2 / 2 * F₂ (P.x0 t) t| = (|h| ^ 2 / 2) * |F₂ (P.x0 t) t| := by
        rw [abs_mul, abs_div, abs_pow]
        norm_num
      _ ≤ (|h| ^ 2 / 2) * C₂ := mul_le_mul_of_nonneg_left hC₂ (by positivity)
      _ = (C₂ / 2) * |h| ^ 2 := by ring
  have hpow : |h| ^ 3 ≤ d * |h| ^ 2 := by
    calc
      |h| ^ 3 = |h| ^ 2 * |h| := by ring
      _ ≤ |h| ^ 2 * d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = d * |h| ^ 2 := by ring
  calc
    _ ≤ |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t)| + |h ^ 2 / 2 * F₂ (P.x0 t) t| := abs_add_le _ _
    _ ≤ K * |h| ^ 3 + (C₂ / 2) * |h| ^ 2 := add_le_add hmain hquad
    _ ≤ K * (d * |h| ^ 2) + (C₂ / 2) * |h| ^ 2 := by
      have hK : 0 ≤ K := by dsimp [K]; positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hpow hK) le_rfl
    _ = (C₂ / 2 + (C₃ / 6 + C₄ * d / 24) * d) * |h| ^ 2 := by
      dsimp [K]
      ring
theorem finalField_continuousOn_slice
    {F : Field} {side : Side} {t : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (sideDomain P side)) :
    ContinuousOn (fun x => F x t) (sideInterval P side t) := by
  apply hF.comp (continuous_id.prodMk continuous_const).continuousOn
  intro x hx
  change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
  rw [slice_set_eq_sideInterval (P := P) (side := side) t]
  exact hx
theorem finalOuter_taylor3_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ t s ξ : ℝ,
      P.x0 t + s * ξ ∈ sideInterval P side t →
      |outer φm φp side (P.x0 t + s * ξ) t -
        (outer φm φp side (P.x0 t) t +
          (s * ξ) * Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
          (s * ξ) ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side
            (outer φm φp side) t (P.x0 t) +
          (s * ξ) ^ 3 / 6 * finalPhiX3 P φm φp side (P.x0 t) t)| ≤
        B * |s * ξ| ^ 4 / 24 := by
  obtain ⟨B, hB, hb⟩ := finalOuterJetSum_bounded i4 side
  refine ⟨B, hB, ?_⟩
  intro t s ξ hq
  let F₀ := outer φm φp side
  let F₁ : Field := fun x τ => Rev127ReviewPlanSecondOrder.sideDx P side F₀ x τ
  let F₂ : Field := fun x τ => Rev128SecondOrderBarrier.sideDx2 P side F₀ τ x
  let F₃ := finalPhiX3 P φm φp side
  let F₄ := finalPhiX4 P φm φp side
  have hout : ContDiffOn ℝ 3 (Function.uncurry F₀) (sideDomain P side) :=
    outer_contDiffOn_three i4.toSimple side
  have hF₁ : ContDiffOn ℝ 2 (Function.uncurry F₁) (sideDomain P side) := by
    have hdir := direction_smooth (n := 2) (uniqueDiff_sideDomain i4.toSimple side) hout (1, 0)
    apply hdir.congr
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple (hout.of_le (by norm_num)) hzI).symm
  have hF₂ : ContDiffOn ℝ 1 (Function.uncurry F₂) (sideDomain P side) := by
    have hdir := direction_smooth (n := 1) (uniqueDiff_sideDomain i4.toSimple side) hF₁ (1, 0)
    apply hdir.congr
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple (hF₁.of_le (by norm_num)) hzI).symm
  have hspace : ContDiffOn ℝ 2 (Function.uncurry
      (spaceFx (sideDomain P side) (sideA P side) (sideF P side) F₀)) (sideDomain P side) :=
    spaceFx_contDiffOn_two i4.toSimple side
  have hF₃ : ContDiffOn ℝ 1 (Function.uncurry F₃) (sideDomain P side) :=
    direction_smooth (uniqueDiff_sideDomain i4.toSimple side) hspace (1, 0)
  have h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t) :=
    (slice_contDiffOn hout).continuousOn
  have h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t) :=
    (slice_contDiffOn hF₁).continuousOn
  have h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t) :=
    (slice_contDiffOn hF₂).continuousOn
  have h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t) :=
    finalField_continuousOn_slice (finalOuterJets_continuous_periodic i4 side).1.1
  have h4c : ContinuousOn (fun x => F₄ x t) (sideInterval P side t) :=
    finalField_continuousOn_slice (finalOuterJets_continuous_periodic i4 side).1.2.1
  have h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (hout.of_le (by norm_num)) hx
  have h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (hF₁.of_le (by norm_num)) hx
  have h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x := by
    intro x hx
    have hxI : x ∈ sideInterval P side t := interior_subset hx
    have hnhds : sideInterval P side t ∈ 𝓝 x :=
      mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    have hsp := finalSide_hasDerivAt_interior i4 (hspace.of_le (by norm_num)) hx
    have hev : (fun y => F₂ y t) =ᶠ[𝓝 x]
        (fun y => spaceFx (sideDomain P side) (sideA P side) (sideF P side) F₀ y t) := by
      filter_upwards [hnhds] with y hy
      exact sideDx2_outer_eq_spaceFx i4.toSimple side t hy
    have hdir : F₃ x t = Rev127ReviewPlanSecondOrder.sideDx P side
        (spaceFx (sideDomain P side) (sideA P side) (sideF P side) F₀) x t := by
      exact sideDx_eq_dir2 i4.toSimple (hspace.of_le (by norm_num)) hxI
    rw [hdir]
    exact hsp.congr_of_eventuallyEq hev
  have h34 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₃ y t) (F₄ x t) x := by
    intro x hx
    have hxI : x ∈ sideInterval P side t := interior_subset hx
    have h := finalSide_hasDerivAt_interior i4 hF₃ hx
    have hdir := sideDx_eq_dir2 i4.toSimple hF₃ hxI
    change HasDerivAt (fun y => F₃ y t)
      (direction (sideDomain P side) (Function.uncurry F₃) (1, 0) (x, t)) x
    rw [hdir]
    exact h
  have hC : ∀ x ∈ sideInterval P side t, |F₄ x t| ≤ B := by
    intro x hx
    have hxD : (x, t) ∈ sideDomain P side := by
      change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    have h := hb (x, t) hxD
    have hle : |F₄ x t| ≤ finalOuterJetSum P φm φp E side (x, t) := by
      unfold finalOuterJetSum
      dsimp only [F₄]
      nlinarith [abs_nonneg (finalV1X3 P φm φp E side x t),
        abs_nonneg (finalV2X2 P φm φp E side x t), abs_nonneg (finalMuX2 P φm φp E side x t),
        abs_nonneg (finalPhiT P φm φp side x t), abs_nonneg (finalPhiXT P φm φp side x t),
        abs_nonneg (finalPhiXXT P φm φp side x t), abs_nonneg (finalV1T P φm φp E side x t),
        abs_nonneg (finalV2T P φm φp E side x t), abs_nonneg (finalMuT P φm φp E side x t)]
    exact hle.trans h
  exact finalSide_taylor3_bound i4 h0c h1c h2c h3c h4c h01 h12 h23 h34 hC hq
theorem finalSide_taylor1_direct
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ F₃ : Field} {t s ξ C₂ C₃ d : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x)
    (hC₂ : |F₂ (P.x0 t) t| ≤ C₂)
    (hC₃ : ∀ x ∈ sideInterval P side t, |F₃ x t| ≤ C₃)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) (hd : |s * ξ| ≤ d) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t)| ≤
      (C₂ / 2 + C₃ * d / 6) * |s * ξ| ^ 2 := by
  let h := s * ξ
  have hp : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans hC₂
  have hC₃0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ _ hp)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hmain := finalSide_taylor2_direct i4 h0c h1c h2c h3c h01 h12 h23 hC₃ hq
  have hid : F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t) =
      (F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t)) + h ^ 2 / 2 * F₂ (P.x0 t) t := by ring
  rw [hid]
  have hquad : |h ^ 2 / 2 * F₂ (P.x0 t) t| ≤ (C₂ / 2) * |h| ^ 2 := by
    calc
      |h ^ 2 / 2 * F₂ (P.x0 t) t| = (|h| ^ 2 / 2) * |F₂ (P.x0 t) t| := by
        rw [abs_mul, abs_div, abs_pow]
        norm_num
      _ ≤ (|h| ^ 2 / 2) * C₂ := mul_le_mul_of_nonneg_left hC₂ (by positivity)
      _ = (C₂ / 2) * |h| ^ 2 := by ring
  have hpow : |h| ^ 3 ≤ d * |h| ^ 2 := by
    calc
      |h| ^ 3 = |h| ^ 2 * |h| := by ring
      _ ≤ |h| ^ 2 * d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = d * |h| ^ 2 := by ring
  calc
    _ ≤ |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + h * F₁ (P.x0 t) t +
        h ^ 2 / 2 * F₂ (P.x0 t) t)| + |h ^ 2 / 2 * F₂ (P.x0 t) t| := abs_add_le _ _
    _ ≤ C₃ * |h| ^ 3 / 6 + (C₂ / 2) * |h| ^ 2 := add_le_add hmain hquad
    _ ≤ C₃ * (d * |h| ^ 2) / 6 + (C₂ / 2) * |h| ^ 2 := by
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC₃0) (by norm_num)) le_rfl
    _ = (C₂ / 2 + C₃ * d / 6) * |h| ^ 2 := by ring
theorem finalRegular1_taylor2_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 < B ∧ ∀ t s ξ : ℝ,
      P.x0 t + s * ξ ∈ sideInterval P side t →
      |regular1 P φm φp E side (P.x0 t + s * ξ) t -
        (regular1 P φm φp E side (P.x0 t) t +
          (s * ξ) * Rev127ReviewPlanSecondOrder.sideDx P side
            (regular1 P φm φp E side) (P.x0 t) t +
          (s * ξ) ^ 2 / 2 * Rev128SecondOrderBarrier.sideDx2 P side
            (regular1 P φm φp E side) t (P.x0 t))| ≤ B * |s * ξ| ^ 3 / 6 := by
  obtain ⟨B, hB, hb⟩ := finalOuterJetSum_bounded i4 side
  refine ⟨B, hB, ?_⟩
  intro t s ξ hq
  let F₀ := regular1 P φm φp E side
  let F₁ : Field := fun x τ => Rev127ReviewPlanSecondOrder.sideDx P side F₀ x τ
  let F₂ : Field := fun x τ => Rev128SecondOrderBarrier.sideDx2 P side F₀ τ x
  let F₃ := finalV1X3 P φm φp E side
  let H₁ : Field := fun x τ => Function.uncurry (h2cUx P φm φp E side)
    (chartInv (outerEndpoint side) P.x0 (x, τ))
  have hH₁ : ContDiffOn ℝ 2 (Function.uncurry H₁) (sideDomain P side) :=
    chartComp_contDiffOn (n := 2) (by norm_num) i4.toSimple
      (finalRegularSlope_contDiffOn_two i4.toSimple side)
  have hF₁eq : EqOn (Function.uncurry F₁) (Function.uncurry H₁) (sideDomain P side) := by
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    change Rev127ReviewPlanSecondOrder.sideDx P side F₀ z.1 z.2 =
      rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0
        ((z.1 - outerEndpoint side) / (P.x0 z.2 - outerEndpoint side)) z.2
    exact sideDx_eq_chartSlope_regular1 (P := P) (side := side) (t := z.2) i4.toSimple hzI
  have hF₁ : ContDiffOn ℝ 2 (Function.uncurry F₁) (sideDomain P side) :=
    hH₁.congr hF₁eq
  let H₂ : Field := fun x τ => direction (sideDomain P side) (Function.uncurry H₁)
    (1, 0) (x, τ)
  have hF₂eq : EqOn (Function.uncurry F₂) (Function.uncurry H₂) (sideDomain P side) := by
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    calc
      Function.uncurry F₂ z = direction (sideDomain P side) (Function.uncurry F₁) (1, 0) z :=
        (sideDx_eq_dir2 i4.toSimple (hF₁.of_le (by norm_num)) hzI).symm
      _ = Function.uncurry H₂ z := by
        unfold H₂ direction
        exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
          (fderivWithin_congr hF₁eq (hF₁eq hz))
  have hF₂ : ContDiffOn ℝ 1 (Function.uncurry F₂) (sideDomain P side) := by
    have hH₂ : ContDiffOn ℝ 1 (Function.uncurry H₂) (sideDomain P side) :=
      direction_smooth (uniqueDiff_sideDomain i4.toSimple side) hH₁ (1, 0)
    exact hH₂.congr hF₂eq
  have h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t) :=
    (regular1_slice_contDiffOn_two i4.toSimple side t).continuousOn
  have h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t) :=
    (sideDx_contDiffOn_one_regular1 i4.toSimple (side := side) (t := t)).continuousOn
  have h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t) :=
    sideDx2_continuousOn_regular1 i4.toSimple
  have h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t) :=
    finalField_continuousOn_slice (finalOuterJets_continuous_periodic i4 side).1.2.2.1
  have h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (regular1_contDiffOn_one_closed i4.toSimple) hx
  have h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x := by
    intro x hx
    exact finalSide_hasDerivAt_interior i4 (hF₁.of_le (by norm_num)) hx
  have h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x := by
    intro x hx
    have hxI : x ∈ sideInterval P side t := interior_subset hx
    have hxD : (x, t) ∈ sideDomain P side := by
      change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hxI
    have h := finalSide_hasDerivAt_interior i4 hF₂ hx
    have hdir : F₃ x t = Rev127ReviewPlanSecondOrder.sideDx P side F₂ x t := by
      have hdir0 := sideDx_eq_dir2 i4.toSimple hF₂ hxI
      change direction (sideDomain P side) (Function.uncurry F₂) (1, 0) (x, t) =
        Rev127ReviewPlanSecondOrder.sideDx P side F₂ x t at hdir0
      rw [← hdir0]
      change direction (sideDomain P side) (Function.uncurry H₂) (1, 0) (x, t) = _
      unfold direction
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
        (fderivWithin_congr hF₂eq (hF₂eq hxD)).symm
    rw [hdir]
    exact h
  have hC : ∀ x ∈ sideInterval P side t, |F₃ x t| ≤ B := by
    intro x hx
    have hxD : (x, t) ∈ sideDomain P side := by
      change x ∈ {y : ℝ | (y, t) ∈ sideDomain P side}
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    have h := hb (x, t) hxD
    have hle : |F₃ x t| ≤ finalOuterJetSum P φm φp E side (x, t) := by
      unfold finalOuterJetSum
      dsimp only [F₃]
      nlinarith [abs_nonneg (finalPhiX4 P φm φp side x t),
        abs_nonneg (finalV2X2 P φm φp E side x t), abs_nonneg (finalMuX2 P φm φp E side x t),
        abs_nonneg (finalPhiT P φm φp side x t), abs_nonneg (finalPhiXT P φm φp side x t),
        abs_nonneg (finalPhiXXT P φm φp side x t), abs_nonneg (finalV1T P φm φp E side x t),
        abs_nonneg (finalV2T P φm φp E side x t), abs_nonneg (finalMuT P φm φp E side x t)]
    exact hle.trans h
  exact finalSide_taylor2_direct i4 h0c h1c h2c h3c h01 h12 h23 hC hq
end Rev128SecondOrderBarrier
