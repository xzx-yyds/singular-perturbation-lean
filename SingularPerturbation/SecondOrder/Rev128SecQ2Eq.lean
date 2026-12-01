import SingularPerturbation.SecondOrder.Rev128SecQ2Resp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {J : Set ℝ} {Φ a ax H A U W Y : ℝ → ℝ}
theorem q2Green_deriv (hJ : UniqueDiffOn ℝ J)
    (hY : ∀ z, Y z = Φ z * W z)
    (hΦU : ∀ z, Φ z * U z = A z)
    (hP : ∀ z ∈ J, HasDerivWithinAt Φ (a z * Φ z) J z)
    (hW : ∀ z ∈ J, HasDerivWithinAt W (U z) J z) :
    ∀ ξ ∈ J, HasDerivWithinAt Y (a ξ * Y ξ + A ξ) J ξ := by
  intro ξ hξ
  have h := (hP ξ hξ).mul (hW ξ hξ)
  have hfun : (Φ * W) = Y := funext (fun z => (hY z).symm)
  have hval : a ξ * Φ ξ * W ξ + Φ ξ * U ξ = a ξ * Y ξ + A ξ := by
    rw [hY ξ, hΦU ξ]; ring
  rw [hfun, hval] at h
  exact h
theorem q2Green_deriv_two (hJ : UniqueDiffOn ℝ J)
    (hY1 : ∀ z ∈ J, HasDerivWithinAt Y (a z * Y z + A z) J z)
    (hax : ∀ z ∈ J, HasDerivWithinAt a (ax z) J z)
    (hA : ∀ z ∈ J, HasDerivWithinAt A (H z) J z) :
    ∀ ξ ∈ J,
      HasDerivWithinAt (fun z => derivWithin Y J z) (ax ξ * Y ξ + a ξ * (a ξ * Y ξ + A ξ) + H ξ) J ξ := by
  intro ξ hξ
  have hG : HasDerivWithinAt (fun z => a z * Y z + A z)
      (ax ξ * Y ξ + a ξ * (a ξ * Y ξ + A ξ) + H ξ) J ξ := by
    have h1 := (hax ξ hξ).mul (hY1 ξ hξ)
    have h2 := hA ξ hξ
    have hsum := h1.add h2
    have hval : ax ξ * Y ξ + a ξ * (a ξ * Y ξ + A ξ) + H ξ
        = (ax ξ * Y ξ + a ξ * (a ξ * Y ξ + A ξ)) + H ξ := by ring
    rw [hval]
    exact hsum
  refine hG.congr ?_ ?_
  · intro z hz
    exact (hY1 z hz).derivWithin (hJ z hz)
  · exact (hY1 ξ hξ).derivWithin (hJ ξ hξ)
theorem q2Green_layerOp (hJ : UniqueDiffOn ℝ J)
    (hY1 : ∀ z ∈ J, HasDerivWithinAt Y (a z * Y z + A z) J z)
    (hax : ∀ z ∈ J, HasDerivWithinAt a (ax z) J z)
    (hA : ∀ z ∈ J, HasDerivWithinAt A (H z) J z)
    {ξ : ℝ} (hξ : ξ ∈ J) :
    derivWithin (fun z => derivWithin Y J z) J ξ - a ξ * derivWithin Y J ξ - ax ξ * Y ξ = H ξ := by
  have h2 := q2Green_deriv_two (J := J) hJ hY1 hax hA ξ hξ
  have h2' := h2.derivWithin (hJ ξ hξ)
  have h1' := (hY1 ξ hξ).derivWithin (hJ ξ hξ)
  rw [h2', h1']
  ring
end Rev128SecondOrderBarrier
