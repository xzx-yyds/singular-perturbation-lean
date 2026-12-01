import SingularPerturbation.Peano
import SingularPerturbation.SecondOrder.Rev128SecQ2Source

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem q2_source_limit_of_split (D : Pieces) (side : Side) (Src : Family) (ξ t p : ℝ)
    {r : ℝ → ℝ}
    (hsplit : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p = 0 + 0 * s + (-Src ξ t p) * s ^ 2 + r s)
    (hr : Tendsto (fun s => r s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    q2Source P φm φp p₀ E D side ξ t p = Src ξ t p ∧
      Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p)) := by
  obtain ⟨hcoeff, htend⟩ := frozen_limit_of_split hsplit rfl rfl hr
  have hsrc : q2Source P φm φp p₀ E D side ξ t p = Src ξ t p := by
    simp only [q2Source, hcoeff]
    ring
  refine ⟨hsrc, ?_⟩
  rw [hsrc]
  have hc : -Src ξ t p = -(Src ξ t p) := rfl
  rw [hc]
  exact htend
end Rev128SecondOrderBarrier
