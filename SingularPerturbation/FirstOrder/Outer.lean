import SingularPerturbation.FirstOrder.R60RegTime

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.LayerSourceJet DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.JointCThree DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outer_path (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hi : P.x0 t + s*ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun τ => φm (P.x0 τ + s*ξ) τ)
      (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + s*ξ,t)
        (deriv P.x0 t,1)) t := by
  have hC := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hN : leftClosed P.x0 ∈ 𝓝 (P.x0 t + s*ξ,t) := left_nhds i.hx.continuous hi
  have H := ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  exact H.comp_hasDerivAt_of_eq t ((hX.add_const (s*ξ)).prodMk (hasDerivAt_id t)) rfl
end DiplomPhysical.Pullback.Ut2Probe
