import SingularPerturbation.SecondOrder.Rev128SecQ2TimeLim

set_option autoImplicit false
open Set Filter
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
theorem deriv_eq_directionT {F : ℝ → ℝ → ℝ} {side : Side} {x t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hx : (x, t) ∈ sideOpen P side) :
    deriv (fun σ => F x σ) t = directionT (P := P) side F (x, t) := by
  have hopen := (isOpen_sideOpen (P := P) i.toInputs.hx.continuous side).mem_nhds hx
  have hsub : sideOpen P side ⊆ sideDomain P side := fun p hp => sideOpen_subset_sideDomain P side hp
  have hnhds : sideDomain P side ∈ 𝓝 (x, t) := Filter.mem_of_superset hopen hsub
  have hFdAt : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
    ((hF.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨-, h2⟩ := hasFDerivAt_coord hFdAt
  have hwithin : fderivWithin ℝ (Function.uncurry F) (sideDomain P side) (x, t)
      = fderiv ℝ (Function.uncurry F) (x, t) := fderivWithin_of_mem_nhds hnhds
  simp only [directionT, direction]
  rw [hwithin]
  simpa only [Function.uncurry_apply_pair] using h2.symm
theorem sideDx_continuousOn {F : ℝ → ℝ → ℝ} {side : Side} {t : ℝ} {n : ℕ}
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1)
    (hF : ContDiffOn ℝ n (Function.uncurry F) (sideDomain P side)) (hn : 1 ≤ n) :
    ContinuousOn (sideDx P side F t) (sideInterval P side t) :=
  (sideDx_contDiffOn (P := P) (side := side) (t := t) (F := F) hgeo hF (n := n) (m := 0)
    (by omega)).continuousOn
end Rev128SecondOrderBarrier
