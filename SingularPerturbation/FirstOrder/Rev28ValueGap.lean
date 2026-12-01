import SingularPerturbation.FirstOrder.A1RightTime
import SingularPerturbation.FirstOrder.Rev27StripPair

open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev28
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem phi_fixed_value_right (i : Inputs P φm φp p₀ E) {ξ ε t : ℝ}
    (hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun τ => φp (P.x0 t + ε * ξ) τ)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
        (0, 1)) t := by
  have hC := DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hN : rightClosed P.x0 ∈ 𝓝 (P.x0 t + ε * ξ, t) :=
    DiplomPhysical.Pullback.SideJets.right_nhds i.hx.continuous ⟨hi.1, hi.2⟩
  have hD : HasFDerivAt (Function.uncurry φp)
      (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
      (P.x0 t + ε * ξ, t) :=
    ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  exact hD.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const (x := t) (c := P.x0 t + ε * ξ)).prodMk (hasDerivAt_id t)) rfl
theorem outer_value_gap (i : Inputs P φm φp p₀ E) {ξ ε t : ℝ}
    (hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    deriv (fun τ => φp (P.x0 τ + ε * ξ) τ) t
        - deriv (fun τ => φp (P.x0 t + ε * ξ) τ) t
      = deriv P.x0 t
        * (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
            (1, 0) := by

  have hA := DiplomPhysical.Pullback.A1RightTime.outer_path_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hi

  have hB := phi_fixed_value_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    (ξ := ξ) (ε := ε) (t := t) hi
  have hA' : deriv (fun τ => φp (P.x0 τ + ε * ξ) τ) t
      = (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
          (deriv P.x0 t, 1) := hA.deriv
  have hB' : deriv (fun τ => φp (P.x0 t + ε * ξ) τ) t
      = (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
          (0, 1) := hB.deriv
  rw [hA', hB']
  have hpair := DiplomPhysical.Pullback.Rev25.clm_pair (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0)
    (P.x0 t + ε * ξ, t)) (deriv P.x0 t)
  linarith [hpair]
end DiplomPhysical.Pullback.Rev28
