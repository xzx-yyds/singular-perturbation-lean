import SingularPerturbation.FirstOrder.A1RightTime
import SingularPerturbation.FirstOrder.Rev24R61Values

open Set Filter
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev25
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem clm_pair (D : (ℝ × ℝ) →L[ℝ] ℝ) (d : ℝ) :
    D (d, 1) - D (0, 1) = d * D (1, 0) := by
  have h : (d, 1) = d • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul]
  ring
theorem outer_dir_pair_right (_i : Inputs P φm φp p₀ E) {ξ ε t : ℝ}
    (_hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
        (deriv P.x0 t, 1)
      - (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
        (0, 1)
      = deriv P.x0 t
        * (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t))
            (1, 0) :=
  clm_pair _ _
theorem strip_dir_pair_right (_i : Inputs P φm φp p₀ E) {ξ ε t : ℝ}
    (_hd : P.x0 t - 1 < 0) :
    (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip
        (1 + ε * ξ / (P.x0 t - 1), t))
        (deriv P.x0 t, 1)
      - (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip
          (1 + ε * ξ / (P.x0 t - 1), t))
        (0, 1)
      = deriv P.x0 t
        * (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
            DiplomPhysical.Pullback.JointVariation.strip
            (1 + ε * ξ / (P.x0 t - 1), t))
          (1, 0) :=
  clm_pair _ _
end DiplomPhysical.Pullback.Rev25
