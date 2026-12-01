import SingularPerturbation.FirstOrder.Rev26ChiVelocity

open Set Filter
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev27
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem clm_pair_same_time (D : (ℝ × ℝ) →L[ℝ] ℝ) (a a' : ℝ) :
    D (a, 1) - D (a', 1) = (a - a') * D (1, 0) := by
  have h : (a, 1) - (a', 1) = ((a - a', (0 : ℝ))) := by
    ext <;> simp
  have h2 : D (a, 1) - D (a', 1) = D ((a - a', (0 : ℝ))) := by
    rw [← map_sub, h]
  rw [h2]
  have h3 : ((a - a', (0 : ℝ))) = (a - a') • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [h3, map_smul]
  ring
theorem strip_pair_velocities (_i : Inputs P φm φp p₀ E) {ε ξ t : ℝ}
    (_hb : P.x0 t - 1 ≠ 0) :
    (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip
        (1 + ε * ξ / (P.x0 t - 1), t))
        (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
      - (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip
          (1 + ε * ξ / (P.x0 t - 1), t))
        (-(P.x0 t - 1 + ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
      = deriv P.x0 t / (P.x0 t - 1)
        * (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
            DiplomPhysical.Pullback.JointVariation.strip
            (1 + ε * ξ / (P.x0 t - 1), t))
          (1, 0) := by
  rw [clm_pair_same_time]
  have hsub : (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2)
      - (-(P.x0 t - 1 + ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2)
      = deriv P.x0 t / (P.x0 t - 1) := by
    field_simp
    ring
  rw [hsub]
end DiplomPhysical.Pullback.Rev27
