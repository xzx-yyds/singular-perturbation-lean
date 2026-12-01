import SingularPerturbation.FirstOrder.Rev22UintFunTime

open Set Filter
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev23
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem moving_g_value {x0 : ℝ → ℝ} {ε ξ t : ℝ} (hε : ε ≠ 0) :
    (x0 t + ε * ξ - x0 t) / ε = ξ := by
  rw [add_sub_cancel_left]
  exact mul_div_cancel_left₀ ξ hε
theorem moving_g_deriv {x0 : ℝ → ℝ} {x ε t : ℝ} (_hε : ε ≠ 0)
    (hx : HasDerivAt x0 (deriv x0 t) t) :
    HasDerivAt (fun s => (x - x0 s) / ε) (-(deriv x0 t) / ε) t := by
  have h1 : HasDerivAt (fun s => x - x0 s) (-(deriv x0 t)) t := hx.const_sub x
  exact h1.div_const ε
end DiplomPhysical.Pullback.Rev23
