import SingularPerturbation.FirstOrder.R61Hut
import SingularPerturbation.FirstOrder.Rev23MovingChain

open Set Filter
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev24
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hasDerivAt_deriv_of_exists {f : ℝ → ℝ} {t : ℝ} (h : ∃ D, HasDerivAt f D t) :
    HasDerivAt f (deriv f t) t :=
  h.elim fun _D hD => hD.differentiableAt.hasDerivAt
theorem phi_fixed_x_time_left_val (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun s => φm x s) (deriv (fun s => φm x s) t) t :=
  hasDerivAt_deriv_of_exists (DiplomPhysical.Pullback.ProtoR59.phi_fixed_x_time_left
    (P := P) (φm := φm) (φp := φp) (E := E) i hx)
theorem phi_fixed_x_time_right_val (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun s => φp x s) (deriv (fun s => φp x s) t) t :=
  hasDerivAt_deriv_of_exists (DiplomPhysical.Pullback.ProtoR59.phi_fixed_x_time_right
    (P := P) (φm := φm) (φp := φp) (E := E) i hx)
theorem regP_fixed_x_time_val (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun s => regP P φp E x s) (deriv (fun s => regP P φp E x s) t) t :=
  hasDerivAt_deriv_of_exists (DiplomPhysical.Pullback.ProtoR60.regP_fixed_x_time
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hx)
end DiplomPhysical.Pullback.Rev24
