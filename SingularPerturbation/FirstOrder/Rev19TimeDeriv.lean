import SingularPerturbation.FirstOrder.A1RightTime
import SingularPerturbation.FirstOrder.Rev18G2Factor

open Set
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.Rev19
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem zero_slot_time_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ : ℝ} (hξ : 0 < ξ) {ε t : ℝ} (hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun τ => φp (P.x0 τ + ε * ξ) τ + Qp ξ τ)
      (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)
          (deriv P.x0 t, 1) + deriv (fun s => Qp ξ s) t) t := by
  have hout := DiplomPhysical.Pullback.A1RightTime.outer_path_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hi
  have hQ : HasDerivAt (fun s => Qp ξ s) (deriv (fun s => Qp ξ s) t) t :=
    DiplomPhysical.Pullback.ProtoR57.Q0_fixed_time_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hξ.le t
  exact hout.add hQ
end DiplomPhysical.Pullback.Rev19
