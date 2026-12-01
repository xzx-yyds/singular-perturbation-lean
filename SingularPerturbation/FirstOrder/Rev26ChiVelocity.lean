import SingularPerturbation.FirstOrder.Rev25DirectionPair

open Set Filter
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev26
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem chi_moving (_i : Inputs P φm φp p₀ E) {ε ξ t : ℝ}
    (hx : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    HasDerivAt (fun τ => 1 + ε * ξ / (P.x0 τ - 1))
      (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2) t := by
  have hden : HasDerivAt (fun τ => P.x0 τ - 1) (deriv P.x0 t) t := hx.sub_const 1
  have hinv : HasDerivAt (fun τ => (P.x0 τ - 1)⁻¹)
      (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2) t := hden.inv hb
  have h2 : HasDerivAt (fun τ => ε * ξ * (P.x0 τ - 1)⁻¹)
      (ε * ξ * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2)) t :=
    hinv.const_mul (ε * ξ)
  have h3 := h2.const_add 1
  have h4 : HasDerivAt (fun τ => 1 + ε * ξ / (P.x0 τ - 1))
      (ε * ξ * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2)) t :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp only [div_eq_mul_inv])
  exact h4.congr_deriv (by ring)
theorem chi_fixed (_i : Inputs P φm φp p₀ E) {ε ξ t : ℝ}
    (hx : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    HasDerivAt (fun τ => (P.x0 t + ε * ξ - 1) / (P.x0 τ - 1))
      (-(P.x0 t + ε * ξ - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2) t := by
  have hden : HasDerivAt (fun τ => P.x0 τ - 1) (deriv P.x0 t) t := hx.sub_const 1
  have hinv : HasDerivAt (fun τ => (P.x0 τ - 1)⁻¹)
      (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2) t := hden.inv hb
  have h2 : HasDerivAt (fun τ => (P.x0 t + ε * ξ - 1) * (P.x0 τ - 1)⁻¹)
      ((P.x0 t + ε * ξ - 1) * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2)) t :=
    hinv.const_mul (P.x0 t + ε * ξ - 1)
  have h3 : HasDerivAt (fun τ => (P.x0 t + ε * ξ - 1) / (P.x0 τ - 1))
      ((P.x0 t + ε * ξ - 1) * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2)) t :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp only [div_eq_mul_inv])
  exact h3.congr_deriv (by ring)
theorem chi_velocity_gap {d b εξ : ℝ} (hb : b ≠ 0) :
    (-(εξ) * d / b ^ 2) - (-(b + εξ) * d / b ^ 2) = d / b := by
  field_simp
  ring
end DiplomPhysical.Pullback.Rev26
