import SingularPerturbation.FirstOrder.R4Proof
import SingularPerturbation.FirstOrder.R6D

open DiplomPhysical DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR4Proof DiplomPhysical.Pullback.ProtoR6D
namespace R4Review
theorem H_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ k > 0, ∀ t,
      (∀ ξ ≤ 0, |deriv (fun s => Hm P E φm Qm ξ s) t| ≤ C * Real.exp (-k * |ξ|)) ∧
      (∀ ξ, 0 ≤ ξ → |deriv (fun s => Hp P E φp Qp ξ s) t| ≤ C * Real.exp (-k * |ξ|)) :=
  H_deriv_exp_of_r4 i q (r4_proved P φm φp Qm Qp p₀ E)
end R4Review
