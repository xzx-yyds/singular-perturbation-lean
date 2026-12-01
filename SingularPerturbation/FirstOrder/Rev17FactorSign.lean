import SingularPerturbation.FirstOrder.Rev16ConvInventory

open Diplom DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev17
variable {P : EquationData}
theorem ResidualSide_unfold (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) :
    Diplom.ResidualSide A f U ε x t
      = ε * (Diplom.Uxx U ε x t - Diplom.Ut U ε x t)
        - A (U x t ε) x t ε * Diplom.Ux U ε x t - f (U x t ε) x t ε := rfl
theorem G2_unfold (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t ε : ℝ) :
    Diplom.G2 A f ubar Q n x0 ξ t ε
      = Diplom.Uxixi ubar Q n x0 ξ t ε
        - A (Diplom.UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε
            * Diplom.Uxi ubar Q n x0 ξ t ε
        + ε * deriv x0 t * Diplom.Uxi ubar Q n x0 ξ t ε
        - ε ^ 2 * Diplom.Ut2 ubar Q n x0 ξ t ε
        - ε * f (Diplom.UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε := rfl
theorem eps_ResidualSide_shape (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) :
    ε * Diplom.ResidualSide A f U ε x t
      = ε ^ 2 * (Diplom.Uxx U ε x t - Diplom.Ut U ε x t)
        - ε * (A (U x t ε) x t ε * Diplom.Ux U ε x t)
        - ε * f (U x t ε) x t ε := by
  rw [ResidualSide_unfold]; ring
end DiplomPhysical.Pullback.Rev17
