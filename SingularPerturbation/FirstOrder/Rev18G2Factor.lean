import SingularPerturbation.FirstOrder.Rev17FactorSign

open Diplom DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev18
theorem G2_eq_eps_residual (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t ε : ℝ) {Uxx Ux Ut : ℝ}
    (hxi : Diplom.Uxi ubar Q n x0 ξ t ε = ε * Ux)
    (hxixi : Diplom.Uxixi ubar Q n x0 ξ t ε = ε ^ 2 * Uxx)
    (ht2 : Diplom.Ut2 ubar Q n x0 ξ t ε = Ut + deriv x0 t * Ux) :
    Diplom.G2 A f ubar Q n x0 ξ t ε
      = ε * (ε * (Uxx - Ut)
          - A (Diplom.UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε * Ux
          - f (Diplom.UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) := by
  rw [DiplomPhysical.Pullback.Rev17.G2_unfold, hxi, hxixi, ht2]
  ring
theorem G2_eq_eps_ResidualSide (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t ε : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    {Uxx Ux Ut : ℝ}
    (hxi : Diplom.Uxi ubar Q n x0 ξ t ε = ε * Ux)
    (hxixi : Diplom.Uxixi ubar Q n x0 ξ t ε = ε ^ 2 * Uxx)
    (ht2 : Diplom.Ut2 ubar Q n x0 ξ t ε = Ut + deriv x0 t * Ux)
    (hUx : Diplom.Ux U ε (x0 t + ε * ξ) t = Ux)
    (hUxx : Diplom.Uxx U ε (x0 t + ε * ξ) t = Uxx)
    (hUt : Diplom.Ut U ε (x0 t + ε * ξ) t = Ut)
    (hUval : U (x0 t + ε * ξ) t ε = Diplom.UintFun ubar Q n x0 ξ t ε) :
    Diplom.G2 A f ubar Q n x0 ξ t ε = ε * Diplom.ResidualSide A f U ε (x0 t + ε * ξ) t := by
  rw [G2_eq_eps_residual A f ubar Q n x0 ξ t ε hxi hxixi ht2,
    DiplomPhysical.Pullback.Rev17.ResidualSide_unfold, hUx, hUxx, hUt, hUval]
end DiplomPhysical.Pullback.Rev18
