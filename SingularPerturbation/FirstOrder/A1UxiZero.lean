import SingularPerturbation.FirstOrder.A1Fterm2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.A1UxiZero
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Uxi_zero (t ξ : ℝ) :
    Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = deriv (fun z => Qm z t) ξ := by
  unfold Uxi
  have h : (fun ξ' => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t 0)
      = fun ξ' => φm (P.x0 t) t + Qm ξ' t := by
    funext ξ'
    rw [UintFun_zero]
    simp [ubarM, QlayM]
  rw [h, deriv_const_add]
theorem Uxixi_zero (t ξ : ℝ) :
    Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = deriv (fun z => deriv (fun z' => Qm z' t) z) ξ := by
  unfold Uxixi
  have h : (fun ξ' => deriv (fun ξ'' => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1
      P.x0 ξ'' t 0) ξ')
      = fun ξ' => deriv (fun z => Qm z t) ξ' := by
    funext ξ'
    have hinner : (fun ξ'' => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ'' t 0)
        = fun ξ'' => φm (P.x0 t) t + Qm ξ'' t := by
      funext ξ''
      rw [UintFun_zero]
      simp [ubarM, QlayM]
    rw [hinner, deriv_const_add]
  rw [h]
end DiplomPhysical.Pullback.A1UxiZero
