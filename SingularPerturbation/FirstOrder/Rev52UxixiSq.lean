import SingularPerturbation.FirstOrder.Rev51UxixiConv
import SingularPerturbation.MathlibBridge

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev52
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Uxixi_eq_eps_sq_Uxx_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = ε ^ 2 * deriv (fun x => deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x)
          (P.x0 t + ε * ξ) := by
  rw [DiplomPhysical.Pullback.Rev51.Uxixi_eq_deriv_affine (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hx]

  set F : ℝ → ℝ := fun x => deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
    (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x with hF

  rw [deriv_const_mul_field]

  rw [show deriv (fun z => F (P.x0 t + ε * z)) ξ
      = ε • deriv (fun u => F (P.x0 t + u)) (ε * ξ) from
    deriv_comp_mul_left (c := ε) (f := fun u => F (P.x0 t + u)) (x := ξ)]

  rw [show deriv (fun u => F (P.x0 t + u)) (ε * ξ)
      = deriv F (P.x0 t + ε * ξ) from
    deriv_comp_const_add (f := F) (a := P.x0 t) (x := ε * ξ)]

  simp only [smul_eq_mul]
  ring
end DiplomPhysical.Pullback.Rev52
