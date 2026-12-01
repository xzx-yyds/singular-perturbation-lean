import SingularPerturbation.FirstOrder.Rev15TailInstance
import SingularPerturbation.FirstOrder.Rev55G2Scale

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev56
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_value_exp_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, ∀ ξ : ℝ, 0 ≤ ξ → |Qp ξ t| ≤ C * Real.exp (-κ * ξ) :=
  (DiplomPhysical.Pullback.Rev15.uniformExpTail_of_fixed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).right
theorem Qm_value_exp_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, ∀ ξ : ℝ, ξ ≤ 0 → |Qm ξ t| ≤ C * Real.exp (κ * ξ) :=
  (DiplomPhysical.Pullback.Rev15.uniformExpTail_of_fixed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).left
end DiplomPhysical.Pullback.Rev56
