import SingularPerturbation.FirstOrder.R37FullUn2
import SingularPerturbation.FirstOrder.Rev56SingleTerm

set_option autoImplicit false
open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev57
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_slope_uniform (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ → |deriv (fun z => Qp z t) ξ| ≤ C := by
  obtain ⟨C, hC, h⟩ := DiplomPhysical.Pullback.ProtoR37.Q0_slope_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  exact ⟨C, hC, fun t ξ hξ => (h t ξ).2 hξ.le⟩
theorem Qm_slope_uniform (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t : ℝ, ∀ ξ : ℝ, ξ < 0 → |deriv (fun z => Qm z t) ξ| ≤ C := by
  obtain ⟨C, hC, h⟩ := DiplomPhysical.Pullback.ProtoR37.Q0_slope_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  exact ⟨C, hC, fun t ξ hξ => (h t ξ).1 hξ.le⟩
end DiplomPhysical.Pullback.Rev57
