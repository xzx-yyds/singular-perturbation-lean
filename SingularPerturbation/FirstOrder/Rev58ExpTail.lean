import SingularPerturbation.FirstOrder.R6D
import SingularPerturbation.FirstOrder.Rev57SlopeTail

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
namespace DiplomPhysical.Pullback.Rev58
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_slope_exp_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ → |deriv (fun z => Qp z t) ξ| ≤ C * Real.exp (-k * ξ) := by
  obtain ⟨C, hC, k, hk, hb⟩ := DiplomPhysical.Pullback.ProtoR6D.Phi_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C, k, hC, hk, fun t ξ hξ => ?_⟩
  have h := (hb t ξ).2 hξ.le
  rwa [abs_of_pos hξ] at h
theorem Qm_slope_exp_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ t : ℝ, ∀ ξ : ℝ, ξ < 0 → |deriv (fun z => Qm z t) ξ| ≤ C * Real.exp (k * ξ) := by
  obtain ⟨C, hC, k, hk, hb⟩ := DiplomPhysical.Pullback.ProtoR6D.Phi_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C, k, hC, hk, fun t ξ hξ => ?_⟩
  have h := (hb t ξ).1 hξ.le
  rw [abs_of_neg hξ] at h
  rwa [show -k * -ξ = k * ξ by ring] at h
end DiplomPhysical.Pullback.Rev58
