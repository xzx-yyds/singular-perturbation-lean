import SingularPerturbation.FirstOrder.Rev61SlotIdentity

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
namespace DiplomPhysical.Pullback.Rev66
theorem chart_sub_one {X x₀ : ℝ} (h : x₀ - 1 ≠ 0) :
    (X - 1) / (x₀ - 1) - 1 = (X - x₀) / (x₀ - 1) := by
  field_simp
  ring
theorem chart_sub_one_abs {X x₀ : ℝ} (hlt : x₀ < 1) :
    |(X - 1) / (x₀ - 1) - 1| = |X - x₀| / (1 - x₀) := by
  have hne : x₀ - 1 ≠ 0 := by linarith
  rw [chart_sub_one hne]
  have hpos : 0 < 1 - x₀ := by linarith
  rw [show x₀ - 1 = -(1 - x₀) by ring, abs_div, abs_neg]
  rw [abs_of_pos hpos]
end DiplomPhysical.Pullback.Rev66
