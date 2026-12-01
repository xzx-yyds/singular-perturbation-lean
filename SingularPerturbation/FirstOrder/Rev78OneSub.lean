import SingularPerturbation.FirstOrder.Rev15Sync2
import SingularPerturbation.FirstOrder.Rev77DirBound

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
namespace DiplomPhysical.Pullback.Rev78
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem one_sub_x0_lower (i : Inputs P φm φp p₀ E) :
    ∃ c > 0, ∀ t : ℝ, c ≤ 1 - P.x0 t := by

  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) P.T).Nonempty from ⟨0, le_rfl, i.h.geometry.period_pos.le⟩)
    i.h.geometry.interface_continuous.continuousOn
  have ht0lt : P.x0 t₀ < 1 := (i.h.geometry.interface_inside t₀).2
  refine ⟨1 - P.x0 t₀, by linarith, fun t => ?_⟩
  obtain ⟨k, hk, hx0⟩ := DiplomPhysical.Pullback.Rev15.choose_k_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i t
  have hle : P.x0 (t - k • P.T) ≤ P.x0 t₀ := hmax hk
  rw [hx0] at hle
  linarith
end DiplomPhysical.Pullback.Rev78
