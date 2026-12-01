import SingularPerturbation.FirstOrder.Rev71HDir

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
namespace DiplomPhysical.Pullback.Rev73
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def H (P : EquationData) (φp : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -(DiplomPhysical.Pullback.ProtoR39.FR P φp p.1 p.2)
    / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2
theorem uniqueDiffOn_strip :
    UniqueDiffOn ℝ DiplomPhysical.Pullback.JointVariation.strip :=
  uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set ℝ))
theorem D_continuousOn (i : Inputs P φm φp p₀ E) :
    ContinuousOn (DiplomPhysical.Pullback.SideJets.direction
      DiplomPhysical.Pullback.JointVariation.strip (H P φp) ((1 : ℝ), (0 : ℝ)))
      DiplomPhysical.Pullback.JointVariation.strip :=
  (DiplomPhysical.Pullback.SideJets.direction_smooth
    (D := DiplomPhysical.Pullback.JointVariation.strip) (f := H P φp) (n := 0)
    uniqueDiffOn_strip
    (DiplomPhysical.Pullback.Rev71.H_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i) ((1 : ℝ), (0 : ℝ))).continuousOn
end DiplomPhysical.Pullback.Rev73
