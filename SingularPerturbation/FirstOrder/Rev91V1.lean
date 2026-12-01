import SingularPerturbation.FirstOrder.A1RightSlope
import SingularPerturbation.FirstOrder.R39FinalBound
import SingularPerturbation.FirstOrder.Rev89DeltaZ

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
namespace DiplomPhysical.Pullback.Rev91
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem coord_one (P : EquationData) (t : ℝ) :
    DiplomPhysical.Pullback.coordinate 1 P.x0 1 t = P.x0 t := by
  simp only [DiplomPhysical.Pullback.coordinate]
  ring
theorem slope_eq_FR_AR (P : EquationData) (φp : ℝ → ℝ → ℝ) (t : ℝ) :
    -(DiplomPhysical.Pullback.ProtoR39.FR P φp 1 t)
        / (DiplomPhysical.Pullback.ProtoR39.AR P φp 1 t)
      = DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t := by
  simp only [DiplomPhysical.Pullback.ProtoR39.FR, DiplomPhysical.Pullback.ProtoR39.AR,
    DiplomPhysical.Pullback.LayerSourceJet.slope, coord_one,
    DiplomPhysical.Pullback.RegularData.full]
end DiplomPhysical.Pullback.Rev91
