import SingularPerturbation.FirstOrder.A1RightSlope
import SingularPerturbation.FirstOrder.Rev69T2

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
namespace DiplomPhysical.Pullback.Rev71
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem H_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      -(DiplomPhysical.Pullback.ProtoR39.FR P φp p.1 p.2)
        / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2)
      DiplomPhysical.Pullback.JointVariation.strip :=
  DiplomPhysical.Pullback.A1RightSlope.chartRatioR_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
theorem H_periodic (i : Inputs P φm φp p₀ E) {z : ℝ}
    (hz : z ∈ ParameterDerivativeContract.spatialInterval) :
    Function.Periodic (fun t => -(DiplomPhysical.Pullback.ProtoR39.FR P φp z t)
        / DiplomPhysical.Pullback.ProtoR39.AR P φp z t) P.T := by
  have hFR := DiplomPhysical.Pullback.ProtoR39.FR_periodic (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i z hz
  have hAR := DiplomPhysical.Pullback.ProtoR39.AR_periodic (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i z hz
  intro t
  have h1 := hFR t
  have h2 := hAR t
  simp only [h1, h2]
end DiplomPhysical.Pullback.Rev71
