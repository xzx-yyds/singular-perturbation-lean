import SingularPerturbation.FirstOrder.R56MovingRight

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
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
namespace DiplomPhysical.Pullback.ProtoR57
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Q0_fixed_time_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ : ℝ} (hξ : ξ ≤ 0) (t : ℝ) :
    HasDerivAt (fun s => Qm ξ s) (deriv (fun s => Qm ξ s) t) t := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hc : ContDiff ℝ 1 (Qm ξ) := endpoint_time_c1 (seg.1 ξ hξ)
  exact (hc.differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0) t).hasDerivAt
set_option maxHeartbeats 16000000 in
theorem Q0_fixed_time_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℝ) :
    HasDerivAt (fun s => Qp ξ s) (deriv (fun s => Qp ξ s) t) t := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hc : ContDiff ℝ 1 (Qp ξ) := endpoint_time_c1 (seg.2 ξ hξ)
  exact (hc.differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0) t).hasDerivAt
end DiplomPhysical.Pullback.ProtoR57
