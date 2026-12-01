import SingularPerturbation.FirstOrder.R58Q0Moving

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
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.TimeBridge
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR26
namespace DiplomPhysical.Pullback.ProtoR59
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem phi_fixed_x_time_left (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) :
    ∃ Dφ : ℝ, HasDerivAt (fun s => φm x s) Dφ t := by
  have h11 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h := left_fixed_x_time (P := P) (φm := φm) (φp := φp) i.h (i.hx.of_le h11)
    (i.sAm.of_le h11) (i.sfm.of_le h11) (i.hum.of_le h11) x t hx
  exact ⟨_, h⟩
set_option maxHeartbeats 16000000 in
theorem phi_fixed_x_time_right (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    ∃ Dφ : ℝ, HasDerivAt (fun s => φp x s) Dφ t := by
  have h11 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h := right_fixed_x_time (P := P) (φm := φm) (φp := φp) i.h (i.hx.of_le h11)
    (i.sAp.of_le h11) (i.sfp.of_le h11) (i.hup.of_le h11) x t hx
  exact ⟨_, h⟩
end DiplomPhysical.Pullback.ProtoR59
