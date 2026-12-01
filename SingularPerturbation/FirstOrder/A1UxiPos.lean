import SingularPerturbation.FirstOrder.A1UxiZero

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.LayerSourceJet
namespace DiplomPhysical.Pullback.A1UxiPos
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regM_hasDerivAt_of_side (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun y => regM P φm E y t) (deriv (fun y => regM P φm E y t) x) x := by
  have hsolves : Solves P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
      (leftClosed P.x0) (Function.uncurry φm) (-1) P.T P.x0 (regM P φm E) :=
    left_correction i.h i.hE (i.hx.of_le (by norm_num)) (i.hum.of_le (by norm_num))
      i.hAm i.hfm i.pAm i.pfm
  have hr : (x - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0 : ℝ) 1 := by
    have hden : 0 < P.x0 t - (-1) := by linarith [hx.2, (i.h.geometry.interface_inside t).1]
    constructor
    · exact div_pos (by linarith [hx.1]) hden
    · rw [div_lt_one hden]; linarith [hx.2]
  exact (hsolves.2.2.2 x t hr).differentiableAt.hasDerivAt
end DiplomPhysical.Pullback.A1UxiPos
