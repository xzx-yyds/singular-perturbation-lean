import SingularPerturbation.FirstOrder.Rev104UxiExpand

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.ProbeRev106
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def B (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (t y : ℝ) : ℝ :=
  (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
      (rightClosed P.x0) (Function.uncurry φp) (y, t)
    - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
        (rightClosed P.x0) (Function.uncurry φp) (y, t) * regP P φp E y t)
  / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)
theorem regP_deriv_eq_B (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    deriv (fun y => regP P φp E y t) X = B P φp E t X :=
  (DiplomPhysical.Pullback.ProtoR37.Un2_x_part_reg_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hX).deriv
theorem regP_deriv_eq_B_eventually (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    (fun y => deriv (fun z => regP P φp E z t) y) =ᶠ[𝓝 X] (fun y => B P φp E t y) := by
  filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
  exact regP_deriv_eq_B (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
theorem B_hasDerivAt (i : Inputs P φm φp p₀ E) {X t : ℝ} (hX : X ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => B P φp E t y) (deriv (fun y => B P φp E t y) X) X := by
  have h := DiplomPhysical.Pullback.A1RightUxixi.physRegRatioRight_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i t hX
  have hfun : (fun y => B P φp E t y)
      = (fun y => (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
            (rightClosed P.x0) (Function.uncurry φp) (y, t)
          - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
              (rightClosed P.x0) (Function.uncurry φp) (y, t) * regP P φp E y t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)) := by
    funext y; rfl
  rw [hfun]
  exact h.congr_deriv h.deriv.symm
end DiplomPhysical.Pullback.ProbeRev106
