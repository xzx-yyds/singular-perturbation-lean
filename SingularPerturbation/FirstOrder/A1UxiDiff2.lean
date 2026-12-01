import SingularPerturbation.FirstOrder.A1Spatial
import SingularPerturbation.FirstOrder.A1UxiZero
import SingularPerturbation.FirstOrder.R37FullUn2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.A1UxiPhys
open DiplomPhysical.Pullback.A1UxiZero
namespace DiplomPhysical.Pullback.A1UxiDiff2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Uxi_diff_quot_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    (Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s
      = -P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        + s * ((RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (P.x0 t + s * ξ, t)
            - RegularData.weightW P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (P.x0 t + s * ξ, t) * regM P φm E (P.x0 t + s * ξ) t)
            / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t))
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t := by

  have h1 := Uxi_eq_smul_deriv_Un2 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hs hξ hx
  rw [h1]

  have hR := (Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := s) hs (x := P.x0 t + s * ξ) (t := t) hx).deriv
  rw [hR]

  rw [Uxi_zero (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξ]

  have hξeq : (P.x0 t + s * ξ - P.x0 t) / s = ξ := by
    rw [show P.x0 t + s * ξ - P.x0 t = s * ξ from by ring]
    field_simp
  rw [hξeq]

  set F : ℝ := P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
    / P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 with hF
  set R : ℝ := (RegularData.source P.Am P.fm
        (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (P.x0 t + s * ξ, t)
      - RegularData.weightW P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (P.x0 t + s * ξ, t) * regM P φm E (P.x0 t + s * ξ) t)
      / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t) with hRdef
  set L : ℝ := leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t with hL

  field_simp
  ring
end DiplomPhysical.Pullback.A1UxiDiff2
