import SingularPerturbation.FirstOrder.A1RightSlope
import SingularPerturbation.FirstOrder.Rev78OneSub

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
namespace DiplomPhysical.Pullback.Rev80
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def hphys (P : EquationData) (φp : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  -P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0
theorem h_deriv_bound (i : Inputs P φm φp p₀ E) :
    ∃ K ≥ 0, ∀ t : ℝ, ∀ y : ℝ, y ∈ Ioo (P.x0 t) 1 →
      |deriv (fun y => hphys P φp y t) y| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := DiplomPhysical.Pullback.Rev77.D_uniform_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨c, hc0, hc⟩ := DiplomPhysical.Pullback.Rev78.one_sub_x0_lower (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨C / c, by positivity, fun t y hy => ?_⟩

  have hz : (y - 1) / (P.x0 t - 1) ∈ ParameterDerivativeContract.spatialInterval :=
    (DiplomPhysical.Pullback.ProtoR39.chartR_mem (P := P) (E := E) i hy).1
  have hD : |DiplomPhysical.Pullback.SideJets.direction DiplomPhysical.Pullback.JointVariation.strip
      (fun p => -DiplomPhysical.Pullback.ProtoR39.FR P φp p.1 p.2
        / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2)
      ((1 : ℝ), (0 : ℝ)) ((y - 1) / (P.x0 t - 1), t)| ≤ C :=
    hC ((y - 1) / (P.x0 t - 1)) hz t

  have ha : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  have hct : c ≤ 1 - P.x0 t := hc t
  have hpos : 0 < 1 - P.x0 t := by linarith

  have hder := (DiplomPhysical.Pullback.A1RightSlope.physRatioRight_hasDerivAt (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t (x := y) hy).deriv
  rw [show deriv (fun y => hphys P φp y t) y
      = DiplomPhysical.Pullback.SideJets.direction DiplomPhysical.Pullback.JointVariation.strip
          (fun p => -DiplomPhysical.Pullback.ProtoR39.FR P φp p.1 p.2
            / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2)
          ((1 : ℝ), (0 : ℝ)) ((y - 1) / (P.x0 t - 1), t) * (1 / (P.x0 t - 1)) from hder]
  rw [abs_mul, abs_div, abs_one, abs_of_neg ha]
  rw [show (1 : ℝ) / -(P.x0 t - 1) = 1 / (1 - P.x0 t) by ring]

  have hstep1 : |DiplomPhysical.Pullback.SideJets.direction
        DiplomPhysical.Pullback.JointVariation.strip
        (fun p => -DiplomPhysical.Pullback.ProtoR39.FR P φp p.1 p.2
          / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2)
        ((1 : ℝ), (0 : ℝ)) ((y - 1) / (P.x0 t - 1), t)|
        * (1 / (1 - P.x0 t)) ≤ C * (1 / (1 - P.x0 t)) :=
    mul_le_mul_of_nonneg_right hD (by positivity)
  have hstep2 : C * (1 / (1 - P.x0 t)) ≤ C / c := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hC0 hc0 hct
  exact le_trans hstep1 hstep2
end DiplomPhysical.Pullback.Rev80
