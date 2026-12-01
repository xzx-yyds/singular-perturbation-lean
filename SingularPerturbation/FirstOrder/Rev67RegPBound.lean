import SingularPerturbation.FirstOrder.R39FinalBound
import SingularPerturbation.FirstOrder.R40AbsDerivBound
import SingularPerturbation.FirstOrder.Rev66ChartGeom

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
namespace DiplomPhysical.Pullback.Rev67
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regP_deriv_bound (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ t : ℝ, ∀ y : ℝ, y ∈ Ioo (P.x0 t) 1 →
      |deriv (fun z => regP P φp E z t) y| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := DiplomPhysical.Pullback.ProtoR39.GR_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, fun t y hy => ?_⟩

  have hder := (DiplomPhysical.Pullback.ProtoR37.Un2_x_part_reg_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (x := y) (t := t) hy).deriv
  rw [hder]

  rw [DiplomPhysical.Pullback.ProtoR40.chartR_regRat (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (x := y) (t := t) hy]

  have hz := (DiplomPhysical.Pullback.ProtoR39.chartR_mem (P := P) (E := E) i hy).1
  have hsum := hM _ hz t
  exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hsum
end DiplomPhysical.Pullback.Rev67
