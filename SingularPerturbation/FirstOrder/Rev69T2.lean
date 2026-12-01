import SingularPerturbation.FirstOrder.A1RightUxixi
import SingularPerturbation.FirstOrder.Rev67RegPBound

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
namespace DiplomPhysical.Pullback.Rev69
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regP_lipschitz_right (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp) :
    ∃ R ≥ 0, ∀ t : ℝ, ∀ X : ℝ, P.x0 t ≤ X → X < 1 →
      |regP P φp E X t - regP P φp E (P.x0 t) t| ≤ R * |X - P.x0 t| := by
  obtain ⟨M, hM0, hM⟩ := DiplomPhysical.Pullback.Rev67.regP_deriv_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, fun t X hX0 hX1 => ?_⟩
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h]; simp
  set a : ℝ := P.x0 t with ha
  have hb : a - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    rw [ha]; linarith
  have hz : ∀ y ∈ Icc a X, (y - 1) / (a - 1) ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    refine ⟨?_, ?_⟩
    · have heq : (y - 1) / (a - 1) = (-(y - 1)) / (-(a - 1)) := by
        field_simp
      rw [heq]
      exact div_nonneg (by linarith [hy.2, hX1]) (by linarith [hb])
    · rw [div_le_one_of_neg hb]; linarith [hy.1]

  have hcont : ContinuousOn (fun y => regP P φp E y t) (Icc a X) := by
    have h1 : Continuous (fun y : ℝ => (y - 1) / (a - 1)) :=
      (continuous_id.sub continuous_const).div_const _
    have hchart : ContinuousOn (fun y : ℝ => ((y - 1) / (a - 1), t)) (Icc a X) :=
      (h1.prodMk continuous_const).continuousOn
    have hstrip : ∀ y ∈ Icc a X, ((y - 1) / (a - 1), t)
        ∈ DiplomPhysical.Pullback.JointVariation.strip := by
      intro y hy
      exact ⟨hz y hy, trivial⟩
    have hcomp := (DiplomPhysical.Pullback.A1RightUxixi.regSolP_contDiffOn_one (P := P)
      (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).continuousOn.comp hchart hstrip
    refine hcomp.congr (fun y _ => ?_)
    exact DiplomPhysical.Pullback.ProtoR26.regP_eq_regSolP P φp E y t

  have hdiff : DifferentiableOn ℝ (fun y => regP P φp E y t) (Ioo a X) := by
    intro y hy
    exact ((DiplomPhysical.Pullback.ProtoR37.Un2_x_part_reg_right (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i (x := y) (t := t)
      ⟨hy.1, by linarith [hy.2, hX1]⟩).differentiableAt).differentiableWithinAt

  obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope (fun y => regP P φp E y t) h hcont hdiff
  have hMc : |deriv (fun y => regP P φp E y t) c| ≤ M :=
    hM t c ⟨hc.1, by linarith [hc.2, hX1]⟩

  have hpos : 0 < X - a := by linarith
  have hval : |regP P φp E X t - regP P φp E a t|
      = |deriv (fun y => regP P φp E y t) c| * (X - a) := by
    rw [hder, abs_div, abs_of_pos hpos]
    field_simp
  have hgoal : |deriv (fun y => regP P φp E y t) c| * (X - a) ≤ M * (X - a) :=
    mul_le_mul_of_nonneg_right hMc hpos.le
  rw [hval, abs_of_pos hpos]
  exact hgoal
end DiplomPhysical.Pullback.Rev69
