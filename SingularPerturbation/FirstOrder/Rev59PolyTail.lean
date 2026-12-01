import SingularPerturbation.FirstOrder.Rev58ExpTail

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
namespace DiplomPhysical.Pullback.Rev59
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_slope_poly_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ K > 0, ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ →
      (1 + ξ) ^ 2 * |deriv (fun z => Qp z t) ξ| ≤ K := by
  obtain ⟨C, k, hC, hk, htail⟩ := DiplomPhysical.Pullback.Rev58.Qp_slope_exp_tail
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  set B : ℝ := max 1 (2 / k) with hB
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBk : 2 / k ≤ B := le_max_right _ _
  refine ⟨C * B ^ 2, mul_pos hC (pow_pos hBpos 2), fun t ξ hξ => ?_⟩

  have h1 : |deriv (fun z => Qp z t) ξ| ≤ C * Real.exp (-k * ξ) := htail t ξ hξ

  set y : ℝ := k * ξ / 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hky : k * ξ = 2 * y := by rw [hy]; ring

  have hA : 1 + ξ ≤ B * (1 + y) := by
    have hξy : ξ = (2 / k) * y := by
      rw [hy]; field_simp
    have hmul : (2 / k) * y ≤ B * y := mul_le_mul_of_nonneg_right hBk hy0
    have hone : (1 : ℝ) ≤ B * 1 := by linarith
    nlinarith [hmul, hone]

  have hE : 1 + y ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have h2 : 1 + ξ ≤ B * Real.exp y := by
    have hBnn : 0 ≤ B := le_of_lt hBpos
    have hstep : B * (1 + y) ≤ B * Real.exp y := mul_le_mul_of_nonneg_left hE hBnn
    linarith

  have hsq : (1 + ξ) ^ 2 ≤ B ^ 2 * Real.exp (k * ξ) := by
    have hnn : 0 ≤ 1 + ξ := by linarith
    have hBexp : 0 ≤ B * Real.exp y := by positivity
    have := pow_le_pow_left₀ hnn h2 2

    have h2y : Real.exp y * Real.exp y = Real.exp (k * ξ) := by
      rw [← Real.exp_add, hky]
      ring_nf
    calc (1 + ξ) ^ 2 ≤ (B * Real.exp y) ^ 2 := this
      _ = B ^ 2 * (Real.exp y * Real.exp y) := by ring
      _ = B ^ 2 * Real.exp (k * ξ) := by rw [h2y]
  have hkey : (1 + ξ) ^ 2 * Real.exp (-k * ξ) ≤ B ^ 2 := by
    have hpos : 0 < Real.exp (-k * ξ) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hsq (le_of_lt hpos)
    have hone : Real.exp (k * ξ) * Real.exp (-k * ξ) = 1 := by
      rw [← Real.exp_add]
      simp
    calc (1 + ξ) ^ 2 * Real.exp (-k * ξ)
        ≤ (B ^ 2 * Real.exp (k * ξ)) * Real.exp (-k * ξ) := this
      _ = B ^ 2 * (Real.exp (k * ξ) * Real.exp (-k * ξ)) := by ring
      _ = B ^ 2 := by rw [hone, mul_one]
  calc (1 + ξ) ^ 2 * |deriv (fun z => Qp z t) ξ|
      ≤ (1 + ξ) ^ 2 * (C * Real.exp (-k * ξ)) := by
        have hnn : 0 ≤ (1 + ξ) ^ 2 := sq_nonneg _
        exact mul_le_mul_of_nonneg_left h1 hnn
    _ = C * ((1 + ξ) ^ 2 * Real.exp (-k * ξ)) := by ring
    _ ≤ C * B ^ 2 := by
        have := mul_le_mul_of_nonneg_left hkey (le_of_lt hC)
        linarith
end DiplomPhysical.Pullback.Rev59
