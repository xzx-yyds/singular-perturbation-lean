import SingularPerturbation.FirstOrder.Rev15Composite
import SingularPerturbation.FirstOrder.Rev91V1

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
namespace DiplomPhysical.Pullback.Rev92
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem v1_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C₁ ≥ 0, ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ →
      |DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t| ≤ C₁ * (1 + ξ) := by
  obtain ⟨M, hM0, hM⟩ := DiplomPhysical.Pullback.ProtoR39.GR_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨R, hR0, hR⟩ := DiplomPhysical.Pullback.Rev15.regSolP_uniform_bound (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Q, hQ, hQb⟩ := DiplomPhysical.Pullback.Rev15.Q1_uniform_bound_right (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨M + R + Q, by linarith, fun t ξ hξ => ?_⟩
  have h1 : (1 : ℝ) ∈ ParameterDerivativeContract.spatialInterval := by
    simp only [ParameterDerivativeContract.spatialInterval]
    exact ⟨by norm_num, by norm_num⟩

  have hslope : |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
      (φp (P.x0 t) t) (P.x0 t) t| ≤ M := by
    have h := hM 1 h1 t
    rw [show -(DiplomPhysical.Pullback.ProtoR39.FR P φp 1 t
          / DiplomPhysical.Pullback.ProtoR39.AR P φp 1 t)
        = (-(DiplomPhysical.Pullback.ProtoR39.FR P φp 1 t))
            / (DiplomPhysical.Pullback.ProtoR39.AR P φp 1 t) by ring] at h
    have hfirst : |-(DiplomPhysical.Pullback.ProtoR39.FR P φp 1 t)
        / (DiplomPhysical.Pullback.ProtoR39.AR P φp 1 t)| ≤ M :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
    rwa [DiplomPhysical.Pullback.Rev91.slope_eq_FR_AR] at hfirst

  have hreg : |regP P φp E (P.x0 t) t| ≤ R := by
    rw [DiplomPhysical.Pullback.ProtoR26.regP_eq_regSolP]
    have hcoord : (P.x0 t - 1) / (P.x0 t - 1) = 1 := by
      have hne : P.x0 t - 1 ≠ 0 := by
        have := (i.h.geometry.interface_inside t).2
        linarith
      exact div_self hne
    rw [hcoord]
    exact hR 1 h1 t

  have hQ' : |QlayP P φm φp Qm Qp E 1 ξ t| ≤ Q := hQb t ξ hξ.le

  have hsum : |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
        (φp (P.x0 t) t) (P.x0 t) t
      + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t|
      ≤ ξ * M + R + Q := by
    have h2 : |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
          (φp (P.x0 t) t) (P.x0 t) t
        + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t|
        ≤ |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
              (φp (P.x0 t) t) (P.x0 t) t + regP P φp E (P.x0 t) t|
          + |QlayP P φm φp Qm Qp E 1 ξ t| := abs_add_le _ _
    have h3 : |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
          (φp (P.x0 t) t) (P.x0 t) t + regP P φp E (P.x0 t) t|
        ≤ |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
              (φp (P.x0 t) t) (P.x0 t) t| + |regP P φp E (P.x0 t) t| := abs_add_le _ _
    have h4 : |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
          (φp (P.x0 t) t) (P.x0 t) t| ≤ ξ * M := by
      rw [abs_mul, abs_of_nonneg hξ.le]
      exact mul_le_mul_of_nonneg_left hslope hξ.le
    linarith

  have hfin : ξ * M + R + Q ≤ (M + R + Q) * (1 + ξ) := by
    nlinarith [hM0, hR0, hQ, hξ.le]
  calc |DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t|
      = |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
            (φp (P.x0 t) t) (P.x0 t) t
          + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t| := by
        rw [DiplomPhysical.Pullback.Rev89.v1]
    _ ≤ ξ * M + R + Q := hsum
    _ ≤ (M + R + Q) * (1 + ξ) := hfin
end DiplomPhysical.Pullback.Rev92
