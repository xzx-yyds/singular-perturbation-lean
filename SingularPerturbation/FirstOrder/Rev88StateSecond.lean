import SingularPerturbation.FirstOrder.Rev61SlotIdentity
import SingularPerturbation.FirstOrder.Rev86T1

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
namespace DiplomPhysical.Pullback.Rev88
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem state_second_order (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ L ≥ 0, ∀ t : ℝ, ∀ ξ : ℝ, ∀ ε : ℝ, ∀ s : ℝ,
      0 < ξ → 0 ≤ s → s ≤ ε → P.x0 t + ε * ξ < 1 →
      |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)
          - s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
                (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t)|
        ≤ L * s ^ 2 * (1 + ξ) ^ 2 := by
  obtain ⟨K, hK0, hT1⟩ := DiplomPhysical.Pullback.Rev86.T1 (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨R, hR0, hT2⟩ := DiplomPhysical.Pullback.Rev69.regP_lipschitz_right (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨K + R, by linarith, fun t ξ ε s hξ hs hse hX => ?_⟩

  have hX' : P.x0 t + s * ξ < 1 := by
    have hle : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    linarith
  have hsξ : 0 ≤ s * ξ := mul_nonneg hs hξ.le
  have haX : P.x0 t ≤ P.x0 t + s * ξ := by linarith

  rw [DiplomPhysical.Pullback.Rev61.slot_identity (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q (ξ := ξ) (t := t) (s := s)]

  have hA : |φp (P.x0 t + s * ξ) t - φp (P.x0 t) t
      - s * ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
          (φp (P.x0 t) t) (P.x0 t) t| ≤ K * (s * ξ) ^ 2 := by
    have := hT1 t (P.x0 t + s * ξ) haX hX'
    have hsub : P.x0 t + s * ξ - P.x0 t = s * ξ := by ring
    rwa [hsub, sq_abs] at this
  have hB : |regP P φp E (P.x0 t + s * ξ) t - regP P φp E (P.x0 t) t| ≤ R * (s * ξ) := by
    have := hT2 t (P.x0 t + s * ξ) haX hX'
    have hsub : P.x0 t + s * ξ - P.x0 t = s * ξ := by ring
    rwa [hsub, abs_of_nonneg hsξ] at this

  have h1 : |φp (P.x0 t + s * ξ) t - φp (P.x0 t) t
      - s * ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
          (φp (P.x0 t) t) (P.x0 t) t
      + s * (regP P φp E (P.x0 t + s * ξ) t - regP P φp E (P.x0 t) t)|
      ≤ K * (s * ξ) ^ 2 + s * (R * (s * ξ)) := by
    have htri := abs_add_le (φp (P.x0 t + s * ξ) t - φp (P.x0 t) t
        - s * ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
            (φp (P.x0 t) t) (P.x0 t) t)
      (s * (regP P φp E (P.x0 t + s * ξ) t - regP P φp E (P.x0 t) t))
    have hmul : |s * (regP P φp E (P.x0 t + s * ξ) t - regP P φp E (P.x0 t) t)|
        = s * |regP P φp E (P.x0 t + s * ξ) t - regP P φp E (P.x0 t) t| := by
      rw [abs_mul, abs_of_nonneg hs]
    rw [hmul] at htri
    have := mul_le_mul_of_nonneg_left hB hs
    linarith
  refine h1.trans ?_

  have hfac1 : ξ ^ 2 ≤ (1 + ξ) ^ 2 := by nlinarith [sq_nonneg ξ, hξ.le]
  have hfac2 : ξ ≤ (1 + ξ) ^ 2 := by nlinarith [sq_nonneg ξ, hξ.le]
  have hKs : 0 ≤ K * s ^ 2 := by positivity
  have hRs : 0 ≤ R * s ^ 2 := by positivity
  have step1 : K * s ^ 2 * ξ ^ 2 ≤ K * s ^ 2 * (1 + ξ) ^ 2 :=
    mul_le_mul_of_nonneg_left hfac1 hKs
  have step2 : R * s ^ 2 * ξ ≤ R * s ^ 2 * (1 + ξ) ^ 2 :=
    mul_le_mul_of_nonneg_left hfac2 hRs
  have hkey : K * (s * ξ) ^ 2 + s * (R * (s * ξ)) = K * s ^ 2 * ξ ^ 2 + R * s ^ 2 * ξ := by
    ring
  rw [hkey]
  calc K * s ^ 2 * ξ ^ 2 + R * s ^ 2 * ξ
      ≤ K * s ^ 2 * (1 + ξ) ^ 2 + R * s ^ 2 * (1 + ξ) ^ 2 := add_le_add step1 step2
    _ = (K + R) * s ^ 2 * (1 + ξ) ^ 2 := by ring
end DiplomPhysical.Pullback.Rev88
