import SingularPerturbation.FirstOrder.Rev88StateSecond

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
namespace DiplomPhysical.Pullback.Rev89
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def v1 (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (Qm Qp : ℝ → ℝ → ℝ)
    (E ξ t : ℝ) : ℝ :=
  ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
    + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t
theorem u_sub_u0_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ L ≥ 0, ∀ t : ℝ, ∀ ξ : ℝ, ∀ ε : ℝ, ∀ s : ℝ,
      0 < ξ → 0 ≤ s → s ≤ ε → P.x0 t + ε * ξ < 1 →
      |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)|
        ≤ L * s ^ 2 * (1 + ξ) ^ 2 + s * |v1 P φm φp Qm Qp E ξ t| := by
  obtain ⟨L, hL0, hL⟩ := DiplomPhysical.Pullback.Rev88.state_second_order (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨L, hL0, fun t ξ ε s hξ hs hse hX => ?_⟩
  have h := hL t ξ ε s hξ hs hse hX

  have hdecomp : Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φp (P.x0 t) t + Qp ξ t)
      = (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)
          - s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
                (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t))
        + s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
                (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t) := by
    ring
  rw [hdecomp]
  have h1 : |(Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)
          - s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
                (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t))
        + s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
                (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t)|
      ≤ L * s ^ 2 * (1 + ξ) ^ 2 + s * |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope
            P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t| := by
    refine (abs_add_le _ _).trans ?_
    have hmul : |s * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
            (φp (P.x0 t) t) (P.x0 t) t
          + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t)|
        = s * |ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
            (φp (P.x0 t) t) (P.x0 t) t
          + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t| := by
      rw [abs_mul, abs_of_nonneg hs]
    rw [hmul]
    linarith
  simpa only [v1] using h1
end DiplomPhysical.Pullback.Rev89
