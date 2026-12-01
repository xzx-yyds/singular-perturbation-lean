import SingularPerturbation.FirstOrder.R62ResidualFinal

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR42
open DiplomPhysical.Pullback.ProtoR44
open DiplomPhysical.Pullback.ProtoR45
open DiplomPhysical.Pullback.ProtoR48
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR52
open DiplomPhysical.Pullback.ProtoR61
namespace DiplomPhysical.Pullback.ProtoR63
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem res_bound_final (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ε < E → ∀ t : ℝ,
      (∀ x : ℝ, x ∈ Ioo (-1) (P.x0 t) →
        uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi →
        |ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
            (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) ε x t
          - ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
            (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t| ≤ C * ε) ∧
      (∀ x : ℝ, x ∈ Ioo (P.x0 t) 1 →
        uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi →
        |ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
            (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) ε x t
          - ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
            (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t| ≤ C * ε) := by
  obtain ⟨C, hC, h45⟩ := res_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q
  refine ⟨C, hC, fun ε hε hε1 hεE t => ⟨?_, ?_⟩⟩
  · intro x hx hseg
    have hUxx := ProtoR49.hUxx_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx
    obtain ⟨ut, hUt⟩ := hUt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx
    exact (h45 ε hε hε1 hεE t).1 x hx hseg _ ut hUxx hUt
  · intro x hx hseg
    have hUxx := ProtoR52.hUxx_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx
    obtain ⟨ut, hUt⟩ := hUt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx
    exact (h45 ε hε hε1 hεE t).2 x hx hseg _ ut hUxx hUt
end DiplomPhysical.Pullback.ProtoR63
