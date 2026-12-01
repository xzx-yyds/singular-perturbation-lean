import SingularPerturbation.FirstOrder.A1UxiLimit
import SingularPerturbation.FirstOrder.A1UxixiLimit
import SingularPerturbation.FirstOrder.Assemble

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1UxiLimit
open DiplomPhysical.Pullback.A1UxixiLimit
namespace DiplomPhysical.Pullback.A1UxixiG2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem left_G2_hasDerivWithinAt (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t)
      0 (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨ρ, hρ0, -, hjet⟩ :=
    DiplomPhysical.Pullback.ConditionalAssembly.left_G2_of_spatial_jets i q t hξ
  obtain ⟨δ1, hδ1, hδ1E, hUxi⟩ := Uxi_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δ2, hδ2, -, hUxixi⟩ := Uxixi_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  refine ⟨min (min δ1 ρ) δ2, lt_min (lt_min hδ1 hρ0) hδ2,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ1E), ?_⟩
  exact hjet _ (lt_min (lt_min hδ1 hρ0) hδ2)
    ((min_le_left _ _).trans (min_le_right _ _))
    (hUxi _ ((min_le_left _ _).trans (min_le_left _ _)))
    (hUxixi _ (min_le_right _ _))
theorem left_G2_window_with_range (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t)
        0 (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δg, hδg, hδgE, hG⟩ := left_G2_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := left_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨min δg δr, lt_min hδg hδr, (min_le_left _ _).trans hδgE, ?_, ?_⟩
  · intro s hs
    exact hrange s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  · exact hG.mono (Icc_subset_Icc_right (min_le_left _ _))
end DiplomPhysical.Pullback.A1UxixiG2
