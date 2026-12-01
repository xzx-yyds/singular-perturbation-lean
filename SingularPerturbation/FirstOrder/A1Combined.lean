import SingularPerturbation.FirstOrder.A1Jet2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1Jet2
namespace DiplomPhysical.Pullback.A1Combined
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem window_jet_and_range (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ,
        (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (fun s => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t
          + QlayM P φm φp Qm Qp E 1 ξ t)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δj, hδj, hδjE, hjet⟩ := UintFun_path_jet (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := left_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  set δ : ℝ := min (δj / 2) δr with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) hδr
  have hδle_half : δ ≤ δj / 2 := min_le_left _ _
  have hδlt : δ < δj := lt_of_le_of_lt hδle_half (by linarith)
  have hδler : δ ≤ δr := min_le_right _ _
  have hδE : δ ≤ E := hδler.trans hδrE
  refine ⟨δ, hδpos, hδE, fun s hs => hrange s ⟨hs.1, hs.2.trans hδler⟩, ?_⟩

  rw [hasDerivWithinAt_iff_tendsto_slope] at hjet ⊢
  refine hjet.mono_left ?_
  rw [nhdsWithin_le_iff]
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  show (0:ℝ) < x ∧ x < δj
  exact ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hx.2), lt_of_le_of_lt hx.1.2 hδlt⟩
end DiplomPhysical.Pullback.A1Combined
