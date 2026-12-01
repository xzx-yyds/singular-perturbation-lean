import SingularPerturbation.FirstOrder.A1Combined

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.LayerSourceCurve
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1Jet2
open DiplomPhysical.Pullback.A1Combined
namespace DiplomPhysical.Pullback.A1Path406
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Am_path_hasDerivWithinAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      HasDerivWithinAt
        (fun z => P.Am (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t z)
            (P.x0 t + z * ξ) t z)
        (derivWithin (fun u => P.Am u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0)
          * (ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t
              + QlayM P φm φp Qm Qp E 1 ξ t)
          + derivWithin (fun z => P.Am (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1
              P.x0 ξ t 0) z t 0) (Icc (-1) (P.x0 t)) (P.x0 t) * ξ
          + derivWithin (fun e => P.Am (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1
              P.x0 ξ t 0) (P.x0 t) t e) (Icc 0 E) 0) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange, hjet⟩ := window_jet_and_range (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩

  have hA : ContDiffOn ℝ 1 (fun q : Point × ℝ => P.Am q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc P.stateLo P.stateHi ×ˢ leftClosed P.x0) ×ˢ Icc 0 E) := by
    have h2 : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)) := i.hAm
    have h1 : ContDiffOn ℝ 1 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)) :=
      h2.of_le (by norm_num)
    exact h1
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have hx : P.x0 t ∈ Icc (-1 : ℝ) (P.x0 t) := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hs : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) (P.x0 t)) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 (P.x0 t) hx
  have hS : ∀ z ∈ Icc (-1 : ℝ) (P.x0 t), (z, t) ∈ leftClosed P.x0 := by
    intro z hz
    exact ⟨hz.1, hz.2⟩
  have ha : MapsTo (fun z => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t z)
      (Icc (0 : ℝ) δ) (Icc P.stateLo P.stateHi) := by
    intro z hz
    exact (hrange z hz).2
  have hpath : ∀ z ∈ Icc (0 : ℝ) δ, P.x0 t + z * ξ ∈ Icc (-1 : ℝ) (P.x0 t) := by
    intro z hz
    exact (hrange z hz).1
  exact sampled_derivative hA hl hδ hδE hx hs hS ha hpath hjet
theorem Am_path_hasDerivWithinAt' (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      HasDerivWithinAt
        (fun z => P.Am (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t z)
            (P.x0 t + z * ξ) t z)
        (derivWithin (fun u => P.Am u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Qm ξ t)
          * (ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t
              + QlayM P φm φp Qm Qp E 1 ξ t)
          + derivWithin (fun z => P.Am (φm (P.x0 t) t + Qm ξ t) z t 0)
              (Icc (-1) (P.x0 t)) (P.x0 t) * ξ
          + derivWithin (fun e => P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t e) (Icc 0 E) 0)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hjet⟩ := Am_path_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  simpa only [A1Loc.UintFun_zero_val (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t ξ] using hjet
end DiplomPhysical.Pullback.A1Path406
