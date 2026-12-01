import SingularPerturbation.FirstOrder.Rev15ZeroSlot

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem main_sampling_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ ξ : ℝ, ξ < 0 → -1 < P.x0 t + ε * ξ →
      ∀ s : ℝ, 0 ≤ s → s ≤ ε →
        P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) 1 ∧
          P.stateLo + ρ ≤ UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
          UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ≤ P.stateHi - ρ := by
  obtain ⟨ε₀, hε₀, ρ₁, hρ₁, hε₀E, hseg⟩ := segment_window_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨ρ₂, hρ₂, hzero⟩ := zero_slot_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hε₀E, ?_⟩
  intro t ε hε hεε ξ hξ hlow s hs hse
  have hxmem : P.x0 t + ε * ξ ∈ Ioo (-1 : ℝ) (P.x0 t) :=
    Set.mem_Ioo.mpr ⟨hlow, by have := mul_neg_of_pos_of_neg hε hξ; linarith⟩
  have hsp := segment_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i hε hs hse hxmem
  have h3 : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
  refine ⟨Set.mem_Ioo.mpr ⟨hsp.2, by linarith [hsp.1, h3]⟩, ?_⟩
  have hmain : P.stateLo + min ρ₁ ρ₂ ≤
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
      UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ≤
        P.stateHi - min ρ₁ ρ₂ := by
    rcases eq_or_lt_of_le hs with h0 | h0
    · rw [← h0]
      have hz := hzero t ξ hξ.le
      exact ⟨by linarith [hz.1, min_le_right ρ₁ ρ₂],
        by linarith [hz.2, min_le_right ρ₁ ρ₂]⟩
    · have hU := A1UxiPhys.UintFun_eq_Un2_comp (P := P) (φm := φm) (φp := φp) (Qm := Qm)
        (Qp := Qp) (E := E) (s := s) (ξ' := ξ) (t := t) h0 hξ
      rw [hU]
      have hw := hseg t ε hε hεε ξ hxmem s h0 hse
      exact ⟨by linarith [hw.1, min_le_left ρ₁ ρ₂],
        by linarith [hw.2, min_le_left ρ₁ ρ₂]⟩
  exact hmain
theorem main_sampling_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ ξ : ℝ, 0 < ξ → P.x0 t + ε * ξ < 1 →
      ∀ s : ℝ, 0 ≤ s → s ≤ ε →
        P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) 1 ∧
          P.stateLo + ρ ≤ UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
          UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ≤ P.stateHi - ρ := by
  obtain ⟨ε₀, hε₀, ρ₁, hρ₁, hε₀E, hseg⟩ := segment_window_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨ρ₂, hρ₂, hzero⟩ := zero_slot_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hε₀E, ?_⟩
  intro t ε hε hεε ξ hξ hhigh s hs hse
  have hxmem : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1 :=
    Set.mem_Ioo.mpr ⟨by have := mul_pos hε hξ; linarith, hhigh⟩
  have hsp := segment_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i hε hs hse hxmem
  have h3 : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
  refine ⟨Set.mem_Ioo.mpr ⟨by linarith [hsp.1, h3], hsp.2⟩, ?_⟩
  have hmain : P.stateLo + min ρ₁ ρ₂ ≤
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ≤
        P.stateHi - min ρ₁ ρ₂ := by
    rcases eq_or_lt_of_le hs with h0 | h0
    · rw [← h0]
      have hz := hzero t ξ hξ.le
      exact ⟨by linarith [hz.1, min_le_right ρ₁ ρ₂],
        by linarith [hz.2, min_le_right ρ₁ ρ₂]⟩
    · have hU := A1RightUxi.UintFun_eq_Un2_comp_right (P := P) (φm := φm) (φp := φp)
        (Qm := Qm) (Qp := Qp) (E := E) (s := s) (ξ' := ξ) (t := t) h0 hξ
      rw [hU]
      have hw := hseg t ε hε hεε ξ hxmem s h0 hse
      exact ⟨by linarith [hw.1, min_le_left ρ₁ ρ₂],
        by linarith [hw.2, min_le_left ρ₁ ρ₂]⟩
  exact hmain
end DiplomPhysical.Pullback.Rev15
