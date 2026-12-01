import SingularPerturbation.FirstOrder.Rev15Main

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
theorem main_sampling_both (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧
      ((∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ξ : ℝ, ξ < 0 → -1 < P.x0 t + ε * ξ →
          ∀ s : ℝ, 0 ≤ s → s ≤ ε →
            P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) 1 ∧
              P.stateLo + ρ ≤ UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
              UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ≤ P.stateHi - ρ) ∧
        (∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ξ : ℝ, 0 < ξ → P.x0 t + ε * ξ < 1 →
          ∀ s : ℝ, 0 ≤ s → s ≤ ε →
            P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) 1 ∧
              P.stateLo + ρ ≤ UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ∧
              UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s ≤
                P.stateHi - ρ)) := by
  obtain ⟨εL, hεL, ρL, hρL, hεLE, hL⟩ := main_sampling_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εR, hεR, ρR, hρR, hεRE, hR⟩ := main_sampling_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨min εL εR, lt_min hεL hεR, min ρL ρR, lt_min hρL hρR,
    (min_le_left _ _).trans hεLE, ?_, ?_⟩
  · intro t ε hε hεε ξ hξ hlow s hs hse
    have h1 := hL t ε hε (hεε.trans (min_le_left _ _)) ξ hξ hlow s hs hse
    exact ⟨h1.1, by linarith [h1.2.1, min_le_left ρL ρR],
      by linarith [h1.2.2, min_le_left ρL ρR]⟩
  · intro t ε hε hεε ξ hξ hhigh s hs hse
    have h1 := hR t ε hε (hεε.trans (min_le_right _ _)) ξ hξ hhigh s hs hse
    exact ⟨h1.1, by linarith [h1.2.1, min_le_right ρL ρR],
      by linarith [h1.2.2, min_le_right ρL ρR]⟩
end DiplomPhysical.Pullback.Rev15
