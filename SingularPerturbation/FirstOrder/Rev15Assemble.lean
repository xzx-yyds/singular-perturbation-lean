import SingularPerturbation.FirstOrder.Rev15NearRegion

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem combined_constants (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) P.T,
      (∀ x ∈ Icc (-1 : ℝ) (P.x0 t), ∀ ξ : ℝ, ξ ≤ 0 →
        (ξ ≤ -M ∨ |x - P.x0 t| ≤ δ) →
        P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ) ∧
      (∀ x ∈ Icc (P.x0 t) 1, ∀ ξ : ℝ, 0 ≤ ξ →
        (M ≤ ξ ∨ |x - P.x0 t| ≤ δ) →
        P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ) := by
  obtain ⟨Ml, hMl, δl, hδl, ρl, hρl, hl⟩ := far_near_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨Mr, hMr, δr, hδr, ρr, hρr, hr⟩ := far_near_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨max Ml Mr, lt_of_lt_of_le hMl (le_max_left _ _), min δl δr,
    lt_min hδl hδr, min ρl ρr, lt_min hρl hρr, ?_⟩
  intro t ht
  constructor
  · intro x hx ξ hξ hcase
    have hδle : min δl δr ≤ δl := min_le_left _ _
    have hMle : Ml ≤ max Ml Mr := le_max_left _ _
    have hcase' : ξ ≤ -Ml ∨ |x - P.x0 t| ≤ δl := by
      rcases hcase with h | h
      · left; linarith [h]
      · right; linarith [h, hδle]
    have h1 := hl t ht x hx ξ hξ hcase'
    exact ⟨by linarith [h1.1, min_le_left ρl ρr],
      by linarith [h1.2, min_le_left ρl ρr]⟩
  · intro x hx ξ hξ hcase
    have hδle : min δl δr ≤ δr := min_le_right _ _
    have hMre : Mr ≤ max Ml Mr := le_max_right _ _
    have hcase' : Mr ≤ ξ ∨ |x - P.x0 t| ≤ δr := by
      rcases hcase with h | h
      · left; linarith [h]
      · right; linarith [h, hδle]
    have h1 := hr t ht x hx ξ hξ hcase'
    exact ⟨by linarith [h1.1, min_le_right ρl ρr],
      by linarith [h1.2, min_le_right ρl ρr]⟩
theorem coverage_left (P : EquationData) (t : ℝ) {M δ s ε ξ : ℝ} (hM : 0 < M) (hs : 0 < s)
    (hse : s ≤ ε) (hεM : ε * M ≤ δ) (hξ : ξ ≤ 0) :
    ξ ≤ -M ∨ |(P.x0 t + s * ξ) - P.x0 t| ≤ δ := by
  by_cases h : ξ ≤ -M
  · exact Or.inl h
  · simp only [not_le] at h
    right
    rw [add_sub_cancel_left, abs_of_nonpos (by nlinarith : s * ξ ≤ 0)]
    have h2 : s * (-ξ) ≤ ε * M := by
      have h3 : -ξ ≤ M := by linarith
      have h4 : (0:ℝ) ≤ -ξ := by linarith
      nlinarith [h3, h4, hse, hM, hs]
    nlinarith [h2, hεM]
theorem coverage_right (P : EquationData) (t : ℝ) {M δ s ε ξ : ℝ} (hM : 0 < M) (hs : 0 < s)
    (hse : s ≤ ε) (hεM : ε * M ≤ δ) (hξ : 0 ≤ ξ) :
    M ≤ ξ ∨ |(P.x0 t + s * ξ) - P.x0 t| ≤ δ := by
  by_cases h : M ≤ ξ
  · exact Or.inl h
  · simp only [not_le] at h
    right
    rw [add_sub_cancel_left, abs_of_nonneg (by nlinarith : 0 ≤ s * ξ)]
    nlinarith [h.le, hse, hM]
end DiplomPhysical.Pullback.Rev15
