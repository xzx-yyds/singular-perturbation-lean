import SingularPerturbation.FirstOrder.Rev15FarRegion

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem near_zeroth_left_period (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ δ > 0, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : ℝ,
      x ∈ Icc (-1 : ℝ) (P.x0 t) → |x - P.x0 t| ≤ δ → ∀ ξ : ℝ, ξ ≤ 0 →
      P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, hleft, -⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  obtain ⟨δ, hδ, hmod⟩ := left_uniform_modulus_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (η := min η ηp / 2) (by positivity)
  refine ⟨δ, hδ, min η ηp / 2, by positivity, ?_⟩
  intro t ht x hx hxd ξ hξ
  have hxlt : x ≤ 1 := by
    have := (i.h.geometry.interface_inside t).2
    linarith [hx.2]
  have hmemx : (x, t) ∈ leftPeriodSet P :=
    ⟨⟨⟨hx.1, hxlt⟩, ht⟩, Set.mem_ofPred_eq.mpr hx.2⟩
  have hmem0 : (P.x0 t, t) ∈ leftPeriodSet P :=
    ⟨⟨⟨(i.h.geometry.interface_inside t).1.le, (i.h.geometry.interface_inside t).2.le⟩, ht⟩,
      Set.mem_ofPred_eq.mpr (le_refl (P.x0 t))⟩
  have hφ := abs_le.mp (hmod t ht x (P.x0 t) hmemx hmem0 hxd)
  obtain ⟨hQpos, hQle⟩ := (q.L t).amplitude ξ hξ
  have hp := hp0 t
  have hl := hleft t x hx
  have hη'min : min η ηp / 2 ≤ η / 2 := by
    have := min_le_left η ηp; linarith
  have hη'minp : min η ηp / 2 ≤ ηp / 2 := by
    have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hφ.1, hQpos, hl.1, hη'min]
  · nlinarith [hφ.2, hQle, hp.2, hη'minp]
theorem near_zeroth_right_period (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ δ > 0, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : ℝ,
      x ∈ Icc (P.x0 t) 1 → |x - P.x0 t| ≤ δ → ∀ ξ : ℝ, 0 ≤ ξ →
      P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, -, hright⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  obtain ⟨δ, hδ, hmod⟩ := right_uniform_modulus_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (η := min η ηp / 2) (by positivity)
  refine ⟨δ, hδ, min η ηp / 2, by positivity, ?_⟩
  intro t ht x hx hxd ξ hξ
  have hxlt : -1 ≤ x := by
    have := (i.h.geometry.interface_inside t).1
    linarith [hx.1]
  have hmemx : (x, t) ∈ rightPeriodSet P :=
    ⟨⟨⟨hxlt, hx.2⟩, ht⟩, Set.mem_ofPred_eq.mpr hx.1⟩
  have hmem0 : (P.x0 t, t) ∈ rightPeriodSet P :=
    ⟨⟨⟨(i.h.geometry.interface_inside t).1.le, (i.h.geometry.interface_inside t).2.le⟩, ht⟩,
      Set.mem_ofPred_eq.mpr (le_refl (P.x0 t))⟩
  have hφ := abs_le.mp (hmod t ht x (P.x0 t) hmemx hmem0 hxd)
  obtain ⟨hQle, hQneg⟩ := (q.R t).amplitude ξ hξ
  have hp := hp0 t
  have hr := hright t x hx
  have hη'min : min η ηp / 2 ≤ η / 2 := by
    have := min_le_left η ηp; linarith
  have hη'minp : min η ηp / 2 ≤ ηp / 2 := by
    have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hφ.1, hQle, hp.1, hη'minp]
  · nlinarith [hφ.2, hQneg, hr.2, hη'minp]
theorem far_near_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t),
      ∀ ξ : ℝ, ξ ≤ 0 → (ξ ≤ -M ∨ |x - P.x0 t| ≤ δ) →
      P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, ρ₁, hρ₁, hfar⟩ := far_zeroth_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨δ, hδ, ρ₂, hρ₂, hnear⟩ := near_zeroth_left_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨M, hM, δ, hδ, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro t ht x hx ξ hξ hcase
  have hmin1 := min_le_left ρ₁ ρ₂
  have hmin2 := min_le_right ρ₁ ρ₂
  rcases hcase with h | h
  · have := hfar t x hx ξ h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hnear t ht x hx h ξ hξ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
theorem far_near_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x ∈ Icc (P.x0 t) 1,
      ∀ ξ : ℝ, 0 ≤ ξ → (M ≤ ξ ∨ |x - P.x0 t| ≤ δ) →
      P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, ρ₁, hρ₁, hfar⟩ := far_zeroth_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨δ, hδ, ρ₂, hρ₂, hnear⟩ := near_zeroth_right_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨M, hM, δ, hδ, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro t ht x hx ξ hξ hcase
  have hmin1 := min_le_left ρ₁ ρ₂
  have hmin2 := min_le_right ρ₁ ρ₂
  rcases hcase with h | h
  · have := hfar t x hx ξ h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hnear t ht x hx h ξ hξ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
end DiplomPhysical.Pullback.Rev15
