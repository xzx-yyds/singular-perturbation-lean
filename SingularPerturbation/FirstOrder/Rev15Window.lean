import SingularPerturbation.FirstOrder.Rev15Assemble

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem eps0_window (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∃ K ≥ 0,
        ε * M ≤ δ ∧ ε * K ≤ ρ / 2 := by
  obtain ⟨M, hM, δ, hδ, ρ, hρ, -⟩ := combined_constants (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨R, hR, -⟩ := regM_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  obtain ⟨Cv, hCv, -⟩ := Q1_uniform_bound_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  set K : ℝ := R + Cv with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min E (min (δ / M) (ρ / (2 * (K + 1)))), lt_min i.hE (lt_min (by positivity)
    (by positivity)), min_le_left _ _, ?_⟩
  intro ε hε hε0
  have hεE : ε ≤ E := hε0.trans (min_le_left _ _)
  have hε1 : ε ≤ δ / M := hε0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ρ / (2 * (K + 1)) :=
    hε0.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨M, hM, δ, hδ, ρ, hρ, K, hK0, ?_, ?_⟩
  · rw [le_div_iff₀ hM] at hε1
    linarith
  · have hpos : (0:ℝ) < 2 * (K + 1) := by positivity
    rw [le_div_iff₀ hpos] at hε2
    nlinarith [hε2, hε.le, hK0]
end DiplomPhysical.Pullback.Rev15
