import SingularPerturbation.FirstOrder.Rev15TailInstance

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem far_zeroth_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ ρ > 0, ∀ t, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t), ∀ ξ : ℝ, ξ ≤ -M →
      P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, hleft, -⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨M, hM, htail, -⟩ := Q0_tail_uniform_of_fixed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (η := η / 2) (by linarith)
  refine ⟨M, hM, η / 2, by linarith, ?_⟩
  intro t x hx ξ hξ
  have h1 := hleft t x hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp (htail t ξ hξ)
  constructor <;> linarith
theorem far_zeroth_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ ρ > 0, ∀ t, ∀ x ∈ Icc (P.x0 t) 1, ∀ ξ : ℝ, M ≤ ξ →
      P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, -, hright⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨M0, hM0, -, htailp⟩ := Q0_tail_uniform_of_fixed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (η := η / 2) (by linarith)
  refine ⟨M0, hM0, η / 2, by linarith, ?_⟩
  intro t x hx ξ hξ
  have h1 := hright t x hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp (htailp t ξ hξ)
  constructor <;> linarith
end DiplomPhysical.Pullback.Rev15
