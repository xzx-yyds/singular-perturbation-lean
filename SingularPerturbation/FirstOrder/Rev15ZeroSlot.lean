import SingularPerturbation.FirstOrder.A1RightUxi
import SingularPerturbation.FirstOrder.A1UxiPhys
import SingularPerturbation.FirstOrder.Rev15Segment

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
theorem zero_slot_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ρ > 0, ∀ t : ℝ, ∀ ξ : ℝ, ξ ≤ 0 →
      P.stateLo + ρ ≤ UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0 ∧
      UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0 ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, hleft, -⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  refine ⟨min η ηp / 2, by positivity, ?_⟩
  intro t ξ hξ
  rw [UintFun_zero, show ubarM P φm E 0 = φm from by simp [ubarM],
    show QlayM P φm φp Qm Qp E 0 = Qm from by simp [QlayM]]
  have hl := hleft t (P.x0 t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  obtain ⟨hQpos, hQle⟩ := (q.L t).amplitude ξ hξ
  have hp := hp0 t
  have h1 : min η ηp / 2 ≤ η / 2 := by have := min_le_left η ηp; linarith
  have h2 : min η ηp / 2 ≤ ηp / 2 := by have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hl.1, hQpos, h1]
  · nlinarith [hl.2, hQle, hp.2, h2]
theorem zero_slot_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ρ > 0, ∀ t : ℝ, ∀ ξ : ℝ, 0 ≤ ξ →
      P.stateLo + ρ ≤ UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0 ∧
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0 ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, -, hright⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  refine ⟨min η ηp / 2, by positivity, ?_⟩
  intro t ξ hξ
  rw [UintFun_zero, show ubarP P φp E 0 = φp from by simp [ubarP],
    show QlayP P φm φp Qm Qp E 0 = Qp from by simp [QlayP]]
  have hr := hright t (P.x0 t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  obtain ⟨hQle, hQneg⟩ := (q.R t).amplitude ξ hξ
  have hp := hp0 t
  have h1 : min η ηp / 2 ≤ η / 2 := by have := min_le_left η ηp; linarith
  have h2 : min η ηp / 2 ≤ ηp / 2 := by have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hr.1, hQle, h2]
  · nlinarith [hr.2, hQneg, h1]
end DiplomPhysical.Pullback.Rev15
