import SingularPerturbation.SecondOrder.Rev128SecQ2SourceInst

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
theorem centerBase_congr {D₁ D₂ : Pieces} (hO : D₁.outer2 = D₂.outer2) (hQ0 : D₁.Q0 = D₂.Q0)
    (hQ1 : D₁.Q1 = D₂.Q1) :
    centerBase P φm φp E D₁ side = centerBase P φm φp E D₂ side := by
  funext s ξ t p
  simp only [centerBase, regPoly, hO, hQ0, hQ1]
theorem scaledOp_congr {V₁ V₂ : ScaledFamily} (hV : V₁ = V₂) (s ξ t p : ℝ) :
    scaledOp P side p₀ V₁ s ξ t p = scaledOp P side p₀ V₂ s ξ t p := by
  rw [hV]
theorem q2Source_congr {D₁ D₂ : Pieces} (hO : D₁.outer2 = D₂.outer2) (hQ0 : D₁.Q0 = D₂.Q0)
    (hQ1 : D₁.Q1 = D₂.Q1) :
    q2Source P φm φp p₀ E D₁ side = q2Source P φm φp p₀ E D₂ side := by
  funext ξ t p
  simp only [q2Source, centerBase_congr hO hQ0 hQ1]
theorem layerLinearOp_congr {D₁ D₂ : Pieces} (hQ0 : D₁.Q0 = D₂.Q0) (Y : Family) :
    layerLinearOp P φm φp D₁ side Y = layerLinearOp P φm φp D₂ side Y := by
  funext ξ t p
  simp only [layerLinearOp, hQ0]
theorem q2Source_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    q2Source P φm φp p₀ E (piecesWithQ2 D Q2 p2 q1 delta) side
      = q2Source P φm φp p₀ E D side :=
  q2Source_congr rfl rfl rfl
theorem layerLinearOp_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) (Y : Family) :
    layerLinearOp P φm φp (piecesWithQ2 D Q2 p2 q1 delta) side Y
      = layerLinearOp P φm φp D side Y :=
  layerLinearOp_congr rfl Y
theorem centerBase_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) :
    centerBase P φm φp E (piecesWithQ2 D Q2 p2 q1 delta) side
      = centerBase P φm φp E D side :=
  centerBase_congr rfl rfl rfl
theorem Q2_source_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) {ξ t p : ℝ}
    (hY : layerLinearOp P φm φp D side (Q2 side) ξ t p
      = q2Source P φm φp p₀ E D side ξ t p) :
    layerLinearOp P φm φp (piecesWithQ2 D Q2 p2 q1 delta) side (Q2 side) ξ t p
      = q2Source P φm φp p₀ E (piecesWithQ2 D Q2 p2 q1 delta) side ξ t p := by
  rw [layerLinearOp_piecesWithQ2, q2Source_piecesWithQ2]
  exact hY
theorem Q2_source_limit_piecesWithQ2 (D : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ)
    (q1 : Side → ℝ → Family) (delta : ℝ) {ξ t p : ℝ}
    (h : Tendsto (fun s : ℝ => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p))) :
    Tendsto (fun s : ℝ => scaledOp P side p₀
        (centerBase P φm φp E (piecesWithQ2 D Q2 p2 q1 delta) side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-q2Source P φm φp p₀ E (piecesWithQ2 D Q2 p2 q1 delta) side ξ t p)) := by
  rw [centerBase_piecesWithQ2, q2Source_piecesWithQ2]
  exact h
theorem installed_source_facts_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (Q2 : Side → Family) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family)
    (delta : ℝ) :
    (∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < (c4StagePack i4 fixed).r_com →
        Tendsto (fun s : ℝ => scaledOp P side p₀
            (centerBase P φm φp E
              (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side) s ξ t p / s ^ 2)
          (𝓝[>] (0 : ℝ))
          (𝓝 (-q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side ξ t p))) ∧
    (∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < (c4StagePack i4 fixed).r_com →
        q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side ξ t p
          = S4fun P φm φp p₀
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side E (ξ, (t, p))) ∧
    (∀ side : Side, ContDiffOn ℝ 1
        (fun z : ℝ × (ℝ × ℝ) => q2Source P φm φp p₀ E
          (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side z.1 z.2.1 z.2.2)
        (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com)) ∧
    (∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < (c4StagePack i4 fixed).r_com →
        |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com →
        q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side ξ (t + P.T) p
          = q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side ξ t p) ∧
    (∃ B₂ k₂ : ℝ, 0 < B₂ ∧ 0 < k₂ ∧ ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < (c4StagePack i4 fixed).r_com →
        |q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side ξ t p|
            ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
          |familyT (q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side) ξ t p|
            ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
          |familyP (q2Source P φm φp p₀ E
            (piecesWithQ2 (instPieces i4 fixed remaining) Q2 p2 q1 delta) side) ξ t p|
            ≤ B₂ * Real.exp (-k₂ * |ξ|)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro side ξ t p hξ hp
    rw [q2Source_piecesWithQ2]
    exact Q2_source_limit_piecesWithQ2 _ _ _ _ _ (c4StagePack_Q2_source_limit i4 fixed remaining side ξ t p hξ hp)
  · intro side ξ t p hξ hp
    rw [q2Source_piecesWithQ2]
    exact c4StagePack_q2Source_eq_S4fun i4 fixed remaining side ξ t p hξ hp
  · intro side
    refine (c4StagePack_q2Source_contDiffOn_one (i4 := i4) (fixed := fixed) (remaining := remaining)
      side).congr (fun z _ => ?_)
    exact congrFun (congrFun (congrFun (q2Source_piecesWithQ2 (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) (side := side) (instPieces i4 fixed remaining) Q2 p2 q1 delta)
      z.1) z.2.1) z.2.2
  · intro side ξ t p hξ hp hpT
    rw [q2Source_piecesWithQ2]
    exact c4StagePack_q2Source_periodic i4 fixed remaining side ξ t p hξ hp hpT
  · obtain ⟨B₂, k₂, hB, hk, h⟩ := c4StagePack_exists_q2Source_tail3 i4 fixed remaining
    refine ⟨B₂, k₂, hB, hk, fun side ξ t p hξ hp => ?_⟩
    rw [q2Source_piecesWithQ2]
    exact h side ξ t p hξ hp
end Rev128SecondOrderBarrier
