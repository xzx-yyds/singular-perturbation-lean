import SingularPerturbation.SecondOrder.Rev128SecFinalOrder

set_option autoImplicit false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem finalPieces_levels_half_tube
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ min 1 E ∧ ∀ s, 0 < s → s < s₀ → ∀ t σ,
      σ ∈ ({-1, 1} : Set ℝ) →
      |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| ≤
        (c4StagePack i4 fixed).r_com / 2 := by
  obtain ⟨B1, hB1, hb1⟩ := DiplomPhysical.Pullback.ProtoR18.physLevel_abs_bound
    i4.toInputs fixed
  obtain ⟨B2, hB2, hb2⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num)
    (c4StagePack_p2_c1 i4 fixed (finalRemaining i4 fixed remaining))
    (c4StagePack_p2_periodic i4 fixed (finalRemaining i4 fixed remaining))
  obtain ⟨s₀, hs₀, hs₀E, h⟩ := levels_in_tube_of_bounds
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (finalPieces i4 fixed remaining) i4.toInputs.hE
    (half_pos (c4StagePack i4 fixed).pos.2.2.1)
    (fun t => by simpa only [p1, ← DiplomPhysical.Pullback.ProtoR12.physLevel_eq_physicalLevel] using hb1 t)
    hb2
  exact ⟨s₀, hs₀, hs₀E, fun s hs hs₀s t σ hσ => (h s hs hs₀s t σ hσ).le⟩
theorem finalAssembledSide_interface
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s (P.x0 t) t =
      level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) := by
  let D := finalPieces i4 fixed remaining
  let q := level P φm φp Qm Qp E D σ s t (p₀ t)
  have hx : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact interface_mem_left i4.toSimple t
    | plus => exact interface_mem_right i4.toSimple t
  have hχ : D.chi side (P.x0 t) t = 1 := L.cutoff_near side _ _ hx (by
    simp only [sub_self, abs_zero]
    exact (c4StagePack i4 fixed).pos.2.2.2.1.le)
  have hQ0 := L.Q0_boundary side t q hp
  have hb := L.family_boundary side t q hp
  have hq1 := hb.2.2.2 σ hσ
  simp only [assembledSide, regPoly, xi, sub_self, zero_div]
  rw [hχ, hQ0, hb.1, hb.2.1, hb.2.2.1, hq1]
  simp only [outer]
  ring
theorem finalRegular1_outer_anchor
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) (t : ℝ) :
    regular1 P φm φp E side (outerEndpoint side) t = 0 := by
  cases side with
  | minus =>
    change DiplomPhysical.Pullback.ProtoR23.regM P φm E (-1) t = 0
    rw [regM_eq_physical]
    exact (physical_anchors (corrA P φm E) (corrW P φm E)
      (corrH P φm E) (-1) P.x0 t
      (x0_sub_neg_one_ne i4.toInputs.h.geometry.interface_inside t)).1
  | plus =>
    change DiplomPhysical.Pullback.ProtoR23.regP P φp E 1 t = 0
    rw [regP_eq_physical]
    exact (physical_anchors (corrAp P φp E) (corrWp P φp E)
      (corrHp P φp E) 1 P.x0 t
      (x0_sub_one_ne i4.toInputs.h.geometry.interface_inside t)).1
theorem finalAssembledSide_outerEndpoint
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s t : ℝ) :
    assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s
      (outerEndpoint side) t = outer φm φp side (outerEndpoint side) t + σ * s ^ 2 := by
  let D := finalPieces i4 fixed remaining
  have hr := finalRegular1_outer_anchor i4 side t
  have h2 := L.outer2_boundary t
  have hχ := L.cutoff_outer t
  have hm := mu_boundary i4.toSimple t
  cases side with
  | minus =>
    change regular1 P φm φp E .minus (-1) t = 0 at hr
    have hm' : D.mu .minus (-1) t = 1 := hm.1
    simp only [assembledSide, regPoly, outerEndpoint]
    rw [hr, h2.1, hχ.1, hm']
    ring
  | plus =>
    change regular1 P φm φp E .plus 1 t = 0 at hr
    have hm' : D.mu .plus 1 t = 1 := hm.2
    simp only [assembledSide, regPoly, outerEndpoint]
    rw [hr, h2.2, hχ.2, hm']
    ring
theorem finalConvexState_eq_assembledSide
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (σ s x t : ℝ) (hs : s ≠ 0) :
    finalConvexState P φm φp Qm Qp p₀ E D side σ 1 s (xi P s x t) t
      (level P φm φp Qm Qp E D σ s t (p₀ t)) (D.chi side x t) =
      assembledSide P φm φp Qm Qp p₀ E D side σ s x t := by
  simp only [finalConvexState, assembledSide, regPoly]
  rw [x0_add_mul_xi hs]
  ring
theorem finalPieces_barrier_range
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ min 1 E ∧ ∀ s, 0 < s → s < s₀ → ∀ σ,
      σ ∈ ({-1, 1} : Set ℝ) →
      StateRangeOn P (barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) σ s)
        closedStrip := by
  obtain ⟨s₁, hs₁, hs₁E, hlevel⟩ := finalPieces_levels_half_tube i4 fixed remaining
  obtain ⟨δ₂, s₂, hδ₂, hs₂, hstate⟩ := finalPieces_exists_state_margin i4 fixed remaining hm
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  let s₀ := min s₁ s₂
  have hs₀ : 0 < s₀ := lt_min hs₁ hs₂
  have hs₀E : s₀ ≤ min 1 E := (min_le_left _ _).trans hs₁E
  refine ⟨s₀, hs₀, hs₀E, ?_⟩
  intro s hs hs₀s σ hσ z hz
  have hs₁' : s < s₁ := hs₀s.trans_le (min_le_left _ _)
  have hs₂' : s < s₂ := hs₀s.trans_le (min_le_right _ _)
  by_cases hside : z.1 ≤ P.x0 z.2
  · let side := Side.minus
    have hx : (z.1, z.2) ∈ sideDomain P side := ⟨hz.1.1, hside⟩
    have hχ := L.cutoff_range side z hx
    have h := hstate side σ 1 s s (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2))
      ((finalPieces i4 fixed remaining).chi side z.1 z.2)
      hσ (by simp) hχ hs.le (le_refl s) hs hs₂'
      (xi_mem_layerDomain_minus hs hside) (hlevel s hs hs₁' z.2 σ hσ) (by
        rw [x0_add_mul_xi hs.ne']
        exact hx)
    have heq := finalConvexState_eq_assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) side σ s z.1 z.2 hs.ne'
    have hval : finalConvexState P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
        side σ 1 s (xi P s z.1 z.2) z.2
        (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2))
        ((finalPieces i4 fixed remaining).chi side z.1 z.2) ∈ Icc P.stateLo P.stateHi := by
      constructor <;> nlinarith [h.1, h.2]
    rw [heq] at hval
    simpa only [barrier, hside, ite_true] using hval
  · let side := Side.plus
    have hle : P.x0 z.2 ≤ z.1 := le_of_not_ge hside
    have hx : (z.1, z.2) ∈ sideDomain P side := ⟨hle, hz.1.2⟩
    have hχ := L.cutoff_range side z hx
    have h := hstate side σ 1 s s (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2))
      ((finalPieces i4 fixed remaining).chi side z.1 z.2)
      hσ (by simp) hχ hs.le (le_refl s) hs hs₂'
      (xi_mem_layerDomain_plus hs hle) (hlevel s hs hs₁' z.2 σ hσ) (by
        rw [x0_add_mul_xi hs.ne']
        exact hx)
    have heq := finalConvexState_eq_assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) side σ s z.1 z.2 hs.ne'
    have hval : finalConvexState P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
        side σ 1 s (xi P s z.1 z.2) z.2
        (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2))
        ((finalPieces i4 fixed remaining).chi side z.1 z.2) ∈ Icc P.stateLo P.stateHi := by
      constructor <;> nlinarith [h.1, h.2]
    rw [heq] at hval
    simpa only [barrier, hside, ite_false] using hval
end Rev128SecondOrderBarrier
