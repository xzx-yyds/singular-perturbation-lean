import SingularPerturbation.SecondOrder.Rev128SecFinalNearJets

set_option autoImplicit false
open Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstMatch
open Rev127ReviewPlanSecondOrder Rev128SecondOrderBarrier
open scoped Topology

namespace SecondOrderExamples

private def blank : Pieces :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0,
    fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ => 0, fun _ => 0, 0⟩

variable {P : EquationData} {φm φp Qm Qp : Rev127ReviewPlanSecondOrder.Field}
    {p₀ : ℝ → ℝ} {E : ℝ}

noncomputable def installed (i4 : SecondBarrierInputsC4 P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) : Pieces := finalPieces i4 fixed blank

theorem same_representatives (i4 : SecondBarrierInputsC4 P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) (seed : Pieces) :
    finalPieces i4 fixed seed = installed i4 fixed := by
  cases seed
  rfl

theorem endpoints_and_source (i4 : SecondBarrierInputsC4 P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) (sm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ side t p, |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∀ σ ∈ ({-1, 1} : Set ℝ),
      (installed i4 fixed).q1 side σ 0 t p = 0 ∧
      HasDerivWithinAt (fun ξ => (installed i4 fixed).q1 side σ ξ t p)
        (familyXi (layerDomain side) ((installed i4 fixed).q1 side σ) 0 t p) (layerDomain side) 0 ∧
      Tendsto (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E (installed i4 fixed) side σ) s 0 t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E (installed i4 fixed) side σ) s 0 t p) / s ^ 3)
        (𝓝[>] (0 : ℝ)) (𝓝 (-σ * q1Source P φm φp Qm Qp p₀ E (installed i4 fixed) side σ 0 t p)) := by
  obtain ⟨C, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed blank sm
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro side t p hp σ hσ
  have hz : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  exact ⟨(L.family_boundary side t p hp).2.2.2 σ hσ,
    (L.family_class side).2.2.2.2 σ hσ |>.has_xi 0 t p hz hp,
    L.q1_source_limit side 0 t p σ hz hp hσ⟩

theorem both_slope_jumps (i4 : SecondBarrierInputsC4 P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) (sm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ t,
    let J := fun σ =>
      derivWithin (fun x => barrier P φm φp Qm Qp p₀ E (installed i4 fixed) σ s x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => barrier P φm φp Qm Qp p₀ E (installed i4 fixed) σ s x t) (Iio (P.x0 t)) (P.x0 t)
    s / 2 ≤ J (-1) ∧ J 1 ≤ -s / 2 := by
  obtain ⟨a, ha, hlo⟩ := finalPieces_jump_lower i4 fixed blank sm
  obtain ⟨b, hb, hhi⟩ := finalPieces_jump_upper i4 fixed blank sm
  exact ⟨min a b, lt_min ha hb, fun s hs h t =>
    ⟨hlo s hs (h.trans_le (min_le_left a b)) t, hhi s hs (h.trans_le (min_le_right a b)) t⟩⟩

end SecondOrderExamples
