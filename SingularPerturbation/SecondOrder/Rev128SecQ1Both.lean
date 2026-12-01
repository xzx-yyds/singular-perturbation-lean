import SingularPerturbation.SecondOrder.Rev128SecQ1BridgePlus

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
noncomputable def Q1cand (P : EquationData) (φm φp : Field) (q q' : ℝ) (E : ℝ) :
    Side → Family
  | .minus => fun ξ t p => Q1L P φm φp q q' E p ξ t
  | .plus => fun ξ t p => Q1R P φm φp q q' E p ξ t
theorem Q1cand_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hbdd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|))
    (hbdd' : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∀ side t, Q1cand P φm φp q q' E side 0 t p = -regular1 P φm φp E side (P.x0 t) t := by
  intro side
  cases side
  · exact Q1L_value i hq hq' hgap p hC hk hbdd
  · exact Q1R_value i hq hq' hgap p hC hk hbdd'
theorem Q1cand_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hbdd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|))
    (hbdd' : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∀ side ξ, ξ ∈ layerDomain side →
      Function.Periodic (fun t => Q1cand P φm φp q q' E side ξ t p) P.T := by
  intro side
  cases side
  · intro ξ hξ
    exact ((Q1L_jets i hq hq' hgap p hC hk hbdd).2.2.1 ξ hξ).1
  · intro ξ hξ
    exact ((Q1R_jets i hq hq' hgap p hC hk hbdd').2.2.1 ξ hξ).1
theorem Q1cand_decay (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hbdd : ∀ t ξ, ξ ≤ 0 →
      |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|))
    (hbdd' : ∀ t ξ, 0 ≤ ξ →
      |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∃ C' l : ℝ, 0 < C' ∧ 0 < l ∧ ∀ side ξ t, ξ ∈ layerDomain side →
      |Q1cand P φm φp q q' E side ξ t p| ≤ C' * Real.exp (-l * |ξ|) := by
  obtain ⟨C₁, hC₁, l₁, hl₁, hb₁⟩ := Q1L_decay (C := C) (k := k) i hq hq' hgap p hC hk hbdd
  obtain ⟨C₂, hC₂, l₂, hl₂, hb₂⟩ := Q1R_decay (C := C) (k := k) i hq hq' hgap p hC hk hbdd'
  refine ⟨max C₁ C₂, min l₁ l₂, lt_max_of_lt_left hC₁, lt_min hl₁ hl₂, ?_⟩
  intro side
  cases side
  · intro ξ t hξ
    have h := hb₁ t ξ hξ
    have h2 : |Q1L P φm φp q q' E p ξ t| ≤ C₁ * Real.exp (-l₁ * |ξ|) := by
      linarith [h, abs_nonneg (DiplomPhysical.Pullback.HalfLineResponse.leftV
        (Q1coef P φm φp q q' p) (Hfam (E := E) P φm φp q q' p)
        (dOne P φm φp E) ξ t)]
    have he : Real.exp (-l₁ * |ξ|) ≤ Real.exp (-(min l₁ l₂) * |ξ|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [abs_nonneg ξ, min_le_left l₁ l₂]
    calc |Q1cand P φm φp q q' E .minus ξ t p|
        ≤ C₁ * Real.exp (-l₁ * |ξ|) := h2
      _ ≤ max C₁ C₂ * Real.exp (-(min l₁ l₂) * |ξ|) := by
          refine mul_le_mul (le_max_left _ _) he (Real.exp_pos _).le
            (le_trans hC₁.le (le_max_left _ _))
  · intro ξ t hξ
    have h := hb₂ t ξ hξ
    have h2 : |Q1R P φm φp q q' E p ξ t| ≤ C₂ * Real.exp (-l₂ * |ξ|) := by
      linarith [h, abs_nonneg (DiplomPhysical.Pullback.HalfLineResponse.outwardV
        (Q1coefR P φm φp q q' p) (HfamP P φm φp q q' E p)
        (dOneP P φm φp E) ξ t)]
    have he : Real.exp (-l₂ * |ξ|) ≤ Real.exp (-(min l₁ l₂) * |ξ|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [abs_nonneg ξ, min_le_right l₁ l₂]
    calc |Q1cand P φm φp q q' E .plus ξ t p|
        ≤ C₂ * Real.exp (-l₂ * |ξ|) := h2
      _ ≤ max C₁ C₂ * Real.exp (-(min l₁ l₂) * |ξ|) := by
          refine mul_le_mul (le_max_right _ _) he (Real.exp_pos _).le
            (le_trans hC₂.le (le_max_right _ _))
theorem Q1_fixed_bridge (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    {r : ℝ} (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {C k : ℝ} (hC : 0 ≤ C)
    (hk : 0 < k)
    (hbdd : ∀ t s ξ, ξ ≤ 0 →
      |Hfam (E := E) P φm φp q q' (p₀ t) ξ s| ≤ C * Real.exp (-k * |ξ|))
    (hbdd' : ∀ t s ξ, 0 ≤ ξ →
      |HfamP P φm φp q q' E (p₀ t) ξ s| ≤ C * Real.exp (-k * ξ)) :
    ∀ side ξ t, ξ ∈ layerDomain side →
      fixedLayer1 P φm φp Qm Qp E side ξ t
        = Q1cand P φm φp q q' E side ξ t (p₀ t)
          + p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp side) ξ t (p₀ t) := by
  intro side
  cases side
  · intro ξ t hξ
    exact Q1_bridge_fixed_minus i hq hq' hgap hr hr0 qf hC hk t
      (fun s ξ hξ => hbdd t s ξ hξ) ξ hξ
  · intro ξ t hξ
    exact Q1_bridge_fixed_plus i hq hq' hgap hr hr0 qf hC hk t
      (fun s ξ hξ => hbdd' t s ξ hξ) ξ hξ
theorem Q1_fixed_bridge_exists (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    {r : ℝ} (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ side ξ t, ξ ∈ layerDomain side →
      fixedLayer1 P φm φp Qm Qp E side ξ t
        = Q1cand P φm φp q q' E side ξ t (p₀ t)
          + p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp side) ξ t (p₀ t) := by
  obtain ⟨B₁, hB₁, k₁, hk₁, hdec₁⟩ := Hfam_decay_minus i hq hq' hgap
  obtain ⟨B₂, hB₂, k₂, hk₂, hdec₂⟩ := HfamP_decay i hq hq' hgap
  refine ⟨max B₁ B₂, min k₁ k₂, lt_max_of_lt_left hB₁, lt_min hk₁ hk₂, ?_⟩
  have hbdd : ∀ t s ξ, ξ ≤ 0 →
      |Hfam (E := E) P φm φp q q' (p₀ t) ξ s| ≤ max B₁ B₂ * Real.exp (-(min k₁ k₂) * |ξ|) := by
    intro t s ξ hξ
    have h1 := hdec₁ s (p₀ t) ξ hξ
    have he : Real.exp (-k₁ * |ξ|) ≤ Real.exp (-(min k₁ k₂) * |ξ|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [abs_nonneg ξ, min_le_left k₁ k₂]
    calc |Hfam (E := E) P φm φp q q' (p₀ t) ξ s|
        ≤ B₁ * Real.exp (-k₁ * |ξ|) := h1
      _ ≤ max B₁ B₂ * Real.exp (-(min k₁ k₂) * |ξ|) := by
          refine mul_le_mul (le_max_left _ _) he (Real.exp_pos _).le
            (le_trans hB₁.le (le_max_left _ _))
  have hbdd' : ∀ t s ξ, 0 ≤ ξ →
      |HfamP P φm φp q q' E (p₀ t) ξ s| ≤ max B₁ B₂ * Real.exp (-(min k₁ k₂) * ξ) := by
    intro t s ξ hξ
    have h1 := hdec₂ s (p₀ t) ξ hξ
    rw [abs_of_nonneg hξ] at h1
    have he : Real.exp (-k₂ * ξ) ≤ Real.exp (-(min k₁ k₂) * ξ) := by
      apply Real.exp_le_exp.mpr
      nlinarith [min_le_right k₁ k₂]
    calc |HfamP P φm φp q q' E (p₀ t) ξ s|
        ≤ B₂ * Real.exp (-k₂ * ξ) := h1
      _ ≤ max B₁ B₂ * Real.exp (-(min k₁ k₂) * ξ) := by
          refine mul_le_mul (le_max_right _ _) he (Real.exp_pos _).le
            (le_trans hB₂.le (le_max_right _ _))
  exact Q1_fixed_bridge i hq hq' hgap hr hr0 qf (le_trans hB₁.le (le_max_left _ _))
    (lt_min hk₁ hk₂) hbdd hbdd'
end Rev128SecondOrderBarrier
