import SingularPerturbation.SecondOrder.Rev128SecFinalStateBounds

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
theorem finalQ0_mem_minus
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {ξ t q : ℝ} (hξ : ξ ≤ 0)
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    (finalPieces i4 fixed remaining).Q0 .minus ξ t q ∈
      Ioc 0 (q - outer φm φp .minus (P.x0 t) t) := by
  have ht := (instLaws i4 fixed remaining).tube_inside t q hq
  change Q0cand P φm φp .minus ξ t q ∈ _
  have hpos := (famCoreM i4.toSimple t).famQ0_mem ⟨ht.1, ht.2⟩ hξ
  have hle := (famCoreM i4.toSimple t).famQ0_le ⟨ht.1, ht.2⟩ hξ
  exact ⟨hpos.1, by simpa only [Q0cand, outer] using hle⟩
theorem finalQ0_mem_plus
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {ξ t q : ℝ} (hξ : 0 ≤ ξ)
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    (finalPieces i4 fixed remaining).Q0 .plus ξ t q ∈
      Ico (q - outer φm φp .plus (P.x0 t) t) 0 := by
  have ht := (instLaws i4 fixed remaining).tube_inside t q hq
  change φm (P.x0 t) t < q ∧ q < φp (P.x0 t) t at ht
  have hp' : -q ∈ Ioo (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) := by
    constructor
    · linarith [ht.2]
    · linarith [ht.1]
  have hmem := (famCoreP i4.toSimple t).famQ0_mem (p := -q) (ξ := -ξ) hp' (by linarith)
  have hle := (famCoreP i4.toSimple t).famQ0_le (p := -q) (ξ := -ξ) hp' (by linarith)
  change -famQ0 (reflCoeff (sideCoeff P .plus t))
    (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-ξ) (-q) ∈ _
  simp only [outer] at hmem hle ⊢
  constructor <;> linarith [hmem.1, hle]
theorem finalQ0_convex_margin
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {η ξ t q θ : ℝ}
    (hη : 0 < η) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com)
    (heM : P.stateLo + η ≤ traceM P φm t ∧ traceM P φm t ≤ P.stateHi - η)
    (heP : P.stateLo + η ≤ traceP P φp t ∧ traceP P φp t ≤ P.stateHi - η)
    (hqm : traceM P φm t + η ≤ q) (hqp : q ≤ traceP P φp t - η) :
    P.stateLo + η ≤ outer φm φp side (P.x0 t) t +
      θ * (finalPieces i4 fixed remaining).Q0 side ξ t q ∧
    outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q ≤
      P.stateHi - η := by
  have hθ0 := hθ.1
  have hθ1 := hθ.2
  simp only [traceM, traceP] at hqm hqp
  cases side with
  | minus =>
    have he : P.stateLo + η ≤ outer φm φp .minus (P.x0 t) t ∧
      outer φm φp .minus (P.x0 t) t ≤ P.stateHi - η := heM
    have hQ := finalQ0_mem_minus i4 fixed remaining hξ hq
    have hmul0 : 0 ≤ θ * (finalPieces i4 fixed remaining).Q0 .minus ξ t q :=
      mul_nonneg hθ0 hQ.1.le
    have hmul1 : θ * (finalPieces i4 fixed remaining).Q0 .minus ξ t q ≤
        θ * (q - outer φm φp .minus (P.x0 t) t) :=
      mul_le_mul_of_nonneg_left hQ.2 hθ0
    have hconv : (1 - θ) * outer φm φp .minus (P.x0 t) t + θ * q ≤ P.stateHi - η := by
      have h1 : 0 ≤ (1 - θ) * (P.stateHi - η - outer φm φp .minus (P.x0 t) t) :=
        mul_nonneg (by linarith) (by linarith [he.2])
      have h2 : 0 ≤ θ * (P.stateHi - η - q) :=
        mul_nonneg hθ0 (by simp only [traceP] at heP hqp; linarith [heP.2, hqp])
      nlinarith
    simp only [outer] at he hmul0 hmul1 ⊢
    constructor
    · linarith
    · calc
        φm (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 .minus ξ t q
            ≤ (1 - θ) * φm (P.x0 t) t + θ * q := by nlinarith
        _ ≤ P.stateHi - η := hconv
  | plus =>
    have he : P.stateLo + η ≤ outer φm φp .plus (P.x0 t) t ∧
      outer φm φp .plus (P.x0 t) t ≤ P.stateHi - η := heP
    have hQ := finalQ0_mem_plus i4 fixed remaining hξ hq
    have hmul0 : θ * (finalPieces i4 fixed remaining).Q0 .plus ξ t q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ0 hQ.2.le
    have hmul1 : θ * (q - outer φm φp .plus (P.x0 t) t) ≤
        θ * (finalPieces i4 fixed remaining).Q0 .plus ξ t q :=
      mul_le_mul_of_nonneg_left hQ.1 hθ0
    have hconv : P.stateLo + η ≤
        (1 - θ) * outer φm φp .plus (P.x0 t) t + θ * q := by
      have h1 : 0 ≤ (1 - θ) * (outer φm φp .plus (P.x0 t) t - (P.stateLo + η)) :=
        mul_nonneg (by linarith) (by linarith [he.1])
      have h2 : 0 ≤ θ * (q - (P.stateLo + η)) :=
        mul_nonneg hθ0 (by simp only [traceM] at heM hqm; linarith [heM.1, hqm])
      nlinarith
    simp only [outer] at he hmul0 hmul1 ⊢
    constructor
    · calc
        P.stateLo + η ≤ (1 - θ) * φp (P.x0 t) t + θ * q := hconv
        _ ≤ φp (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 .plus ξ t q := by nlinarith
    · linarith
theorem finalOuterSlope_bounded
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ sideDomain P side,
      |Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) z.1 z.2| ≤ B := by
  apply exists_abs_bound_on_closedSide_periodic i4.toSimple side
  · have hc := (direction_smooth (n := 2) (uniqueDiff_sideDomain i4.toSimple side)
      (outer_contDiffOn_three i4.toSimple side) (1, 0)).continuousOn
    refine hc.congr (fun z hz => ?_)
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple
      (outer_contDiffOn_three i4.toSimple side |>.of_le (by norm_num)) hzI).symm
  · have hp := direction_side_periodic (F := Function.uncurry (outer φm φp side))
      i4.toSimple side (fun z hz => outer_periodicT i4.toSimple side z hz) (1, 0)
    intro z hz
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    have hzT : (z.1, z.2 + P.T) ∈ sideDomain P side :=
      (sideDomain_shift i4.toInputs.h.geometry.interface_periodic side z).2 hz
    have hzTI : z.1 ∈ sideInterval P side (z.2 + P.T) := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) (z.2 + P.T)]
      exact hzT
    calc
      _ = direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)
          (z.1, z.2 + P.T) :=
        (sideDx_eq_dir2 i4.toSimple (outer_contDiffOn_three i4.toSimple side |>.of_le (by norm_num)) hzTI).symm
      _ = direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) z := hp z hz
      _ = _ := sideDx_eq_dir2 i4.toSimple
        (outer_contDiffOn_three i4.toSimple side |>.of_le (by norm_num)) hzI
theorem finalOuter_sub_interface_abs_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side)
    {B x t : ℝ}
    (hB : ∀ z ∈ sideDomain P side,
      |Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) z.1 z.2| ≤ B)
    (hx : (x, t) ∈ sideDomain P side) :
    |outer φm φp side x t - outer φm φp side (P.x0 t) t| ≤ B * |x - P.x0 t| := by
  have hxI : x ∈ sideInterval P side t := by
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hx
  have hyI : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (t := t) (i4.toInputs.h.geometry.interface_inside t)
  have hdiff : DifferentiableOn ℝ (fun y => outer φm φp side y t) (sideInterval P side t) :=
    (slice_contDiffOn (outer_contDiffOn_three i4.toSimple side)).differentiableOn (by norm_num)
  have hb : ∀ y ∈ sideInterval P side t,
      ‖derivWithin (fun z => outer φm φp side z t) (sideInterval P side t) y‖ ≤ B := by
    intro y hy
    have hyD : (y, t) ∈ sideDomain P side := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) t] at hy
      exact hy
    exact hB (y, t) hyD
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hb
    (sideInterval_convex side t) hyI hxI
  simpa only [Real.norm_eq_abs] using h
theorem final_exp_tail_le
    {C κ η M ξ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hη : 0 < η)
    (hM : Real.log (1 + 4 * C / η) / κ ≤ M) (hξ : M ≤ |ξ|) :
    C * Real.exp (-κ * |ξ|) ≤ η / 4 := by
  let A := 1 + 4 * C / η
  have hA : 0 < A := by dsimp [A]; positivity
  have hkξ : Real.log A ≤ κ * |ξ| := by
    have h1 : Real.log A ≤ κ * M := by
      have h := (div_le_iff₀ hκ).mp (by simpa [A] using hM)
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hξ hκ.le)
  have he : Real.exp (-κ * |ξ|) ≤ 1 / A := by
    rw [show -κ * |ξ| = -(κ * |ξ|) by ring, Real.exp_neg]
    have hpos := Real.exp_pos (κ * |ξ|)
    have hle : A ≤ Real.exp (κ * |ξ|) := by
      rw [← Real.exp_log hA]
      exact Real.exp_le_exp.mpr hkξ
    simpa only [one_div] using one_div_le_one_div_of_le hA hle
  have hCA : C / A ≤ η / 4 := by
    rw [div_le_iff₀ hA]
    have hηA : η ≤ η * A := by
      have hAC : 1 ≤ A := by
        have hnn : 0 ≤ 4 * C / η := by positivity
        dsimp [A]
        linarith
      exact (le_mul_of_one_le_right hη.le hAC)
    dsimp [A] at hηA ⊢
    field_simp
    nlinarith
  calc
    C * Real.exp (-κ * |ξ|) ≤ C * (1 / A) :=
      mul_le_mul_of_nonneg_left he hC.le
    _ = C / A := by ring
    _ ≤ η / 4 := hCA
theorem finalPieces_value_tail
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) {ξ t q : ℝ} (hξ : ξ ∈ layerDomain side)
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |(finalPieces i4 fixed remaining).Q0 side ξ t q| ≤ Ctail * Real.exp (-κ * |ξ|) ∧
    |(finalPieces i4 fixed remaining).Q1 side ξ t q| ≤ Ctail * Real.exp (-κ * |ξ|) ∧
    |(finalPieces i4 fixed remaining).Q2 side ξ t q| ≤ Ctail * Real.exp (-κ * |ξ|) ∧
    |(finalPieces i4 fixed remaining).q0 side ξ t q| ≤ Ctail * Real.exp (-κ * |ξ|) := by
  have h0 := (L.family_tail side ξ t q hξ hq).1 0 0 0 (by omega)
  have h1 := (L.family_tail side ξ t q hξ hq).2.1 0 0 0 (by omega)
  have h2 := (L.family_tail side ξ t q hξ hq).2.2.1 0 0 0 (by omega) (by omega)
  have h3 := L.q0_tail side ξ t q hξ hq 0 0 0 (by omega) (by omega)
  simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero] using And.intro h0
    (And.intro h1 (And.intro h2 h3))
theorem finalPieces_q1_value_tail
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) {σ ξ t q : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |(finalPieces i4 fixed remaining).q1 side σ ξ t q| ≤ Ctail * Real.exp (-κ * |ξ|) := by
  have h := (L.family_tail side ξ t q hξ hq).2.2.2 σ hσ 0 0 0 (by omega) (by omega)
  simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero] using h
noncomputable def finalConvexState
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (σ τ r ξ t q θ : ℝ) : ℝ :=
  let X := P.x0 t + r * ξ
  outer φm φp side X t + r * regular1 P φm φp E side X t + r ^ 2 * D.outer2 side X t +
    σ * r ^ 2 * D.mu side X t +
    θ * (D.Q0 side ξ t q + r * D.Q1 side ξ t q +
      r ^ 2 * (D.Q2 side ξ t q + σ * D.q0 side ξ t q) +
      σ * τ * r ^ 3 * D.q1 side σ ξ t q)
theorem finalConvexState_sub_outer
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (σ τ r ξ t q θ : ℝ) :
    finalConvexState P φm φp Qm Qp p₀ E D side σ τ r ξ t q θ -
        outer φm φp side (P.x0 t + r * ξ) t =
      r * regular1 P φm φp E side (P.x0 t + r * ξ) t + r ^ 2 * D.outer2 side (P.x0 t + r * ξ) t +
        σ * r ^ 2 * D.mu side (P.x0 t + r * ξ) t +
        θ * (D.Q0 side ξ t q + r * D.Q1 side ξ t q +
          r ^ 2 * (D.Q2 side ξ t q + σ * D.q0 side ξ t q) +
          σ * τ * r ^ 3 * D.q1 side σ ξ t q) := by
  simp only [finalConvexState]
  ring
theorem finalConvexState_sub_center
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (σ τ r ξ t q θ : ℝ) :
    finalConvexState P φm φp Qm Qp p₀ E D side σ τ r ξ t q θ -
        (outer φm φp side (P.x0 t) t + θ * D.Q0 side ξ t q) =
      (outer φm φp side (P.x0 t + r * ξ) t - outer φm φp side (P.x0 t) t) +
        r * regular1 P φm φp E side (P.x0 t + r * ξ) t + r ^ 2 * D.outer2 side (P.x0 t + r * ξ) t +
        σ * r ^ 2 * D.mu side (P.x0 t + r * ξ) t +
        θ * (r * D.Q1 side ξ t q + r ^ 2 * (D.Q2 side ξ t q + σ * D.q0 side ξ t q) +
          σ * τ * r ^ 3 * D.q1 side σ ξ t q) := by
  simp only [finalConvexState]
  ring
theorem finalPieces_exists_state_margin
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ δ₂ s₂ : ℝ, 0 < δ₂ ∧ 0 < s₂ ∧
      ∀ (side : Side) (σ τ r s ξ t q θ : ℝ), σ ∈ ({-1, 1} : Set ℝ) →
        τ ∈ Icc (0 : ℝ) 1 → θ ∈ Icc (0 : ℝ) 1 → 0 ≤ r → r ≤ s → 0 < s → s < s₂ →
        ξ ∈ layerDomain side → |q - p₀ t| ≤ (c4StagePack i4 fixed).r_com / 2 →
        (P.x0 t + r * ξ, t) ∈ sideDomain P side →
        P.stateLo + δ₂ ≤ finalConvexState P φm φp Qm Qp p₀ E
          (finalPieces i4 fixed remaining) side σ τ r ξ t q θ ∧
        finalConvexState P φm φp Qm Qp p₀ E
          (finalPieces i4 fixed remaining) side σ τ r ξ t q θ ≤ P.stateHi - δ₂ := by
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  obtain ⟨η₀, hη₀, hmM, hmP⟩ := DiplomPhysical.Pullback.Rev15.uniform_margin_traces
    i4.toInputs hm
  let S := c4StagePack i4 fixed
  let ηq := min (3 * S.q / 4) (3 * S.q' / 4)
  let η := min η₀ ηq
  have hηq : 0 < ηq := lt_min (by positivity [S.pos.1]) (by positivity [S.pos.2.1])
  have hη : 0 < η := lt_min hη₀ hηq
  let M := max 1 (Real.log (1 + 4 * Ctail / η) / κ)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMlog : Real.log (1 + 4 * Ctail / η) / κ ≤ M := le_max_right _ _
  obtain ⟨V, hV0, hV⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .minus
    (F := Function.uncurry (regular1 P φm φp E .minus))
    (regular1_contDiffOn_one_closed i4.toSimple).continuousOn (finalRegular1_periodic i4.toSimple .minus)
  obtain ⟨Vp, hVp0, hVp⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .plus
    (F := Function.uncurry (regular1 P φm φp E .plus))
    (regular1_contDiffOn_one_closed i4.toSimple).continuousOn (finalRegular1_periodic i4.toSimple .plus)
  obtain ⟨U, hU0, hU⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .minus
    (F := Function.uncurry (outer2Frozen P φm φp E .minus))
    (outer2Frozen_contDiffOn_one_closed i4.toSimple).continuousOn
    (fun z hz => outer2Frozen_periodic i4.toSimple .minus z.1 z.2 hz)
  obtain ⟨Up, hUp0, hUp⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .plus
    (F := Function.uncurry (outer2Frozen P φm φp E .plus))
    (outer2Frozen_contDiffOn_one_closed i4.toSimple).continuousOn
    (fun z hz => outer2Frozen_periodic i4.toSimple .plus z.1 z.2 hz)
  obtain ⟨N, hN0, hN⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .minus
    (F := Function.uncurry (muSide P φm φp E .minus))
    (muSide_contDiffOn_two_closed i4.toSimple .minus).continuousOn
    (fun z hz => mu_periodic i4.toSimple .minus z.1 z.2 hz)
  obtain ⟨Np, hNp0, hNp⟩ := exists_abs_bound_on_closedSide_periodic i4.toSimple .plus
    (F := Function.uncurry (muSide P φm φp E .plus))
    (muSide_contDiffOn_two_closed i4.toSimple .plus).continuousOn
    (fun z hz => mu_periodic i4.toSimple .plus z.1 z.2 hz)
  obtain ⟨Fm, hFm0, hFm⟩ := finalOuterSlope_bounded i4 .minus
  obtain ⟨Fp, hFp0, hFp⟩ := finalOuterSlope_bounded i4 .plus
  let V' := max V Vp
  let U' := max U Up
  let N' := max N Np
  let F' := max Fm Fp
  let Bst := V' + U' + N' + 4 * Ctail
  have hV' : 0 ≤ V' := le_max_of_le_left hV0
  have hU' : 0 ≤ U' := le_max_of_le_left hU0
  have hN' : 0 ≤ N' := le_max_of_le_left hN0
  have hF' : 0 ≤ F' := le_max_of_le_left hFm0
  have hBst : 0 ≤ Bst := by dsimp [Bst]; positivity
  let s₂ := min 1 (η / (4 * (F' * M + Bst + 1)))
  have hden : 0 < 4 * (F' * M + Bst + 1) := by positivity
  have hs₂ : 0 < s₂ := lt_min zero_lt_one (div_pos hη hden)
  refine ⟨η / 2, s₂, half_pos hη, hs₂, ?_⟩
  intro side σ τ r s ξ t q θ hσ hτ hθ hr0 hrs hs0 hs₂s hξ hq hx
  have hr₂ : r < s₂ := lt_of_le_of_lt hrs hs₂s
  have hr1 : r ≤ 1 := (hr₂.trans_le (min_le_left _ _)).le
  have hrwin : r * (F' * M + Bst + 1) < η / 4 := by
    have h := (lt_of_le_of_lt hrs hs₂s).trans_le (min_le_right _ _)
    have hpos : 0 < F' * M + Bst + 1 := by positivity
    rw [lt_div_iff₀ hden] at h
    nlinarith
  have hqopen : |q - p₀ t| < S.r_com :=
    lt_of_le_of_lt hq (half_lt_self S.pos.2.2.1)
  have hqv := finalPieces_value_tail i4 fixed remaining L side hξ hqopen
  have hq1v := finalPieces_q1_value_tail i4 fixed remaining L side hσ hξ hqopen
  have hσabs : |σ| = 1 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl <;> simp
  have hθ0 := hθ.1
  have hθ1 := hθ.2
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hexp : 0 ≤ Ctail * Real.exp (-κ * |ξ|) := mul_nonneg hC.le (Real.exp_pos _).le
  have hEC : Ctail * Real.exp (-κ * |ξ|) ≤ Ctail := by
    have he : Real.exp (-κ * |ξ|) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      rw [show -κ * |ξ| = -(κ * |ξ|) by ring]
      exact neg_nonpos.mpr (mul_nonneg hκ.le (abs_nonneg ξ))
    simpa using mul_le_mul_of_nonneg_left he hC.le
  have hqM : traceM P φm t + η ≤ q := by
    have hg := (S.gap t).1
    have habs := abs_le.mp hq
    have hηq' : η ≤ 3 * S.q / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hrq : S.r_com / 2 ≤ S.q / 4 := by
      have := S.radius_le.trans (min_le_left _ _)
      linarith
    dsimp [S] at hg habs hrq ⊢
    nlinarith
  have hqP : q ≤ traceP P φp t - η := by
    have hg := (S.gap t).2
    have habs := abs_le.mp hq
    have hηq' : η ≤ 3 * S.q' / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hrq : S.r_com / 2 ≤ S.q' / 4 := by
      have := S.radius_le.trans (min_le_right _ _)
      linarith
    dsimp [S] at hg habs hrq ⊢
    nlinarith
  by_cases hlarge : M ≤ |ξ|
  · have hsmall : Ctail * Real.exp (-κ * |ξ|) ≤ η / 4 :=
      final_exp_tail_le hC hκ hη hMlog hlarge
    have hbase : P.stateLo + η ≤ outer φm φp side (P.x0 t + r * ξ) t ∧
        outer φm φp side (P.x0 t + r * ξ) t ≤ P.stateHi - η := by
      cases side with
      | minus =>
        have h : P.stateLo + η₀ ≤ outer φm φp .minus (P.x0 t + r * ξ) t ∧
            outer φm φp .minus (P.x0 t + r * ξ) t ≤ P.stateHi - η₀ :=
          hmM t (P.x0 t + r * ξ) hx
        exact ⟨(add_le_add_right (min_le_left η₀ ηq) _).trans h.1,
          h.2.trans (sub_le_sub_left (min_le_left η₀ ηq) _)⟩
      | plus =>
        have h : P.stateLo + η₀ ≤ outer φm φp .plus (P.x0 t + r * ξ) t ∧
            outer φm φp .plus (P.x0 t + r * ξ) t ≤ P.stateHi - η₀ :=
          hmP t (P.x0 t + r * ξ) hx
        exact ⟨(add_le_add_right (min_le_left η₀ ηq) _).trans h.1,
          h.2.trans (sub_le_sub_left (min_le_left η₀ ηq) _)⟩
    have hstate : finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        outer φm φp side (P.x0 t + r * ξ) t =
        r * regular1 P φm φp E side (P.x0 t + r * ξ) t +
        r ^ 2 * (finalPieces i4 fixed remaining).outer2 side (P.x0 t + r * ξ) t +
        σ * r ^ 2 * (finalPieces i4 fixed remaining).mu side (P.x0 t + r * ξ) t +
        θ * ((finalPieces i4 fixed remaining).Q0 side ξ t q +
          r * (finalPieces i4 fixed remaining).Q1 side ξ t q +
          r ^ 2 * ((finalPieces i4 fixed remaining).Q2 side ξ t q +
            σ * (finalPieces i4 fixed remaining).q0 side ξ t q) +
          σ * τ * r ^ 3 * (finalPieces i4 fixed remaining).q1 side σ ξ t q) := by
      exact finalConvexState_sub_outer P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ
    have hv : |regular1 P φm φp E side (P.x0 t + r * ξ) t| ≤ V' := by
      cases side with
      | minus => exact (hV _ hx).trans (le_max_left _ _)
      | plus => exact (hVp _ hx).trans (le_max_right _ _)
    have hu : |(finalPieces i4 fixed remaining).outer2 side (P.x0 t + r * ξ) t| ≤ U' := by
      cases side with
      | minus => exact (hU _ hx).trans (le_max_left _ _)
      | plus => exact (hUp _ hx).trans (le_max_right _ _)
    have hn : |(finalPieces i4 fixed remaining).mu side (P.x0 t + r * ξ) t| ≤ N' := by
      cases side with
      | minus => exact (hN _ hx).trans (le_max_left _ _)
      | plus => exact (hNp _ hx).trans (le_max_right _ _)
    have herr : |finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        outer φm φp side (P.x0 t + r * ξ) t| ≤ η / 2 := by
      rw [hstate]
      have hbound := finalFar_error_bound (V := V') (U := U') (N := N') (C := Ctail)
        (E := Ctail * Real.exp (-κ * |ξ|)) hr0 hr1 hσabs hθ0 hθ1 hτ0 hτ1 hv hu hn
        hqv.1 hqv.2.1 hqv.2.2.1 hqv.2.2.2 hq1v hexp hEC
      calc
        _ ≤ r * (V' + U' + N' + 4 * Ctail) + Ctail * Real.exp (-κ * |ξ|) := hbound
        _ ≤ η / 2 := by
          have hrr : r * (V' + U' + N' + 4 * Ctail) ≤
              r * (F' * M + Bst + 1) := by
            apply mul_le_mul_of_nonneg_left _ hr0
            dsimp [Bst]
            nlinarith only [hF', hM.le]
          dsimp [Bst] at hrwin
          nlinarith only [hrwin, hsmall, hrr]
    constructor
    · have hlo := neg_abs_le (finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        outer φm φp side (P.x0 t + r * ξ) t)
      nlinarith only [hlo, herr, hbase.1]
    · have hhi := le_abs_self (finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        outer φm φp side (P.x0 t + r * ξ) t)
      nlinarith only [hhi, herr, hbase.2]
  · have hbounded : |ξ| ≤ M := le_of_not_ge hlarge
    have houter : |outer φm φp side (P.x0 t + r * ξ) t -
        outer φm φp side (P.x0 t) t| ≤ F' * (r * M) := by
      have hsub := finalOuter_sub_interface_abs_le i4 side (B := F') (fun z hz => ?_) hx
      · calc
          _ ≤ F' * |r * ξ| := by simpa only [add_sub_cancel_left] using hsub
          _ = F' * (r * |ξ|) := by rw [abs_mul, abs_of_nonneg hr0]
          _ ≤ F' * (r * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbounded hr0) hF'
      · cases side with
        | minus => exact (hFm z hz).trans (le_max_left _ _)
        | plus => exact (hFp z hz).trans (le_max_right _ _)
    have hbase : P.stateLo + η ≤ outer φm φp side (P.x0 t) t +
        θ * (finalPieces i4 fixed remaining).Q0 side ξ t q ∧
        outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q ≤
          P.stateHi - η := by
      have heM : P.stateLo + η ≤ traceM P φm t ∧ traceM P φm t ≤ P.stateHi - η := by
        have h := hmM t (P.x0 t) ⟨(i4.toInputs.h.geometry.interface_inside t).1.le, le_rfl⟩
        exact ⟨(add_le_add_right (min_le_left η₀ ηq) _).trans h.1,
          h.2.trans (sub_le_sub_left (min_le_left η₀ ηq) _)⟩
      have heP : P.stateLo + η ≤ traceP P φp t ∧ traceP P φp t ≤ P.stateHi - η := by
        have h := hmP t (P.x0 t) ⟨le_rfl, (i4.toInputs.h.geometry.interface_inside t).2.le⟩
        exact ⟨(add_le_add_right (min_le_left η₀ ηq) _).trans h.1,
          h.2.trans (sub_le_sub_left (min_le_left η₀ ηq) _)⟩
      exact finalQ0_convex_margin i4 fixed remaining side hη hθ hξ hqopen heM heP hqM hqP
    have hstate : finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        (outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q) =
        (outer φm φp side (P.x0 t + r * ξ) t - outer φm φp side (P.x0 t) t) +
        r * regular1 P φm φp E side (P.x0 t + r * ξ) t +
        r ^ 2 * (finalPieces i4 fixed remaining).outer2 side (P.x0 t + r * ξ) t +
        σ * r ^ 2 * (finalPieces i4 fixed remaining).mu side (P.x0 t + r * ξ) t +
        θ * (r * (finalPieces i4 fixed remaining).Q1 side ξ t q +
          r ^ 2 * ((finalPieces i4 fixed remaining).Q2 side ξ t q +
            σ * (finalPieces i4 fixed remaining).q0 side ξ t q) +
          σ * τ * r ^ 3 * (finalPieces i4 fixed remaining).q1 side σ ξ t q) := by
      exact finalConvexState_sub_center P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ
    have hv : |regular1 P φm φp E side (P.x0 t + r * ξ) t| ≤ V' := by
      cases side with
      | minus => exact (hV _ hx).trans (le_max_left _ _)
      | plus => exact (hVp _ hx).trans (le_max_right _ _)
    have hu : |(finalPieces i4 fixed remaining).outer2 side (P.x0 t + r * ξ) t| ≤ U' := by
      cases side with
      | minus => exact (hU _ hx).trans (le_max_left _ _)
      | plus => exact (hUp _ hx).trans (le_max_right _ _)
    have hn : |(finalPieces i4 fixed remaining).mu side (P.x0 t + r * ξ) t| ≤ N' := by
      cases side with
      | minus => exact (hN _ hx).trans (le_max_left _ _)
      | plus => exact (hNp _ hx).trans (le_max_right _ _)
    have herr : |finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        (outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q)| ≤
        η / 4 := by
      rw [hstate]
      have hbound := finalNear_error_bound (V := V') (U := U') (N := N') (C := Ctail)
        (E := Ctail * Real.exp (-κ * |ξ|)) (F := F') (M := M)
        hr0 hr1 hσabs hθ0 hθ1 hτ0 hτ1 houter hv hu hn
        hqv.2.1 hqv.2.2.1 hqv.2.2.2 hq1v hexp hEC
      calc
        _ ≤ r * (F' * M + V' + U' + N' + 4 * Ctail) := hbound
        _ ≤ η / 4 := by
          have hrr : r * (F' * M + V' + U' + N' + 4 * Ctail) ≤
              r * (F' * M + Bst + 1) := by
            apply mul_le_mul_of_nonneg_left _ hr0
            dsimp [Bst]
            nlinarith only
          dsimp [Bst] at hrwin
          nlinarith only [hrwin, hrr]
    constructor
    · have hlo := neg_abs_le (finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        (outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q))
      nlinarith only [hlo, herr, hbase.1, hη.le]
    · have hhi := le_abs_self (finalConvexState P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side σ τ r ξ t q θ -
        (outer φm φp side (P.x0 t) t + θ * (finalPieces i4 fixed remaining).Q0 side ξ t q))
      nlinarith only [hhi, herr, hbase.2, hη.le]
end Rev128SecondOrderBarrier
