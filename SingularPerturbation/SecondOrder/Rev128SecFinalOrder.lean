import SingularPerturbation.SecondOrder.Rev128SecFinalGain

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
theorem final_mem_parameterTube_uIcc
    {p₀ : ℝ → ℝ} {r a b t : ℝ} (ha : |a - p₀ t| < r) (hb : |b - p₀ t| < r) :
    ∀ y ∈ uIcc a b, |y - p₀ t| < r := by
  intro y hy
  rw [abs_lt] at ha hb ⊢
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hy
    exact ⟨by linarith [ha.1, hy.1], by linarith [hb.2, hy.2]⟩
  · rw [uIcc_of_ge hba] at hy
    exact ⟨by linarith [hb.1, hy.1], by linarith [ha.2, hy.2]⟩
theorem final_abs_sub_of_mem_uIcc
    {p a b y H : ℝ} (ha : |a - p| ≤ H) (hb : |b - p| ≤ H) (hy : y ∈ uIcc a b) :
    |y - p| ≤ H := by
  rw [abs_le] at ha hb ⊢
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hy
    exact ⟨by linarith [ha.1, hy.1], by linarith [hb.2, hy.2]⟩
  · rw [uIcc_of_ge hba] at hy
    exact ⟨by linarith [hb.1, hy.1], by linarith [ha.2, hy.2]⟩
theorem finalFamily_param_sub_abs_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (Q : Family) {ξ t a b : ℝ}
    (hQ : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => Q z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com))
    (hP : ∀ y ∈ uIcc a b, |familyP Q ξ t y| ≤ Ctail * Real.exp (-κ * |ξ|))
    (hξ : ξ ∈ layerDomain side)
    (ha : |a - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hb : |b - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |Q ξ t b - Q ξ t a| ≤ (Ctail * Real.exp (-κ * |ξ|)) * |b - a| := by
  let K := Ctail * Real.exp (-κ * |ξ|)
  have hmaps : MapsTo (fun y : ℝ => (ξ, (t, y))) (uIcc a b)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro y hy
    exact ⟨hξ, final_mem_parameterTube_uIcc ha hb y hy⟩
  have hc : ContDiffOn ℝ 1 (fun y => Q ξ t y) (uIcc a b) :=
    hQ.comp (by fun_prop) hmaps
  have hdiff : DifferentiableOn ℝ (fun y => Q ξ t y) (uIcc a b) :=
    hc.differentiableOn (by norm_num)
  have hbder : ∀ y ∈ uIcc a b,
      ‖derivWithin (fun z => Q ξ t z) (uIcc a b) y‖ ≤ K := by
    intro y hy
    have hy' := hP y hy
    have hmem := hmaps hy
    have hd := family_c_hasDerivAt_p (J := layerDomain side) (Q := Q)
      (r := (c4StagePack i4 fixed).r_com) hmem ((hQ (ξ, (t, y)) hmem).of_le (by norm_num))
    by_cases hab : a = b
    · subst b
      have hK : 0 ≤ K := (abs_nonneg (familyP Q ξ t y)).trans (hP y hy)
      have hya : y = a := by simpa only [uIcc_self, mem_singleton_iff] using hy
      subst y
      rw [derivWithin_zero_of_not_accPt (by rw [accPt_iff_frequently]; simp)]
      simpa only [norm_zero] using hK
    · rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hab y hy)]
      simpa only [Real.norm_eq_abs] using hy'
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbder
    (convex_uIcc a b) (left_mem_uIcc) (right_mem_uIcc)
  simpa only [Real.norm_eq_abs] using h
theorem finalQ0_exists_mean_value
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) {ξ t a b : ℝ} (hab : a < b)
    (hξ : ξ ∈ layerDomain side)
    (ha : |a - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hb : |b - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∃ c ∈ Ioo a b, (finalPieces i4 fixed remaining).Q0 side ξ t b -
      (finalPieces i4 fixed remaining).Q0 side ξ t a =
      (b - a) * familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t c := by
  let Q := (finalPieces i4 fixed remaining).Q0 side
  have hQ := (L.parameter_regular side).1
  have hmaps : MapsTo (fun y : ℝ => (ξ, (t, y))) (Icc a b)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro y hy
    exact ⟨hξ, final_mem_parameterTube_uIcc ha hb y (by rwa [uIcc_of_le hab.le])⟩
  have hc : ContDiffOn ℝ 3 (fun y => Q ξ t y) (Icc a b) :=
    hQ.comp (by fun_prop) hmaps
  obtain ⟨c, hc, hval⟩ := exists_deriv_eq_slope (fun y => Q ξ t y) hab hc.continuousOn
    (fun y hy => by
      have hy' : y ∈ Icc a b := Ioo_subset_Icc_self hy
      have hmem := hmaps hy'
      exact (family_c_hasDerivAt_p (J := layerDomain side) (Q := Q)
        (r := (c4StagePack i4 fixed).r_com) hmem
        ((hQ (ξ, (t, y)) hmem).of_le (by norm_num))).differentiableAt.differentiableWithinAt)
  refine ⟨c, hc, ?_⟩
  have hval' : deriv (fun y => Q ξ t y) c = (Q ξ t b - Q ξ t a) / (b - a) := hval
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  change Q ξ t b - Q ξ t a = (b - a) * familyP Q ξ t c
  change Q ξ t b - Q ξ t a = (b - a) * deriv (fun y => Q ξ t y) c
  rw [hval']
  field_simp
theorem finalQ0Parameter_slope_abs_sub_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) {ξ t a b : ℝ}
    (hξ : ξ ∈ layerDomain side)
    (ha : |a - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hb : |b - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t b -
      familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t a| ≤
      (Ctail * Real.exp (-κ * |ξ|)) * |b - a| := by
  let Q := (finalPieces i4 fixed remaining).Q0 side
  let R := familyP Q
  let K := Ctail * Real.exp (-κ * |ξ|)
  have hP : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => R z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    exact familyP_Q0cand_contDiffOn i4.toSimple (instLaws i4 fixed remaining).tube_inside side
  have hmaps : MapsTo (fun y : ℝ => (ξ, (t, y))) (uIcc a b)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro y hy
    exact ⟨hξ, final_mem_parameterTube_uIcc ha hb y hy⟩
  have hc : ContDiffOn ℝ 2 (fun y => R ξ t y) (uIcc a b) := hP.comp (by fun_prop) hmaps
  have hdiff : DifferentiableOn ℝ (fun y => R ξ t y) (uIcc a b) :=
    hc.differentiableOn (by norm_num)
  have hbder : ∀ y ∈ uIcc a b, ‖derivWithin (fun z => R ξ t z) (uIcc a b) y‖ ≤ K := by
    intro y hy
    have hmem := hmaps hy
    have ht := L.family_tail side ξ t y hξ hmem.2
    have htail := ht.1 0 0 2 (by omega)
    let U : Set ℝ := {z | |z - p₀ t| < (c4StagePack i4 fixed).r_com}
    have hUopen : IsOpen U := (isOpen_parameterDomain
      (contDiff_p0 i4.toSimple).continuous _).preimage (continuous_const.prodMk continuous_id)
    have hPopen : ContDiffOn ℝ 2 (fun z => R ξ t z) U :=
      hP.comp (by fun_prop : ContDiffOn ℝ 2 (fun z : ℝ => (ξ, (t, z))) U)
        (fun z hz => ⟨hξ, hz⟩)
    have hAt : ContDiffAt ℝ 2 (fun z => R ξ t z) y := hPopen.contDiffAt
      (hUopen.mem_nhds hmem.2)
    have hd : HasDerivAt (fun z => R ξ t z) (deriv (fun z => R ξ t z) y) y :=
      (hAt.differentiableAt (by norm_num)).hasDerivAt
    by_cases hab : a = b
    · subst b
      have hK : 0 ≤ K := (abs_nonneg (familyJet (layerDomain side) Q 0 0 2 ξ t y)).trans htail
      have hya : y = a := by simpa only [uIcc_self, mem_singleton_iff] using hy
      subst y
      rw [derivWithin_zero_of_not_accPt (by rw [accPt_iff_frequently]; simp)]
      simpa only [norm_zero] using hK
    · rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hab y hy)]
      change |iteratedDeriv 2 (fun z => Q ξ t z) y| ≤ K at htail
      simpa only [R, familyP, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
        Real.norm_eq_abs] using htail
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbder
    (convex_uIcc a b) (left_mem_uIcc) (right_mem_uIcc)
  simpa only [Real.norm_eq_abs] using h
theorem finalOrdering_error_bound
    {χ δ s K H e0 e1 e2 e3 e4 e5 e6 : ℝ}
    (hχ : χ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hH : 0 ≤ H)
    (he0 : |e0| ≤ K * H * s)
    (he1 : |e1| ≤ K * (2 * δ * s ^ 2)) (he2 : |e2| ≤ K * (2 * δ * s ^ 2))
    (he3 : |e3| ≤ K * H * s) (he4 : |e4| ≤ K * H * s)
    (he5 : |e5| ≤ K) (he6 : |e6| ≤ K) :
    |χ * (2 * δ * s ^ 2 * e0) + χ * s * e1 + χ * s ^ 2 * e2 +
      s ^ 2 * χ * (e3 + e4) + s ^ 3 * χ * (e5 + e6)| ≤
      (2 * K * (δ * H + 2 * δ + H + 1)) * s ^ 3 := by
  have hs0 := hs.le
  have hKHs : 0 ≤ K * H * s := mul_nonneg (mul_nonneg hK hH) hs0
  have hδ2 : 0 ≤ 2 * δ * s ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hδ) (sq_nonneg s)
  have hKs : 0 ≤ K * (2 * δ * s ^ 2) :=
    mul_nonneg hK hδ2
  have htri := final_abs_sum5 (χ * (2 * δ * s ^ 2 * e0)) (χ * s * e1)
    (χ * s ^ 2 * e2) (s ^ 2 * χ * (e3 + e4)) (s ^ 3 * χ * (e5 + e6))
  have h34 : |e3 + e4| ≤ |e3| + |e4| := abs_add_le _ _
  have h56 : |e5 + e6| ≤ |e5| + |e6| := abs_add_le _ _
  have h0 : |χ * (2 * δ * s ^ 2 * e0)| ≤ 2 * δ * K * H * s ^ 3 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hχ.1, abs_of_nonneg hδ, abs_of_pos hs]
    have hA : 0 ≤ χ * (2 * δ * s ^ 2) := mul_nonneg hχ.1 hδ2
    have h1 := mul_le_mul_of_nonneg_left he0 hA
    have hχ' : χ * (2 * δ * s ^ 2) ≤ 2 * δ * s ^ 2 := by
      exact mul_le_of_le_one_left hδ2 hχ.2
    have h2 := mul_le_mul_of_nonneg_right hχ' hKHs
    norm_num
    nlinarith only [h1, h2]
  have h1 : |χ * s * e1| ≤ 2 * δ * K * s ^ 3 := by
    simp only [abs_mul, abs_of_nonneg hχ.1, abs_of_pos hs]
    have hA : 0 ≤ χ * s := mul_nonneg hχ.1 hs0
    have h1 := mul_le_mul_of_nonneg_left he1 hA
    have hχ' : χ * s ≤ s := mul_le_of_le_one_left hs0 hχ.2
    have h2 := mul_le_mul_of_nonneg_right hχ' hKs
    nlinarith
  have h2 : |χ * s ^ 2 * e2| ≤ 2 * δ * K * s ^ 3 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hχ.1, abs_of_pos hs]
    have hA : 0 ≤ χ * s ^ 2 := mul_nonneg hχ.1 (sq_nonneg s)
    have h1 := mul_le_mul_of_nonneg_left he2 hA
    have hχ' : χ * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg s) hχ.2
    have h2 := mul_le_mul_of_nonneg_right hχ' hKs
    have hs4 : s ^ 4 ≤ s ^ 3 := by
      nlinarith [mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.mpr hs1)]
    have hδK : 0 ≤ 2 * δ * K := mul_nonneg (mul_nonneg (by norm_num) hδ) hK
    calc
      _ ≤ s ^ 2 * (K * (2 * δ * s ^ 2)) := h1.trans h2
      _ = (2 * δ * K) * s ^ 4 := by ring
      _ ≤ (2 * δ * K) * s ^ 3 := mul_le_mul_of_nonneg_left hs4 hδK
      _ = 2 * δ * K * s ^ 3 := by ring
  have h3 : |s ^ 2 * χ * (e3 + e4)| ≤ 2 * K * H * s ^ 3 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hχ.1, abs_of_pos hs]
    have hA : 0 ≤ s ^ 2 * χ := mul_nonneg (sq_nonneg s) hχ.1
    have h34' : |e3 + e4| ≤ 2 * (K * H * s) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left h34' hA
    have hχ' : s ^ 2 * χ ≤ s ^ 2 := by
      rw [mul_comm]
      exact mul_le_of_le_one_left (sq_nonneg s) hχ.2
    have h2 := mul_le_mul_of_nonneg_right hχ' hKHs
    nlinarith
  have h4 : |s ^ 3 * χ * (e5 + e6)| ≤ 2 * K * s ^ 3 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hχ.1, abs_of_pos hs]
    have hA : 0 ≤ s ^ 3 * χ := mul_nonneg (pow_nonneg hs0 3) hχ.1
    have h56' : |e5 + e6| ≤ 2 * K := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left h56' hA
    have hχ' : s ^ 3 * χ ≤ s ^ 3 := by
      rw [mul_comm]
      exact mul_le_of_le_one_left (pow_nonneg hs0 3) hχ.2
    nlinarith
  nlinarith
theorem finalPieces_difference_cubic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ side x t s,
      (x, t) ∈ sideDomain P side → 0 < s → s < s₀ →
      |assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side 1 s x t -
        assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side (-1) s x t -
        2 * s ^ 2 * finalOrderGain P φm φp Qm Qp p₀ E
          (finalPieces i4 fixed remaining) side s x t| ≤ C * s ^ 3 := by
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  obtain ⟨sL, hsL, hsLE, hlevels⟩ := finalPieces_levels_in_tube i4 fixed remaining
  obtain ⟨B1, hB1, hb1⟩ := DiplomPhysical.Pullback.ProtoR18.physLevel_abs_bound
    i4.toInputs fixed
  obtain ⟨B2, hB2, hb2⟩ := abs_bound_of_contDiff_periodic (k := 1)
    i4.toInputs.h.geometry.period_pos (by norm_num)
    (c4StagePack_p2_c1 i4 fixed (finalRemaining i4 fixed remaining))
    (c4StagePack_p2_periodic i4 fixed (finalRemaining i4 fixed remaining))
  let D := finalPieces i4 fixed remaining
  let δ := D.delta
  have hδ : 0 < δ := finalDelta_pos i4 fixed remaining
  let H := B1 + B2 + δ
  have hH : 0 < H := by dsimp [H]; positivity
  let C := 2 * Ctail * (δ * H + 2 * δ + H + 1) + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  let s₀ := min 1 sL
  have hs₀ : 0 < s₀ := lt_min zero_lt_one hsL
  refine ⟨C, s₀, hCpos, hs₀, ?_⟩
  intro side x t s hx hs hs₀s
  have hs1 : s ≤ 1 := (hs₀s.trans_le (min_le_left _ _)).le
  have hξ : xi P s x t ∈ layerDomain side := by
    cases side with
    | minus => exact xi_mem_layerDomain_minus hs hx.2
    | plus => exact xi_mem_layerDomain_plus hs hx.1
  have hsL' : s < sL := hs₀s.trans_le (min_le_right _ _)
  have hlm := hlevels s hs hsL' t (-1) (by simp)
  have hlp := hlevels s hs hsL' t 1 (by simp)
  have hlevel (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
      |level P φm φp Qm Qp E D σ s t (p₀ t) - p₀ t| ≤ H * s := by
    have h1 := hb1 t
    have h2 := hb2 t
    have hσabs : |σ| = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl <;> simp
    have hδabs : |D.delta| = δ := by
      change |D.delta| = D.delta
      exact abs_of_pos (by simpa only [δ] using hδ)
    simp only [Rev127ReviewPlanSecondOrder.level]
    have htri := abs_add_le (s * p1 P φm φp Qm Qp E t)
      (s ^ 2 * (D.p2 t + σ * D.delta))
    simp only [abs_mul, abs_pow, abs_of_pos hs] at htri
    have h2' : |D.p2 t + σ * D.delta| ≤ B2 + δ := by
      have hσδ : |σ * D.delta| = δ := by simp [abs_mul, hσabs, hδabs]
      have ht := abs_add_le (D.p2 t) (σ * D.delta)
      rw [hσδ] at ht
      exact ht.trans (add_le_add h2 (le_rfl))
    have hδle : D.delta ≤ δ := le_rfl
    have heq : p₀ t + s * p1 P φm φp Qm Qp E t + s ^ 2 * (D.p2 t + σ * D.delta) - p₀ t =
        s * p1 P φm φp Qm Qp E t + s ^ 2 * (D.p2 t + σ * D.delta) := by ring
    rw [heq]
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have h1H : s * |p1 P φm φp Qm Qp E t| ≤ s * B1 :=
      mul_le_mul_of_nonneg_left h1 hs.le
    have h2H : s ^ 2 * |D.p2 t + σ * D.delta| ≤ s ^ 2 * (B2 + δ) :=
      mul_le_mul_of_nonneg_left h2' (sq_nonneg s)
    have h1H' : s * B1 ≤ s * H :=
      mul_le_mul_of_nonneg_left (show B1 ≤ H by dsimp [H]; linarith) hs.le
    have h2H' : s ^ 2 * (B2 + δ) ≤ s * (B2 + δ) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    have h2H'' : s * (B2 + δ) ≤ s * H :=
      mul_le_mul_of_nonneg_left (show B2 + δ ≤ H by dsimp [H]; linarith) hs.le
    calc
      _ ≤ s * |p1 P φm φp Qm Qp E t| + s ^ 2 * |D.p2 t + σ * D.delta| := htri
      _ ≤ s * B1 + s ^ 2 * (B2 + δ) := add_le_add h1H h2H
      _ ≤ H * s := by nlinarith only [h1H', h2H', h2H'']
  have hlmb : |level P φm φp Qm Qp E D (-1) s t (p₀ t) - p₀ t| ≤ H * s :=
    hlevel (-1) (by simp)
  have hlpb : |level P φm φp Qm Qp E D 1 s t (p₀ t) - p₀ t| ≤ H * s :=
    hlevel 1 (by simp)
  have hab : level P φm φp Qm Qp E D (-1) s t (p₀ t) <
      level P φm φp Qm Qp E D 1 s t (p₀ t) := by
    simp only [Rev127ReviewPlanSecondOrder.level]
    have hδD : D.delta = δ := rfl
    nlinarith [sq_pos_of_pos hs]
  have hldiff : level P φm φp Qm Qp E D 1 s t (p₀ t) -
      level P φm φp Qm Qp E D (-1) s t (p₀ t) = 2 * δ * s ^ 2 := by
    simp only [Rev127ReviewPlanSecondOrder.level]
    dsimp [δ]
    ring
  obtain ⟨c, hc, hmean⟩ := finalQ0_exists_mean_value i4 fixed remaining L side hab hξ hlm hlp
  have hcU : c ∈ uIoo (level P φm φp Qm Qp E D (-1) s t (p₀ t))
      (level P φm φp Qm Qp E D 1 s t (p₀ t)) := by
    rw [uIoo_of_le hab.le]
    exact hc
  have hcTube : |c - p₀ t| < (c4StagePack i4 fixed).r_com :=
    final_mem_parameterTube_uIcc hlm hlp c (uIoo_subset_uIcc_self hcU)
  have hcBound : |c - p₀ t| ≤ H * s :=
    final_abs_sub_of_mem_uIcc hlmb hlpb (uIoo_subset_uIcc_self hcU)
  have hPmean0 := finalQ0Parameter_slope_abs_sub_le i4 fixed remaining L side hξ
    (show |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com by simpa using (c4StagePack i4 fixed).pos.2.2.1)
    hcTube
  have hK0 : 0 ≤ Ctail * Real.exp (-κ * |xi P s x t|) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  have hPmean : |familyP (D.Q0 side) (xi P s x t) t c -
      familyP (D.Q0 side) (xi P s x t) t (p₀ t)| ≤
      (Ctail * Real.exp (-κ * |xi P s x t|)) * H * s := by
    have h := hPmean0.trans (mul_le_mul_of_nonneg_left hcBound hK0)
    nlinarith
  have hP1 : ∀ y ∈ uIcc (level P φm φp Qm Qp E D (-1) s t (p₀ t))
      (level P φm φp Qm Qp E D 1 s t (p₀ t)),
      |familyP (D.Q1 side) (xi P s x t) t y| ≤ Ctail * Real.exp (-κ * |xi P s x t|) := by
    intro y hy
    have hy' := final_mem_parameterTube_uIcc hlm hlp y hy
    have h := (L.family_tail side _ t y hξ hy').2.1 0 0 1 (by omega)
    change |deriv (fun z => D.Q1 side (xi P s x t) t z) y| ≤ _
    simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero, iteratedDeriv_one] using h
  have hP2 : ∀ y ∈ uIcc (level P φm φp Qm Qp E D (-1) s t (p₀ t))
      (level P φm φp Qm Qp E D 1 s t (p₀ t)),
      |familyP (D.Q2 side) (xi P s x t) t y| ≤ Ctail * Real.exp (-κ * |xi P s x t|) := by
    intro y hy
    have hy' := final_mem_parameterTube_uIcc hlm hlp y hy
    have h := (L.family_tail side _ t y hξ hy').2.2.1 0 0 1 (by omega) (by omega)
    change |deriv (fun z => D.Q2 side (xi P s x t) t z) y| ≤ _
    simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero, iteratedDeriv_one] using h
  have hP0 : ∀ y, |y - p₀ t| < (c4StagePack i4 fixed).r_com →
      |familyP (D.q0 side) (xi P s x t) t y| ≤ Ctail * Real.exp (-κ * |xi P s x t|) := by
    intro y hy'
    have h := L.q0_tail side _ t y hξ hy' 0 0 1 (by omega) (by omega)
    change |deriv (fun z => D.q0 side (xi P s x t) t z) y| ≤ _
    simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero, iteratedDeriv_one] using h
  have h1 := finalFamily_param_sub_abs_le i4 fixed remaining L side (D.Q1 side)
    (L.family_class side).2.1.joint_c1 hP1 hξ hlm hlp
  have h2 := finalFamily_param_sub_abs_le i4 fixed remaining L side (D.Q2 side)
    (L.family_class side).2.2.1.joint_c1 hP2 hξ hlm hlp
  rw [hldiff, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (sq_nonneg s))] at h1 h2
  have hcenter (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :=
    finalFamily_param_sub_abs_le i4 fixed remaining L side (D.q0 side)
      (a := p₀ t) (b := level P φm φp Qm Qp E D σ s t (p₀ t))
      (hQ := (L.family_class side).2.2.2.1.joint_c1)
      (fun y hy => hP0 y (final_mem_parameterTube_uIcc
        (by simpa using (c4StagePack i4 fixed).pos.2.2.1)
        (hlevels s hs hsL' t σ hσ) y hy))
      hξ (by simpa using (c4StagePack i4 fixed).pos.2.2.1) (hlevels s hs hsL' t σ hσ)
  have hq0p := hcenter 1 (by simp)
  have hq0m := hcenter (-1) (by simp)
  have hq0p' : |D.q0 side (xi P s x t) t (level P φm φp Qm Qp E D 1 s t (p₀ t)) -
      D.q0 side (xi P s x t) t (p₀ t)| ≤ (Ctail * Real.exp (-κ * |xi P s x t|)) * H * s :=
    by simpa only [mul_assoc] using
      hq0p.trans (mul_le_mul_of_nonneg_left (hlevel 1 (by simp)) hK0)
  have hq0m' : |D.q0 side (xi P s x t) t (level P φm φp Qm Qp E D (-1) s t (p₀ t)) -
      D.q0 side (xi P s x t) t (p₀ t)| ≤ (Ctail * Real.exp (-κ * |xi P s x t|)) * H * s :=
    by simpa only [mul_assoc] using
      hq0m.trans (mul_le_mul_of_nonneg_left hlmb hK0)
  have hq1p := finalPieces_q1_value_tail i4 fixed remaining L side (σ := 1) (by simp) hξ hlp
  have hq1m := finalPieces_q1_value_tail i4 fixed remaining L side (σ := -1) (by simp) hξ hlm
  have hKle : Ctail * Real.exp (-κ * |xi P s x t|) ≤ Ctail := by
    have he : Real.exp (-κ * |xi P s x t|) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [show -κ * |xi P s x t| = -(κ * |xi P s x t|) by ring]
      exact neg_nonpos.mpr (mul_nonneg hκ.le (abs_nonneg _)))
    simpa using mul_le_mul_of_nonneg_left he hC.le
  have hid : assembledSide P φm φp Qm Qp p₀ E D side 1 s x t -
      assembledSide P φm φp Qm Qp p₀ E D side (-1) s x t -
      2 * s ^ 2 * finalOrderGain P φm φp Qm Qp p₀ E D side s x t =
      D.chi side x t * (2 * δ * s ^ 2 *
        (familyP (D.Q0 side) (xi P s x t) t c - familyP (D.Q0 side) (xi P s x t) t (p₀ t))) +
      D.chi side x t * s * (D.Q1 side (xi P s x t) t (level P φm φp Qm Qp E D 1 s t (p₀ t)) -
        D.Q1 side (xi P s x t) t (level P φm φp Qm Qp E D (-1) s t (p₀ t))) +
      D.chi side x t * s ^ 2 * (D.Q2 side (xi P s x t) t (level P φm φp Qm Qp E D 1 s t (p₀ t)) -
        D.Q2 side (xi P s x t) t (level P φm φp Qm Qp E D (-1) s t (p₀ t))) +
      s ^ 2 * D.chi side x t * ((D.q0 side (xi P s x t) t (level P φm φp Qm Qp E D 1 s t (p₀ t)) -
        D.q0 side (xi P s x t) t (p₀ t)) +
        (D.q0 side (xi P s x t) t (level P φm φp Qm Qp E D (-1) s t (p₀ t)) -
          D.q0 side (xi P s x t) t (p₀ t))) +
      s ^ 3 * D.chi side x t * (D.q1 side 1 (xi P s x t) t (level P φm φp Qm Qp E D 1 s t (p₀ t)) +
        D.q1 side (-1) (xi P s x t) t (level P φm φp Qm Qp E D (-1) s t (p₀ t))) := by
    simp only [assembledSide, finalOrderGain]
    rw [hldiff] at hmean
    dsimp [δ] at hmean ⊢
    linear_combination D.chi side x t * hmean
  rw [hid]
  have hbudget := finalOrdering_error_bound (L.cutoff_range side (x, t) hx) hδ.le hs hs1
    hK0 hH.le hPmean h1 h2 hq0p' hq0m' hq1p hq1m
  have hnon : 0 ≤ δ * H + 2 * δ + H + 1 := by positivity
  have hfactor : 2 * (Ctail * Real.exp (-κ * |xi P s x t|)) *
      (δ * H + 2 * δ + H + 1) ≤ 2 * Ctail * (δ * H + 2 * δ + H + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKle (by norm_num)) hnon
  have hpow : 0 ≤ s ^ 3 := by positivity
  calc
    _ ≤ (2 * (Ctail * Real.exp (-κ * |xi P s x t|)) *
        (δ * H + 2 * δ + H + 1)) * s ^ 3 := hbudget
    _ ≤ (2 * Ctail * (δ * H + 2 * δ + H + 1)) * s ^ 3 :=
      mul_le_mul_of_nonneg_right hfactor hpow
    _ ≤ C * s ^ 3 := by
      dsimp [C]
      nlinarith only [hpow]
theorem finalPieces_exists_strict_ordering
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ b s₀ : ℝ, 0 < b ∧ 0 < s₀ ∧ ∀ side x t s,
      (x, t) ∈ sideDomain P side → 0 < s → s < s₀ →
      b * s ^ 2 ≤ assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side 1 s x t -
        assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side (-1) s x t := by
  obtain ⟨C, sD, hC, hsD, hdiff⟩ := finalPieces_difference_cubic i4 fixed remaining hm
  obtain ⟨b, sG, hb, hsG, hgain⟩ := finalPieces_exists_orderGain_lower i4 fixed remaining hm
  let s₀ := min sD (min sG (b / (C + 1)))
  have hs₀ : 0 < s₀ := lt_min hsD (lt_min hsG (div_pos hb (by linarith)))
  refine ⟨b, s₀, hb, hs₀, ?_⟩
  intro side x t s hx hs hs₀s
  have hsD' : s < sD := hs₀s.trans_le (min_le_left _ _)
  have hsG' : s < sG := hs₀s.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCwin : s < b / (C + 1) :=
    hs₀s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCb : C * s < b := by
    have hpos : 0 < C + 1 := by linarith
    have h := (lt_div_iff₀ hpos).mp hCwin
    nlinarith
  have hg := hgain side x t s hx hs hsG'
  have hd := hdiff side x t s hx hs hsD'
  have hlo := neg_abs_le (assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      side 1 s x t - assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      side (-1) s x t - 2 * s ^ 2 * finalOrderGain P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) side s x t)
  have hmain : 2 * s ^ 2 * b ≤ 2 * s ^ 2 *
      finalOrderGain P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side s x t :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have hC3 : C * s ^ 3 ≤ b * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hCb.le (sq_nonneg s)
    nlinarith
  linarith
theorem finalPieces_ordered
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ z ∈ closedStrip,
      barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) (-1) s z.1 z.2 ≤
        barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) 1 s z.1 z.2 := by
  obtain ⟨b, s₀, hb, hs₀, hord⟩ := finalPieces_exists_strict_ordering i4 fixed remaining hm
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hs₀s z hz
  have hb0 : 0 ≤ b * s ^ 2 := mul_nonneg hb.le (sq_nonneg s)
  by_cases hside : z.1 ≤ P.x0 z.2
  · have hx : (z.1, z.2) ∈ sideDomain P .minus := ⟨hz.1.1, hside⟩
    have h := (hord .minus z.1 z.2 s hx hs hs₀s).trans' hb0
    have hle := sub_nonneg.mp h
    simpa only [barrier, hside, ite_true] using hle
  · have hside' : P.x0 z.2 ≤ z.1 := le_of_not_ge hside
    have hx : (z.1, z.2) ∈ sideDomain P .plus := ⟨hside', hz.1.2⟩
    have h := (hord .plus z.1 z.2 s hx hs hs₀s).trans' hb0
    have hle := sub_nonneg.mp h
    simpa only [barrier, hside, ite_false] using hle
end Rev128SecondOrderBarrier
