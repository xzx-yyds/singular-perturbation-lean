import SingularPerturbation.SecondOrder.Rev128SecFinalBase
import SingularPerturbation.SecondOrder.Rev128SecFinalState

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
theorem finalField_sub_interface_abs_le
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {F : Field}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) {B x t : ℝ}
    (hB : ∀ z ∈ sideDomain P side,
      |Rev127ReviewPlanSecondOrder.sideDx P side F z.1 z.2| ≤ B)
    (hx : (x, t) ∈ sideDomain P side) :
    |F x t - F (P.x0 t) t| ≤ B * |x - P.x0 t| := by
  have hxI : x ∈ sideInterval P side t := by
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hx
  have hyI : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (t := t) (i.toInputs.h.geometry.interface_inside t)
  have hdiff : DifferentiableOn ℝ (fun y => F y t) (sideInterval P side t) :=
    (slice_contDiffOn hF).differentiableOn (by norm_num)
  have hb : ∀ y ∈ sideInterval P side t,
      ‖derivWithin (fun z => F z t) (sideInterval P side t) y‖ ≤ B := by
    intro y hy
    have hyD : (y, t) ∈ sideDomain P side := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) t] at hy
      exact hy
    exact hB (y, t) hyD
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hb
    (sideInterval_convex side t) hyI hxI
  simpa only [Real.norm_eq_abs] using h
theorem finalMuSlope_bounded
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ sideDomain P side,
      |Rev127ReviewPlanSecondOrder.sideDx P side (muSide P φm φp E side) z.1 z.2| ≤ B := by
  apply exists_abs_bound_on_closedSide_periodic i4.toSimple side
  · have hc := (direction_smooth (n := 1) (uniqueDiff_sideDomain i4.toSimple side)
      (muSide_contDiffOn_two_closed i4.toSimple side) (1, 0)).continuousOn
    refine hc.congr (fun z hz => ?_)
    have hzI : z.1 ∈ sideInterval P side z.2 := by
      rw [← slice_set_eq_sideInterval (P := P) (side := side) z.2]
      exact hz
    exact (sideDx_eq_dir2 i4.toSimple
      (muSide_contDiffOn_two_closed i4.toSimple side |>.of_le (by norm_num)) hzI).symm
  · have hp := direction_side_periodic (F := Function.uncurry (muSide P φm φp E side))
      i4.toSimple side (fun z hz => mu_periodic i4.toSimple side z.1 z.2 hz) (1, 0)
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
      _ = direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side)) (1, 0)
          (z.1, z.2 + P.T) :=
        (sideDx_eq_dir2 i4.toSimple
          (muSide_contDiffOn_two_closed i4.toSimple side |>.of_le (by norm_num)) hzTI).symm
      _ = direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side)) (1, 0) z :=
        hp z hz
      _ = _ := sideDx_eq_dir2 i4.toSimple
        (muSide_contDiffOn_two_closed i4.toSimple side |>.of_le (by norm_num)) hzI
theorem finalPieces_Q0Parameter_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    0 < familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t (p₀ t) := by
  have hr := (c4StagePack i4 fixed).pos.2.2.1
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by simpa using hr
  have hpmin : |p₀ t - p₀ t| < min (c4StagePack i4 fixed).r_com
      (min ((c4StagePack i4 fixed).q / 2) ((c4StagePack i4 fixed).q' / 2)) :=
    hp.trans_le (le_min le_rfl (c4StagePack i4 fixed).radius_le)
  change 0 < familyP (Q0cand P φm φp side) ξ t (p₀ t)
  have hphase := (instLaws i4 fixed remaining).tube_inside t (p₀ t) hp
  rw [Q0cand_parameter_bridge i4.toSimple side ξ t (p₀ t) hξ hphase.1 hphase.2]
  have hpos (y : ℝ) (hy : y ∈ layerDomain side) :
      0 < familyXi (layerDomain side) (Q0cand P φm φp side) y t (p₀ t) :=
    familyXi_Q0cand_pos i4.toSimple (c4StagePack i4 fixed).pos.1
      (c4StagePack i4 fixed).pos.2.1 (c4StagePack i4 fixed).gap
      (instLaws i4 fixed remaining).tube_inside hpmin side hy
  exact div_pos (hpos ξ hξ) (hpos 0 (by cases side <;> simp [layerDomain]))
theorem finalPieces_Q0Parameter_tail
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) {ξ t q : ℝ} (hξ : ξ ∈ layerDomain side)
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |familyP ((finalPieces i4 fixed remaining).Q0 side) ξ t q| ≤
      Ctail * Real.exp (-κ * |ξ|) := by
  have h := (L.family_tail side ξ t q hξ hq).1 0 0 1 (by omega)
  change |deriv (fun z => (finalPieces i4 fixed remaining).Q0 side ξ t z) q| ≤ _
  simpa only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero, iteratedDeriv_one] using h
noncomputable def finalOrderGain
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (s x t : ℝ) : ℝ :=
  D.mu side x t + D.chi side x t * D.q0 side (xi P s x t) t (p₀ t) +
    D.delta * D.chi side x t * familyP (D.Q0 side) (xi P s x t) t (p₀ t)
theorem finalPieces_exists_orderGain_lower
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ b s₀ : ℝ, 0 < b ∧ 0 < s₀ ∧ ∀ side x t s,
      (x, t) ∈ sideDomain P side → 0 < s → s < s₀ →
      b ≤ finalOrderGain P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side s x t := by
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  obtain ⟨cμ, hcμ, hmu⟩ := exists_mu_lower i4.toSimple
  let M := max 1 (Real.log (1 + 4 * Ctail / cμ) / κ)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMlog : Real.log (1 + 4 * Ctail / cμ) / κ ≤ M := le_max_right _ _
  obtain ⟨cm, hcm, hcmle⟩ := finalPieces_exists_Q0Parameter_lower i4 fixed remaining .minus hM.le
  obtain ⟨cp, hcp, hcple⟩ := finalPieces_exists_Q0Parameter_lower i4 fixed remaining .plus hM.le
  let c₀ := min cm cp
  have hc₀ : 0 < c₀ := lt_min hcm hcp
  obtain ⟨Nm, hNm0, hNm⟩ := finalMuSlope_bounded i4 .minus
  obtain ⟨Np, hNp0, hNp⟩ := finalMuSlope_bounded i4 .plus
  let N := max Nm Np
  have hN : 0 ≤ N := le_max_of_le_left hNm0
  let δ := (finalPieces i4 fixed remaining).delta
  have hδ : 0 < δ := finalDelta_pos i4 fixed remaining
  let b := min (cμ / 2) (δ * c₀ / 2)
  have hb : 0 < b := lt_min (half_pos hcμ) (half_pos (mul_pos hδ hc₀))
  let s₀ := min 1 (min ((c4StagePack i4 fixed).d_com / M)
    (δ * c₀ / (2 * (1 + N * M))))
  have hd : 0 < (c4StagePack i4 fixed).d_com := (c4StagePack i4 fixed).pos.2.2.2.1
  have hs₀ : 0 < s₀ := lt_min zero_lt_one (lt_min (div_pos hd hM)
    (div_pos (mul_pos hδ hc₀) (by positivity)))
  refine ⟨b, s₀, hb, hs₀, ?_⟩
  intro side x t s hx hs hs₀s
  have hξ : xi P s x t ∈ layerDomain side := by
    cases side with
    | minus => exact xi_mem_layerDomain_minus hs hx.2
    | plus => exact xi_mem_layerDomain_plus hs hx.1
  have hp0 : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simpa using (c4StagePack i4 fixed).pos.2.2.1
  have hχ := L.cutoff_range side (x, t) hx
  have hQpos := (finalPieces_Q0Parameter_pos i4 fixed remaining side (t := t) hξ).le
  have hq0 := L.q0_tail side (xi P s x t) t (p₀ t) hξ hp0 0 0 0 (by omega) (by omega)
  simp only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero] at hq0
  have hδ0 := hδ.le
  by_cases hlarge : M ≤ |xi P s x t|
  · have hsmall : Ctail * Real.exp (-κ * |xi P s x t|) ≤ cμ / 4 :=
      final_exp_tail_le hC hκ hcμ hMlog hlarge
    have hm := hmu side x t hx
    have hnonneg : 0 ≤ δ * (finalPieces i4 fixed remaining).chi side x t *
        familyP ((finalPieces i4 fixed remaining).Q0 side) (xi P s x t) t (p₀ t) := by
      exact mul_nonneg (mul_nonneg hδ0 hχ.1) hQpos
    have hlow : -Ctail * Real.exp (-κ * |xi P s x t|) ≤
        (finalPieces i4 fixed remaining).chi side x t *
          (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) := by
      have h1 : -(Ctail * Real.exp (-κ * |xi P s x t|)) ≤
          (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) :=
        (neg_le_neg hq0).trans
          (neg_abs_le ((finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t)))
      have h2 : (finalPieces i4 fixed remaining).chi side x t *
          (-(Ctail * Real.exp (-κ * |xi P s x t|))) ≤
          (finalPieces i4 fixed remaining).chi side x t *
            (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) :=
        mul_le_mul_of_nonneg_left h1 hχ.1
      have hE0 : 0 ≤ Ctail * Real.exp (-κ * |xi P s x t|) :=
        mul_nonneg hC.le (Real.exp_pos _).le
      have h3 : -(Ctail * Real.exp (-κ * |xi P s x t|)) ≤
          (finalPieces i4 fixed remaining).chi side x t *
            (-(Ctail * Real.exp (-κ * |xi P s x t|))) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hχ.2) hE0]
      simpa only [neg_mul] using h3.trans h2
    dsimp [finalOrderGain]
    dsimp [δ] at hnonneg
    have hq : -(cμ / 4) ≤ (finalPieces i4 fixed remaining).chi side x t *
        (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) :=
      (neg_le_neg hsmall).trans (by simpa only [neg_mul] using hlow)
    have hg : cμ / 2 ≤ (finalPieces i4 fixed remaining).mu side x t +
        (finalPieces i4 fixed remaining).chi side x t *
          (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) := by
      have hsum := add_le_add hm hq
      calc
        cμ / 2 ≤ cμ + -(cμ / 4) := by linarith
        _ ≤ _ := hsum
    exact (show b ≤ cμ / 2 from min_le_left _ _).trans
      (hg.trans (le_add_of_nonneg_right hnonneg))
  · have hbounded : |xi P s x t| ≤ M := le_of_not_ge hlarge
    have hsd : s < (c4StagePack i4 fixed).d_com / M :=
      hs₀s.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hnear : |x - P.x0 t| ≤ (c4StagePack i4 fixed).d_com := by
      have hmul := mul_xi (P := P) (x := x) (t := t) hs.ne'
      have hsm : s * |xi P s x t| < (c4StagePack i4 fixed).d_com := by
        have h1 : s * |xi P s x t| ≤ s * M := mul_le_mul_of_nonneg_left hbounded hs.le
        have h2 : s * M < ((c4StagePack i4 fixed).d_com / M) * M :=
          mul_lt_mul_of_pos_right hsd hM
        exact h1.trans_lt (by rwa [div_mul_cancel₀ _ hM.ne'] at h2)
      rw [← hmul]
      calc
        |s * xi P s x t| = s * |xi P s x t| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ (c4StagePack i4 fixed).d_com := hsm.le
    have hχ1 := L.cutoff_near side x t hx hnear
    have hNside : ∀ w ∈ sideDomain P side,
        |Rev127ReviewPlanSecondOrder.sideDx P side (muSide P φm φp E side) w.1 w.2| ≤ N := by
      intro w hw
      cases side with
      | minus => exact (hNm w hw).trans (le_max_left _ _)
      | plus => exact (hNp w hw).trans (le_max_right _ _)
    have hmuDiff := finalField_sub_interface_abs_le i4.toSimple side
      (muSide_contDiffOn_one_closed i4.toSimple side) (B := N) hNside hx
    have hxiId : P.x0 t + s * xi P s x t = x := x0_add_mul_xi hs.ne'
    have hdiff : -(N * M * s) ≤ muSide P φm φp E side x t - muSide P φm φp E side (P.x0 t) t := by
      have habs : |muSide P φm φp E side x t - muSide P φm φp E side (P.x0 t) t| ≤ N * M * s := by
        calc
          _ ≤ N * |x - P.x0 t| := hmuDiff
          _ = N * |s * xi P s x t| := by
            have hxx : x - P.x0 t = s * xi P s x t := by linarith
            rw [hxx]
          _ = N * (s * |xi P s x t|) := by rw [abs_mul, abs_of_pos hs]
          _ ≤ N * (M * s) := by
            have h1 : s * |xi P s x t| ≤ M * s := by
              calc
                s * |xi P s x t| ≤ s * M := mul_le_mul_of_nonneg_left hbounded hs.le
                _ = M * s := by ring
            exact mul_le_mul_of_nonneg_left h1 hN
          _ = N * M * s := by ring
      exact (neg_le_neg habs).trans
        (neg_abs_le (muSide P φm φp E side x t - muSide P φm φp E side (P.x0 t) t))
    have hcomp := finalPieces_companion_nonneg i4 fixed remaining side hp0 (xi P s x t) hξ
    change 0 ≤ muSide P φm φp E side (P.x0 t) t +
      (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) at hcomp
    have hc : c₀ ≤ familyP ((finalPieces i4 fixed remaining).Q0 side) (xi P s x t) t (p₀ t) := by
      cases side with
      | minus => exact (min_le_left _ _).trans (hcmle _ _ hξ hbounded)
      | plus => exact (min_le_right _ _).trans (hcple _ _ hξ hbounded)
    have hsN : s < δ * c₀ / (2 * (1 + N * M)) :=
      hs₀s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmargin : N * M * s < δ * c₀ / 2 := by
      have hpos : 0 < 2 * (1 + N * M) := by positivity
      have h := (lt_div_iff₀ hpos).mp hsN
      nlinarith
    dsimp [finalOrderGain]
    rw [hχ1]
    simp only [one_mul, mul_one]
    have hbδ : b ≤ δ * c₀ / 2 := min_le_right _ _
    have hδc := mul_le_mul_of_nonneg_left hc hδ0
    dsimp [δ] at hδc
    have hμq : -(N * M * s) ≤ (finalPieces i4 fixed remaining).mu side x t +
        (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) := by
      change -(N * M * s) ≤ muSide P φm φp E side x t +
        (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t)
      have hsum := add_le_add hdiff hcomp
      convert hsum using 1 <;> ring
    have hfin : finalDelta i4 fixed remaining * c₀ / 2 ≤
        (finalPieces i4 fixed remaining).mu side x t +
          (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t) +
        finalDelta i4 fixed remaining *
          familyP ((finalPieces i4 fixed remaining).Q0 side) (xi P s x t) t (p₀ t) := by
      calc
        finalDelta i4 fixed remaining * c₀ / 2 ≤
            -(N * M * s) + finalDelta i4 fixed remaining * c₀ := by
              calc
                finalDelta i4 fixed remaining * c₀ / 2 =
                    finalDelta i4 fixed remaining * c₀ - finalDelta i4 fixed remaining * c₀ / 2 := by ring
                _ ≤ finalDelta i4 fixed remaining * c₀ - N * M * s :=
                  (sub_lt_sub_left hmargin _).le
                _ = -(N * M * s) + finalDelta i4 fixed remaining * c₀ := by ring
        _ ≤ ((finalPieces i4 fixed remaining).mu side x t +
              (finalPieces i4 fixed remaining).q0 side (xi P s x t) t (p₀ t)) +
            finalDelta i4 fixed remaining *
              familyP ((finalPieces i4 fixed remaining).Q0 side) (xi P s x t) t (p₀ t) :=
          add_le_add hμq hδc
        _ = _ := by ring
    exact hbδ.trans hfin
end Rev128SecondOrderBarrier
