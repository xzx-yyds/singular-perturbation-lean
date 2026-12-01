import SingularPerturbation.SecondOrder.Rev128SecP2Traces

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 FreeQ1
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem p2Q1Slope_response
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    p2Q1Slope (instPieces i4 fixed remaining) side t p = orient side 1 *
      (FreeQ1.b P φm φp side (0, t, p) *
        FreeQ1.responseX (FreeQ1.b P φm φp side)
          (FreeQ1.fluxX (FreeQ1.F P φm φp E side)) (fun τ => -corr P φm φp E side τ) (0, t, p) +
       FreeQ1.fluxX (FreeQ1.F P φm φp E side) (0, t, p)) := by
  let T := q2Tube i4 fixed remaining
  have hpT : |p - p₀ t| < T.rad := by rwa [q2Tube_rad]
  let G := FreeQ1.fluxX (FreeQ1.F P φm φp E side)
  let Y := FreeQ1.responseX (FreeQ1.b P φm φp side) G (fun τ => -corr P φm φp E side τ)
  let L := fun z : X => FreeQ1.b P φm φp side z * Y z + G z
  have hc : ∀ v ∈ parameterDomain p₀ T.rad, ContinuousOn (fun x => L (x, v)) (Ici 0) := by
    intro v hv x hx
    simpa only [L, Y, G, Function.comp_def] using (((((FreeQ1.b_cd T i4.toSimple side hx hv).of_le (by norm_num)).mul
      (FreeQ1.Y_cd T i4.toSimple side hx hv)).add
      (FreeQ1.flux_cd T i4.toSimple side hx hv)).continuousAt.comp
        (f := fun y : ℝ => (y, v)) (by fun_prop)).continuousWithinAt
  have dx := (FreeQ1.Y_volterra T i4.toSimple side).dx T hc (x := (0 : ℝ)) (v := (t, p)) le_rfl hpT
  change familyXi (layerDomain side) (Q1cand P φm φp T.q T.q' E side) 0 t p = _
  cases side with
  | plus =>
    have eq (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) : Q1cand P φm φp T.q T.q' E .plus u t p = Y (u, t, p) := by
      exact FreeQ1.actual_response T i4.toSimple .plus hu hpT
    have H := (dx.congr eq (eq 0 (by simp))).derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 (by simp))
    simpa only [familyXi, layerDomain, orient, one_mul, Y, L, G] using H
  | minus =>
    have H := hasDerivWithinAt_neg_comp_neg (a := -(0 : ℝ)) (by rw [neg_neg]; exact dx)
    have eq (u : ℝ) (hu : u ∈ Iic (0 : ℝ)) : Q1cand P φm φp T.q T.q' E .minus u t p = Y (-u, t, p) := by
      have h := FreeQ1.actual_response T i4.toSimple .minus (x := -u) (neg_nonneg.mpr hu) hpT
      simpa only [orient, neg_neg] using h
    have HH := (H.congr eq (eq (-0) (by simp))).derivWithin (by
      simpa only [neg_zero] using uniqueDiffOn_Iic (0 : ℝ) 0 (by simp))
    simpa only [familyXi, layerDomain, orient, neg_one_mul, neg_zero, Y, L, G] using HH
theorem p2Q1Slope_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 2 (fun w : ℝ × ℝ => p2Q1Slope (instPieces i4 fixed remaining) side w.1 w.2)
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  let T := q2Tube i4 fixed remaining
  let G := FreeQ1.fluxX (FreeQ1.F P φm φp E side)
  let Y := FreeQ1.responseX (FreeQ1.b P φm φp side) G (fun τ => -corr P φm φp E side τ)
  have hreg : ContDiffOn ℝ 2 (fun w : ℝ × ℝ => orient side 1 *
      (FreeQ1.b P φm φp side (0, w) * Y (0, w) + G (0, w)))
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro w hw
    have hwT : w ∈ parameterDomain p₀ T.rad := by rwa [q2Tube_rad]
    have hin : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => ((0 : ℝ), v)) w := by fun_prop
    exact (contDiffAt_const.mul (((((FreeQ1.b_cd T i4.toSimple side (x := (0 : ℝ)) le_rfl hwT).of_le
      (by norm_num)).comp w hin).mul
      ((FreeQ1.Y_cd T i4.toSimple side (x := (0 : ℝ)) le_rfl hwT).comp w hin)).add
      ((FreeQ1.flux_cd T i4.toSimple side (x := (0 : ℝ)) le_rfl hwT).comp w hin))).contDiffWithinAt
  exact hreg.congr (fun w hw => p2Q1Slope_response i4 fixed remaining side hw)
theorem p2Q1Slope_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    p2Q1Slope (instPieces i4 fixed remaining) side (t + P.T) p =
      p2Q1Slope (instPieces i4 fixed remaining) side t p := by
  have hper := (instLaws i4 fixed remaining).Q1_periodic side
  exact derivWithin_congr (fun y hy => hper y t p hy hp) (hper 0 t p (by cases side <;> simp [layerDomain]) hp)
noncomputable def p2Q1Psi (D : Pieces) (side : Side) : ℝ → ℝ :=
  fun t => deriv (fun p => p2Q1Slope D side t p) (p₀ t)
theorem p2Q1Psi_contDiff
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiff ℝ 1 (p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side) := by
  let U := parameterDomain p₀ (c4StagePack i4 fixed).r_com
  let Q : Family := fun _ t p => p2Q1Slope (instPieces i4 fixed remaining) side t p
  have hU : IsOpen U := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _
  have hs := p2Q1Slope_contDiffOn i4 fixed remaining side
  have hF : ContDiffOn ℝ 2 (fun z : X => Q z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ U) := by
    exact hs.comp contDiffOn_snd (fun z hz => hz.2)
  have hpder := contDiffOn_familyP (J := layerDomain side) (p₀ := p₀)
    (r := (c4StagePack i4 fixed).r_com) (Q := Q) (n := 2) (by norm_num) hF
    (uniqueDiffOn_layerProd hU)
  have hmap : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => ((0 : ℝ), w)) U := contDiffOn_const.prodMk contDiffOn_id
  have hmem : MapsTo (fun w : ℝ × ℝ => ((0 : ℝ), w)) U (parDom (layerDomain side) p₀
      (c4StagePack i4 fixed).r_com) := by
    intro w hw
    exact ⟨by cases side <;> simp [layerDomain], hw⟩
  have hj : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => familyP Q 0 w.1 w.2) U := hpder.comp hmap hmem
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t, p₀ t)) := contDiff_id.prodMk ((contDiff_p0 i4.toSimple).of_le (by norm_num))
  have hm : ∀ t, (t, p₀ t) ∈ U := by
    intro t
    simp only [U, parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have ht := hj.comp_contDiff hc hm
  change ContDiff ℝ 1 (fun t : ℝ => deriv
    (fun p => p2Q1Slope (instPieces i4 fixed remaining) side t p) (p₀ t))
  simpa only [familyP, Q, Function.comp_def] using ht
theorem p2Q1Psi_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    Function.Periodic (p2Q1Psi (p₀ := p₀) (instPieces i4 fixed remaining) side) P.T := by
  intro t
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hp0 : (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact (c4StagePack i4 fixed).pos.2.2.1
  have hevU : ∀ᶠ p in 𝓝 (p₀ t), (t, p) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com :=
    (by fun_prop : ContinuousAt (fun p : ℝ => (t, p)) (p₀ t)).eventually (hU.mem_nhds hp0)
  have hev : (fun p => p2Q1Slope (instPieces i4 fixed remaining) side (t + P.T) p) =ᶠ[𝓝 (p₀ t)]
      fun p => p2Q1Slope (instPieces i4 fixed remaining) side t p := by
    filter_upwards [hevU] with p hp
    exact p2Q1Slope_periodic i4 fixed remaining side hp
  simpa only [p2Q1Psi, i4.toSimple.tr.periodic t] using hev.deriv_eq
noncomputable def p2Q2Kappa (D : Pieces) (side : Side) : ℝ → ℝ :=
  fun t => p2Q2Slope D side t (p₀ t)
theorem p2Q2Slope_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (fun w : ℝ × ℝ => p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side w.1 w.2)
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have h := (c4StagePack_q2cand_familyClass_piecesWithQ2 i4 fixed remaining
    remaining.p2 remaining.q1 remaining.delta side).xi_c1
  have hmap : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => ((0 : ℝ), w))
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com) := contDiffOn_const.prodMk contDiffOn_id
  have hmem : MapsTo (fun w : ℝ × ℝ => ((0 : ℝ), w))
      (parameterDomain p₀ (c4StagePack i4 fixed).r_com)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro w hw
    exact ⟨by cases side <;> simp [layerDomain], hw⟩
  exact h.comp hmap hmem
theorem p2Q2Slope_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side (t + P.T) p =
      p2Q2Slope (c4StagePiecesQ2 i4 fixed remaining) side t p := by
  have hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
    simpa only [i4.toSimple.tr.periodic t] using hp
  have hper (y : ℝ) (hy : y ∈ layerDomain side) :=
    c4StagePack_q2cand_periodic_piecesWithQ2 i4 fixed remaining remaining.p2 remaining.q1
      remaining.delta side (ξ := y) (t := t) (p := p) hy hp hpT
  exact derivWithin_congr (fun y hy => hper y hy) (hper 0 (by cases side <;> simp [layerDomain]))
theorem p2Q2Kappa_contDiff
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiff ℝ 1 (p2Q2Kappa (p₀ := p₀) (c4StagePiecesQ2 i4 fixed remaining) side) := by
  have hs := p2Q2Slope_contDiffOn i4 fixed remaining side
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t, p₀ t)) := contDiff_id.prodMk ((contDiff_p0 i4.toSimple).of_le (by norm_num))
  have hm : ∀ t, (t, p₀ t) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := by
    intro t
    simp only [parameterDomain, sub_self, abs_zero, Set.mem_ofPred_eq]
    exact (c4StagePack i4 fixed).pos.2.2.1
  exact hs.comp_contDiff hc hm
theorem p2Q2Kappa_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    Function.Periodic (p2Q2Kappa (p₀ := p₀) (c4StagePiecesQ2 i4 fixed remaining) side) P.T := by
  intro t
  simp only [p2Q2Kappa, i4.toSimple.tr.periodic t]
  have hp : |p₀ t - p₀ t| < (c4StagePack i4 fixed).r_com := by
    simp only [sub_self, abs_zero]
    exact (c4StagePack i4 fixed).pos.2.2.1
  exact p2Q2Slope_periodic i4 fixed remaining side hp
end Rev128SecondOrderBarrier
