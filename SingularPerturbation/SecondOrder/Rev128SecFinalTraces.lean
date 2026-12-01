import SingularPerturbation.SecondOrder.Rev128SecFinalContinuity

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem finalFamily_physical_hasDerivWithinAt
    {side : Side} {Q : Family} {r s t q : ℝ} (hs : 0 < s)
    (hQ : FamilyClass (layerDomain side) p₀ r Q) (hq : |q - p₀ t| < r) :
    HasDerivWithinAt (fun x => Q (xi P s x t) t q)
      (familyXi (layerDomain side) Q 0 t q / s) (sideInterval P side t) (P.x0 t) := by
  have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  have hQd := (hQ.has_xi 0 t q h0 hq).hasFDerivWithinAt
  have hxi : HasDerivAt (fun x => xi P s x t) (1 / s) (P.x0 t) := by
    simpa only [xi, one_div, id_eq] using
      ((hasDerivAt_id (P.x0 t)).sub_const (P.x0 t)).div_const s
  have hmap : MapsTo (fun x => xi P s x t) (sideInterval P side t) (layerDomain side) := by
    intro x hx
    cases side with
    | minus => exact xi_mem_layerDomain_minus hs hx.2
    | plus => exact xi_mem_layerDomain_plus hs hx.1
  have hc := hQd.comp_hasDerivWithinAt_of_eq (f := fun x => xi P s x t) (P.x0 t)
    hxi.hasDerivWithinAt hmap (by simp [xi])
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm, one_mul, mul_one] using hc
noncomputable def finalUncutSide (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (σ s x t : ℝ) : ℝ :=
  let ξ := xi P s x t
  let q := level P φm φp Qm Qp E D σ s t (p₀ t)
  regPoly P φm φp E D side s x t +
    (D.Q0 side ξ t q + s * D.Q1 side ξ t q + s ^ 2 * D.Q2 side ξ t q) +
    σ * s ^ 2 * (D.mu side x t + D.q0 side ξ t q + s * D.q1 side σ ξ t q)
noncomputable def finalCenterSlopeAt (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (σ s t : ℝ) : ℝ :=
  let q := level P φm φp Qm Qp E D σ s t (p₀ t)
  s * (Rev127ReviewPlanSecondOrder.sideDx P side (outer φm φp side) (P.x0 t) t +
    s * Rev127ReviewPlanSecondOrder.sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
    s ^ 2 * Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t) +
    familyXi (layerDomain side) (D.Q0 side) 0 t q +
    s * familyXi (layerDomain side) (D.Q1 side) 0 t q +
    s ^ 2 * familyXi (layerDomain side) (D.Q2 side) 0 t q
noncomputable def finalInterfaceSlope (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (σ s t : ℝ) : ℝ :=
  let q := level P φm φp Qm Qp E D σ s t (p₀ t)
  finalCenterSlopeAt P φm φp Qm Qp p₀ E D side σ s t / s +
    σ * s ^ 2 * Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t +
    σ * s * familyXi (layerDomain side) (D.q0 side) 0 t q +
    σ * s ^ 2 * familyXi (layerDomain side) (D.q1 side σ) 0 t q
theorem finalCenterSlopeAt_zero
    (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ)
    (D : Pieces) (side : Side) (s t : ℝ) :
    finalCenterSlopeAt P φm φp Qm Qp p₀ E D side 0 s t =
      centerSlope P φm φp Qm Qp p₀ E D side s t := rfl
theorem finalClosedSide_hasDerivWithinAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {F : Field} {side : Side} {t : ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) :
    HasDerivWithinAt (fun x => F x t)
      (Rev127ReviewPlanSecondOrder.sideDx P side F (P.x0 t) t)
      (sideInterval P side t) (P.x0 t) := by
  have hmem : P.x0 t ∈ sideInterval P side t := by
    cases side with
    | minus => exact interface_mem_left i4.toSimple t
    | plus => exact interface_mem_right i4.toSimple t
  simpa only [Rev127ReviewPlanSecondOrder.sideDx] using
    (((slice_contDiffOn hF).differentiableOn (by norm_num)) _ hmem).hasDerivWithinAt
theorem finalAssembledSide_eq_uncut_near
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s x t : ℝ) (hx : (x, t) ∈ sideDomain P side)
    (hnear : |x - P.x0 t| ≤ (c4StagePack i4 fixed).d_com) :
    assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s x t =
      finalUncutSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s x t := by
  have hχ := L.cutoff_near side x t hx hnear
  simp only [assembledSide, finalUncutSide]
  rw [hχ]
  ring
theorem finalUncutSide_hasDerivWithinAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => finalUncutSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) side σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s t)
      (sideInterval P side t) (P.x0 t) := by
  let D := finalPieces i4 fixed remaining
  let q := level P φm φp Qm Qp E D σ s t (p₀ t)
  have hφ := finalClosedSide_hasDerivWithinAt i4 (t := t)
    ((outer_contDiffOn_three i4.toSimple side).of_le (by norm_num))
  have hr := finalClosedSide_hasDerivWithinAt i4 (t := t)
    (regular1_contDiffOn_one_closed i4.toSimple (side := side))
  have h2 : HasDerivWithinAt (fun x => D.outer2 side x t)
      (Rev127ReviewPlanSecondOrder.sideDx P side (D.outer2 side) (P.x0 t) t)
      (sideInterval P side t) (P.x0 t) := by
    exact finalClosedSide_hasDerivWithinAt i4
      (outer2Frozen_contDiffOn_one_closed i4.toSimple (side := side))
  have hμ : HasDerivWithinAt (fun x => D.mu side x t)
      (Rev127ReviewPlanSecondOrder.sideDx P side (D.mu side) (P.x0 t) t)
      (sideInterval P side t) (P.x0 t) := by
    exact finalClosedSide_hasDerivWithinAt i4
      ((muSide_contDiffOn_two_closed i4.toSimple side).of_le (by norm_num))
  have hQ0 := finalFamily_physical_hasDerivWithinAt (P := P) (p₀ := p₀) hs
    (L.family_class side).1 hp
  have hQ1 := finalFamily_physical_hasDerivWithinAt (P := P) (p₀ := p₀) hs
    (L.family_class side).2.1 hp
  have hQ2 := finalFamily_physical_hasDerivWithinAt (P := P) (p₀ := p₀) hs
    (L.family_class side).2.2.1 hp
  have hq0 := finalFamily_physical_hasDerivWithinAt (P := P) (p₀ := p₀) hs
    (L.family_class side).2.2.2.1 hp
  have hq1 := finalFamily_physical_hasDerivWithinAt (P := P) (p₀ := p₀) hs
    ((L.family_class side).2.2.2.2 σ hσ) hp
  have hreg := (hφ.add (hr.const_mul s)).add (h2.const_mul (s ^ 2))
  have hlayer := (hQ0.add (hQ1.const_mul s)).add (hQ2.const_mul (s ^ 2))
  have hcorr := (hμ.add (hq0.add (hq1.const_mul s))).const_mul (σ * s ^ 2)
  have htotal := (hreg.add hlayer).add hcorr
  convert htotal using 1
  · ext x
    simp only [finalUncutSide, regPoly, Pi.add_apply, D]
    ring
  · simp only [finalInterfaceSlope, finalCenterSlopeAt]
    field_simp [hs.ne']
    ring
theorem finalAssembledSide_hasDerivWithinAt
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) side σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s t)
      (sideInterval P side t) (P.x0 t) := by
  have hd := (c4StagePack i4 fixed).pos.2.2.2.1
  have hU := finalUncutSide_hasDerivWithinAt i4 fixed remaining L side σ s t hσ hs hp
  apply hU.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd))]
      with x hxI hx
    have hxD : (x, t) ∈ sideDomain P side := by
      have hxmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hxI
      exact hxmem
    exact finalAssembledSide_eq_uncut_near i4 fixed remaining L side σ s x t hxD
      (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
  · apply finalAssembledSide_eq_uncut_near i4 fixed remaining L side σ s (P.x0 t) t
    · cases side with
      | minus => exact interface_mem_left i4.toSimple t
      | plus => exact interface_mem_right i4.toSimple t
    · simp only [sub_self, abs_zero]
      exact hd.le
theorem finalAssembledSide_hasDerivWithinAt_left
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) .minus σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus σ s t)
      (Iio (P.x0 t)) (P.x0 t) := by
  have hgeo := i4.toInputs.h.geometry.interface_inside t
  have h := finalAssembledSide_hasDerivWithinAt i4 fixed remaining L .minus σ s t hσ hs hp
  have hIoo : HasDerivWithinAt (fun x => assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) .minus σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus σ s t)
      (Ioo (-1) (P.x0 t)) (P.x0 t) := h.mono Ioo_subset_Icc_self
  apply hIoo.mono_of_mem_nhdsWithin
  have hmem := inter_mem (self_mem_nhdsWithin : Iio (P.x0 t) ∈ 𝓝[Iio (P.x0 t)] (P.x0 t))
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgeo.1))
  rw [show Ioo (-1) (P.x0 t) = Iio (P.x0 t) ∩ Ioi (-1) by
    ext x; simp only [mem_Ioo, mem_Iio, mem_Ioi, mem_inter_iff]; tauto]
  exact hmem
theorem finalAssembledSide_hasDerivWithinAt_right
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => assembledSide P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) .plus σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .plus σ s t)
      (Ioi (P.x0 t)) (P.x0 t) := by
  have hgeo := i4.toInputs.h.geometry.interface_inside t
  have h := finalAssembledSide_hasDerivWithinAt i4 fixed remaining L .plus σ s t hσ hs hp
  exact (h.mono Ioo_subset_Icc_self).Ioi_of_Ioo hgeo.2
theorem finalBarrier_hasDerivWithinAt_left
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => barrier P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus σ s t)
      (Iio (P.x0 t)) (P.x0 t) := by
  have h := finalAssembledSide_hasDerivWithinAt_left i4 fixed remaining L σ s t hσ hs hp
  apply h.congr
  · intro x hx
    have hx' : x < P.x0 t := hx
    simp only [barrier, hx'.le, ite_true]
  · simp [barrier]
theorem finalBarrier_hasDerivWithinAt_right
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun x => barrier P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) σ s x t)
      (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .plus σ s t)
      (Ioi (P.x0 t)) (P.x0 t) := by
  have h := finalAssembledSide_hasDerivWithinAt_right i4 fixed remaining L σ s t hσ hs hp
  apply h.congr
  · intro x hx
    have hx' : P.x0 t < x := hx
    simp only [barrier, not_le.mpr hx', ite_false]
  · calc
      barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) σ s (P.x0 t) t =
          assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus σ s
            (P.x0 t) t := by simp [barrier]
      _ = level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) :=
        finalAssembledSide_interface i4 fixed remaining L .minus σ s t hσ hp
      _ = assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .plus σ s
            (P.x0 t) t :=
        (finalAssembledSide_interface i4 fixed remaining L .plus σ s t hσ hp).symm
theorem finalBarrier_left_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) σ s x t) (Iio (P.x0 t)) (P.x0 t) =
      finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .minus σ s t :=
  (finalBarrier_hasDerivWithinAt_left i4 fixed remaining L σ s t hσ hs hp).derivWithin
    (uniqueDiffWithinAt_Iio _)
theorem finalBarrier_right_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
      (finalPieces i4 fixed remaining) σ s x t) (Ioi (P.x0 t)) (P.x0 t) =
      finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) .plus σ s t :=
  (finalBarrier_hasDerivWithinAt_right i4 fixed remaining L σ s t hσ hs hp).derivWithin
    (uniqueDiffWithinAt_Ioi _)
theorem finalPieces_interfaceTraces
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (σ s : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hlevel : ∀ t, |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) -
      p₀ t| < (c4StagePack i4 fixed).r_com) :
    InterfaceTraces (barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) σ s) P.x0 where
  left t := by
    have h := finalBarrier_hasDerivWithinAt_left i4 fixed remaining L σ s t hσ hs (hlevel t)
    rw [h.derivWithin (uniqueDiffWithinAt_Iio _)]
    exact h
  right t := by
    have h := finalBarrier_hasDerivWithinAt_right i4 fixed remaining L σ s t hσ hs (hlevel t)
    rw [h.derivWithin (uniqueDiffWithinAt_Ioi _)]
    exact h
theorem finalSideA_param_sub_abs_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) {B : ℝ}
    (hB : ∀ t u, u ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ B)
    {t a b : ℝ} (ha : a ∈ Icc P.stateLo P.stateHi) (hb : b ∈ Icc P.stateLo P.stateHi) :
    |sideA P side b (P.x0 t) t 0 - sideA P side a (P.x0 t) t 0| ≤ B * |b - a| := by
  let A := fun q => sideA P side q (P.x0 t) t 0
  have hA : ContDiffOn ℝ 1 A (Icc P.stateLo P.stateHi) := by
    cases side with
    | minus =>
      exact (sideSlice_contDiffOn i4.toSimple .minus t).of_le (by norm_num)
    | plus =>
      exact (sideSlice_contDiffOn i4.toSimple .plus t).of_le (by norm_num)
  have hbder : ∀ y ∈ Icc P.stateLo P.stateHi,
      ‖derivWithin A (Icc P.stateLo P.stateHi) y‖ ≤ B := by
    intro y hy
    simpa only [A, Real.norm_eq_abs] using hB t y hy
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (hA.differentiableOn (by norm_num)) hbder (convex_Icc _ _) ha hb
  simpa only [A, Real.norm_eq_abs] using h
theorem finalQ0Slope_exists_mean_value
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t a b : ℝ} (hab : a ≠ b)
    (ha : |a - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hb : |b - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∃ c ∈ uIcc a b, p2Q0Slope (instPieces i4 fixed remaining) side t b -
      p2Q0Slope (instPieces i4 fixed remaining) side t a =
        (b - a) * sideA P side c (P.x0 t) t 0 := by
  have key : ∀ {x y : ℝ}, x < y →
      |x - p₀ t| < (c4StagePack i4 fixed).r_com →
      |y - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∃ c ∈ Ioo x y, p2Q0Slope (instPieces i4 fixed remaining) side t y -
        p2Q0Slope (instPieces i4 fixed remaining) side t x =
          (y - x) * sideA P side c (P.x0 t) t 0 := by
    intro x y hxy hx hy
    let f := fun q => p2Q0Slope (instPieces i4 fixed remaining) side t q
    have htube : ∀ z ∈ Icc x y, |z - p₀ t| < (c4StagePack i4 fixed).r_com := by
      intro z hz
      exact final_mem_parameterTube_uIcc hx hy z (by rwa [uIcc_of_le hxy.le])
    have hf : ContDiffOn ℝ 3 f (Icc x y) :=
      (p2Q0Slice_contDiffOn_three i4 fixed remaining side t).mono htube
    obtain ⟨c, hc, hval⟩ := exists_deriv_eq_slope f hxy hf.continuousOn
      (fun z hz => by
        have hzU := htube z (Ioo_subset_Icc_self hz)
        have hopen : IsOpen {q : ℝ | |q - p₀ t| < (c4StagePack i4 fixed).r_com} :=
          (isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous _).preimage
            (continuous_const.prodMk continuous_id)
        have hAt := (p2Q0Slice_contDiffOn_three i4 fixed remaining side t).contDiffAt
          (hopen.mem_nhds hzU)
        exact hAt.differentiableAt (by norm_num) |>.differentiableWithinAt)
    have hcU := htube c (Ioo_subset_Icc_self hc)
    have hd := (p2Q0Slope_hasDerivAt i4 fixed remaining side hcU).deriv
    rw [hd] at hval
    refine ⟨c, hc, ?_⟩
    change f y - f x = (y - x) * sideA P side c (P.x0 t) t 0
    rw [hval]
    field_simp [sub_ne_zero.mpr hxy.ne']
  rcases lt_or_gt_of_ne hab with hab' | hab'
  · obtain ⟨c, hc, h⟩ := key hab' ha hb
    refine ⟨c, ?_, h⟩
    rw [uIcc_of_le hab'.le]
    exact Ioo_subset_Icc_self hc
  · obtain ⟨c, hc, h⟩ := key hab' hb ha
    refine ⟨c, ?_, by linear_combination -h⟩
    rw [uIcc_comm, uIcc_of_le hab'.le]
    exact Ioo_subset_Icc_self hc
theorem finalQ0Slope_signed_shift_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t σ s,
      σ ∈ ({-1, 1} : Set ℝ) → 0 < s → s < sm →
      |p2Q0Slope (instPieces i4 fixed (finalRemaining i4 fixed remaining)) side t
          (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t)) -
        p2Q0Slope (instPieces i4 fixed (finalRemaining i4 fixed remaining)) side t
          (level P φm φp Qm Qp E (finalPieces i4 fixed remaining) 0 s t (p₀ t)) -
        σ * finalDelta i4 fixed remaining * s ^ 2 * sideA P side (p₀ t) (P.x0 t) t 0| ≤
        C * s ^ 3 := by
  let seed := finalRemaining i4 fixed remaining
  let D := finalPieces i4 fixed remaining
  let δ := finalDelta i4 fixed remaining
  obtain ⟨H, smH, hH, hsmH, hsmH1, hw⟩ := exists_matching_level_window i4 fixed seed
  obtain ⟨B, hB, hb⟩ := exists_coef_deriv_bound i4.toSimple side
  obtain ⟨sL, hsL, hsLE, hlevel⟩ := finalPieces_levels_half_tube i4 fixed remaining
  have hδ : 0 < δ := finalDelta_pos i4 fixed remaining
  let C := δ * B * (H + δ) + 1
  let sm := min smH sL
  have hsm : 0 < sm := lt_min hsmH hsL
  have hsm1 : sm ≤ 1 := (min_le_left _ _).trans hsmH1
  refine ⟨C, sm, by dsimp [C]; positivity, hsm, hsm1, ?_⟩
  intro t σ s hσ hs hss
  have hsH : s < smH := hss.trans_le (min_le_left _ _)
  have hsL' : s < sL := hss.trans_le (min_le_right _ _)
  have hs1 : s ≤ 1 := (hss.trans_le hsm1).le
  let qc := level P φm φp Qm Qp E D 0 s t (p₀ t)
  let qσ := level P φm φp Qm Qp E D σ s t (p₀ t)
  have hqcEq : qc = levelCurve (p₀ t) (p1 P φm φp Qm Qp E t)
      (p2cand i4 fixed seed t) s := by
    exact c4StagePiecesQ2P2_level i4 fixed seed s t
  have hqc0 : |qc - p₀ t| ≤ H * s := by
    rw [hqcEq]
    exact (hw t s hs hsH).1
  have hqc : |qc - p₀ t| < (c4StagePack i4 fixed).r_com := by
    have h := (hw t s hs hsH).2
    rw [← hqcEq] at h
    exact h.trans (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hqσ : |qσ - p₀ t| < (c4StagePack i4 fixed).r_com := by
    exact (hlevel s hs hsL' t σ hσ).trans_lt
      (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hshift : qσ - qc = σ * δ * s ^ 2 := by
    simp only [qσ, qc, Rev127ReviewPlanSecondOrder.level, D, δ, finalPieces_delta]
    ring
  have hshift0 : qσ - qc ≠ 0 := by
    rw [hshift]
    exact mul_ne_zero (mul_ne_zero (ne_zero_of_mem_sign hσ) hδ.ne') (pow_ne_zero 2 hs.ne')
  have hab : qc ≠ qσ := by
    intro heq
    apply hshift0
    rw [heq]
    simp
  obtain ⟨c, hc, hmean⟩ := finalQ0Slope_exists_mean_value i4 fixed seed side hab hqc hqσ
  have hcTube : |c - p₀ t| < (c4StagePack i4 fixed).r_com :=
    final_mem_parameterTube_uIcc hqc hqσ c hc
  have hcState : c ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (finalTube_mem_Ioo i4 fixed seed hcTube)
  have hp0State : p₀ t ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (p0_mem_Ioo i4.toSimple t)
  have hAdiff := finalSideA_param_sub_abs_le i4 side hb (t := t) hp0State hcState
  have hshiftAbs : |qσ - qc| = δ * s ^ 2 := by
    rw [hshift, abs_mul, abs_mul, abs_of_mem_sign hσ, abs_of_pos hδ,
      abs_of_pos (by positivity : 0 < s ^ 2), one_mul]
  have hqσ0 : |qσ - p₀ t| ≤ (H + δ) * s := by
    calc
      |qσ - p₀ t| = |(qc - p₀ t) + (qσ - qc)| := by congr 1; ring
      _ ≤ |qc - p₀ t| + |qσ - qc| := abs_add_le _ _
      _ ≤ H * s + δ * s ^ 2 := by rw [hshiftAbs]; exact add_le_add hqc0 le_rfl
      _ ≤ (H + δ) * s := by
        have hs2 : s ^ 2 ≤ s := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hs2 hδ.le]
  have hc0 : |c - p₀ t| ≤ (H + δ) * s :=
    final_abs_sub_of_mem_uIcc
      (hqc0.trans (by nlinarith [mul_nonneg hδ.le hs.le])) hqσ0 hc
  have hid : p2Q0Slope (instPieces i4 fixed seed) side t qσ -
      p2Q0Slope (instPieces i4 fixed seed) side t qc -
        σ * δ * s ^ 2 * sideA P side (p₀ t) (P.x0 t) t 0 =
      (qσ - qc) * (sideA P side c (P.x0 t) t 0 - sideA P side (p₀ t) (P.x0 t) t 0) := by
    rw [hshift] at hmean ⊢
    linear_combination hmean
  change |p2Q0Slope (instPieces i4 fixed seed) side t qσ -
    p2Q0Slope (instPieces i4 fixed seed) side t qc -
      σ * δ * s ^ 2 * sideA P side (p₀ t) (P.x0 t) t 0| ≤ C * s ^ 3
  rw [hid]
  calc
    |(qσ - qc) * (sideA P side c (P.x0 t) t 0 - sideA P side (p₀ t) (P.x0 t) t 0)| =
        |qσ - qc| * |sideA P side c (P.x0 t) t 0 - sideA P side (p₀ t) (P.x0 t) t 0| :=
      abs_mul _ _
    _ ≤ (δ * s ^ 2) * (B * |c - p₀ t|) := by
      rw [hshiftAbs]
      exact mul_le_mul_of_nonneg_left hAdiff (by positivity)
    _ ≤ (δ * s ^ 2) * (B * ((H + δ) * s)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc0 hB) (by positivity)
    _ = (δ * B * (H + δ)) * s ^ 3 := by ring
    _ ≤ C * s ^ 3 := by
      have hs3 : 0 < s ^ 3 := by positivity
      dsimp [C]
      nlinarith
theorem finalFamilySlope_param_sub_abs_le
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (Q : Family) {t a b : ℝ}
    (hQ : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => familyXi (layerDomain side) Q
      z.1 z.2.1 z.2.2) (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com))
    (hP : ∀ y ∈ uIcc a b, |familyP (familyXi (layerDomain side) Q) 0 t y| ≤ Ctail)
    (ha : |a - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hb : |b - p₀ t| < (c4StagePack i4 fixed).r_com) :
    |familyXi (layerDomain side) Q 0 t b - familyXi (layerDomain side) Q 0 t a| ≤
      Ctail * |b - a| := by
  have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  have hP' : ∀ y ∈ uIcc a b, |familyP (familyXi (layerDomain side) Q) 0 t y| ≤
      Ctail * Real.exp (-κ * |(0 : ℝ)|) := by
    intro y hy
    simpa only [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using hP y hy
  have h := finalFamily_param_sub_abs_le i4 fixed remaining L side (familyXi (layerDomain side) Q)
    (ξ := 0) hQ hP' h0 ha hb
  simpa only [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using h
theorem finalQ0Slope_jump_eq
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {t q : ℝ}
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    familyXi (layerDomain .plus) ((finalPieces i4 fixed remaining).q0 .plus) 0 t q -
      familyXi (layerDomain .minus) ((finalPieces i4 fixed remaining).q0 .minus) 0 t q =
        finalQ0Jump i4 fixed remaining t := by
  change familyXi (layerDomain .plus)
      ((c4StagePiecesQ2P2 i4 fixed (finalRemaining i4 fixed remaining)).q0 .plus) 0 t q -
    familyXi (layerDomain .minus)
      ((c4StagePiecesQ2P2 i4 fixed (finalRemaining i4 fixed remaining)).q0 .minus) 0 t q = _
  rw [c4StagePack_q0Full_interface_slope i4 fixed (finalRemaining i4 fixed remaining) .plus hq,
    c4StagePack_q0Full_interface_slope i4 fixed (finalRemaining i4 fixed remaining) .minus hq]
  rfl
theorem finalPieces_interfaceJump_cubic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (hC : 0 < Ctail) :
    ∃ C sm : ℝ, 0 < C ∧ 0 < sm ∧ sm ≤ 1 ∧ ∀ t σ s,
      σ ∈ ({-1, 1} : Set ℝ) → 0 < s → s < sm →
      |s * (finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
          .plus σ s t -
        finalInterfaceSlope P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
          .minus σ s t) -
        σ * s ^ 2 * (finalDelta i4 fixed remaining * levelDen P φm φp Qm Qp t +
          finalQ0Jump i4 fixed remaining t)| ≤ C * s ^ 3 := by
  let D := finalPieces i4 fixed remaining
  let δ := finalDelta i4 fixed remaining
  let seed := finalRemaining i4 fixed remaining
  obtain ⟨CM, smM, hCM, hsmM, hmatch⟩ := finalPieces_center_matching_cubic i4 fixed remaining
  obtain ⟨H, smH, hH, hsmH, hsmH1, hw⟩ := exists_matching_level_window i4 fixed seed
  obtain ⟨CP, smP, hCP, hsmP, hsmP1, hQ0P⟩ :=
    finalQ0Slope_signed_shift_bound i4 fixed remaining .plus
  obtain ⟨CM0, smM0, hCM0, hsmM0, hsmM01, hQ0M⟩ :=
    finalQ0Slope_signed_shift_bound i4 fixed remaining .minus
  obtain ⟨Nm, hNm, hμm⟩ := finalMuSlope_bounded i4 .minus
  obtain ⟨Np, hNp, hμp⟩ := finalMuSlope_bounded i4 .plus
  obtain ⟨sL, hsL, hsLE, hlevel⟩ := finalPieces_levels_half_tube i4 fixed remaining
  have hδ : 0 < δ := finalDelta_pos i4 fixed remaining
  let C := CM + CP + CM0 + 4 * Ctail * δ + Nm + Np + 2 * Ctail + 1
  let sm := min smM (min smP (min smM0 (min smH sL)))
  have hsm : 0 < sm := lt_min hsmM (lt_min hsmP (lt_min hsmM0 (lt_min hsmH hsL)))
  have hsm1 : sm ≤ 1 := by
    dsimp [sm]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans hsmP1
  refine ⟨C, sm, by dsimp [C]; positivity, hsm, hsm1, ?_⟩
  intro t σ s hσ hs hss
  have hsM : s < smM := hss.trans_le (min_le_left _ _)
  have hsP : s < smP := hss.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsM0 : s < smM0 :=
    hss.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsH : s < smH :=
    hss.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hsL' : s < sL :=
    hss.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hs1 : s ≤ 1 := (hss.trans_le hsm1).le
  let qc := level P φm φp Qm Qp E D 0 s t (p₀ t)
  let qσ := level P φm φp Qm Qp E D σ s t (p₀ t)
  have hqcEq : qc = levelCurve (p₀ t) (p1 P φm φp Qm Qp E t)
      (p2cand i4 fixed seed t) s := c4StagePiecesQ2P2_level i4 fixed seed s t
  have hqc : |qc - p₀ t| < (c4StagePack i4 fixed).r_com := by
    rw [hqcEq]
    exact (hw t s hs hsH).2.trans (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hqσ : |qσ - p₀ t| < (c4StagePack i4 fixed).r_com :=
    (hlevel s hs hsL' t σ hσ).trans_lt
      (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hshift : qσ - qc = σ * δ * s ^ 2 := by
    simp only [qσ, qc, Rev127ReviewPlanSecondOrder.level, D, δ, finalPieces_delta]
    ring
  have hshiftAbs : |qσ - qc| = δ * s ^ 2 := by
    rw [hshift, abs_mul, abs_mul, abs_of_mem_sign hσ, abs_of_pos hδ,
      abs_of_pos (by positivity : 0 < s ^ 2), one_mul]
  let eM := centerSlope P φm φp Qm Qp p₀ E D .plus s t -
    centerSlope P φm φp Qm Qp p₀ E D .minus s t
  let e0P := familyXi (layerDomain .plus) (D.Q0 .plus) 0 t qσ -
    familyXi (layerDomain .plus) (D.Q0 .plus) 0 t qc -
    σ * δ * s ^ 2 * sideA P .plus (p₀ t) (P.x0 t) t 0
  let e0M := familyXi (layerDomain .minus) (D.Q0 .minus) 0 t qσ -
    familyXi (layerDomain .minus) (D.Q0 .minus) 0 t qc -
    σ * δ * s ^ 2 * sideA P .minus (p₀ t) (P.x0 t) t 0
  let e1P := familyXi (layerDomain .plus) (D.Q1 .plus) 0 t qσ -
    familyXi (layerDomain .plus) (D.Q1 .plus) 0 t qc
  let e1M := familyXi (layerDomain .minus) (D.Q1 .minus) 0 t qσ -
    familyXi (layerDomain .minus) (D.Q1 .minus) 0 t qc
  let e2P := familyXi (layerDomain .plus) (D.Q2 .plus) 0 t qσ -
    familyXi (layerDomain .plus) (D.Q2 .plus) 0 t qc
  let e2M := familyXi (layerDomain .minus) (D.Q2 .minus) 0 t qσ -
    familyXi (layerDomain .minus) (D.Q2 .minus) 0 t qc
  let eμ := Rev127ReviewPlanSecondOrder.sideDx P .plus (D.mu .plus) (P.x0 t) t -
    Rev127ReviewPlanSecondOrder.sideDx P .minus (D.mu .minus) (P.x0 t) t
  let eQ := familyXi (layerDomain .plus) (D.q1 .plus σ) 0 t qσ -
    familyXi (layerDomain .minus) (D.q1 .minus σ) 0 t qσ
  have h0P := hQ0P t σ s hσ hs hsP
  have h0M := hQ0M t σ s hσ hs hsM0
  change |e0P| ≤ CP * s ^ 3 at h0P
  change |e0M| ≤ CM0 * s ^ 3 at h0M
  have h1P : |e1P| ≤ Ctail * |qσ - qc| := by
    apply finalFamilySlope_param_sub_abs_le i4 fixed remaining L .plus (D.Q1 .plus)
      (L.family_class .plus).2.1.xi_c1 _ hqc hqσ
    intro y hy
    have hyU := final_mem_parameterTube_uIcc hqc hqσ y hy
    have ht := (L.family_tail .plus 0 t y (by simp [layerDomain]) hyU).2.1 1 0 1 (by omega)
    simpa only [familyJet, familyP, familyXi, iteratedDeriv_one, iteratedDeriv_zero,
      iteratedDerivWithin_one, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have h1M : |e1M| ≤ Ctail * |qσ - qc| := by
    apply finalFamilySlope_param_sub_abs_le i4 fixed remaining L .minus (D.Q1 .minus)
      (L.family_class .minus).2.1.xi_c1 _ hqc hqσ
    intro y hy
    have hyU := final_mem_parameterTube_uIcc hqc hqσ y hy
    have ht := (L.family_tail .minus 0 t y (by simp [layerDomain]) hyU).2.1 1 0 1 (by omega)
    simpa only [familyJet, familyP, familyXi, iteratedDeriv_one, iteratedDeriv_zero,
      iteratedDerivWithin_one, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have h2P : |e2P| ≤ Ctail * |qσ - qc| := by
    apply finalFamilySlope_param_sub_abs_le i4 fixed remaining L .plus (D.Q2 .plus)
      (L.family_class .plus).2.2.1.xi_c1 _ hqc hqσ
    intro y hy
    have hyU := final_mem_parameterTube_uIcc hqc hqσ y hy
    have ht := (L.family_tail .plus 0 t y (by simp [layerDomain]) hyU).2.2.1 1 0 1
      (by omega) (by omega)
    simpa only [familyJet, familyP, familyXi, iteratedDeriv_one, iteratedDeriv_zero,
      iteratedDerivWithin_one, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have h2M : |e2M| ≤ Ctail * |qσ - qc| := by
    apply finalFamilySlope_param_sub_abs_le i4 fixed remaining L .minus (D.Q2 .minus)
      (L.family_class .minus).2.2.1.xi_c1 _ hqc hqσ
    intro y hy
    have hyU := final_mem_parameterTube_uIcc hqc hqσ y hy
    have ht := (L.family_tail .minus 0 t y (by simp [layerDomain]) hyU).2.2.1 1 0 1
      (by omega) (by omega)
    simpa only [familyJet, familyP, familyXi, iteratedDeriv_one, iteratedDeriv_zero,
      iteratedDerivWithin_one, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have hμP : |Rev127ReviewPlanSecondOrder.sideDx P .plus (D.mu .plus) (P.x0 t) t| ≤ Np :=
    hμp (P.x0 t, t) (interface_mem_right i4.toSimple t)
  have hμM : |Rev127ReviewPlanSecondOrder.sideDx P .minus (D.mu .minus) (P.x0 t) t| ≤ Nm :=
    hμm (P.x0 t, t) (interface_mem_left i4.toSimple t)
  have hQ1P : |familyXi (layerDomain .plus) (D.q1 .plus σ) 0 t qσ| ≤ Ctail := by
    have ht := (L.family_tail .plus 0 t qσ (by simp [layerDomain]) hqσ).2.2.2 σ hσ
      1 0 0 (by omega) (by omega)
    simpa only [familyJet, familyXi, iteratedDeriv_zero, iteratedDerivWithin_one,
      abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have hQ1M : |familyXi (layerDomain .minus) (D.q1 .minus σ) 0 t qσ| ≤ Ctail := by
    have ht := (L.family_tail .minus 0 t qσ (by simp [layerDomain]) hqσ).2.2.2 σ hσ
      1 0 0 (by omega) (by omega)
    simpa only [familyJet, familyXi, iteratedDeriv_zero, iteratedDerivWithin_one,
      abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using ht
  have hid : s * (finalInterfaceSlope P φm φp Qm Qp p₀ E D .plus σ s t -
        finalInterfaceSlope P φm φp Qm Qp p₀ E D .minus σ s t) -
      σ * s ^ 2 * (δ * levelDen P φm φp Qm Qp t + finalQ0Jump i4 fixed remaining t) =
      eM + (e0P - e0M) + s * (e1P - e1M) + s ^ 2 * (e2P - e2M) +
        σ * s ^ 3 * eμ + σ * s ^ 3 * eQ := by
    simp only [eM, e0P, e0M, e1P, e1M, e2P, e2M, eμ, eQ,
      finalInterfaceSlope, finalCenterSlopeAt, centerSlope]
    rw [levelDen_eq_sideA i4.toSimple fixed t]
    field_simp [hs.ne']
    linear_combination σ * s ^ 2 * (finalQ0Slope_jump_eq i4 fixed remaining hqσ)
  rw [hshiftAbs] at h1P h1M h2P h2M
  have h1s : |s * (e1P - e1M)| ≤ (2 * Ctail * δ) * s ^ 3 := by
    rw [abs_mul, abs_of_pos hs]
    have hsub : |e1P - e1M| ≤ 2 * (Ctail * (δ * s ^ 2)) := by
      have h := (abs_sub e1P e1M).trans (add_le_add h1P h1M)
      convert h using 1
      ring
    calc
      s * |e1P - e1M| ≤ s * (2 * (Ctail * (δ * s ^ 2))) :=
        mul_le_mul_of_nonneg_left hsub hs.le
      _ = (2 * Ctail * δ) * s ^ 3 := by ring
  have h2s : |s ^ 2 * (e2P - e2M)| ≤ (2 * Ctail * δ) * s ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    have hsub : |e2P - e2M| ≤ 2 * (Ctail * (δ * s ^ 2)) := by
      have h := (abs_sub e2P e2M).trans (add_le_add h2P h2M)
      convert h using 1
      ring
    have hraw : s ^ 2 * |e2P - e2M| ≤ (2 * Ctail * δ) * s ^ 4 := by
      calc
        s ^ 2 * |e2P - e2M| ≤ s ^ 2 * (2 * (Ctail * (δ * s ^ 2))) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (2 * Ctail * δ) * s ^ 4 := by ring
    have hs4 : s ^ 4 ≤ s ^ 3 := by
      calc
        s ^ 4 = s ^ 3 * s := by ring
        _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = s ^ 3 := by ring
    exact hraw.trans (mul_le_mul_of_nonneg_left hs4 (by positivity))
  have hμs : |σ * s ^ 3 * eμ| ≤ (Nm + Np) * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_mem_sign hσ, abs_of_pos (by positivity : 0 < s ^ 3), one_mul]
    have hsub : |eμ| ≤ Np + Nm := (abs_sub _ _).trans (add_le_add hμP hμM)
    calc
      s ^ 3 * |eμ| ≤ s ^ 3 * (Np + Nm) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (Nm + Np) * s ^ 3 := by ring
  have hQs : |σ * s ^ 3 * eQ| ≤ (2 * Ctail) * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_mem_sign hσ, abs_of_pos (by positivity : 0 < s ^ 3), one_mul]
    have hsub : |eQ| ≤ 2 * Ctail := by
      have h := (abs_sub _ _).trans (add_le_add hQ1P hQ1M)
      convert h using 1
      ring
    calc
      s ^ 3 * |eQ| ≤ s ^ 3 * (2 * Ctail) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (2 * Ctail) * s ^ 3 := by ring
  change |s * (finalInterfaceSlope P φm φp Qm Qp p₀ E D .plus σ s t -
      finalInterfaceSlope P φm φp Qm Qp p₀ E D .minus σ s t) -
    σ * s ^ 2 * (δ * levelDen P φm φp Qm Qp t + finalQ0Jump i4 fixed remaining t)| ≤ C * s ^ 3
  rw [hid]
  calc
    |eM + (e0P - e0M) + s * (e1P - e1M) + s ^ 2 * (e2P - e2M) +
        σ * s ^ 3 * eμ + σ * s ^ 3 * eQ|
      ≤ |eM + (e0P - e0M) + s * (e1P - e1M) + s ^ 2 * (e2P - e2M) + σ * s ^ 3 * eμ| +
        |σ * s ^ 3 * eQ| := abs_add_le _ _
    _ ≤ (|eM + (e0P - e0M) + s * (e1P - e1M) + s ^ 2 * (e2P - e2M)| +
        |σ * s ^ 3 * eμ|) + |σ * s ^ 3 * eQ| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|eM + (e0P - e0M) + s * (e1P - e1M)| + |s ^ 2 * (e2P - e2M)|) +
        |σ * s ^ 3 * eμ|) + |σ * s ^ 3 * eQ| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (((|eM + (e0P - e0M)| + |s * (e1P - e1M)|) + |s ^ 2 * (e2P - e2M)|) +
        |σ * s ^ 3 * eμ|) + |σ * s ^ 3 * eQ| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ ((((|eM| + |e0P - e0M|) + |s * (e1P - e1M)|) + |s ^ 2 * (e2P - e2M)|) +
        |σ * s ^ 3 * eμ|) + |σ * s ^ 3 * eQ| :=
      add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ ((((|eM| + (|e0P| + |e0M|)) + |s * (e1P - e1M)|) + |s ^ 2 * (e2P - e2M)|) +
        |σ * s ^ 3 * eμ|) + |σ * s ^ 3 * eQ| := by
      gcongr
      exact abs_sub _ _
    _ ≤ CM * s ^ 3 + (CP * s ^ 3 + CM0 * s ^ 3) + (2 * Ctail * δ) * s ^ 3 +
        (2 * Ctail * δ) * s ^ 3 + (Nm + Np) * s ^ 3 + (2 * Ctail) * s ^ 3 := by
      have hm := hmatch t s hs hsM
      change |eM| ≤ CM * s ^ 3 at hm
      nlinarith
    _ = (C - 1) * s ^ 3 := by dsimp [C]; ring
    _ ≤ C * s ^ 3 := by nlinarith [pow_pos hs 3]
theorem finalPieces_jump_upper
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ t,
      derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) 1 s x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) 1 s x t) (Iio (P.x0 t)) (P.x0 t) ≤ -s / 2 := by
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  obtain ⟨C, sm, hCpos, hsm, hsm1, herr⟩ := finalPieces_interfaceJump_cubic i4 fixed remaining L hC
  obtain ⟨sL, hsL, hsLE, hlevel⟩ := finalPieces_levels_in_tube i4 fixed remaining
  let s₀ := min sm (min sL (1 / (2 * (C + 1))))
  have hs₀ : 0 < s₀ := lt_min hsm (lt_min hsL (by positivity))
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hss t
  have hsSm : s < sm := hss.trans_le (min_le_left _ _)
  have hsL' : s < sL := hss.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwin : s < 1 / (2 * (C + 1)) :=
    hss.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσ : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hp := hlevel s hs hsL' t 1 hσ
  rw [finalBarrier_right_deriv i4 fixed remaining L 1 s t hσ hs hp,
    finalBarrier_left_deriv i4 fixed remaining L 1 s t hσ hs hp]
  have he0 := herr t 1 s hσ hs hsSm
  simp only [one_mul] at he0
  have he := (le_abs_self _).trans he0
  have hd := finalDelta_jump_dominates i4 fixed remaining t
  have hCs : C * s < 1 / 2 := by
    have hpos : 0 < 2 * (C + 1) := by positivity
    have hmul := (lt_div_iff₀ hpos).mp hwin
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left hd (sq_nonneg s)
  apply le_of_mul_le_mul_left (a := s) _ hs
  nlinarith [sq_pos_of_pos hs]
theorem finalPieces_jump_lower
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ t,
      s / 2 ≤ derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) (-1) s x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => barrier P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) (-1) s x t) (Iio (P.x0 t)) (P.x0 t) := by
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  obtain ⟨C, sm, hCpos, hsm, hsm1, herr⟩ := finalPieces_interfaceJump_cubic i4 fixed remaining L hC
  obtain ⟨sL, hsL, hsLE, hlevel⟩ := finalPieces_levels_in_tube i4 fixed remaining
  let s₀ := min sm (min sL (1 / (2 * (C + 1))))
  have hs₀ : 0 < s₀ := lt_min hsm (lt_min hsL (by positivity))
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hss t
  have hsSm : s < sm := hss.trans_le (min_le_left _ _)
  have hsL' : s < sL := hss.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwin : s < 1 / (2 * (C + 1)) :=
    hss.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσ : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hp := hlevel s hs hsL' t (-1) hσ
  rw [finalBarrier_right_deriv i4 fixed remaining L (-1) s t hσ hs hp,
    finalBarrier_left_deriv i4 fixed remaining L (-1) s t hσ hs hp]
  have he0 := herr t (-1) s hσ hs hsSm
  simp only [neg_one_mul] at he0
  have he : -(C * s ^ 3) ≤ _ := (neg_le_neg he0).trans (neg_abs_le _)
  have hd := finalDelta_jump_dominates i4 fixed remaining t
  have hCs : C * s < 1 / 2 := by
    have hpos : 0 < 2 * (C + 1) := by positivity
    have hmul := (lt_div_iff₀ hpos).mp hwin
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left hd (sq_nonneg s)
  apply le_of_mul_le_mul_left (a := s) _ hs
  nlinarith [sq_pos_of_pos hs]
end Rev128SecondOrderBarrier
