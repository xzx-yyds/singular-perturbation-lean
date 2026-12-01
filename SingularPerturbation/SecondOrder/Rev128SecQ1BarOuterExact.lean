import SingularPerturbation.SecondOrder.Rev128SecQ1BarTaylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem muSource_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (muSource P φm φp E side)) strip := by
  have hW : ContDiffOn ℝ 2 (Function.uncurry (u1W P φm φp E side)) strip :=
    u1W_contDiffOn_two i side
  have heq : Function.uncurry (muSource P φm φp E side) =
      fun z : ℝ × ℝ => 1 - Function.uncurry (u1W P φm φp E side) z := by
    funext z
    rfl
  rw [heq]
  exact contDiffOn_const.sub hW
theorem muSol_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (muSol P φm φp E side)) strip := by
  exact sol_contDiffOn_two (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (muSource_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
theorem muSide_contDiffOn_two_closed (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (muSide P φm φp E side)) (sideDomain P side) := by
  have hu : ContDiffOn ℝ 2 (Function.uncurry (muU P φm φp E side)) (sideDomain P side) := by
    have heq : Function.uncurry (muU P φm φp E side) =
        fun z : ℝ × ℝ => Function.uncurry (muSol P φm φp E side)
          (chartInv (outerEndpoint side) P.x0 z) := by
      funext z
      rfl
    rw [heq]
    exact chartComp_contDiffOn (P := P) (side := side) (n := 2) (by norm_num) i
      (muSol_contDiffOn_two i side)
  exact hu.add contDiffOn_const
theorem q1Zero_familyClass (side : Side) (p₀ : ℝ → ℝ) (r : ℝ) :
    FamilyClass (layerDomain side) p₀ r (fun _ _ _ => 0) := by
  change FamilyClass (layerDomain side) p₀ r
    (fun ξ t p => (fun _ : ℝ × (ℝ × ℝ) => 0) (ξ, (t, p)))
  exact familyClass_of_contDiffOn_two (F := fun _ : ℝ × (ℝ × ℝ) => 0)
    (fun _ hξ => layerDomain_uniqueDiff side hξ) contDiffOn_const
noncomputable def q1OuterPieces (D : Pieces) (σ : ℝ) : Pieces :=
  { D with
    outer2 := fun side x t => D.outer2 side x t + σ * D.mu side x t
    Q0 := fun _ _ _ _ => 0
    Q1 := fun _ _ _ _ => 0 }
theorem q1OuterPieces_centerBase (D : Pieces) (side : Side) (σ : ℝ) (s ξ t p : ℝ) :
    centerBase P φm φp E (q1OuterPieces D σ) side s ξ t p =
      outerBarrierBase P φm φp E D side σ s ξ t p := by
  simp only [centerBase, q1OuterPieces, regPoly, outerBarrierBase]
  ring
theorem q1OuterPieces_outer2_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry
      ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side))
      (sideDomain P side) := by
  have h2 := outer2Frozen_contDiffOn_one_closed i4.toSimple (side := side)
  have hm := muSide_contDiffOn_one_closed i4.toSimple side
  have H := h2.add ((contDiffOn_const (c := σ)).mul hm)
  change ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
    outer2Frozen P φm φp E side z.1 z.2 + σ * muSide P φm φp E side z.1 z.2)
    (sideDomain P side)
  exact H
theorem q1OuterPieces_sideDx_contDiffOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) (t : ℝ) :
    ContDiffOn ℝ 1 (sideDx P side
      ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t)
      (sideInterval P side t) := by
  have h2 := sideDx_contDiffOn_one_outer2Frozen i4.toSimple (side := side) (t := t)
  have hm : ContDiffOn ℝ 1 (sideDx P side (muSide P φm φp E side) t)
      (sideInterval P side t) :=
    sideDx_contDiffOn' i4.toSimple (muSide_contDiffOn_two_closed i4.toSimple side) (by norm_num)
  have heq : sideDx P side
      ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t =
      fun x => sideDx P side (outer2Frozen P φm φp E side) t x +
        σ * sideDx P side (muSide P φm φp E side) t x := by
    funext x
    simp only [q1OuterPieces, c4StagePiecesQ2P2, piecesWithQ2, instPieces, c4StagePieces,
      StageScales.install, sideDx]
    by_cases hx : x ∈ sideInterval P side t
    · have hd2 := ((slice_contDiffOn
        (outer2Frozen_contDiffOn_one_closed i4.toSimple (side := side))).differentiableOn
        (by norm_num) x hx).hasDerivWithinAt
      have hdm := ((slice_contDiffOn
        (muSide_contDiffOn_one_closed i4.toSimple side)).differentiableOn
        (by norm_num) x hx).hasDerivWithinAt
      exact (hd2.add (hdm.const_mul σ)).derivWithin
        (sideInterval_uniqueDiff i4.toInputs.h.geometry.interface_inside side t x hx)
    · have hc : closure (sideInterval P side t) = sideInterval P side t := by
        cases side <;> exact isClosed_Icc.closure_eq
      have hxc : x ∉ closure (sideInterval P side t) := by rwa [hc]
      simp only [derivWithin_zero_of_notMem_closure hxc, add_zero, mul_zero]
  rw [heq]
  exact h2.add ((contDiffOn_const (c := σ)).mul hm)
theorem q1Outer_time_hasDeriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt (fun τ => centerBase P φm φp E
      (q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ) side s ξ τ p)
      (deriv P.x0 t * (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
        s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
        s ^ 2 * sideDx P side
          ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t
          (P.x0 t + s * ξ)) +
        (directionT (P := P) side (outer φm φp side) (P.x0 t + s * ξ, t) +
        s * directionT (P := P) side (regular1 P φm φp E side) (P.x0 t + s * ξ, t) +
        s ^ 2 * directionT (P := P) side
          ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side)
          (P.x0 t + s * ξ, t))) t := by
  let D := q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ
  have hO := q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  by_cases hz : ξ = 0
  · subst ξ
    filter_upwards [] with s
    have hφ := trace_deriv_eq i4.toSimple
      ((outer_contDiffOn_three i4.toSimple side).of_le (by norm_num)) (t := t)
    have h1 := trace_deriv_eq (F := regular1 P φm φp E side) (side := side)
      i4.toSimple (regular1_contDiffOn_one_closed i4.toSimple) (t := t)
    have h2 := trace_deriv_eq i4.toSimple hO (t := t)
    have H := (hφ.add (h1.const_mul s)).add (h2.const_mul (s ^ 2))
    convert H using 1
    · funext τ
      simp only [centerBase, regPoly, q1OuterPieces, Pi.add_apply]
      ring
    · ring
  · have hx := eventually_mem_sideOpen i4.toSimple hξ hz t
    filter_upwards [hx] with s hs
    have hQ0 : HasDerivAt (fun τ : ℝ => (0 : ℝ)) (familyT (fun _ _ _ => 0) ξ t p) t := by
      simpa only [familyT, deriv_const] using (hasDerivAt_const t (0 : ℝ))
    have hQ1 : HasDerivAt (fun τ : ℝ => (0 : ℝ)) (familyT (fun _ _ _ => 0) ξ t p) t := hQ0
    have H := centerBase_t_hasDeriv (D := D) (side := side) (s := s) (ξ := ξ) (t := t) (p := p)
      i4.toSimple hO hs hQ0 hQ1
    have hxI : P.x0 t + s * ξ ∈ interior (sideInterval P side t) := by
      cases side <;> simpa only [sideOpen, leftOpen, rightOpen, sideInterval, interior_Icc,
        mem_ofPred_eq, mem_Ioo] using hs
    rw [← sideDx_eq_deriv hxI, ← sideDx_eq_deriv hxI, ← sideDx_eq_deriv hxI,
      deriv_eq_directionT i4.toSimple ((outer_contDiffOn_three i4.toSimple side).of_le (by norm_num)) hs,
      deriv_eq_directionT i4.toSimple (regular1_contDiffOn_one_closed i4.toSimple) hs,
      deriv_eq_directionT i4.toSimple hO hs] at H
    simpa only [D, q1OuterPieces, familyT, deriv_const, zero_mul, add_zero, mul_zero,
      zero_add] using H
theorem c4StagePack_scaledOp_outerBarrierBase_exact
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      scaledOp P side p₀ (outerBarrierBase P φm φp E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t p =
      let D0 := q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ
      let X := P.x0 t + s * ξ
      s ^ 2 * ((sideDx2 P side (outer φm φp side) t X +
          s * sideDx2 P side (regular1 P φm φp E side) t X +
          s ^ 2 * sideDx2 P side (D0.outer2 side) t X) -
        (directionT (P := P) side (outer φm φp side) (X, t) +
          s * directionT (P := P) side (regular1 P φm φp E side) (X, t) +
          s ^ 2 * directionT (P := P) side (D0.outer2 side) (X, t))) -
      s * (sideA P side (centerBase P φm φp E D0 side s ξ t p) X t s *
        (sideDx P side (outer φm φp side) t X +
          s * sideDx P side (regular1 P φm φp E side) t X +
          s ^ 2 * sideDx P side (D0.outer2 side) t X) +
        sideF P side (centerBase P φm φp E D0 side s ξ t p) X t s) := by
  let D0 := q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ
  let r := |p - p₀ t| + 1
  have hp : |p - p₀ t| < r := by dsimp [r]; linarith
  have hO := q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  have hzero := q1Zero_familyClass (p₀ := p₀) side r
  have hS1 := sideDx_contDiffOn_one_regular1 i4.toSimple (side := side) (t := t)
  have hS2 := q1OuterPieces_sideDx_contDiffOn i4 fixed remaining side σ t
  set K : Set ℝ := layerDomain side ∩ Ioo (ξ - 1) (ξ + 1) with hK
  have hξK : ξ ∈ K := ⟨hξ, ⟨by linarith, by linarith⟩⟩
  have hKmem : ∀ z ∈ K, K ∈ 𝓝[layerDomain side] z := by
    intro z hz
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (ξ - 1) (ξ + 1), Ioo_mem_nhds hz.2.1 hz.2.2, ?_⟩
    intro w hw
    exact ⟨hw.2, hw.1⟩
  have hseg : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side :=
    eventually_segment_mem_sideDomain (P := P) (side := side) (t := t) (ξ := ξ) i4.toSimple
  have htime := q1Outer_time_hasDeriv i4 fixed remaining side σ (ξ := ξ) (t := t) (p := p) hξ
  filter_upwards [hseg, htime] with s hs ht
  have hxi := centerBase_xi_full (D := D0) (K := K) (s := s) (ξ := ξ) (t := t) (p := p)
    (r := r) i4.toSimple hO hzero hzero hξ (hs) hξK (hKmem ξ hξK) hp
  have hxixi := centerBase_xixi_full (D := D0) (K := K) (s := s) (ξ := ξ) (t := t) (p := p)
    (r := r) i4.toSimple hO hzero hzero hS1 hS2 hs (fun _ hz => hz.1) hξK hKmem hp
  have hzfun : (fun _ : ℝ => (0 : ℝ)) = 0 := rfl
  have hxi' : derivWithin (fun z => centerBase P φm φp E D0 side s z t p)
      (layerDomain side) ξ = s * (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
      s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
      s ^ 2 * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ)) := by
    rw [hxi]
    simp only [sideDx, D0, q1OuterPieces, familyXi, hzfun, derivWithin_zero, Pi.zero_apply]
    ring
  have hxixi' : derivWithin (fun z => derivWithin (fun y =>
      centerBase P φm φp E D0 side s y t p) (layerDomain side) z) (layerDomain side) ξ =
      s ^ 2 * (sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ) +
        s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
        s ^ 2 * sideDx2 P side (D0.outer2 side) t (P.x0 t + s * ξ)) := by
    change familyXiXi (layerDomain side) (centerBase P φm φp E D0 side s) ξ t p = _
    rw [hxixi]
    simp only [sideDx2, D0, q1OuterPieces, familyXi, familyXiXi, hzfun,
      derivWithin_zero, Pi.zero_apply]
    ring
  dsimp only
  trans scaledOp P side p₀ (centerBase P φm φp E
    (q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ) side) s ξ t p
  · have hfun : outerBarrierBase P φm φp E (c4StagePiecesQ2P2 i4 fixed remaining) side σ =
        centerBase P φm φp E (q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ) side := by
      funext s' ξ' t' p'
      exact (q1OuterPieces_centerBase (P := P) (φm := φm) (φp := φp) (E := E)
        (D := c4StagePiecesQ2P2 i4 fixed remaining) (side := side) (σ := σ)
        (s := s') (ξ := ξ') (t := t') (p := p')).symm
    exact congrArg (fun V => scaledOp P side p₀ V s ξ t p) hfun
  simp only [scaledOp]
  rw [hxi', hxixi', ht.deriv]
  have hpzero : deriv (fun q => centerBase P φm φp E D0 side s ξ t q) p = 0 := by
    have heq : (fun q => centerBase P φm φp E D0 side s ξ t q) =
        fun _ => centerBase P φm φp E D0 side s ξ t p := by
      funext q
      simp only [centerBase, regPoly, D0, q1OuterPieces]
    rw [heq]
    exact deriv_const p _
  rw [hpzero]
  ring
end Rev128SecondOrderBarrier
