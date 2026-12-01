import SingularPerturbation.SecondOrder.Rev128SecQ1BarOuterExact
import SingularPerturbation.SecondOrder.Rev128SecQ1BarUniformTaylor

set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
private theorem closure_interior_Icc_eq {a b : ℝ} (h : a < b) :
    closure (interior (Icc a b)) = Icc a b := by
  rw [interior_Icc, closure_Ioo h.ne]
theorem closure_interior_boxT (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    closure (interior (boxT P E side t)) = boxT P E side t := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hx : -1 < P.x0 t ∧ P.x0 t < 1 := i.toInputs.h.geometry.interface_inside t
  have hside : closure (interior (sideInterval P side t)) = sideInterval P side t := by
    cases side with
    | minus => exact closure_interior_Icc_eq hx.1
    | plus => exact closure_interior_Icc_eq hx.2
  simp only [boxT]
  rw [interior_prod_eq, interior_prod_eq, closure_prod_eq, closure_prod_eq,
    closure_interior_Icc_eq hlr, hside, closure_interior_Icc_eq hE]
theorem jetAlong_comm_boxT (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F (boxT P E side t))
    (v w : (ℝ × ℝ) × ℝ) {z : (ℝ × ℝ) × ℝ} (hz : z ∈ boxT P E side t) :
    jetAlong (boxT P E side t) w 1 (jetAlong (boxT P E side t) v 1 F) z =
      jetAlong (boxT P E side t) v 1 (jetAlong (boxT P E side t) w 1 F) z := by
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  have hc1 : ContDiffOn ℝ 0 (jetAlong K w 1 (jetAlong K v 1 F)) K := by
    have h1 : ContDiffOn ℝ 1 (jetAlong K v 1 F) K :=
      contDiffOn_jetAlong (n := 1) (k := 1) hK (hF.of_le (by norm_num))
    exact contDiffOn_jetAlong (n := 1) (k := 0) hK (h1.of_le (by norm_num))
  have hc2 : ContDiffOn ℝ 0 (jetAlong K v 1 (jetAlong K w 1 F)) K := by
    have h1 : ContDiffOn ℝ 1 (jetAlong K w 1 F) K :=
      contDiffOn_jetAlong (n := 1) (k := 1) hK (hF.of_le (by norm_num))
    exact contDiffOn_jetAlong (n := 1) (k := 0) hK (h1.of_le (by norm_num))
  have hint : ∀ y ∈ interior K,
      jetAlong K w 1 (jetAlong K v 1 F) y = jetAlong K v 1 (jetAlong K w 1 F) y := by
    intro y hy
    have hKnh : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have hFy : ContDiffAt ℝ 2 F y := hF.contDiffAt hKnh
    have hfd := (hFy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsymm := hFy.isSymmSndFDerivAt (by norm_num)
    have heqv : (jetAlong K v 1 F) =ᶠ[𝓝 y] (fun x => fderiv ℝ F x v) := by
      filter_upwards [isOpen_interior.mem_nhds hy] with x hx
      have hxK : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
      simp only [jetAlong, direction, fderivWithin_of_mem_nhds hxK]
    have heqw : (jetAlong K w 1 F) =ᶠ[𝓝 y] (fun x => fderiv ℝ F x w) := by
      filter_upwards [isOpen_interior.mem_nhds hy] with x hx
      have hxK : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
      simp only [jetAlong, direction, fderivWithin_of_mem_nhds hxK]
    have hd1 : HasFDerivAt (jetAlong K v 1 F)
        ((fderiv ℝ (fderiv ℝ F) y).flip v) y := by
      simpa using (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).congr_of_eventuallyEq heqv
    have hd2 : HasFDerivAt (jetAlong K w 1 F)
        ((fderiv ℝ (fderiv ℝ F) y).flip w) y := by
      simpa using (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).congr_of_eventuallyEq heqw
    have hL : jetAlong K w 1 (jetAlong K v 1 F) y = fderiv ℝ (fderiv ℝ F) y w v := by
      change direction K (jetAlong K v 1 F) w y = fderiv ℝ (fderiv ℝ F) y w v
      simp only [direction, fderivWithin_of_mem_nhds hKnh]
      rw [hd1.fderiv]
      rfl
    have hR : jetAlong K v 1 (jetAlong K w 1 F) y = fderiv ℝ (fderiv ℝ F) y v w := by
      change direction K (jetAlong K w 1 F) v y = fderiv ℝ (fderiv ℝ F) y v w
      simp only [direction, fderivWithin_of_mem_nhds hKnh]
      rw [hd2.fderiv]
      rfl
    rw [hL, hR, hsymm.eq]
  have hzcl : z ∈ closure (interior K) := by
    rw [closure_interior_boxT i side t]
    exact hz
  haveI : NeBot (𝓝[interior K] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
  have ht1 : Tendsto (jetAlong K w 1 (jetAlong K v 1 F)) (𝓝[interior K] z)
      (𝓝 (jetAlong K w 1 (jetAlong K v 1 F) z)) :=
    (hc1.continuousOn.continuousWithinAt hz).mono_left (nhdsWithin_mono z interior_subset)
  have ht2 : Tendsto (jetAlong K v 1 (jetAlong K w 1 F)) (𝓝[interior K] z)
      (𝓝 (jetAlong K v 1 (jetAlong K w 1 F) z)) :=
    (hc2.continuousOn.continuousWithinAt hz).mono_left (nhdsWithin_mono z interior_subset)
  have ht1' : Tendsto (jetAlong K w 1 (jetAlong K v 1 F)) (𝓝[interior K] z)
      (𝓝 (jetAlong K v 1 (jetAlong K w 1 F) z)) :=
    ht2.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hint y hy).symm)
  exact tendsto_nhds_unique ht1 ht1'
theorem pathSecond_asl_eq_coefA2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) {b : (ℝ × ℝ) × ℝ} (hb : b ∈ boxT P E side t) (ξ B M : ℝ) :
    pathSecond (boxT P E side t) (asl P side t) b ξ B M = coefA2 P E side t b ξ B M := by
  have hA2 : ContDiffOn ℝ 2 (asl P side t) (boxT P E side t) :=
    (asl_contDiffOn i side t).of_le (by norm_num)
  have hUX := jetAlong_comm_boxT i side t hA2 ((1, 0), 0) ((0, 1), 0) hb
  have hUE := jetAlong_comm_boxT i side t hA2 ((1, 0), 0) ((0, 0), 1) hb
  have hXE := jetAlong_comm_boxT i side t hA2 ((0, 1), 0) ((0, 0), 1) hb
  have hdirc : dirc P E side t = fun F v q => direction (boxT P E side t) F v q := rfl
  dsimp only [pathSecond, pathJet2, pathDiff, coefA2, jetAlong, Pi.add_apply, Pi.mul_apply]
    at hUX hUE hXE ⊢
  rw [hdirc]
  dsimp only
  rw [hUX, hUE, hXE]
  ring
theorem pathSecond_asl_shift (side : Side) (t : ℝ) (b : (ℝ × ℝ) × ℝ) (ξ B M δM : ℝ) :
    pathSecond (boxT P E side t) (asl P side t) b ξ B (M + δM) =
      pathSecond (boxT P E side t) (asl P side t) b ξ B M +
        dirc P E side t (asl P side t) ((1, 0), 0) b * δM := by
  simp only [pathSecond, pathJet2, pathDiff, dirc, jetAlong, Pi.add_apply, Pi.mul_apply]
  ring
theorem c4StagePack_q0_second_cancel
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    familyXiXi (layerDomain side) (D.q0 side) ξ t q -
      asl P side t (base3 P φm φp D side ξ t q) * familyXi (layerDomain side) (D.q0 side) ξ t q -
      dirc P E side t (asl P side t) ((1, 0), 0) (base3 P φm φp D side ξ t q) *
        familyXi (layerDomain side) (D.Q0 side) ξ t q *
        (D.mu side (P.x0 t) t + D.q0 side ξ t q) = 0 := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have heq0 := (L.stageLaws.q0_equations side ξ t q hξ hq).2
  have hQ0 : D.Q0 side = Q0cand P φm φp side := rfl
  have ht := L.stageLaws.tube_inside t q hq
  have hu0 : outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (by rw [hQ0]; exact Q0cand_amp_mem i ht.1 ht.2 hξ)
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hAu := dirc_u_eq (P := P) i hu0 hX0
  have heq : layerLinearOp P φm φp D side
      (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t q =
      familyXiXi (layerDomain side) (D.q0 side) ξ t q -
      asl P side t (base3 P φm φp D side ξ t q) * familyXi (layerDomain side) (D.q0 side) ξ t q -
      dirc P E side t (asl P side t) ((1, 0), 0) (base3 P φm φp D side ξ t q) *
        familyXi (layerDomain side) (D.Q0 side) ξ t q *
        (D.mu side (P.x0 t) t + D.q0 side ξ t q) := by
    have hxi : familyXi (layerDomain side)
        (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t q =
        familyXi (layerDomain side) (D.q0 side) ξ t q := by
      simp only [familyXi]
      exact derivWithin_const_add _
    have hxixi : familyXiXi (layerDomain side)
        (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t q =
        familyXiXi (layerDomain side) (D.q0 side) ξ t q := by
      simp only [familyXiXi, familyXi]
      refine derivWithin_congr (fun y _ => derivWithin_const_add _) (derivWithin_const_add _)
    change familyXiXi (layerDomain side)
        (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t q -
      sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t q) (P.x0 t) t 0 *
        familyXi (layerDomain side)
          (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t q -
      derivWithin (fun z => sideA P side z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + D.Q0 side ξ t q) *
        familyXi (layerDomain side) (D.Q0 side) ξ t q *
        (D.mu side (P.x0 t) t + D.q0 side ξ t q) = _
    rw [hxixi, hxi, ← hAu]
    rfl
  linarith [heq, heq0]
private theorem outer_iface_mem_Ioo
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (t : ℝ) :
    outer φm φp side (P.x0 t) t ∈ Ioo P.stateLo P.stateHi := by
  have hx := i.toInputs.h.geometry.interface_inside t
  cases side with
  | minus => exact hm.left_strict t (P.x0 t) ⟨hx.1.le, le_rfl⟩
  | plus => exact hm.right_strict t (P.x0 t) ⟨le_rfl, hx.2.le⟩
private theorem sideDx2_continuousOn_q1OuterPieces
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ t : ℝ) :
    ContinuousOn (sideDx2 P side ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t)
      (sideInterval P side t) :=
  (q1OuterPieces_sideDx_contDiffOn i4 fixed remaining side σ t).continuousOn_derivWithin
    (sideInterval_uniqueDiff i4.toInputs.h.geometry.interface_inside side t) le_rfl
theorem c4StagePack_outerBarrierBase_scaledOp_div_sq
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => scaledOp P side p₀ (outerBarrierBase P φm φp E
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let i := i4.toSimple
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let D0 := q1OuterPieces D σ
  have he : outer φm φp side (P.x0 t) t ∈ Ioo P.stateLo P.stateHi :=
    outer_iface_mem_Ioo i hm side t
  have hO : ContDiffOn ℝ 1 (Function.uncurry (D0.outer2 side)) (sideDomain P side) :=
    q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hud : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hrayI : Tendsto (fun s => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝[sideInterval P side t] (P.x0 t)) :=
    tendsto_ray_sideInterval i hξ
  have hrayD : Tendsto (fun s => (P.x0 t + s * ξ, t)) (𝓝[>] (0 : ℝ))
      (𝓝[sideDomain P side] (P.x0 t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ => (P.x0 t + s * ξ, t)) :=
        (continuous_const.add (continuous_id.mul_const ξ)).prodMk continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_ray_mem_sideInterval i hξ] with s hs
      have hmem : P.x0 t + s * ξ ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval t]; exact hs
      exact hmem
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds

  have hφxx : Tendsto (fun s => sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (outer φm φp side) t (P.x0 t))) :=
    ((sideDx2_continuousOn_outer i).continuousWithinAt hX0).tendsto.comp hrayI
  have hv1xx : Tendsto (fun s => sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (regular1 P φm φp E side) t (P.x0 t))) :=
    ((sideDx2_continuousOn_regular1 i).continuousWithinAt hX0).tendsto.comp hrayI
  have hv2xx : Tendsto (fun s => sideDx2 P side (D0.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx2 P side (D0.outer2 side) t (P.x0 t))) :=
    ((sideDx2_continuousOn_q1OuterPieces i4 fixed remaining side σ t).continuousWithinAt hX0).tendsto.comp hrayI
  have hdD : (P.x0 t, t) ∈ sideDomain P side := by
    have hmem : P.x0 t ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval t]; exact hX0
    exact hmem
  have hφt : Tendsto (fun s => directionT (P := P) side (outer φm φp side) (P.x0 t + s * ξ, t))
      (𝓝[>] (0 : ℝ)) (𝓝 (directionT (P := P) side (outer φm φp side) (P.x0 t, t))) :=
    ((directionT_continuousOn hud ((outer_contDiffOn_three i side).of_le (by norm_num))).continuousWithinAt hdD).tendsto.comp hrayD
  have hv1t : Tendsto (fun s => directionT (P := P) side (regular1 P φm φp E side) (P.x0 t + s * ξ, t))
      (𝓝[>] (0 : ℝ)) (𝓝 (directionT (P := P) side (regular1 P φm φp E side) (P.x0 t, t))) :=
    ((directionT_continuousOn hud (regular1_contDiffOn_one_closed i)).continuousWithinAt hdD).tendsto.comp hrayD
  have hv2t : Tendsto (fun s => directionT (P := P) side (D0.outer2 side) (P.x0 t + s * ξ, t))
      (𝓝[>] (0 : ℝ)) (𝓝 (directionT (P := P) side (D0.outer2 side) (P.x0 t, t))) :=
    ((directionT_continuousOn hud hO).continuousWithinAt hdD).tendsto.comp hrayD
  let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
  let τ := directionT (P := P) side (outer φm φp side) (P.x0 t, t)
  have hbrac : Tendsto (fun s =>
      (sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ) +
        s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
        s ^ 2 * sideDx2 P side (D0.outer2 side) t (P.x0 t + s * ξ)) -
      (directionT (P := P) side (outer φm φp side) (P.x0 t + s * ξ, t) +
        s * directionT (P := P) side (regular1 P φm φp E side) (P.x0 t + s * ξ, t) +
        s ^ 2 * directionT (P := P) side (D0.outer2 side) (P.x0 t + s * ξ, t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (j - τ)) := by
    have h1 := ((hφxx.add (hid.mul hv1xx)).add ((hid.pow 2).mul hv2xx)).sub
      ((hφt.add (hid.mul hv1t)).add ((hid.pow 2).mul hv2t))
    simpa [j, τ] using h1

  have hhu : outer φm φp side (P.x0 t) t + D0.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi := by
    simpa [D0, q1OuterPieces] using he
  have hAc := A_curve_expansion (P := P) (D := D0) (side := side) (ξ := ξ) (t := t) (p := p)
    i hO hξ hhu
  have hfc := f_curve_expansion (P := P) (D := D0) (side := side) (ξ := ξ) (t := t) (p := p)
    i hO hξ hhu
  have hA1 : Tendsto (fun s => (sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s -
      (asl P side t (base3 P φm φp D0 side ξ t p) +
        s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p))) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s => s * ((sideA P side (centerBase P φm φp E D0 side s ξ t p)
        (P.x0 t + s * ξ) t s - (asl P side t (base3 P φm φp D0 side ξ t p) +
          s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p) +
          s ^ 2 * coefA2 P E side t (base3 P φm φp D0 side ξ t p) ξ
            (Bcoef P φm φp D0 E side ξ t p) (Mcoef P φm φp D0 E side ξ t))) / s ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul hAc
    have h2 : Tendsto (fun s => s * coefA2 P E side t (base3 P φm φp D0 side ξ t p) ξ
        (Bcoef P φm φp D0 E side ξ t p) (Mcoef P φm φp D0 E side ξ t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul_const _
    have hsum : Tendsto (fun s =>
        s * ((sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s -
          (asl P side t (base3 P φm φp D0 side ξ t p) +
            s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p) +
            s ^ 2 * coefA2 P E side t (base3 P φm φp D0 side ξ t p) ξ
              (Bcoef P φm φp D0 E side ξ t p) (Mcoef P φm φp D0 E side ξ t))) / s ^ 2) +
          s * coefA2 P E side t (base3 P φm φp D0 side ξ t p) ξ
            (Bcoef P φm φp D0 E side ξ t p) (Mcoef P φm φp D0 E side ξ t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
  have hAlim : Tendsto (fun s => sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s)
      (𝓝[>] (0 : ℝ)) (𝓝 (asl P side t (base3 P φm φp D0 side ξ t p))) := by
    have hmul : Tendsto (fun s => s * ((sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s -
        (asl P side t (base3 P φm φp D0 side ξ t p) +
          s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p))) / s))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul hA1
    have hlin : Tendsto (fun s => asl P side t (base3 P φm φp D0 side ξ t p) +
        s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p))
        (𝓝[>] 0) (𝓝 (asl P side t (base3 P φm φp D0 side ξ t p))) := by
      simpa using tendsto_const_nhds.add (hid.mul_const _)
    have hsum : Tendsto (fun s =>
        s * ((sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s -
          (asl P side t (base3 P φm φp D0 side ξ t p) +
            s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p))) / s) +
          (asl P side t (base3 P φm φp D0 side ξ t p) +
            s * coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p)))
        (𝓝[>] 0) (𝓝 (asl P side t (base3 P φm φp D0 side ξ t p))) := by
      simpa using hmul.add hlin
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring

  have hφx1 : Tendsto (fun s => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
      sideDx P side (outer φm φp side) t (P.x0 t) - s * (ξ * j)) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    sideDx_ray_deriv i (sideDx_contDiffOn' i (outer_contDiffOn_three i side) (by norm_num)) hξ
  have hv1x0 : Tendsto (fun s => sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx P side (regular1 P φm φp E side) t (P.x0 t))) :=
    ((sideDx_contDiffOn_one_regular1 i).continuousOn.continuousWithinAt hX0).tendsto.comp hrayI
  have hv2x0 : Tendsto (fun s => sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sideDx P side (D0.outer2 side) t (P.x0 t))) :=
    ((q1OuterPieces_sideDx_contDiffOn i4 fixed remaining side σ t).continuousOn.continuousWithinAt hX0).tendsto.comp hrayI
  let sc := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  have hslope1 : Tendsto (fun s => ((sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
      s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
      s ^ 2 * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ)) -
      (sc.h + s * (ξ * j + sc.z))) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s => sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) - sc.z)
        (𝓝[>] 0) (𝓝 0) := by simpa [sc, q1OuterScalars] using hv1x0.sub_const sc.z
    have h2 : Tendsto (fun s => s * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ))
        (𝓝[>] 0) (𝓝 0) := by simpa using hid.mul hv2x0
    have hsum : Tendsto (fun s =>
        (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
          sideDx P side (outer φm φp side) t (P.x0 t) - s * (ξ * j)) / s +
        (sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) - sc.z) +
        s * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hφx1.add h1).add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [sc, q1OuterScalars, j]
    field_simp
    ring

  have hscA0 : asl P side t (base3 P φm φp D0 side ξ t p) = sc.Abar := by
    simp [sc, q1OuterScalars, base3, D0, q1OuterPieces]
  have hscf0 : fsl P side t (base3 P φm φp D0 side ξ t p) = sc.f0 := by
    simp [sc, q1OuterScalars, base3, D0, q1OuterPieces]
  have hscA1 : coefA1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p) =
      sc.A1 := by
    simp only [sc, q1OuterScalars, Q2Scalars.A1, Q2Scalars.B, Q2Scalars.L, coefA1,
      base3, Bcoef, D0, q1OuterPieces]
    ring
  have hscf1 : coefF1 P E side t (base3 P φm φp D0 side ξ t p) ξ (Bcoef P φm φp D0 E side ξ t p) =
      sc.f1 := by
    simp only [sc, q1OuterScalars, Q2Scalars.f1, Q2Scalars.B, Q2Scalars.L, coefF1,
      base3, Bcoef, D0, q1OuterPieces]
    ring
  have hred : sc.Abar * sc.h + sc.f0 = 0 := by
    simpa [sc, q1OuterScalars, asl, fsl] using outer_reduced_value i (side := side) (t := t)
  have hid33 : sc.id33 = 0 := by
    have H := q2Scalars_id33_zero i D0 side ξ t p
    dsimp only [Q2Scalars.id33, q2Scalars, sc, q1OuterScalars] at H ⊢
    exact H
  have hid34 : sc.id34 = 0 := by
    have H := q2Scalars_id34_zero i D0 side ξ t p
    dsimp only [Q2Scalars.id34, q2Scalars, sc, q1OuterScalars] at H ⊢
    exact H
  have htau : sc.tau = τ := by
    simpa [sc, q1OuterScalars, τ, directionT] using q2Scalars_tau_eq_directionT i side t
  let C1prod := sc.Abar * (ξ * j + sc.z) + sc.A1 * sc.h + sc.f1
  have hprod : Tendsto (fun s =>
      (sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s *
        (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
          s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
          s ^ 2 * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ)) +
        sideF P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 C1prod) := by
    let S_s := fun s => sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
      s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
      s ^ 2 * sideDx P side (D0.outer2 side) t (P.x0 t + s * ξ)
    let A_s := fun s => sideA P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s
    let f_s := fun s => sideF P side (centerBase P φm φp E D0 side s ξ t p) (P.x0 t + s * ξ) t s
    have hA' : Tendsto (fun s => (A_s s - (sc.Abar + s * sc.A1)) / s) (𝓝[>] 0) (𝓝 0) := by
      simpa [A_s, hscA0, hscA1] using hA1
    have hf' : Tendsto (fun s => (f_s s - (sc.f0 + s * sc.f1)) / s) (𝓝[>] 0) (𝓝 0) := by
      refine hfc.congr' ?_
      filter_upwards [] with s
      dsimp only [f_s]
      rw [hscf0, hscf1]
    have hA_lim : Tendsto A_s (𝓝[>] 0) (𝓝 sc.Abar) := by
      simpa [A_s, hscA0] using hAlim
    have herr : Tendsto (fun s =>
        A_s s * ((S_s s - (sc.h + s * (ξ * j + sc.z))) / s) +
        ((A_s s - (sc.Abar + s * sc.A1)) / s) * (sc.h + s * (ξ * j + sc.z)) +
        (f_s s - (sc.f0 + s * sc.f1)) / s + s * (sc.A1 * (ξ * j + sc.z)))
        (𝓝[>] 0) (𝓝 0) := by
      have t1 : Tendsto (fun s => A_s s * ((S_s s - (sc.h + s * (ξ * j + sc.z))) / s)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hA_lim.mul hslope1
      have t2 : Tendsto (fun s => ((A_s s - (sc.Abar + s * sc.A1)) / s) * (sc.h + s * (ξ * j + sc.z)))
          (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun s => sc.h + s * (ξ * j + sc.z)) (𝓝[>] 0) (𝓝 sc.h) := by
          simpa using tendsto_const_nhds.add (hid.mul_const _)
        simpa using hA'.mul ht
      have t4 : Tendsto (fun s => s * (sc.A1 * (ξ * j + sc.z))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul_const _
      simpa using ((t1.add t2).add hf').add t4
    have htot := herr.add_const C1prod
    have htot0 : Tendsto (fun s =>
        A_s s * ((S_s s - (sc.h + s * (ξ * j + sc.z))) / s) +
        ((A_s s - (sc.Abar + s * sc.A1)) / s) * (sc.h + s * (ξ * j + sc.z)) +
        (f_s s - (sc.f0 + s * sc.f1)) / s + s * (sc.A1 * (ξ * j + sc.z)) + C1prod)
        (𝓝[>] 0) (𝓝 C1prod) := by simpa using htot
    refine htot0.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    dsimp [A_s, S_s, f_s, C1prod]
    have h0' : sc.Abar * sc.h + sc.f0 = 0 := hred
    field_simp
    linear_combination -h0'
  have hcancel : j - τ - C1prod = 0 := by
    have hcomb : (j - τ) - C1prod = -(ξ * sc.id33 + sc.id34) := by
      rw [← htau]
      simp only [C1prod, Q2Scalars.id33, Q2Scalars.id34, Q2Scalars.A1, Q2Scalars.f1,
        Q2Scalars.B, Q2Scalars.L, sc, q1OuterScalars, j]
      ring
    rw [hcomb, hid33, hid34]
    ring
  have hfinal := hbrac.sub hprod
  rw [hcancel] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [c4StagePack_scaledOp_outerBarrierBase_exact i4 fixed remaining side σ hξ,
    eventually_ne_zero_gt] with s hex hs
  rw [hex]
  have hcb : centerBase P φm φp E D0 side s ξ t p =
      outerBarrierBase P φm φp E D side σ s ξ t p :=
    q1OuterPieces_centerBase D side σ s ξ t p
  dsimp only [D0]
  rw [hcb]
  field_simp
  ring
end Rev128SecondOrderBarrier
