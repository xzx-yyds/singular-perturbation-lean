import SingularPerturbation.SecondOrder.Rev128SecOuterClose

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem data_contDiffOn_one {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 3 g D)
    (hr : MapsTo g D (Icc l r))
    (hA : ContDiffOn ℝ 2 (full A) (box l r E D))
    (hf : ContDiffOn ℝ 2 (full f) (box l r E D)) :
    ContDiffOn ℝ 1 (weightA A g) D ∧
      ContDiffOn ℝ 1 (weightW A f (box l r E D) D g) D ∧
      ContDiffOn ℝ 1 (source A f (box l r E D) D g) D := by
  have uK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod hu).prod (uniqueDiffOn_Icc hE)
  have cg : ContDiffOn ℝ 1 (graph g) D :=
    ((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).prodMk contDiffOn_id).prodMk contDiffOn_const
  have mg : MapsTo (graph g) D (box l r E D) := fun p hp => ⟨⟨hr hp, hp⟩, le_rfl, hE.le⟩
  have dc {B : Coeff} (hb : ContDiffOn ℝ 2 (full B) (box l r E D)) (v : BoxPoint) :
      ContDiffOn ℝ 1
        (fun p => Pullback.SideJets.direction (box l r E D) (full B) v (graph g p)) D :=
    (Pullback.SideJets.direction_smooth (n := 1) uK hb v).comp cg mg
  have hg2 : ContDiffOn ℝ 2 g D := hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have dxg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Pullback.SideJets.direction D g (1, 0) p) D :=
    Pullback.SideJets.direction_smooth (n := 1) hu hg2 (1, 0)
  have dxxg : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ =>
        Pullback.SideJets.direction D (Pullback.SideJets.direction D g (1, 0)) (1, 0) p) D :=
    Pullback.SideJets.direction_smooth (n := 1) hu
      (Pullback.SideJets.direction_smooth (n := 2) hu hg (1, 0)) (1, 0)
  have dtg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Pullback.SideJets.direction D g (0, 1) p) D :=
    Pullback.SideJets.direction_smooth (n := 1) hu hg2 (0, 1)
  refine ⟨?_, ?_, ?_⟩
  · refine (hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp cg mg |>.congr ?_
    intro p _
    rfl
  · refine (dc hA ((1, 0, 0), 0)).mul dxg |>.add (dc hf ((1, 0, 0), 0)) |>.congr ?_
    intro p _
    simp only [weightW]
  · refine (((dxxg.sub dtg).sub ((dc hA (0, 1)).mul dxg)).sub (dc hf (0, 1))).congr ?_
    intro p _
    simp only [source]
theorem lift_contDiffOn_one {F : ℝ × ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 1 x₀) (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => F (coordinate b x₀ q.1 q.2, q.2)) strip := by
  have hc : ContDiff ℝ 1 (fun q : ℝ × ℝ => (coordinate b x₀ q.1 q.2, q.2)) := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ => b + q.1 * (x₀ q.2 - b)) := by fun_prop
    simpa only [coordinate] using h1.prodMk contDiff_snd
  exact hF.comp hc.contDiffOn (fun q hq => hm q.1 hq.1 q.2)
theorem lift_sDeriv {F : ℝ × ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 1 x₀) (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) :
    ∀ s ∈ spatialInterval, ∀ t,
      HasDerivWithinAt (fun z => F (coordinate b x₀ z t, t))
        (Pullback.SideJets.direction strip
          (fun q : ℝ × ℝ => F (coordinate b x₀ q.1 q.2, q.2)) (1, 0) (s, t)) spatialInterval s := by
  have hG : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => F (coordinate b x₀ q.1 q.2, q.2)) strip :=
    lift_contDiffOn_one hx hm hF
  intro s hs t
  have hderiv := (hG.differentiableOn_one (s, t) ⟨hs, trivial⟩).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun z : ℝ => (z, t)) (1, 0) spatialInterval s := by
    simpa using ((hasDerivAt_id s).prodMk (hasDerivAt_const (c := t) s)).hasDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ => (z, t)) spatialInterval strip := fun z hz => ⟨hz, trivial⟩
  have key := hderiv.comp_hasDerivWithinAt s hcurve hmaps
  simpa only [Function.comp_def, Pullback.SideJets.direction] using key
theorem chart_sDeriv_of_contDiffOn_one {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) strip) :
    ∀ s ∈ spatialInterval, ∀ t, HasDerivWithinAt (fun z => G z t)
      (Pullback.SideJets.direction strip (Function.uncurry G) (1, 0) (s, t)) spatialInterval s := by
  intro s hs t
  have hderiv := (hG.differentiableOn_one (s, t) ⟨hs, trivial⟩).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun z : ℝ => (z, t)) (1, 0) spatialInterval s := by
    simpa using ((hasDerivAt_id s).prodMk (hasDerivAt_const (c := t) s)).hasDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ => (z, t)) spatialInterval strip := fun z hz => ⟨hz, trivial⟩
  have key := hderiv.comp_hasDerivWithinAt s hcurve hmaps
  simpa only [Function.comp_def, Pullback.SideJets.direction, Function.uncurry_apply_pair] using key
theorem slice_continuousOn {G : ℝ → ℝ → ℝ} (hG : ContDiffOn ℝ 1 (Function.uncurry G) strip)
    (t : ℝ) : ContinuousOn (fun s => G s t) spatialInterval := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => Function.uncurry G p) strip := hG.continuousOn
  have := hc.comp (f := fun s : ℝ => (s, t)) (continuousOn_id.prodMk continuousOn_const)
    (fun s hs => ⟨hs, trivial⟩)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
theorem sol_sDeriv_within {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) :
    HasDerivWithinAt (fun z => Pullback.RegularSideSolver.sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t)) / a s t)
      spatialInterval s := by
  have hac : ContinuousOn (fun z => a z t) spatialInterval := slice_continuousOn ha t
  have hWc : ContinuousOn (fun z => W z t) spatialInterval := slice_continuousOn hW t
  have hhc : ContinuousOn (fun z => h z t) spatialInterval := slice_continuousOn hh t
  have hα : ContinuousOn (fun z => -(x₀ t - b) * W z t / a z t) spatialInterval := by
    refine ContinuousOn.div ?_ hac (fun z _ => hn z ‹z ∈ spatialInterval› t)
    exact ContinuousOn.mul (ContinuousOn.neg (continuousOn_const (c := x₀ t - b))) hWc
  have hβ : ContinuousOn (fun z => (x₀ t - b) * h z t / a z t) spatialInterval := by
    refine ContinuousOn.div ?_ hac (fun z _ => hn z ‹z ∈ spatialInterval› t)
    exact ContinuousOn.mul (continuousOn_const (c := x₀ t - b)) hhc
  have key : HasDerivWithinAt
      (fun z => Pullback.RegularSideSolver.sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t)) / a s t)
      (Icc (0 : ℝ) 1) s := by
    have h := DiplomPhysical.FiniteInterval.variation_hasDerivWithinAt hα hβ (0 : ℝ) s hs
    convert h using 1
    · simp only [Pullback.RegularSideSolver.sol]
    · simp only [Pullback.RegularSideSolver.sol]
      field_simp
      ring
  simpa only [spatialInterval] using key
noncomputable def rhsSlope (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (aS WS hS : ℝ → ℝ → ℝ)
    (s t : ℝ) : ℝ :=
  ((hS s t - (WS s t * Pullback.RegularSideSolver.sol a W h b x₀ s t
      + W s t * (((x₀ t - b) * (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t))
        / a s t)))
      * a s t
    - (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t) * aS s t) / a s t ^ 2
theorem rhsOf_hasDerivWithinAt {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {aS WS hS : ℝ → ℝ → ℝ} {s t : ℝ} (_hs : s ∈ spatialInterval) (hane : a s t ≠ 0)
    (ha : HasDerivWithinAt (fun z => a z t) (aS s t) spatialInterval s)
    (hW : HasDerivWithinAt (fun z => W z t) (WS s t) spatialInterval s)
    (hh : HasDerivWithinAt (fun z => h z t) (hS s t) spatialInterval s)
    (hu : HasDerivWithinAt (fun z => Pullback.RegularSideSolver.sol a W h b x₀ z t)
      (((x₀ t - b) * (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t)) / a s t)
      spatialInterval s) :
    HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t)
      (rhsSlope a W h b x₀ aS WS hS s t) spatialInterval s := by
  have hnum : HasDerivWithinAt (fun z => h z t - W z t * Pullback.RegularSideSolver.sol a W h b x₀ z t)
      (hS s t - (WS s t * Pullback.RegularSideSolver.sol a W h b x₀ s t
        + W s t * (((x₀ t - b) * (h s t - W s t * Pullback.RegularSideSolver.sol a W h b x₀ s t))
          / a s t))) spatialInterval s :=
    hh.sub (hW.mul hu)
  have key : HasDerivWithinAt
      (fun z => rhsOf a W h b x₀ z t)
      (rhsSlope a W h b x₀ aS WS hS s t) spatialInterval s := by
    have h := hnum.div ha hane
    convert h using 1
    · funext z
      rfl
    · simp only [rhsSlope]
  exact key
noncomputable def corrA (P : EquationData) (φm : Field) (_E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def corrW (P : EquationData) (φm : Field) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
    (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def corrH (P : EquationData) (φm : Field) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => source P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
    (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def corrAp (P : EquationData) (φp : Field) (_E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => weightA P.Ap (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def corrWp (P : EquationData) (φp : Field) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
    (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def corrHp (P : EquationData) (φp : Field) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => source P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
    (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
theorem regM_eq_physical (P : EquationData) (φm : Field) (E : ℝ) :
    Pullback.ProtoR23.regM P φm E
      = physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 :=
  rfl
theorem regP_eq_physical (P : EquationData) (φp : Field) (E : ℝ) :
    Pullback.ProtoR23.regP P φp E
      = physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 :=
  rfl
theorem corr_left_contDiffOn_one {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Function.uncurry (corrA P φm E)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (corrW P φm E)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (corrH P φm E)) strip ∧
      (∀ s ∈ spatialInterval, ∀ t, corrA P φm E s t ≠ 0) := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hdg : ContDiffOn ℝ 3 (Function.uncurry φm) (leftClosed P.x0) :=
    Pullback.JointCThree.left_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAm
      i.toInputs.sfm i.toInputs.hum
  obtain ⟨hA1, hW1, hh1⟩ := data_contDiffOn_one (l := P.stateLo) (r := P.stateHi)
    (E := E) (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm)
    (Pullback.state_interval_nondegenerate i.toInputs.h) i.toInputs.hE
    (Pullback.SideJets.uniqueDiff_left hgeo hx1) hdg
    (fun p hp => i.toInputs.h.range_m p hp) i.toInputs.hAm i.toInputs.hfm
  have hmem : ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    fun s hs t => coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
  refine ⟨lift_contDiffOn_one (b := -1) hx1 hmem hA1,
    lift_contDiffOn_one (b := -1) hx1 hmem hW1,
    lift_contDiffOn_one (b := -1) hx1 hmem hh1, ?_⟩
  intro s hs t
  have hpos := i.toInputs.h.sign_m (coordinate (-1) P.x0 s t, t) (hmem s hs t)
  simpa only [corrA, weightA, full, graph, Function.uncurry_apply_pair] using hpos.ne'
theorem corr_right_contDiffOn_one {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Function.uncurry (corrAp P φp E)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (corrWp P φp E)) strip ∧
      ContDiffOn ℝ 1 (Function.uncurry (corrHp P φp E)) strip ∧
      (∀ s ∈ spatialInterval, ∀ t, corrAp P φp E s t ≠ 0) := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hdg : ContDiffOn ℝ 3 (Function.uncurry φp) (rightClosed P.x0) :=
    Pullback.JointCThree.right_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAp
      i.toInputs.sfp i.toInputs.hup
  obtain ⟨hA1, hW1, hh1⟩ := data_contDiffOn_one (l := P.stateLo) (r := P.stateHi)
    (E := E) (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp)
    (Pullback.state_interval_nondegenerate i.toInputs.h) i.toInputs.hE
    (Pullback.SideJets.uniqueDiff_right hgeo hx1) hdg
    (fun p hp => i.toInputs.h.range_p p hp) i.toInputs.hAp i.toInputs.hfp
  have hmem : ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    fun s hs t => coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  refine ⟨lift_contDiffOn_one (b := 1) hx1 hmem hA1,
    lift_contDiffOn_one (b := 1) hx1 hmem hW1,
    lift_contDiffOn_one (b := 1) hx1 hmem hh1, ?_⟩
  intro s hs t
  have hneg := i.toInputs.h.sign_p (coordinate 1 P.x0 s t, t) (hmem s hs t)
  simpa only [corrAp, weightA, full, graph, Function.uncurry_apply_pair] using hneg.ne
theorem outer2_u1_dxx_partials {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    HasDerivAt (fun y => dx (regular1 P φm φp E side) y t)
      (dxx (regular1 P φm φp E side) x t) x := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  cases side with
  | minus =>
    obtain ⟨hAl, hWl, hhl, hne⟩ := corr_left_contDiffOn_one i
    have hsolves := Pullback.RegularData.left_correction (P := P) (φm := φm) (φp := φp) (E := E)
      i.toInputs.h i.toInputs.hE (i.toInputs.hx.of_le (by norm_num))
      (i.toInputs.hum.of_le (by norm_num)) i.toInputs.hAm i.toInputs.hfm i.toInputs.pAm
      i.toInputs.pfm
    obtain ⟨_, _, _, hval0⟩ := hsolves
    have hval : ∀ p : ℝ × ℝ, (p.1 - (-1)) / (P.x0 p.2 - (-1)) ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun z => physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 z p.2)
          (rhsOf (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0
            ((p.1 - (-1)) / (P.x0 p.2 - (-1))) p.2) p.1 := by
      intro p hp
      have h := hval0 p.1 p.2 hp
      convert h using 1
      · simp only [Pullback.RegularData.correction, Pullback.RegularSideSolver.physical,
          corrA, corrW, corrH, Pullback.RegularSideSolver.sol]
      · simp only [rhsOf, Pullback.RegularData.correction, Pullback.RegularSideSolver.physical,
          corrA, corrW, corrH, Pullback.RegularSideSolver.sol,
          coordinate_chart (x0_sub_neg_one_ne hgeo.interface_inside p.2)]
    have hR : ∀ s ∈ spatialInterval, ∀ t,
        HasDerivWithinAt (fun z => rhsOf (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 z t)
          (rhsSlope (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrA P φm E)) (1, 0) (s, t))
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrW P φm E)) (1, 0) (s, t))
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrH P φm E)) (1, 0) (s, t))
            s t) spatialInterval s := by
      intro s hs t
      exact rhsOf_hasDerivWithinAt hs (hne s hs t)
        (chart_sDeriv_of_contDiffOn_one hAl s hs t)
        (chart_sDeriv_of_contDiffOn_one hWl s hs t)
        (chart_sDeriv_of_contDiffOn_one hhl s hs t)
        (sol_sDeriv_within (b := -1) hAl hWl hhl hne s hs t)

    have hres := outer_chart_dxx (a := corrA P φm E) (W := corrW P φm E) (h := corrH P φm E)
      (b := -1) (x₀ := P.x0) (D := sideOpen P Side.minus)
      (fun s t => rhsSlope (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrA P φm E)) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrW P φm E)) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrH P φm E)) (1, 0) (s, t))
        s t)
      (fun p hp => ⟨(chart_minus_open hgeo.interface_inside p hp).1.le, (chart_minus_open hgeo.interface_inside p hp).2.le⟩)
      hval hR (x, t) hx (chart_minus_open hgeo.interface_inside (x, t) hx)
    have hfin := hres.2.2
    simpa only [regular1, regM_eq_physical] using hfin
  | plus =>
    obtain ⟨hAl, hWl, hhl, hne⟩ := corr_right_contDiffOn_one i
    have hsolves := Pullback.RegularData.right_correction (P := P) (φm := φm) (φp := φp) (E := E)
      i.toInputs.h i.toInputs.hE (i.toInputs.hx.of_le (by norm_num))
      (i.toInputs.hup.of_le (by norm_num)) i.toInputs.hAp i.toInputs.hfp i.toInputs.pAp
      i.toInputs.pfp
    obtain ⟨_, _, _, hval0⟩ := hsolves
    have hval : ∀ p : ℝ × ℝ, (p.1 - 1) / (P.x0 p.2 - 1) ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun z => physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 z p.2)
          (rhsOf (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0
            ((p.1 - 1) / (P.x0 p.2 - 1)) p.2) p.1 := by
      intro p hp
      have h := hval0 p.1 p.2 hp
      convert h using 1
      · simp only [Pullback.RegularData.correction, Pullback.RegularSideSolver.physical,
          corrAp, corrWp, corrHp, Pullback.RegularSideSolver.sol]
      · simp only [rhsOf, Pullback.RegularData.correction, Pullback.RegularSideSolver.physical,
          corrAp, corrWp, corrHp, Pullback.RegularSideSolver.sol,
          coordinate_chart (x0_sub_one_ne hgeo.interface_inside p.2)]
    have hR : ∀ s ∈ spatialInterval, ∀ t,
        HasDerivWithinAt (fun z => rhsOf (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 z t)
          (rhsSlope (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrAp P φp E)) (1, 0) (s, t))
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrWp P φp E)) (1, 0) (s, t))
            (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrHp P φp E)) (1, 0) (s, t))
            s t) spatialInterval s := by
      intro s hs t
      exact rhsOf_hasDerivWithinAt hs (hne s hs t)
        (chart_sDeriv_of_contDiffOn_one hAl s hs t)
        (chart_sDeriv_of_contDiffOn_one hWl s hs t)
        (chart_sDeriv_of_contDiffOn_one hhl s hs t)
        (sol_sDeriv_within (b := 1) hAl hWl hhl hne s hs t)
    have hres := outer_chart_dxx (a := corrAp P φp E) (W := corrWp P φp E) (h := corrHp P φp E)
      (b := 1) (x₀ := P.x0) (D := sideOpen P Side.plus)
      (fun s t => rhsSlope (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrAp P φp E)) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrWp P φp E)) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry (corrHp P φp E)) (1, 0) (s, t))
        s t)
      (fun p hp => ⟨(chart_plus_open hgeo.interface_inside p hp).1.le, (chart_plus_open hgeo.interface_inside p hp).2.le⟩)
      hval hR (x, t) hx (chart_plus_open hgeo.interface_inside (x, t) hx)
    have hfin := hres.2.2
    simpa only [regular1, regP_eq_physical] using hfin
theorem outer2_curve_contDiffOn_two_of_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    {p₀ : ℝ → ℝ} {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) {x t ρ : ℝ} (hx : (x, t) ∈ sideOpen P side)
    (hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi)
    (hρ : 0 < ρ) (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side)
    (hut : DifferentiableAt ℝ (fun r => regular1 P φm φp E side x r) t) :
    ∃ δ > 0, δ ≤ E ∧ ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ) :=
  outer2_curve_contDiffOn_two_time i side hx hmargin hρ hball
    (outer2_u1_dxx_partials i side hx) hut
end Rev128SecondOrderBarrier
