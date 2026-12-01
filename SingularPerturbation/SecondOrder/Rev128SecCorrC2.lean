import SingularPerturbation.SecondOrder.Rev128SecSpaceGain

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem box_dir_contDiffOn_two {l r E : ℝ} {D : Set (ℝ × ℝ)} {B : Coeff} {g : ℝ × ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ 3 g D) (hr : MapsTo g D (Icc l r))
    (hB : ContDiffOn ℝ 3 (full B) (box l r E D)) (v : BoxPoint) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => direction (box l r E D) (full B) v (graph g p)) D := by
  have uK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod hu).prod (uniqueDiffOn_Icc hE)
  have hB' : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) (full B) (box l r E D) := by
    rw [show ((2 : ℕ∞ω) + 1) = 3 from by norm_num]
    exact hB
  have hdir := direction_smooth (n := 2) uK hB' v
  have hgr : ContDiffOn ℝ 2 (graph g) D :=
    (hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).prodMk contDiffOn_id |>.prodMk contDiffOn_const
  refine (hdir.comp hgr ?_).congr ?_
  · intro p hp
    exact ⟨⟨hr hp, hp⟩, le_rfl, hE.le⟩
  · intro p _
    rfl
theorem graph_dir_contDiffOn_two {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 3 g D) (v : ℝ × ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => direction D g v p) D := by
  have hg' : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) g D := by
    rw [show ((2 : ℕ∞ω) + 1) = 3 from by norm_num]
    exact hg
  exact direction_smooth (n := 2) hu hg' v
theorem weightW_contDiffOn_two {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ 3 g D) (hr : MapsTo g D (Icc l r))
    (hA : ContDiffOn ℝ 3 (full A) (box l r E D))
    (hf : ContDiffOn ℝ 3 (full f) (box l r E D)) :
    ContDiffOn ℝ 2 (weightW A f (box l r E D) D g) D := by
  have hAu := box_dir_contDiffOn_two hl hE hu hg hr hA ((1, 0, 0), 0)
  have hfu := box_dir_contDiffOn_two hl hE hu hg hr hf ((1, 0, 0), 0)
  have hgx := graph_dir_contDiffOn_two hu hg (1, 0)
  exact (hAu.mul hgx).add hfu
noncomputable def sourceBox (D : Set (ℝ × ℝ)) (K : Set BoxPoint) (A f : Coeff) (φ : Field) : Field :=
  fun x t =>
    direction D (Function.uncurry (spaceField A f φ)) (1, 0) (x, t)
      - direction D (Function.uncurry φ) (0, 1) (x, t)
      - direction K (full A) (0, 1) (graph (Function.uncurry φ) (x, t))
          * direction D (Function.uncurry φ) (1, 0) (x, t)
      - direction K (full f) (0, 1) (graph (Function.uncurry φ) (x, t))
theorem sourceBox_contDiffOn_two {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {φ : Field}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D)
    (hF : ContDiffOn ℝ 3 (Function.uncurry (spaceField A f φ)) D)
    (hg : ContDiffOn ℝ 3 (Function.uncurry φ) D)
    (hr : MapsTo (Function.uncurry φ) D (Icc l r))
    (hA : ContDiffOn ℝ 3 (full A) (box l r E D))
    (hf : ContDiffOn ℝ 3 (full f) (box l r E D)) :
    ContDiffOn ℝ 2 (Function.uncurry (sourceBox D (box l r E D) A f φ)) D := by
  have hFx := graph_dir_contDiffOn_two hu hF (1, 0)
  have hφt := graph_dir_contDiffOn_two hu hg (0, 1)
  have hφx := graph_dir_contDiffOn_two hu hg (1, 0)
  have hAu := box_dir_contDiffOn_two hl hE hu hg hr hA (0, 1)
  have hfu := box_dir_contDiffOn_two hl hE hu hg hr hf (0, 1)
  have hcomb := hFx.sub hφt |>.sub (hAu.mul hφx) |>.sub hfu
  refine hcomb.congr ?_
  intro p _
  obtain ⟨x, t⟩ := p
  simp only [sourceBox, Function.uncurry_apply_pair]
theorem sourceBox_eq_source {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {φ : Field}
    {x t : ℝ} (_hx : (x, t) ∈ D)
    (hFx : spaceFx D A f φ x t
      = direction D (direction D (Function.uncurry φ) (1, 0)) (1, 0) (x, t)) :
    sourceBox D (box l r E D) A f φ x t
      = source A f (box l r E D) D (Function.uncurry φ) (x, t) := by
  simp only [sourceBox, source, spaceFx] at hFx ⊢
  rw [hFx]
theorem sideSourceBox_eq_source {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    sourceBox (sideDomain P side) (box P.stateLo P.stateHi E (sideDomain P side))
        (sideA P side) (sideF P side) (outer φm φp side) x t
      = source (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t) :=
  sourceBox_eq_source (sideOpen_subset_sideDomain P side hx) (spaceFx_eq_second i side hx)
theorem sideSourceBox_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (sourceBox (sideDomain P side)
      (box P.stateLo P.stateHi E (sideDomain P side)) (sideA P side) (sideF P side)
      (outer φm φp side))) (sideDomain P side) := by
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hA3 : ContDiffOn ℝ 3 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  exact sourceBox_contDiffOn_two hlr i.toInputs.hE (uniqueDiff_sideDomain i side)
    (spaceField_contDiffOn_three i side) (outer_contDiffOn_three i side)
    (range_of_side i side) hA3 hf3
noncomputable def chartLift (G : Field) (b : ℝ) (x₀ : ℝ → ℝ) : Field :=
  fun s t => G (coordinate b x₀ s t) t
theorem chartLift_contDiffOn_two {G : Field} {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 3 x₀) (hG : ContDiffOn ℝ 2 (Function.uncurry G) D)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D) :
    ContDiffOn ℝ 2 (Function.uncurry (chartLift G b x₀)) strip := by
  have hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => (coordinate b x₀ q.1 q.2, q.2)) := by
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ => b + q.1 * (x₀ q.2 - b)) := by
      have : ContDiff ℝ 2 x₀ := hx.of_le (by norm_num)
      fun_prop
    simpa only [coordinate] using h1.prodMk contDiff_snd
  refine hG.comp hc.contDiffOn ?_
  intro q hq
  exact hm q.1 hq.1 q.2
theorem corrA_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (Function.uncurry (chartLift (Function.curry (weightA P.Am (Function.uncurry φm))) (-1) P.x0))
      strip := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hA2 : ContDiffOn ℝ 2 (weightA P.Am (Function.uncurry φm)) (leftClosed P.x0) :=
    (weightA_contDiffOn_three i.toInputs.hE (i.hAm4.of_le (by norm_num))
      (Pullback.JointCThree.left_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAm
        i.toInputs.sfm i.toInputs.hum) i.toInputs.h.range_m).of_le (by norm_num)
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    fun s hs t => coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
  exact chartLift_contDiffOn_two i.toInputs.hx hA2 hm
theorem corrW_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2
      (Function.uncurry (chartLift (Function.curry (weightW P.Am P.fm
        (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm))) (-1) P.x0)) strip := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hW2 : ContDiffOn ℝ 2 (weightW P.Am P.fm
      (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
      (Function.uncurry φm)) (leftClosed P.x0) :=
    weightW_contDiffOn_two hlr i.toInputs.hE
      (Pullback.SideJets.uniqueDiff_left hgeo (i.toInputs.hx.of_le (by norm_num)))
      (Pullback.JointCThree.left_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAm
        i.toInputs.sfm i.toInputs.hum) i.toInputs.h.range_m
      (i.hAm4.of_le (by norm_num)) i.hfm3
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    fun s hs t => coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
  exact chartLift_contDiffOn_two i.toInputs.hx hW2 hm
noncomputable def corrHC2 (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  chartLift (sourceBox (sideDomain P side) (box P.stateLo P.stateHi E (sideDomain P side))
    (sideA P side) (sideF P side) (outer φm φp side)) (outerEndpoint side) P.x0
theorem corrHC2_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (corrHC2 P φm φp E side)) strip := by
  have hgeo := i.toInputs.h.geometry
  have hm : ∀ s ∈ spatialInterval, ∀ t,
      (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side := by
    intro s hs t
    cases side with
    | minus => exact coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
    | plus => exact coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  exact chartLift_contDiffOn_two i.toInputs.hx (sideSourceBox_contDiffOn_two i side) hm
theorem corrHC2_eq_corrH {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    corrHC2 P φm φp E .minus s t = corrH P φm E s t := by
  have hgeo := i.toInputs.h.geometry
  have hx0 : P.x0 t - (-1) ≠ 0 := x0_sub_neg_one_ne hgeo.interface_inside t
  have hopen : (coordinate (-1) P.x0 s t, t) ∈ sideOpen P .minus := by
    refine ⟨?_, ?_⟩
    · have hd : 0 < P.x0 t - (-1) := by have := (hgeo.interface_inside t).1; linarith
      have := mul_pos hs.1 hd
      simpa only [coordinate] using by linarith
    · have hd : 0 < P.x0 t - (-1) := by have := (hgeo.interface_inside t).1; linarith
      have h1 := hs.2
      have : s * (P.x0 t - (-1)) < 1 * (P.x0 t - (-1)) := by
        exact mul_lt_mul_of_pos_right h1 hd
      simpa only [coordinate] using by linarith
  simp only [corrHC2, corrH, chartLift, sideDomain, sideA, sideF, outer, outerEndpoint]
  exact sideSourceBox_eq_source i .minus hopen
end Rev128SecondOrderBarrier
