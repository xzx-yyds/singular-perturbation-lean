import SingularPerturbation.SecondOrder.Rev128SecU1Box
import SingularPerturbation.SecondOrder.Rev128SecU1C1

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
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
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.JointCTwo
noncomputable def u2Box (P : EquationData) (E : ℝ) (side : Side) : Set BoxPoint :=
  box P.stateLo P.stateHi E (sideDomain P side)
noncomputable def u2Graph (_P : EquationData) (φm φp : Field) (side : Side) (x t : ℝ) : BoxPoint :=
  graph (Function.uncurry (outer φm φp side)) (x, t)
noncomputable def u2S (P : EquationData) (side : Side) (x t : ℝ) : ℝ :=
  (x - outerEndpoint side) / (P.x0 t - outerEndpoint side)
theorem u2S_coordinate {P : EquationData} {side : Side} {s t : ℝ}
    (h : P.x0 t - outerEndpoint side ≠ 0) :
    u2S P side (coordinate (outerEndpoint side) P.x0 s t) t = s := by
  rw [u2S, div_eq_iff h]
  simp only [coordinate]
  ring
theorem coordinate_u2S {P : EquationData} {side : Side} {x t : ℝ}
    (h : P.x0 t - outerEndpoint side ≠ 0) :
    coordinate (outerEndpoint side) P.x0 (u2S P side x t) t = x :=
  coordinate_chart h
theorem x0_sub_endpoint_ne {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) :
    ∀ (side : Side) t, P.x0 t - outerEndpoint side ≠ 0 := by
  intro side
  cases side with
  | minus => exact x0_sub_neg_one_ne hgeo
  | plus => exact x0_sub_one_ne hgeo
noncomputable def liftSide (P : EquationData) (side : Side) (h2 : Field) : Field :=
  fun s t => h2 (coordinate (outerEndpoint side) P.x0 s t) t
noncomputable def h2cDxx (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t =>
    rhsSlopeWidth (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
        (u1HS P φm φp E side) s t * (P.x0 t - outerEndpoint side)
noncomputable def h2cDt (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  physicalTimeStrip (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
    (outerEndpoint side) P.x0
noncomputable def h2cU (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0
noncomputable def h2cUx (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0
noncomputable def h2cPhiX (P : EquationData) (φm φp : Field) (side : Side) : Field :=
  chartLift (spaceField (sideA P side) (sideF P side) (outer φm φp side))
    (outerEndpoint side) P.x0
noncomputable def h2cDir (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (F : BoxPoint → ℝ) (v : BoxPoint) : Field :=
  fun s t => direction (u2Box P E side) F v
    (u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) t)
noncomputable def h2cA1 (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t =>
    h2cU P φm φp E side s t
        * h2cDir P φm φp E side (full (sideA P side)) ((1, 0, 0), 0) s t
      + h2cDir P φm φp E side (full (sideA P side)) ((0, 0), 1) s t
noncomputable def h2cSecond (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (B : Coeff) : Field :=
  fun s t =>
    (h2cU P φm φp E side s t) ^ 2
        * h2cDir P φm φp E side (direction (u2Box P E side) (full B) ((1, 0, 0), 0))
            ((1, 0, 0), 0) s t
      + h2cU P φm φp E side s t
        * h2cDir P φm φp E side (direction (u2Box P E side) (full B) ((0, 0), 1))
            ((1, 0, 0), 0) s t
      + h2cU P φm φp E side s t
        * h2cDir P φm φp E side (direction (u2Box P E side) (full B) ((1, 0, 0), 0))
            ((0, 0), 1) s t
      + h2cDir P φm φp E side (direction (u2Box P E side) (full B) ((0, 0), 1))
          ((0, 0), 1) s t
noncomputable def h2Chart (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t =>
    (h2cDxx P φm φp E side s t - h2cDt P φm φp E side s t)
      - (1 / 2) * (h2cSecond P φm φp E side (sideA P side) s t * h2cPhiX P φm φp side s t
          + 2 * (h2cA1 P φm φp E side s t * h2cUx P φm φp E side s t)
          + h2cSecond P φm φp E side (sideF P side) s t)
noncomputable def h2dir (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun x t => h2Chart P φm φp E side (u2S P side x t) t
theorem liftSide_h2dir_eq {P : EquationData} {φm φp : Field} {E : ℝ} {side : Side} {s t : ℝ}
    (hne : P.x0 t - outerEndpoint side ≠ 0) :
    liftSide P side (h2dir P φm φp E side) s t = h2Chart P φm φp E side s t := by
  simp only [liftSide, h2dir, u2S_coordinate hne]
theorem rhsOf_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0) (hx0 : ContDiff ℝ 1 x₀) :
    ContDiffOn ℝ 1 (Function.uncurry (rhsOf a W h b x₀)) strip := by
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry a) strip := ha.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry W) strip := hW.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) strip := hh.of_le (by norm_num)
  have hsol := sol_contDiffOn_one (b := b) ha1 hW1 hh1 hn hx0
  have hdiv := (hh1.sub (hW1.mul hsol)).div ha1 (fun p hp => hn p.1 hp.1 p.2)
  exact hdiv
theorem h2cDxx_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cDxx P φm φp E side)) strip := by
  have hR := u1_rhsSlopeWidth_contDiffOn_one i side
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hw : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.x0 p.2 - outerEndpoint side) strip :=
    (hx1.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  exact hR.mul hw
theorem h2cDt_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cDt P φm φp E side)) strip :=
  u1_physicalTimeStrip_contDiffOn_one i side
theorem h2cU_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cU P φm φp E side)) strip :=
  u1_sol_contDiffOn_one i side
theorem h2cUx_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cUx P φm φp E side)) strip :=
  rhsOf_contDiffOn_one (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side)
    (u1H_contDiffOn_two i side) (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
theorem h2cPhiX_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cPhiX P φm φp side)) strip := by
  have hF2 : ContDiffOn ℝ 2
      (Function.uncurry (spaceField (sideA P side) (sideF P side) (outer φm φp side)))
      (sideDomain P side) :=
    (spaceField_contDiffOn_three i side).of_le (by norm_num)
  have hm : ∀ s ∈ spatialInterval, ∀ t,
      (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side := by
    intro s hs t
    cases side with
    | minus => exact coordinate_left_closed P.x0 s t (i.toInputs.h.geometry.interface_inside t).1 hs
    | plus => exact coordinate_right_closed P.x0 s t (i.toInputs.h.geometry.interface_inside t).2 hs
  have h2 := chartLift_contDiffOn_two (b := outerEndpoint side) (x₀ := P.x0)
    (D := sideDomain P side) (G := spaceField (sideA P side) (sideF P side) (outer φm φp side))
    i.toInputs.hx hF2 hm
  exact h2.of_le (by norm_num)
theorem h2cDir_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (F : BoxPoint → ℝ) (v : BoxPoint)
    (hF : ContDiffOn ℝ 2 F (u2Box P E side)) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cDir P φm φp E side F v)) strip := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have huD : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hK : UniqueDiffOn ℝ (u2Box P E side) :=
    ((uniqueDiffOn_Icc hlr).prod huD).prod (uniqueDiffOn_Icc i.toInputs.hE)
  have hdir : ContDiffOn ℝ 1 (direction (u2Box P E side) F v) (u2Box P E side) :=
    direction_smooth (n := 1) hK hF v
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hchart : ContDiff ℝ 1
      (fun q : ℝ × ℝ => (coordinate (outerEndpoint side) P.x0 q.1 q.2, q.2)) := by
    have h1 : ContDiff ℝ 1
        (fun q : ℝ × ℝ => outerEndpoint side + q.1 * (P.x0 q.2 - outerEndpoint side)) :=
      contDiff_const.add (contDiff_fst.mul ((hx1.comp contDiff_snd).sub contDiff_const))
    exact h1.prodMk contDiff_snd
  have hmap : ∀ s ∈ spatialInterval, ∀ t,
      (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side := by
    intro s hs t
    cases side with
    | minus => exact coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
    | plus => exact coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  have hφ1 : ContDiffOn ℝ 1 (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    (outer_contDiffOn_three i side).of_le (by norm_num)
  have hgr : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => graph (Function.uncurry (outer φm φp side))
      (coordinate (outerEndpoint side) P.x0 p.1 p.2, p.2)) strip := by
    have hslice : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ => (Function.uncurry (outer φm φp side))
          (coordinate (outerEndpoint side) P.x0 p.1 p.2, p.2)) strip :=
      hφ1.comp hchart.contDiffOn (fun p hp => hmap p.1 hp.1 p.2)
    exact (hslice.prodMk hchart.contDiffOn).prodMk contDiffOn_const
  refine (hdir.comp hgr ?_).congr ?_
  · intro p hp
    have hm := hmap p.1 hp.1 p.2
    have hr := range_of_side i side hm
    exact ⟨⟨hr, hm⟩, le_rfl, i.toInputs.hE.le⟩
  · intro p _
    rfl
theorem h2cA1_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cA1 P φm φp E side)) strip := by
  have hA2 : ContDiffOn ℝ 2 (full (sideA P side)) (u2Box P E side) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have h1 := h2cDir_contDiffOn_one i side (full (sideA P side)) ((1, 0, 0), 0) hA2
  have h2 := h2cDir_contDiffOn_one i side (full (sideA P side)) ((0, 0), 1) hA2
  exact (h2cU_contDiffOn_one i side).mul h1 |>.add h2
theorem h2cSecond_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (B : Coeff)
    (hB : ContDiffOn ℝ 3 (full B) (u2Box P E side)) :
    ContDiffOn ℝ 1 (Function.uncurry (h2cSecond P φm φp E side B)) strip := by
  have hK : UniqueDiffOn ℝ (u2Box P E side) :=
    ((uniqueDiffOn_Icc (Pullback.state_interval_nondegenerate i.toInputs.h)).prod
      (uniqueDiff_sideDomain i side)).prod (uniqueDiffOn_Icc i.toInputs.hE)
  have hdu : ContDiffOn ℝ 2 (direction (u2Box P E side) (full B) ((1, 0, 0), 0))
      (u2Box P E side) := direction_smooth (n := 2) hK hB ((1, 0, 0), 0)
  have hde : ContDiffOn ℝ 2 (direction (u2Box P E side) (full B) ((0, 0), 1))
      (u2Box P E side) := direction_smooth (n := 2) hK hB ((0, 0), 1)
  have h1 := h2cDir_contDiffOn_one i side
    (direction (u2Box P E side) (full B) ((1, 0, 0), 0)) ((1, 0, 0), 0) hdu
  have h2 := h2cDir_contDiffOn_one i side
    (direction (u2Box P E side) (full B) ((0, 0), 1)) ((1, 0, 0), 0) hde
  have h3 := h2cDir_contDiffOn_one i side
    (direction (u2Box P E side) (full B) ((1, 0, 0), 0)) ((0, 0), 1) hdu
  have h4 := h2cDir_contDiffOn_one i side
    (direction (u2Box P E side) (full B) ((0, 0), 1)) ((0, 0), 1) hde
  have hU := h2cU_contDiffOn_one i side
  exact ((hU.pow 2).mul h1).add (hU.mul h2) |>.add (hU.mul h3) |>.add h4
theorem h2Chart_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (h2Chart P φm φp E side)) strip := by
  have hA3 : ContDiffOn ℝ 3 (full (sideA P side)) (u2Box P E side) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hF3 : ContDiffOn ℝ 3 (full (sideF P side)) (u2Box P E side) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  have h1 := h2cDxx_contDiffOn_one i side
  have h2 := h2cDt_contDiffOn_one i side
  have h3 := h2cSecond_contDiffOn_one i side (sideA P side) hA3
  have h4 := h2cPhiX_contDiffOn_one i side
  have h5 := h2cA1_contDiffOn_one i side
  have h6 := h2cUx_contDiffOn_one i side
  have h7 := h2cSecond_contDiffOn_one i side (sideF P side) hF3
  have hmid : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => (Function.uncurry (h2cSecond P φm φp E side (sideA P side)) p
            * Function.uncurry (h2cPhiX P φm φp side) p
          + 2 * ((Function.uncurry (h2cA1 P φm φp E side)) p
              * (Function.uncurry (h2cUx P φm φp E side)) p)
          + Function.uncurry (h2cSecond P φm φp E side (sideF P side)) p)) strip :=
    (h3.mul h4).add (contDiffOn_const.mul (h5.mul h6)) |>.add h7
  exact (h1.sub h2).sub (contDiffOn_const.mul hmid)
theorem liftSide_h2dir_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (liftSide P side (h2dir P φm φp E side))) strip := by
  have hne := x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side
  refine (h2Chart_contDiffOn_one i side).congr ?_
  intro p _
  show liftSide P side (h2dir P φm φp E side) p.1 p.2 = h2Chart P φm φp E side p.1 p.2
  exact liftSide_h2dir_eq (P := P) (φm := φm) (φp := φp) (E := E) (side := side)
    (s := p.1) (t := p.2) (hne p.2)
theorem h2dir_eq_explicitSource2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side)
    (hval : dxx (regular1 P φm φp E side) x t
        = h2cDxx P φm φp E side (u2S P side x t) t ∧
      dx (regular1 P φm φp E side) x t = h2cUx P φm φp E side (u2S P side x t) t ∧
      dt (regular1 P φm φp E side) x t = h2cDt P φm φp E side (u2S P side x t) t) :
    h2dir P φm φp E side x t
      = explicitSource2 (sideA P side) (sideF P side) P.stateLo P.stateHi E
          (outer φm φp side) (regular1 P φm φp E side) x t := by
  obtain ⟨hxx, hx1, ht1⟩ := hval
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hxD : (x, t) ∈ sideDomain P side := sideOpen_subset_sideDomain P side hx
  have huD : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne hgeo.interface_inside side t
  have hmem : (outer φm φp side x t, x, t) ∈
      Icc P.stateLo P.stateHi ×ˢ sideDomain P side := ⟨range_of_side i side hxD, hxD⟩
  have ha := hmem.1
  have hA2 : ContDiffOn ℝ 2 (full (sideA P side)) (u2Box P E side) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hA1 : ContDiffOn ℝ 1 (full (sideA P side)) (u2Box P E side) := hA2.of_le (by norm_num)
  have hF2 : ContDiffOn ℝ 2 (full (sideF P side)) (u2Box P E side) := by
    cases side with
    | minus => exact i.hfm3.of_le (by norm_num)
    | plus => exact i.hfp3.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 (full (sideF P side)) (u2Box P E side) := hF2.of_le (by norm_num)
  have hU : h2cU P φm φp E side (u2S P side x t) t = regular1 P φm φp E side x t := by
    have hphys : physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 x t = h2cU P φm φp E side (u2S P side x t) t := rfl
    rw [← hphys]
    exact u1_physical_eq_regular1 i side hx
  have hPhiX : h2cPhiX P φm φp side (u2S P side x t) t = dx (outer φm φp side) x t := by
    have hcoord : coordinate (outerEndpoint side) P.x0 (u2S P side x t) t = x :=
      coordinate_u2S (P := P) (side := side) (x := x) (t := t) hne
    have hD : sideDomain P side ∈ 𝓝 (x, t) := by
      cases side with
      | minus => exact left_nhds hgeo.interface_continuous hx
      | plus => exact right_nhds hgeo.interface_continuous hx
    have hdirphi : direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) (x, t)
        = dx (outer φm φp side) x t :=
      direction_eq_dx hD ((outer_contDiffOn_three i side).differentiableOn (by norm_num))
    have hval : spaceField (sideA P side) (sideF P side) (outer φm φp side) x t
        = dx (outer φm φp side) x t :=
      (phiX_eq_spaceField i side (x, t) hxD).symm.trans hdirphi
    simp only [h2cPhiX, chartLift, hcoord]
    exact hval
  have e1 : h2cSecond P φm φp E side (sideA P side) (u2S P side x t) t
      = affineSecond (sideA P side) P.stateLo P.stateHi E (outer φm φp side)
          (regular1 P φm φp E side) x t := by
    simp only [h2cSecond, h2cDir, u2Box, u2Graph, graph, Function.uncurry_apply_pair,
      coordinate_u2S (P := P) (side := side) (x := x) (t := t) hne, hU,
      box_bridge_uu hlr i.toInputs.hE huD hxD ha hA2,
      box_bridge_ue hlr i.toInputs.hE huD hxD ha hA2,
      box_bridge_eu hlr i.toInputs.hE huD hxD ha hA2,
      box_bridge_ee hlr i.toInputs.hE huD hxD ha hA2, affineSecond]
  have e2 : h2cA1 P φm φp E side (u2S P side x t) t
      = affineFirst (sideA P side) P.stateLo P.stateHi E (outer φm φp side)
          (regular1 P φm φp E side) x t := by
    simp only [h2cA1, h2cDir, u2Box, u2Graph, graph, Function.uncurry_apply_pair,
      coordinate_u2S (P := P) (side := side) (x := x) (t := t) hne, hU,
      box_bridge_u hlr i.toInputs.hE hxD ha hA1,
      box_bridge_e hlr i.toInputs.hE hxD ha hA1, affineFirst]
  have e3 : h2cSecond P φm φp E side (sideF P side) (u2S P side x t) t
      = affineSecond (sideF P side) P.stateLo P.stateHi E (outer φm φp side)
          (regular1 P φm φp E side) x t := by
    simp only [h2cSecond, h2cDir, u2Box, u2Graph, graph, Function.uncurry_apply_pair,
      coordinate_u2S (P := P) (side := side) (x := x) (t := t) hne, hU,
      box_bridge_uu hlr i.toInputs.hE huD hxD ha hF2,
      box_bridge_ue hlr i.toInputs.hE huD hxD ha hF2,
      box_bridge_eu hlr i.toInputs.hE huD hxD ha hF2,
      box_bridge_ee hlr i.toInputs.hE huD hxD ha hF2, affineSecond]
  simp only [h2dir, h2Chart, e1, e2, e3, hPhiX, hxx, hx1, ht1, explicitSource2]
  ring
end Rev128SecondOrderBarrier
