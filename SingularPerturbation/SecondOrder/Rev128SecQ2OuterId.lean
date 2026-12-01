import SingularPerturbation.SecondOrder.Rev128SecQ2CurveDone

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem dirc_u_eq {side : Side} {t u x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    dirc P E side t (asl P side t) ((1, 0), 0) ((u, x), 0)
      = derivWithin (fun z => sideA P side z x t 0) (Icc P.stateLo P.stateHi) u := by
  show direction (boxT P E side t) (asl P side t) ((1, 0), 0) ((u, x), 0)
      = derivWithin (fun z => sideA P side z x t 0) (Icc P.stateLo P.stateHi) u
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL : HasFDerivWithinAt (asl P side t)
      (fderivWithin ℝ (asl P side t) (boxT P E side t) ((u, x), 0))
      (boxT P E side t) ((u, x), 0) :=
    ((asl_contDiffOn i side t).differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := u) (f := fun z : ℝ => ((z, x), (0 : ℝ)))
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u x)).prodMk
      (hasDerivAt_const u (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hz, hx⟩, ⟨le_rfl, hE.le⟩⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu)).symm
theorem dirc_x_eq {side : Side} {t u x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    dirc P E side t (asl P side t) ((0, 1), 0) ((u, x), 0)
      = derivWithin (fun z => sideA P side u z t 0) (sideInterval P side t) x := by
  show direction (boxT P E side t) (asl P side t) ((0, 1), 0) ((u, x), 0)
      = derivWithin (fun z => sideA P side u z t 0) (sideInterval P side t) x
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL : HasFDerivWithinAt (asl P side t)
      (fderivWithin ℝ (asl P side t) (boxT P E side t) ((u, x), 0))
      (boxT P E side t) ((u, x), 0) :=
    ((asl_contDiffOn i side t).differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := x) (f := fun z : ℝ => ((u, z), (0 : ℝ)))
    (((hasDerivAt_const x u).prodMk (hasDerivAt_id x)).prodMk
      (hasDerivAt_const x (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hu, hz⟩, ⟨le_rfl, hE.le⟩⟩)
  exact (hc.derivWithin (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t x hx)).symm
theorem dirc_e_eq {side : Side} {t u x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    dirc P E side t (asl P side t) ((0, 0), 1) ((u, x), 0)
      = derivWithin (fun e => sideA P side u x t e) (Icc 0 E) 0 := by
  show direction (boxT P E side t) (asl P side t) ((0, 0), 1) ((u, x), 0)
      = derivWithin (fun e => sideA P side u x t e) (Icc 0 E) 0
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL : HasFDerivWithinAt (asl P side t)
      (fderivWithin ℝ (asl P side t) (boxT P E side t) ((u, x), 0))
      (boxT P E side t) ((u, x), 0) :=
    ((asl_contDiffOn i side t).differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := (0 : ℝ)) (f := fun e : ℝ => ((u, x), e))
    ((hasDerivAt_const (0 : ℝ) (u, x)).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
    (fun e he => ⟨⟨hu, hx⟩, he⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc hE 0 ⟨le_rfl, hE.le⟩)).symm
theorem sideDx_contDiffOn' {F : Field} {side : Side} {t : ℝ} {n m : ℕ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ n (Function.uncurry F) (sideDomain P side)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (sideDx P side F t) (sideInterval P side t) :=
  sideDx_contDiffOn (P := P) (F := F) (side := side) (t := t) (n := n) (m := m)
    i.toInputs.h.geometry.interface_inside hF hmn
theorem dir2_x_eq {G : ℝ × ℝ → ℝ} {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ 1 G (sideDomain P side)) {x : ℝ}
    (hx : x ∈ sideInterval P side t) :
    direction (sideDomain P side) G (1, 0) (x, t)
      = derivWithin (fun z => G (z, t)) (sideInterval P side t) x := by
  have hgeo := i.toInputs.h.geometry
  have hud : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hmemslice : (x, t) ∈ sideDomain P side := by
    have h : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact h
  have hL : HasFDerivWithinAt G
      (fderivWithin ℝ G (sideDomain P side) (x, t))
      (sideDomain P side) (x, t) :=
    ((hG.differentiableOn (by norm_num)) _ hmemslice).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := x) (f := fun z : ℝ => (z, t))
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt
    (fun z hz => by
      have h : z ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hz
      exact h)
  exact (hc.derivWithin (sideInterval_uniqueDiff hgeo.interface_inside side t x hx)).symm
theorem sideDx_eq_dir2 {F : Field} {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) {x : ℝ}
    (hx : x ∈ sideInterval P side t) :
    direction (sideDomain P side) (Function.uncurry F) (1, 0) (x, t)
      = sideDx P side F t x := by
  have h := dir2_x_eq (P := P) (G := Function.uncurry F) (side := side) (t := t) i hF hx
  rwa [show (fun z : ℝ => Function.uncurry F (z, t)) = fun z => F z t from rfl] at h
theorem sideDx2_eq_dir2 {F : Field} {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (sideDomain P side)) {x : ℝ}
    (hx : x ∈ sideInterval P side t) :
    direction (sideDomain P side)
        (direction (sideDomain P side) (Function.uncurry F) (1, 0)) (1, 0) (x, t)
      = sideDx2 P side F t x := by
  have hgeo := i.toInputs.h.geometry
  have hud : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hd1 : ContDiffOn ℝ 1 (direction (sideDomain P side) (Function.uncurry F) (1, 0))
      (sideDomain P side) := direction_smooth (n := 1) hud hF ((1, 0) : ℝ × ℝ)
  rw [dir2_x_eq (P := P) (G := direction (sideDomain P side) (Function.uncurry F) (1, 0))
    (side := side) (t := t) i hd1 hx]
  refine derivWithin_congr (fun z hz => ?_) ?_
  · exact sideDx_eq_dir2 (P := P) (F := F) (side := side) (t := t) i
      (hF.of_le (by norm_num)) hz
  · exact sideDx_eq_dir2 (P := P) (F := F) (side := side) (t := t) i
      (hF.of_le (by norm_num)) hx
theorem outer_reduced_value {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0
        * sideDx P side (outer φm φp side) t (P.x0 t)
      + sideF P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 = 0 := by
  have hgeo := i.toInputs.h.geometry
  have hm := i.toInputs.h

  have hslope : HasDerivWithinAt (fun x => outer φm φp side x t)
      (DiplomPhysical.Pullback.LayerSourceJet.slope (sideA P side) (sideF P side) (outer φm φp side (P.x0 t) t) (P.x0 t) t)
      (sideInterval P side t) (P.x0 t) := by
    cases side with
    | minus =>
      exact DiplomPhysical.Pullback.LayerSourceJet.left_trace_slope hm
        (i.toInputs.sAm.of_le (by norm_num)) (i.toInputs.sfm.of_le (by norm_num)) t
    | plus =>
      exact DiplomPhysical.Pullback.LayerSourceJet.right_trace_slope hm
        (i.toInputs.sAp.of_le (by norm_num)) (i.toInputs.sfp.of_le (by norm_num)) t
  have hX : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t) (hgeo.interface_inside t)
  have huniq : sideDx P side (outer φm φp side) t (P.x0 t)
      = DiplomPhysical.Pullback.LayerSourceJet.slope (sideA P side) (sideF P side) (outer φm φp side (P.x0 t) t) (P.x0 t) t :=
    (hslope.derivWithin (sideInterval_uniqueDiff hgeo.interface_inside side t _ hX))
  rw [huniq]
  have hAne : sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 ≠ 0 := by
    cases side with
    | minus =>
      exact (hm.sign_m (P.x0 t, t) ⟨hgeo.interface_inside t |>.1.le, le_rfl⟩).ne'
    | plus =>
      exact (hm.sign_p (P.x0 t, t) ⟨le_rfl, hgeo.interface_inside t |>.2.le⟩).ne
  simp only [DiplomPhysical.Pullback.LayerSourceJet.slope]
  field_simp
  ring
theorem s0_cancellation {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hQ0 : D.Q0 side = Q0cand P φm φp side)
    (hξ : ξ ∈ layerDomain side)
    (htube : outer φm φp .minus (P.x0 t) t < p ∧ p < outer φm φp .plus (P.x0 t) t) :
    familyXiXi (layerDomain side) (D.Q0 side) ξ t p
      - sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0
        * familyXi (layerDomain side) (D.Q0 side) ξ t p = 0 := by
  have h := Q0cand_ode (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side ξ t p hξ
    htube.1 htube.2
  rw [hQ0]
  linarith
theorem sideDx_eq_slope {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    sideDx P side (outer φm φp side) t (P.x0 t)
      = DiplomPhysical.Pullback.LayerSourceJet.slope (sideA P side) (sideF P side)
          (outer φm φp side (P.x0 t) t) (P.x0 t) t := by
  have hgeo := i.toInputs.h.geometry
  have hslope : HasDerivWithinAt (fun x => outer φm φp side x t)
      (DiplomPhysical.Pullback.LayerSourceJet.slope (sideA P side) (sideF P side)
        (outer φm φp side (P.x0 t) t) (P.x0 t) t)
      (sideInterval P side t) (P.x0 t) := by
    cases side with
    | minus =>
      exact DiplomPhysical.Pullback.LayerSourceJet.left_trace_slope i.toInputs.h
        (i.toInputs.sAm.of_le (by norm_num)) (i.toInputs.sfm.of_le (by norm_num)) t
    | plus =>
      exact DiplomPhysical.Pullback.LayerSourceJet.right_trace_slope i.toInputs.h
        (i.toInputs.sAp.of_le (by norm_num)) (i.toInputs.sfp.of_le (by norm_num)) t
  exact hslope.derivWithin (sideInterval_uniqueDiff hgeo.interface_inside side t _
    (x0_mem_sideInterval (P := P) (side := side) (t := t) (hgeo.interface_inside t)))
theorem s1_bridge {side : Side} {D : Pieces} {q q' r : ℝ} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < min r (min (q / 2) (q' / 2))) :
    layerLinearOp P φm φp D side (D.Q1 side) ξ t p
      = (derivWithin (fun z => sideA P side z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
          * (ξ * sideDx P side (outer φm φp side) t (P.x0 t)
            + regular1 P φm φp E side (P.x0 t) t)
        + ξ * derivWithin (fun z => sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
            z t 0) (sideInterval P side t) (P.x0 t)
        + derivWithin (fun z => sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
            (P.x0 t) t z) (Icc 0 E) 0
        - deriv P.x0 t) * familyXi (layerDomain side) (D.Q0 side) ξ t p
      + sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0
          * sideDx P side (outer φm φp side) t (P.x0 t)
      + sideF P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0 := by
  have htube : outer φm φp .minus (P.x0 t) t < p ∧ p < outer φm φp .plus (P.x0 t) t :=
    ht t p (hp.trans_le (min_le_left _ _))
  have hclamp := Q1_clamp_slice (P := P) (i := i) hq hq' hg side hp
  have h1 := Q1cand_equation (P := P) (i := i) hq hq' hg ht D hQ0 side ξ t p hξ hp
  rw [hQ1, h1]

  have hderiv : deriv (fun z => Q0cand P φm φp side z t p) ξ
      = familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p :=
    (derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hξ)
      (Q0slice_xi_hasDerivAt (P := P) (i := i) side hξ htube)).symm
  have hAne : sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 ≠ 0 := by
    cases side with
    | minus =>
      exact (i.toInputs.h.sign_m (P.x0 t, t)
        ⟨i.toInputs.h.geometry.interface_inside t |>.1.le, le_rfl⟩).ne'
    | plus =>
      exact (i.toInputs.h.sign_p (P.x0 t, t)
        ⟨le_rfl, i.toInputs.h.geometry.interface_inside t |>.2.le⟩).ne
  cases side with
  | minus =>
    rw [show Q1actual P φm φp q q' E .minus ξ t p
        = DiplomPhysical.Pullback.LayerSourceJet.sideSource (sideA P .minus) (sideF P .minus) (Icc (-1) (P.x0 t))
            (Icc P.stateLo P.stateHi) E (outer φm φp .minus (P.x0 t) t) (P.x0 t) t ξ
            (physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 (P.x0 t) t)
            (deriv P.x0 t)
            (Qfam P φm φp q q' .minus p ξ t)
            (deriv (fun z => Qfam P φm φp q q' .minus p z t) ξ) from rfl]
    rw [DiplomPhysical.Pullback.LayerSourceJet.sideSource_eq hAne]
    rw [show physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 (P.x0 t) t
      = regular1 P φm φp E .minus (P.x0 t) t from rfl]
    rw [show Qfam P φm φp q q' .minus p ξ t
      = Q0cand P φm φp .minus ξ t p from congrFun hclamp ξ]
    rw [show (fun z => Qfam P φm φp q q' .minus p z t)
      = (fun z => Q0cand P φm φp .minus z t p) from hclamp]
    rw [show deriv (fun z => Q0cand P φm φp .minus z t p) ξ
      = familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p from hderiv]
    rw [hQ0]
    rw [sideDx_eq_slope (P := P) (i := i) (side := .minus) (t := t)]
    rfl
  | plus =>
    rw [show Q1actual P φm φp q q' E .plus ξ t p
        = DiplomPhysical.Pullback.LayerSourceJet.sideSource (sideA P .plus) (sideF P .plus) (Icc (P.x0 t) 1)
            (Icc P.stateLo P.stateHi) E (outer φm φp .plus (P.x0 t) t) (P.x0 t) t ξ
            (physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 (P.x0 t) t)
            (deriv P.x0 t)
            (Qcl P φm φp q q' .plus ξ t p)
            (deriv (fun z => Qcl P φm φp q q' .plus z t p) ξ) from rfl]
    rw [DiplomPhysical.Pullback.LayerSourceJet.sideSource_eq hAne]
    rw [show physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 (P.x0 t) t
      = regular1 P φm φp E .plus (P.x0 t) t from rfl]
    rw [show Qcl P φm φp q q' .plus ξ t p
      = Q0cand P φm φp .plus ξ t p from congrFun hclamp ξ]
    rw [show (fun z => Qcl P φm φp q q' .plus z t p)
      = (fun z => Q0cand P φm φp .plus z t p) from hclamp]
    rw [show deriv (fun z => Q0cand P φm φp .plus z t p) ξ
      = familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p from hderiv]
    rw [hQ0]
    rw [sideDx_eq_slope (P := P) (i := i) (side := .plus) (t := t)]
    rfl
theorem sideDx_ray_deriv {side : Side} {F : Field} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hS : ContDiffOn ℝ 1 (sideDx P side F t) (sideInterval P side t))
    (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => (sideDx P side F t (P.x0 t + s * ξ) - sideDx P side F t (P.x0 t)
        - s * (ξ * sideDx2 P side F t (P.x0 t))) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgeo := i.toInputs.h.geometry
  set J : Set ℝ := sideInterval P side t with hJ
  have hXJ : P.x0 t ∈ J :=
    x0_mem_sideInterval (P := P) (side := side) (t := t) (hgeo.interface_inside t)
  have hder : HasDerivWithinAt (sideDx P side F t) (sideDx2 P side F t (P.x0 t)) J (P.x0 t) :=
    sideDx_hasDerivWithinAt (P := P) (side := side) (t := t) (F := F) hS hXJ
  rcases lt_trichotomy ξ 0 with hneg | hzero | hpos
  · have hξne : ξ ≠ 0 := ne_of_lt hneg
    have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) :=
      (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ).mono_right
        nhdsWithin_le_nhds
    have hray : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
        (𝓝[J \ {P.x0 t}] (P.x0 t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hbase, ?_⟩
      filter_upwards [eventually_ray_mem_sideInterval (P := P) (side := side) (t := t)
        (ξ := ξ) i hξ, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hs, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hcon
      have hzero : s * ξ = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hs0)
      · exact absurd h hξne
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).comp hray
    have hmul : Tendsto (fun s : ℝ => ξ * (slope (sideDx P side F t) (P.x0 t) (P.x0 t + s * ξ)
        - sideDx2 P side F t (P.x0 t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hslope.sub_const (sideDx2 P side F t (P.x0 t))).const_mul ξ
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have hsne : s ≠ 0 := hs
    have h3 : ξ * s ≠ 0 := mul_ne_zero hξne hsne
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    field_simp
    ring_nf
  · subst hzero
    have hzero' : (fun s : ℝ => (sideDx P side F t (P.x0 t + s * 0) - sideDx P side F t (P.x0 t)
        - s * (0 * sideDx2 P side F t (P.x0 t))) / s) = fun _ => 0 := by
      funext s
      ring
    rw [hzero']
    exact tendsto_const_nhds
  · have hξne : ξ ≠ 0 := ne_of_gt hpos
    have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) :=
      (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ).mono_right
        nhdsWithin_le_nhds
    have hray : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
        (𝓝[J \ {P.x0 t}] (P.x0 t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hbase, ?_⟩
      filter_upwards [eventually_ray_mem_sideInterval (P := P) (side := side) (t := t)
        (ξ := ξ) i hξ, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hs, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hcon
      have hzero : s * ξ = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hs0)
      · exact absurd h hξne
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).comp hray
    have hmul : Tendsto (fun s : ℝ => ξ * (slope (sideDx P side F t) (P.x0 t) (P.x0 t + s * ξ)
        - sideDx2 P side F t (P.x0 t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hslope.sub_const (sideDx2 P side F t (P.x0 t))).const_mul ξ
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have hsne : s ≠ 0 := hs
    have h3 : ξ * s ≠ 0 := mul_ne_zero hξne hsne
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    field_simp
    ring_nf
theorem centerBase_xi_second {side : Side} {D : Pieces} {ξ t p r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    Tendsto (fun s : ℝ => (derivWithin (fun z => centerBase P φm φp E D side s z t p)
        (layerDomain side) ξ
        - (familyXi (layerDomain side) (D.Q0 side) ξ t p
          + s * (familyXi (layerDomain side) (D.Q1 side) ξ t p
            + sideDx P side (outer φm φp side) t (P.x0 t))
          + s ^ 2 * (ξ * sideDx2 P side (outer φm φp side) t (P.x0 t)
            + sideDx P side (regular1 P φm φp E side) t (P.x0 t)))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgeo := i.toInputs.h.geometry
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
    eventually_segment_mem_sideDomain (P := P) (side := side) (t := t) (ξ := ξ) i

  have hfull : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      derivWithin (fun z => centerBase P φm φp E D side s z t p) (layerDomain side) ξ
        = familyXi (layerDomain side) (D.Q0 side) ξ t p
          + s * familyXi (layerDomain side) (D.Q1 side) ξ t p
          + s * (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ)
            + s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)
            + s ^ 2 * sideDx P side (D.outer2 side) t (P.x0 t + s * ξ)) := by
    filter_upwards [hseg] with s hs
    have h := centerBase_xi_full (P := P) (side := side) (D := D) (K := K) (s := s) (ξ := ξ)
      (t := t) (p := p) (r := r) i hO hQ0 hQ1 hξ hs hξK (hKmem ξ hξK) hp
    simpa only [sideDx] using h

  have h1 : Tendsto (fun s : ℝ => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ)
      - sideDx P side (outer φm φp side) t (P.x0 t)
      - s * (ξ * sideDx2 P side (outer φm φp side) t (P.x0 t))) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    sideDx_ray_deriv (P := P) (i := i) (side := side) (F := outer φm φp side) (t := t) (ξ := ξ)
      (sideDx_contDiffOn' (P := P) (i := i) (side := side) (F := outer φm φp side) (t := t)
        (n := 3) (m := 1) (outer_contDiffOn_three i side) (by norm_num)) hξ
  have hv1 : ContinuousOn (sideDx P side (regular1 P φm φp E side) t) (sideInterval P side t) :=
    (sideDx_contDiffOn' (P := P) (i := i) (side := side)
      (F := regular1 P φm φp E side) (t := t) (n := 1) (m := 0)
      (regular1_contDiffOn_one_closed (P := P) (side := side) i) (by norm_num)).continuousOn
  have hv2 : ContinuousOn (sideDx P side (D.outer2 side) t) (sideInterval P side t) :=
    (sideDx_contDiffOn' (P := P) (i := i) (side := side) (F := D.outer2 side) (t := t)
      (n := 1) (m := 0) hO (by norm_num)).continuousOn
  have hray := tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hXJ : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t) (hgeo.interface_inside t)
  have h2 : Tendsto (fun s : ℝ => sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)
      - sideDx P side (regular1 P φm φp E side) t (P.x0 t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
        (𝓝[>] (0 : ℝ)) (𝓝 (sideDx P side (regular1 P φm φp E side) t (P.x0 t))) := by
      have h' := Filter.Tendsto.comp (show Tendsto (sideDx P side (regular1 P φm φp E side) t)
        (𝓝[sideInterval P side t] (P.x0 t))
        (𝓝 (sideDx P side (regular1 P φm φp E side) t (P.x0 t))) from
        hv1.continuousWithinAt hXJ) hray
      simpa [Function.comp_def] using h'
    simpa using h.sub_const (sideDx P side (regular1 P φm φp E side) t (P.x0 t))
  have h3 : Tendsto (fun s : ℝ => s * sideDx P side (D.outer2 side) t (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun s : ℝ => sideDx P side (D.outer2 side) t (P.x0 t + s * ξ))
        (𝓝[>] (0 : ℝ)) (𝓝 (sideDx P side (D.outer2 side) t (P.x0 t))) := by
      have h' := Filter.Tendsto.comp (show Tendsto (sideDx P side (D.outer2 side) t)
        (𝓝[sideInterval P side t] (P.x0 t))
        (𝓝 (sideDx P side (D.outer2 side) t (P.x0 t))) from
        hv2.continuousWithinAt hXJ) hray
      simpa [Function.comp_def] using h'
    have h := hid.mul hb
    simpa using h
  have hsum : Tendsto (fun s : ℝ => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ)
      - sideDx P side (outer φm φp side) t (P.x0 t)
      - s * (ξ * sideDx2 P side (outer φm φp side) t (P.x0 t))) / s
      + (sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)
        - sideDx P side (regular1 P φm φp E side) t (P.x0 t))
      + s * sideDx P side (D.outer2 side) t (P.x0 t + s * ξ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (h1.add h2).add h3
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [hfull, eventually_ne_zero_gt] with s hs hne
  rw [hs]
  field_simp
  ring_nf
end Rev128SecondOrderBarrier
