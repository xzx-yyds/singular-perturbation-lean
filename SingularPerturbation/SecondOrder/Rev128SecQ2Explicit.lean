import SingularPerturbation.SecondOrder.Rev128SecQ2Limit

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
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
noncomputable def sideAcurve (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ → ℝ :=
  fun x => asl P side t ((outer φm φp side x t, x), 0)
noncomputable def sideFcurve (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ → ℝ :=
  fun x => fsl P side t ((outer φm φp side x t, x), 0)
noncomputable def sideGcurve (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ → ℝ :=
  fun x => sideAcurve P φm φp side t x * sideDx P side (outer φm φp side) t x
    + sideFcurve P φm φp side t x
noncomputable def ifaceBox (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) :
    (ℝ × ℝ) × ℝ :=
  ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
theorem ifaceBox_mem_boxT (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ifaceBox P φm φp side t ∈ boxT P E side t := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 < E := i.toInputs.hE
  have hd : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact interface_mem_left i t
    | plus => exact interface_mem_right i t
  have he : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact i.toInputs.h.range_m _ hd
    | plus => exact i.toInputs.h.range_p _ hd
  exact ⟨⟨he, x0_mem_sideInterval (hgeo.interface_inside t)⟩, ⟨le_rfl, hE.le⟩⟩
theorem chart_curve_slot {side : Side} {t : ℝ} {G : ((ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hG : ContDiffOn ℝ 1 G (boxT P E side t)) :
    HasDerivWithinAt (fun x : ℝ => G ((outer φm φp side x t, x), (0 : ℝ)))
      (direction (boxT P E side t) G ((1, 0), 0) (ifaceBox P φm φp side t)
          * sideDx P side (outer φm φp side) t (P.x0 t)
        + direction (boxT P E side t) G ((0, 1), 0) (ifaceBox P φm φp side t))
      (sideInterval P side t) (P.x0 t) := by
  have hgeo := i.toInputs.h.geometry
  have hX : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval (hgeo.interface_inside t)
  have hpt : ifaceBox P φm φp side t ∈ boxT P E side t := ifaceBox_mem_boxT i side t
  have hL : HasFDerivWithinAt G (fderivWithin ℝ G (boxT P E side t) (ifaceBox P φm φp side t))
      (boxT P E side t) (ifaceBox P φm φp side t) :=
    (hG.differentiableOn (by norm_num) _ hpt).hasFDerivWithinAt

  have hslope : HasDerivWithinAt (fun x : ℝ => outer φm φp side x t)
      (sideDx P side (outer φm φp side) t (P.x0 t)) (sideInterval P side t) (P.x0 t) :=
    ((slice_contDiffOn (P := P) (F := outer φm φp side) (side := side) (t := t) (n := 3)
      (outer_contDiffOn_three i side)).differentiableOn (by norm_num) _ hX).hasDerivWithinAt
  have hpair : HasDerivWithinAt (fun x : ℝ => (outer φm φp side x t, x))
      ((sideDx P side (outer φm φp side) t (P.x0 t), (1 : ℝ)))
      (sideInterval P side t) (P.x0 t) :=
    hslope.prodMk (hasDerivAt_id (P.x0 t)).hasDerivWithinAt
  have hcurve : HasDerivWithinAt (fun x : ℝ => ((outer φm φp side x t, x), (0 : ℝ)))
      (((sideDx P side (outer φm φp side) t (P.x0 t), (1 : ℝ)), (0 : ℝ)))
      (sideInterval P side t) (P.x0 t) :=
    hpair.prodMk (hasDerivWithinAt_const (s := sideInterval P side t) (x := P.x0 t) (c := (0 : ℝ)))
  have hmap : MapsTo (fun x : ℝ => ((outer φm φp side x t, x), (0 : ℝ)))
      (sideInterval P side t) (boxT P E side t) := by
    intro x hx
    have hd : (x, t) ∈ sideDomain P side := by
      have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hx
      exact hmem
    have he : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
      cases side with
      | minus => exact i.toInputs.h.range_m _ hd
      | plus => exact i.toInputs.h.range_p _ hd
    exact ⟨⟨he, hx⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
  have hcomp := hL.comp_hasDerivWithinAt (P.x0 t) hcurve hmap

  have hval : (fderivWithin ℝ G (boxT P E side t) (ifaceBox P φm φp side t))
      (((sideDx P side (outer φm φp side) t (P.x0 t), (1 : ℝ)), (0 : ℝ)))
      = direction (boxT P E side t) G ((1, 0), 0) (ifaceBox P φm φp side t)
          * sideDx P side (outer φm φp side) t (P.x0 t)
        + direction (boxT P E side t) G ((0, 1), 0) (ifaceBox P φm φp side t) := by
    have hv : (((sideDx P side (outer φm φp side) t (P.x0 t), (1 : ℝ)), (0 : ℝ)) :
        (ℝ × ℝ) × ℝ)
        = sideDx P side (outer φm φp side) t (P.x0 t) • (((1, 0), 0) : (ℝ × ℝ) × ℝ)
          + (((0, 1), 0) : (ℝ × ℝ) × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul]
    simp only [direction]
    ring
  rw [hval] at hcomp
  simpa only [Function.comp_def, sideAcurve, sideFcurve, ifaceBox] using hcomp
theorem interior_sideInterval_subset_open {side : Side} {t x : ℝ}
    (hx : x ∈ interior (sideInterval P side t)) : (x, t) ∈ sideOpen P side := by
  cases side with
  | minus =>
    rw [sideInterval, interior_Icc] at hx
    exact hx
  | plus =>
    rw [sideInterval, interior_Icc] at hx
    exact hx
theorem sideAcurve_mul_slope_add (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side} {t x : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    sideAcurve P φm φp side t x * deriv (fun y => outer φm φp side y t) x
      + sideFcurve P φm φp side t x = 0 := by
  cases side with
  | minus =>
    have hred := i.toInputs.h
    have hne : P.Am (φm x t) x t 0 ≠ 0 :=
      ne_of_gt (hred.sign_m (x, t) ⟨hx.1.le, hx.2.le⟩)
    have hode := (hred.ode_m (x, t) hx).deriv
    show P.Am (φm x t) x t 0 * deriv (fun y => φm y t) x + P.fm (φm x t) x t 0 = 0
    rw [hode]
    field_simp
    ring
  | plus =>
    have hred := i.toInputs.h
    have hne : P.Ap (φp x t) x t 0 ≠ 0 :=
      ne_of_lt (hred.sign_p (x, t) ⟨hx.1.le, hx.2.le⟩)
    have hode := (hred.ode_p (x, t) hx).deriv
    show P.Ap (φp x t) x t 0 * deriv (fun y => φp y t) x + P.fp (φp x t) x t 0 = 0
    rw [hode]
    field_simp
    ring
theorem sideGcurve_zero_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side} {t x : ℝ}
    (hx : x ∈ interior (sideInterval P side t)) : sideGcurve P φm φp side t x = 0 := by
  have hopen : (x, t) ∈ sideOpen P side := interior_sideInterval_subset_open hx
  have hslope : sideDx P side (outer φm φp side) t x = deriv (fun y => outer φm φp side y t) x :=
    sideDx_eq_deriv (P := P) (F := outer φm φp side) (side := side) (t := t) hx
  rw [sideGcurve, hslope]
  exact sideAcurve_mul_slope_add i hopen
theorem sideGcurve_iface (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    sideGcurve P φm φp side t (P.x0 t) = 0 :=
  outer_reduced_value (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (t := t) i
theorem sideGcurve_eventually_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) :
    ∀ᶠ y in 𝓝[sideInterval P side t] (P.x0 t), sideGcurve P φm φp side t y = 0 := by
  have hgeo := i.toInputs.h.geometry.interface_inside t
  cases side with
  | minus =>
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t + (P.x0 t + 1) / 2),
        isOpen_Ioo.mem_nhds (x := P.x0 t) ⟨by linarith [hgeo.1], by linarith [hgeo.1]⟩, ?_⟩
    rintro y ⟨hyIoo, hys⟩
    have hy1 : P.x0 t - (P.x0 t + 1) / 2 < y := hyIoo.1
    have hy2 : y < P.x0 t + (P.x0 t + 1) / 2 := hyIoo.2
    have hys' : y ∈ sideInterval P .minus t := hys
    rw [sideInterval] at hys'
    rcases eq_or_ne y (P.x0 t) with rfl | hne
    · exact sideGcurve_iface i .minus t
    · have hylt : y < P.x0 t := lt_of_le_of_ne hys'.2 hne
      refine sideGcurve_zero_interior i ?_
      rw [sideInterval, interior_Icc]
      exact ⟨by linarith [hgeo.1], hylt⟩
  | plus =>
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (P.x0 t - (1 - P.x0 t) / 2) (P.x0 t + (1 - P.x0 t) / 2),
        isOpen_Ioo.mem_nhds (x := P.x0 t) ⟨by linarith [hgeo.2], by linarith [hgeo.2]⟩, ?_⟩
    rintro y ⟨hyIoo, hys⟩
    have hy1 : P.x0 t - (1 - P.x0 t) / 2 < y := hyIoo.1
    have hy2 : y < P.x0 t + (1 - P.x0 t) / 2 := hyIoo.2
    have hys' : y ∈ sideInterval P .plus t := hys
    rw [sideInterval] at hys'
    rcases eq_or_ne y (P.x0 t) with rfl | hne
    · exact sideGcurve_iface i .plus t
    · have hygt : P.x0 t < y := lt_of_le_of_ne hys'.1 (Ne.symm hne)
      refine sideGcurve_zero_interior i ?_
      rw [sideInterval, interior_Icc]
      exact ⟨hygt, by linarith [hgeo.2]⟩
theorem sideGcurve_derivWithin_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) :
    derivWithin (sideGcurve P φm φp side t) (sideInterval P side t) (P.x0 t) = 0 := by
  have heq : (sideGcurve P φm φp side t) =ᶠ[𝓝[sideInterval P side t] (P.x0 t)] (fun _ => 0) :=
    sideGcurve_eventually_zero (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side t
  have h0 := sideGcurve_iface (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side t
  rw [heq.derivWithin_eq h0]
  simp
theorem q2Scalars_id33_zero (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).id33 = 0 := by
  have hgeo := i.toInputs.h.geometry.interface_inside t
  have hX : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval hgeo
  have huniq := (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t
    ).uniqueDiffWithinAt hX
  have hA := chart_curve_slot (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (t := t) (G := asl P side t) i ((asl_contDiffOn i side t).of_le (by norm_num))
  have hF := chart_curve_slot (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (t := t) (G := fsl P side t) i ((fsl_contDiffOn i side t).of_le (by norm_num))
  have hS : HasDerivWithinAt (sideDx P side (outer φm φp side) t)
      (sideDx2 P side (outer φm φp side) t (P.x0 t)) (sideInterval P side t) (P.x0 t) :=
    sideDx_hasDerivWithinAt (P := P) (F := outer φm φp side) (side := side) (t := t)
      (sideDx_contDiffOn (P := P) (F := outer φm φp side) (side := side) (t := t)
        (n := 3) (m := 1) i.toInputs.h.geometry.interface_inside (outer_contDiffOn_three i side)
        (by norm_num)) hX
  have hd := ((hA.mul hS).add hF).derivWithin huniq
  have hEq : derivWithin (sideGcurve P φm φp side t) (sideInterval P side t) (P.x0 t)
      = (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).id33 := by
    have hfun : sideGcurve P φm φp side t
        = (fun x => asl P side t ((outer φm φp side x t, x), 0)
            * sideDx P side (outer φm φp side) t x
            + fsl P side t ((outer φm φp side x t, x), 0)) := rfl
    have hfun2 : (fun x => asl P side t ((outer φm φp side x t, x), 0)
          * sideDx P side (outer φm φp side) t x
          + fsl P side t ((outer φm φp side x t, x), 0))
        = ((fun x => asl P side t ((outer φm φp side x t, x), 0))
            * sideDx P side (outer φm φp side) t
            + fun x => fsl P side t ((outer φm φp side x t, x), 0)) := rfl
    rw [hfun, hfun2, hd]
    simp only [Q2Scalars.id33, q2Scalars, dirc, fdirc, ifaceBox]
    ring
  have h0 : derivWithin (sideGcurve P φm φp side t) (sideInterval P side t) (P.x0 t) = 0 :=
    sideGcurve_derivWithin_zero i side t
  rw [h0] at hEq
  exact hEq.symm
noncomputable def chartDir (P : EquationData) (G : Coeff) (φm φp : Field) (side : Side) (E : ℝ)
    (t : ℝ) (v : (ℝ × ℝ × ℝ) × ℝ) : ℝ → ℝ :=
  fun x => direction (box P.stateLo P.stateHi E (sideDomain P side)) (full G) v
    (graph (Function.uncurry (outer φm φp side)) (x, t))
noncomputable def sideWcurve (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) (t : ℝ) :
    ℝ → ℝ :=
  fun x => chartDir P (sideA P side) φm φp side E t ((1, 0, 0), 0) x
      * direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) (x, t)
    + chartDir P (sideF P side) φm φp side E t ((1, 0, 0), 0) x
noncomputable def sideScurve (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) (t : ℝ) :
    ℝ → ℝ :=
  fun x => direction (sideDomain P side)
      (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0) (x, t)
    - direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (0, 1) (x, t)
    - chartDir P (sideA P side) φm φp side E t ((0, 0, 0), 1) x
        * direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) (x, t)
    - chartDir P (sideF P side) φm φp side E t ((0, 0, 0), 1) x
noncomputable def sidePhicurve (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) (t : ℝ) :
    ℝ → ℝ :=
  fun x => weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t)
      * sideDx P side (regular1 P φm φp E side) t x
    + sideWcurve P φm φp side E t x * regular1 P φm φp E side x t
    - sideScurve P φm φp side E t x
theorem sideWcurve_apply (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) (t x : ℝ) :
    sideWcurve P φm φp side E t x
      = weightW (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t) := rfl
theorem sideScurve_apply (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) (t x : ℝ) :
    sideScurve P φm φp side E t x
      = source (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t) := rfl
theorem weightA_apply (P : EquationData) (φm φp : Field) (side : Side) (t x : ℝ) :
    weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t)
      = sideAcurve P φm φp side t x := rfl
theorem fdirc_u_eq {side : Side} {t u x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    fdirc P E side t ((1, 0), 0) ((u, x), 0)
      = derivWithin (fun z => sideF P side z x t 0) (Icc P.stateLo P.stateHi) u := by
  show direction (boxT P E side t) (fsl P side t) ((1, 0), 0) ((u, x), 0)
      = derivWithin (fun z => sideF P side z x t 0) (Icc P.stateLo P.stateHi) u
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL : HasFDerivWithinAt (fsl P side t)
      (fderivWithin ℝ (fsl P side t) (boxT P E side t) ((u, x), 0))
      (boxT P E side t) ((u, x), 0) :=
    ((fsl_contDiffOn i side t).differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := u) (f := fun z : ℝ => ((z, x), (0 : ℝ)))
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u x)).prodMk
      (hasDerivAt_const u (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hz, hx⟩, ⟨le_rfl, hE.le⟩⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu)).symm
theorem fdirc_e_eq {side : Side} {t u x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    fdirc P E side t ((0, 0), 1) ((u, x), 0)
      = derivWithin (fun e => sideF P side u x t e) (Icc 0 E) 0 := by
  show direction (boxT P E side t) (fsl P side t) ((0, 0), 1) ((u, x), 0)
      = derivWithin (fun e => sideF P side u x t e) (Icc 0 E) 0
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL : HasFDerivWithinAt (fsl P side t)
      (fderivWithin ℝ (fsl P side t) (boxT P E side t) ((u, x), 0))
      (boxT P E side t) ((u, x), 0) :=
    ((fsl_contDiffOn i side t).differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := (0 : ℝ)) (f := fun e : ℝ => ((u, x), e))
    ((hasDerivAt_const (0 : ℝ) (u, x)).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
    (fun e he => ⟨⟨hu, hx⟩, he⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc hE 0 ⟨le_rfl, hE.le⟩)).symm
theorem chartDir_u_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {x : ℝ} (hx : x ∈ sideInterval P side t) :
    chartDir P (sideA P side) φm φp side E t ((1, 0, 0), 0) x
      = dirc P E side t (asl P side t) ((1, 0), 0) ((outer φm φp side x t, x), 0) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact i.toInputs.h.range_m _ hd
    | plus => exact i.toInputs.h.range_p _ hd
  have he : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hA : ContDiffOn ℝ 1 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hAm4).of_le (by norm_num)
    | plus => exact (i.hAp4).of_le (by norm_num)
  have h1 : chartDir P (sideA P side) φm φp side E t ((1, 0, 0), 0) x
      = derivWithin (fun z => sideA P side z x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t) := by
    simp only [chartDir, graph, Function.uncurry_apply_pair]
    exact direction_u_slice hlr hE hd hu he hA
  rw [h1, ← dirc_u_eq (i := i) (side := side) (t := t) (u := outer φm φp side x t) (x := x) hu hx]
theorem chartDirF_u_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {x : ℝ} (hx : x ∈ sideInterval P side t) :
    chartDir P (sideF P side) φm φp side E t ((1, 0, 0), 0) x
      = fdirc P E side t ((1, 0), 0) ((outer φm φp side x t, x), 0) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact i.toInputs.h.range_m _ hd
    | plus => exact i.toInputs.h.range_p _ hd
  have he : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hF : ContDiffOn ℝ 1 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hfm3).of_le (by norm_num)
    | plus => exact (i.hfp3).of_le (by norm_num)
  have h1 : chartDir P (sideF P side) φm φp side E t ((1, 0, 0), 0) x
      = derivWithin (fun z => sideF P side z x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t) := by
    simp only [chartDir, graph, Function.uncurry_apply_pair]
    exact direction_u_slice hlr hE hd hu he hF
  rw [h1, ← fdirc_u_eq (i := i) (side := side) (t := t) (u := outer φm φp side x t) (x := x) hu hx]
theorem chartDir_e_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {x : ℝ} (hx : x ∈ sideInterval P side t) :
    chartDir P (sideA P side) φm φp side E t ((0, 0, 0), 1) x
      = dirc P E side t (asl P side t) ((0, 0), 1) ((outer φm φp side x t, x), 0) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact i.toInputs.h.range_m _ hd
    | plus => exact i.toInputs.h.range_p _ hd
  have he : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hA : ContDiffOn ℝ 1 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hAm4).of_le (by norm_num)
    | plus => exact (i.hAp4).of_le (by norm_num)
  have h1 : chartDir P (sideA P side) φm φp side E t ((0, 0, 0), 1) x
      = derivWithin (fun e => sideA P side (outer φm φp side x t) x t e) (Icc 0 E) 0 := by
    simp only [chartDir, graph, Function.uncurry_apply_pair]
    exact direction_e_slice hlr hE hd hu he hA
  rw [h1, ← dirc_e_eq (i := i) (side := side) (t := t) (u := outer φm φp side x t) (x := x) hu hx]
theorem chartDirF_e_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {x : ℝ} (hx : x ∈ sideInterval P side t) :
    chartDir P (sideF P side) φm φp side E t ((0, 0, 0), 1) x
      = fdirc P E side t ((0, 0), 1) ((outer φm φp side x t, x), 0) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
    cases side with
    | minus => exact i.toInputs.h.range_m _ hd
    | plus => exact i.toInputs.h.range_p _ hd
  have he : (0 : ℝ) ∈ Icc 0 E := ⟨le_rfl, hE.le⟩
  have hF : ContDiffOn ℝ 1 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hfm3).of_le (by norm_num)
    | plus => exact (i.hfp3).of_le (by norm_num)
  have h1 : chartDir P (sideF P side) φm φp side E t ((0, 0, 0), 1) x
      = derivWithin (fun e => sideF P side (outer φm φp side x t) x t e) (Icc 0 E) 0 := by
    simp only [chartDir, graph, Function.uncurry_apply_pair]
    exact direction_e_slice hlr hE hd hu he hF
  rw [h1, ← fdirc_e_eq (i := i) (side := side) (t := t) (u := outer φm φp side x t) (x := x) hu hx]
theorem q2Scalars_tau_eq_directionT (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) :
    deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
        - deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t)
      = direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (0, 1) (P.x0 t, t) := by
  have h := (trace_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (F := outer φm φp side) (side := side) (t := t) i
    ((outer_contDiffOn_three i side).of_le (by norm_num))).deriv
  simp only [directionT] at h
  linarith
theorem sidePhicurve_zero_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) {x : ℝ} (hx : x ∈ interior (sideInterval P side t)) :
    sidePhicurve P φm φp side E t x = 0 := by
  have hX : x ∈ sideInterval P side t := interior_subset hx
  have hopen : (x, t) ∈ sideOpen P side := interior_sideInterval_subset_open hx
  have hslope : sideDx P side (regular1 P φm φp E side) t x
      = deriv (fun y => regular1 P φm φp E side y t) x :=
    sideDx_eq_deriv (P := P) (F := regular1 P φm φp E side) (side := side) (t := t) hx
  have hane : weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t) ≠ 0 := by
    cases side with
    | minus =>
      exact (i.toInputs.h.sign_m (x, t) ⟨hopen.1.le, hopen.2.le⟩).ne'
    | plus =>
      exact (i.toInputs.h.sign_p (x, t) ⟨hopen.1.le, hopen.2.le⟩).ne
  have hchart : HasDerivAt (fun y => regular1 P φm φp E side y t)
      ((source (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
              (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t)
          - weightW (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
              (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t)
            * regular1 P φm φp E side x t)
        / weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t)) x := by
    cases side with
    | minus =>
      have hsolves := DiplomPhysical.Pullback.RegularData.left_correction (P := P) (φm := φm)
        (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
        (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hum.of_le (by norm_num))
        i.toInputs.hAm i.toInputs.hfm i.toInputs.pAm i.toInputs.pfm
      obtain ⟨-, -, -, hmain⟩ := hsolves
      have hc := chart_minus_open i.toInputs.h.geometry.interface_inside (x, t) hopen
      have h := hmain x t hc
      simpa only [regular1, DiplomPhysical.Pullback.ProtoR23.regM, sideA, sideF, sideDomain,
        outer] using h
    | plus =>
      have hsolves := DiplomPhysical.Pullback.RegularData.right_correction (P := P) (φm := φm)
        (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
        (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hup.of_le (by norm_num))
        i.toInputs.hAp i.toInputs.hfp i.toInputs.pAp i.toInputs.pfp
      obtain ⟨-, -, -, hmain⟩ := hsolves
      have hc := chart_plus_open i.toInputs.h.geometry.interface_inside (x, t) hopen
      have h := hmain x t hc
      simpa only [regular1, DiplomPhysical.Pullback.ProtoR23.regP, sideA, sideF, sideDomain,
        outer] using h
  have hrel : weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t)
        * deriv (fun y => regular1 P φm φp E side y t) x
      + weightW (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t)
        * regular1 P φm φp E side x t
      - source (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t) = 0 := by
    rw [hchart.deriv]
    field_simp
    ring
  rw [sidePhicurve, sideWcurve_apply, sideScurve_apply, hslope]
  exact hrel
theorem chartDir_continuousOn {G : Coeff} {v : (ℝ × ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    (hG : ContDiffOn ℝ 1 (full G) (box P.stateLo P.stateHi E (sideDomain P side))) :
    ContinuousOn (fun x => direction (box P.stateLo P.stateHi E (sideDomain P side)) (full G) v
      (graph (Function.uncurry (outer φm φp side)) (x, t))) (sideInterval P side t) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hE : 0 < E := i.toInputs.hE
  have hud : UniqueDiffOn ℝ (box P.stateLo P.stateHi E (sideDomain P side)) :=
    ((uniqueDiffOn_Icc hlr).prod (uniqueDiff_sideDomain i side)).prod (uniqueDiffOn_Icc hE)
  have hdir : ContDiffOn ℝ 0 (direction (box P.stateLo P.stateHi E (sideDomain P side))
      (full G) v) (box P.stateLo P.stateHi E (sideDomain P side)) :=
    direction_smooth hud hG v
  have hcurve : ContinuousOn (fun x : ℝ => graph (Function.uncurry (outer φm φp side)) (x, t))
      (sideInterval P side t) := by
    have hs : ContinuousOn (fun x : ℝ => outer φm φp side x t) (sideInterval P side t) :=
      (slice_contDiffOn (P := P) (F := outer φm φp side) (side := side) (t := t) (n := 3)
        (outer_contDiffOn_three i side)).continuousOn
    have hpair : ContinuousOn (fun x : ℝ => (outer φm φp side x t, (x, t)))
        (sideInterval P side t) :=
      hs.prodMk (continuousOn_id.prodMk continuousOn_const)
    have h : ContinuousOn (fun x : ℝ => ((outer φm φp side x t, (x, t)), (0 : ℝ)))
        (sideInterval P side t) := hpair.prodMk continuousOn_const
    show ContinuousOn (fun x : ℝ => ((Function.uncurry (outer φm φp side) (x, t), (x, t)), 0))
      (sideInterval P side t)
    simpa only [Function.uncurry_apply_pair] using h
  have hmap : MapsTo (fun x : ℝ => graph (Function.uncurry (outer φm φp side)) (x, t))
      (sideInterval P side t) (box P.stateLo P.stateHi E (sideDomain P side)) := by
    intro x hx
    have hd : (x, t) ∈ sideDomain P side := by
      have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hx
      exact hmem
    have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
      cases side with
      | minus => exact i.toInputs.h.range_m _ hd
      | plus => exact i.toInputs.h.range_p _ hd
    exact ⟨⟨hu, hd⟩, ⟨le_rfl, hE.le⟩⟩
  exact hdir.continuousOn.comp hcurve hmap
theorem continuousOn_dir2 {F : ℝ → ℝ → ℝ} {v : ℝ × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) :
    ContinuousOn (fun x : ℝ => direction (sideDomain P side) (Function.uncurry F) v (x, t))
      (sideInterval P side t) := by
  have hdir : ContDiffOn ℝ 0 (direction (sideDomain P side) (Function.uncurry F) v)
      (sideDomain P side) := direction_smooth (uniqueDiff_sideDomain i side) hF v
  have hcurve : ContinuousOn (fun x : ℝ => (x, t)) (sideInterval P side t) :=
    continuousOn_id.prodMk continuousOn_const
  have hmap : MapsTo (fun x : ℝ => (x, t)) (sideInterval P side t) (sideDomain P side) := by
    intro x hx
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  exact hdir.continuousOn.comp hcurve hmap
theorem continuousOn_dir2_dir2 {F : ℝ → ℝ → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (sideDomain P side)) :
    ContinuousOn (fun x : ℝ => direction (sideDomain P side)
        (direction (sideDomain P side) (Function.uncurry F) (1, 0)) (1, 0) (x, t))
      (sideInterval P side t) := by
  have hud := uniqueDiff_sideDomain i side
  have h1 : ContDiffOn ℝ 1 (direction (sideDomain P side) (Function.uncurry F) (1, 0))
      (sideDomain P side) := direction_smooth hud hF (1, 0)
  have hdir : ContDiffOn ℝ 0 (direction (sideDomain P side)
      (direction (sideDomain P side) (Function.uncurry F) (1, 0)) (1, 0))
      (sideDomain P side) := direction_smooth hud h1 (1, 0)
  have hcurve : ContinuousOn (fun x : ℝ => (x, t)) (sideInterval P side t) :=
    continuousOn_id.prodMk continuousOn_const
  have hmap : MapsTo (fun x : ℝ => (x, t)) (sideInterval P side t) (sideDomain P side) := by
    intro x hx
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  exact hdir.continuousOn.comp hcurve hmap
theorem continuousOn_sideAcurve (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (sideAcurve P φm φp side t) (sideInterval P side t) := by
  have hE : 0 < E := i.toInputs.hE
  have hA : ContDiffOn ℝ 1 (asl P side t) (boxT P E side t) :=
    (asl_contDiffOn i side t).of_le (by norm_num)
  have hcurve : ContinuousOn (fun x : ℝ => ((outer φm φp side x t, x), (0 : ℝ)))
      (sideInterval P side t) := by
    have hs : ContinuousOn (fun x : ℝ => outer φm φp side x t) (sideInterval P side t) :=
      (slice_contDiffOn (P := P) (F := outer φm φp side) (side := side) (t := t) (n := 3)
        (outer_contDiffOn_three i side)).continuousOn
    exact (hs.prodMk continuousOn_id).prodMk continuousOn_const
  have hmap : MapsTo (fun x : ℝ => ((outer φm φp side x t, x), (0 : ℝ)))
      (sideInterval P side t) (boxT P E side t) := by
    intro x hx
    have hd : (x, t) ∈ sideDomain P side := by
      have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hx
      exact hmem
    have hu : outer φm φp side x t ∈ Icc P.stateLo P.stateHi := by
      cases side with
      | minus => exact i.toInputs.h.range_m _ hd
      | plus => exact i.toInputs.h.range_p _ hd
    exact ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hcomp := hA.continuousOn.comp hcurve hmap
  show ContinuousOn (fun x => asl P side t ((outer φm φp side x t, x), 0))
    (sideInterval P side t)
  simpa only [Function.comp_def] using hcomp
theorem continuousOn_sideWcurve (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (sideWcurve P φm φp side E t) (sideInterval P side t) := by
  have hA : ContDiffOn ℝ 1 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hAm4).of_le (by norm_num)
    | plus => exact (i.hAp4).of_le (by norm_num)
  have hF : ContDiffOn ℝ 1 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hfm3).of_le (by norm_num)
    | plus => exact (i.hfp3).of_le (by norm_num)
  have h1 := chartDir_continuousOn (G := sideA P side) (v := ((1, 0, 0), 0)) i side t hA
  have h2 := chartDir_continuousOn (G := sideF P side) (v := ((1, 0, 0), 0)) i side t hF
  have h3 := continuousOn_dir2 (F := outer φm φp side) (v := (1, 0)) i side t
    ((outer_contDiffOn_three i side).of_le (by norm_num))
  show ContinuousOn (fun x => direction (box P.stateLo P.stateHi E (sideDomain P side))
      (full (sideA P side)) ((1, 0, 0), 0)
        (graph (Function.uncurry (outer φm φp side)) (x, t))
      * direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) (x, t)
    + direction (box P.stateLo P.stateHi E (sideDomain P side)) (full (sideF P side)) ((1, 0, 0), 0)
        (graph (Function.uncurry (outer φm φp side)) (x, t))) (sideInterval P side t)
  exact (h1.mul h3).add h2
theorem continuousOn_sideScurve (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (sideScurve P φm φp side E t) (sideInterval P side t) := by
  have h2 : ContDiffOn ℝ 2 (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    (outer_contDiffOn_three i side).of_le (by norm_num)
  have h1 : ContDiffOn ℝ 1 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hAm4).of_le (by norm_num)
    | plus => exact (i.hAp4).of_le (by norm_num)
  have h1f : ContDiffOn ℝ 1 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact (i.hfm3).of_le (by norm_num)
    | plus => exact (i.hfp3).of_le (by norm_num)
  have hxx := continuousOn_dir2_dir2 (F := outer φm φp side) i side t h2
  have ht := continuousOn_dir2 (F := outer φm φp side) (v := (0, 1)) i side t
    (h2.of_le (by norm_num))
  have hx1 := continuousOn_dir2 (F := outer φm φp side) (v := (1, 0)) i side t
    (h2.of_le (by norm_num))
  have hEA := chartDir_continuousOn (G := sideA P side) (v := ((0, 0, 0), 1)) i side t h1
  have hEF := chartDir_continuousOn (G := sideF P side) (v := ((0, 0, 0), 1)) i side t h1f
  show ContinuousOn (fun x => direction (sideDomain P side)
        (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0) (x, t)
      - direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (0, 1) (x, t)
      - direction (box P.stateLo P.stateHi E (sideDomain P side)) (full (sideA P side)) ((0, 0, 0), 1)
          (graph (Function.uncurry (outer φm φp side)) (x, t))
        * direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) (x, t)
      - direction (box P.stateLo P.stateHi E (sideDomain P side)) (full (sideF P side)) ((0, 0, 0), 1)
          (graph (Function.uncurry (outer φm φp side)) (x, t))) (sideInterval P side t)
  exact ((hxx.sub ht).sub (hEA.mul hx1)).sub hEF
theorem continuousOn_sidePhicurve (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (sidePhicurve P φm φp side E t) (sideInterval P side t) := by
  have ha : ContinuousOn (fun x : ℝ => sideAcurve P φm φp side t x)
      (sideInterval P side t) := continuousOn_sideAcurve i side t
  have hs : ContinuousOn (sideDx P side (regular1 P φm φp E side) t) (sideInterval P side t) :=
    sideDx_continuousOn (P := P) (side := side) (t := t) (F := regular1 P φm φp E side) (n := 1)
      i.toInputs.h.geometry.interface_inside (regular1_contDiffOn_one_closed i) (le_refl 1)
  have hw := continuousOn_sideWcurve i side t
  have hu : ContinuousOn (fun x : ℝ => regular1 P φm φp E side x t) (sideInterval P side t) :=
    (slice_contDiffOn (P := P) (F := regular1 P φm φp E side) (side := side) (t := t) (n := 1)
      (regular1_contDiffOn_one_closed i)).continuousOn
  have hsc := continuousOn_sideScurve i side t
  show ContinuousOn (fun x => weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t)
      * sideDx P side (regular1 P φm φp E side) t x
    + sideWcurve P φm φp side E t x * regular1 P φm φp E side x t
    - sideScurve P φm φp side E t x) (sideInterval P side t)
  exact ((ha.mul hs).add (hw.mul hu)).sub hsc
theorem sidePhicurve_iface_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : sidePhicurve P φm φp side E t (P.x0 t) = 0 := by
  have hgeo := i.toInputs.h.geometry.interface_inside t
  have hX : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval hgeo
  have hcont := (continuousOn_sidePhicurve i side t).continuousWithinAt hX
  cases side with
  | minus =>
    have hsub : Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t) ⊆ sideInterval P .minus t := by
      intro y hy
      rw [sideInterval]
      exact ⟨by linarith [hgeo.1, hy.1], hy.2.le⟩
    have hcl : P.x0 t ∈ closure (Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t)) := by
      rw [closure_Ioo (by linarith [hgeo.1])]
      exact ⟨by linarith [hgeo.1], le_rfl⟩
    haveI : NeBot (𝓝[Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t)] (P.x0 t)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have h1 : Tendsto (sidePhicurve P φm φp .minus E t)
        (𝓝[Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t)] (P.x0 t))
        (𝓝 (sidePhicurve P φm φp .minus E t (P.x0 t))) := hcont.mono hsub
    have h2 : Tendsto (sidePhicurve P φm φp .minus E t)
        (𝓝[Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t)] (P.x0 t)) (𝓝 0) := by
      have hev : (sidePhicurve P φm φp .minus E t)
          =ᶠ[𝓝[Ioo (P.x0 t - (P.x0 t + 1) / 2) (P.x0 t)] (P.x0 t)] (fun _ => 0) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine sidePhicurve_zero_interior i .minus t ?_
        rw [sideInterval, interior_Icc]
        exact ⟨by linarith [hgeo.1, hy.1], hy.2⟩
      exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  | plus =>
    have hsub : Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2) ⊆ sideInterval P .plus t := by
      intro y hy
      rw [sideInterval]
      exact ⟨hy.1.le, by linarith [hgeo.2, hy.2]⟩
    have hcl : P.x0 t ∈ closure (Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2)) := by
      rw [closure_Ioo (by linarith [hgeo.2])]
      exact ⟨le_rfl, by linarith [hgeo.2]⟩
    haveI : NeBot (𝓝[Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2)] (P.x0 t)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have h1 : Tendsto (sidePhicurve P φm φp .plus E t)
        (𝓝[Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2)] (P.x0 t))
        (𝓝 (sidePhicurve P φm φp .plus E t (P.x0 t))) := hcont.mono hsub
    have h2 : Tendsto (sidePhicurve P φm φp .plus E t)
        (𝓝[Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2)] (P.x0 t)) (𝓝 0) := by
      have hev : (sidePhicurve P φm φp .plus E t)
          =ᶠ[𝓝[Ioo (P.x0 t) (P.x0 t + (1 - P.x0 t) / 2)] (P.x0 t)] (fun _ => 0) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine sidePhicurve_zero_interior i .plus t ?_
        rw [sideInterval, interior_Icc]
        exact ⟨hy.1, by linarith [hgeo.2, hy.2]⟩
      exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
theorem q2Scalars_id34_zero (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).id34 = 0 := by
  have hgeo := i.toInputs.h.geometry.interface_inside t
  have hX : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval hgeo
  have hzero := sidePhicurve_iface_zero i side t
  have hxx := sideDx2_eq_dir2 (P := P) (F := outer φm φp side) (side := side) (t := t) i
    ((outer_contDiffOn_three i side).of_le (by norm_num)) hX
  have hx1 := sideDx_eq_dir2 (P := P) (F := outer φm φp side) (side := side) (t := t) i
    ((outer_contDiffOn_three i side).of_le (by norm_num)) hX
  have htau := q2Scalars_tau_eq_directionT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i side t
  have hEq : (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).id34
      = sidePhicurve P φm φp side E t (P.x0 t) := by
    rw [show sidePhicurve P φm φp side E t (P.x0 t)
        = (weightA (sideA P side) (Function.uncurry (outer φm φp side)) (P.x0 t, t)
            * sideDx P side (regular1 P φm φp E side) t (P.x0 t)
          + sideWcurve P φm φp side E t (P.x0 t) * regular1 P φm φp E side (P.x0 t) t
          - sideScurve P φm φp side E t (P.x0 t)) from rfl]
    unfold sideWcurve sideScurve weightA
    rw [chartDir_u_eq i side t hX, chartDirF_u_eq i side t hX, chartDir_e_eq i side t hX,
      chartDirF_e_eq i side t hX, hx1, hxx]
    simp only [Q2Scalars.id34, q2Scalars, dirc, fdirc, ifaceBox, asl, fsl, full, graph,
      Function.uncurry_apply_pair]
    rw [← htau]
    ring
  rw [hEq, hzero]
theorem q2Source_eq_S {side : Side} {D : Pieces} {q q' r : ℝ} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hQ0t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t)
    (hQ1t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t)
    (hQ0p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p)
    (hQ1p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p)
    (hp0c : Continuous p₀)
    (hQ0law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hrr : r ≤ min (q / 2) (q' / 2))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    q2Source P φm φp p₀ E D side ξ t p
      = (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).S := by
  have hpeano := scaledOp_peano (P := P) (side := side) (D := D) (q := q) (q' := q') (r := r)
    (ξ := ξ) (t := t) (p := p) i hO hQ0 hQ1 hQ0c hQ1c hS2 hQ0t hQ1t hQ0p hQ1p hp0c hQ0law hQ1law
    hOeq hq hq' hg ht hrr hξ hp
  have hcoeff : coeff 2 (fun s : ℝ => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p)
      = (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).C2 := coeff_eq_of_peano hpeano
  have hsrc : q2Source P φm φp p₀ E D side ξ t p
      = -(q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).C2 := by
    simp only [q2Source, hcoeff]
  have hid := Q2Scalars.C2_eq_neg_S (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p)
    (q2Scalars_id33_zero i D side ξ t p) (q2Scalars_id34_zero i D side ξ t p)
  rw [hsrc, hid]
  ring
end Rev128SecondOrderBarrier
