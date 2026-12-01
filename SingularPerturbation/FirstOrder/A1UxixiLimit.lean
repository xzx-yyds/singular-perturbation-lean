import SingularPerturbation.FirstOrder.A1UxiLimit
import SingularPerturbation.FirstOrder.R7C1
import SingularPerturbation.FirstOrder.R7Phys

open Set Filter MeasureTheory
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1Slope
open DiplomPhysical.Pullback.A1UxiDiff2
open DiplomPhysical.Pullback.A1UxiLimit
open ParameterDerivativeContract
open DiplomPhysical.Pullback.A1UxiZero
open DiplomEngine.FirstOrderGeneral.Phase
namespace DiplomPhysical.Pullback.A1UxixiLimit
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regSolM_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => regSolM P φm E p.1 p.2) strip := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine (variation_c1 (α := alphaL P E φm) (β := betaL P E φm) 0 hab.1 hab.2).congr ?_
  intro p _
  exact regSolM_eq_variation P φm E p.1 p.2
theorem strip_section_continuousOn {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F strip) (t : ℝ) :
    ContinuousOn (fun z : ℝ => F (z, t)) (Icc (0 : ℝ) 1) :=
  hF.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hz => ⟨hz, trivial⟩)
theorem regSolM_section_hasDerivAt (i : Inputs P φm φp p₀ E) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun z => regSolM P φm E z t)
      (alphaL P E φm s t * regSolM P φm E s t + betaL P E φm s t) s := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hvar := variation_hasDerivWithinAt (α := fun z => alphaL P E φm z t)
    (β := fun z => betaL P E φm z t) (d := 0) (x := s)
    (strip_section_continuousOn hab.1 t) (strip_section_continuousOn hab.2 t) hsI
  have hreg : (fun z => regSolM P φm E z t)
      =ᶠ[𝓝 s] (variation (fun z => alphaL P E φm z t) (fun z => betaL P E φm z t) 0) := by
    filter_upwards with z
    exact regSolM_eq_variation P φm E z t
  have hval : alphaL P E φm s t * regSolM P φm E s t + betaL P E φm s t
      = alphaL P E φm s t * variation (fun z => alphaL P E φm z t)
          (fun z => betaL P E φm z t) 0 s + betaL P E φm s t := by
    rw [regSolM_eq_variation]
  rw [hval]
  exact (hvar.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq hreg
theorem regSolM_jet_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      alphaL P E φm p.1 p.2 * regSolM P φm E p.1 p.2 + betaL P E φm p.1 p.2) strip := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact (hab.1.mul (regSolM_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i)).add hab.2
theorem regSolM_second_bound (i : Inputs P φm φp p₀ E) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ spatialInterval,
      |direction strip (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2 * regSolM P φm E p.1 p.2
        + betaL P E φm p.1 p.2) ((1 : ℝ), (0 : ℝ)) (s, t)| ≤ C := by
  have hvp := regSolM_jet_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => direction strip
      (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2 * regSolM P φm E p.1 p.2 + betaL P E φm p.1 p.2)
      ((1 : ℝ), (0 : ℝ)) p) strip :=
    (direction_smooth (n := 0) hu hvp ((1 : ℝ), (0 : ℝ))).continuousOn
  have hcomp : IsCompact (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hmono : ContinuousOn (fun p : ℝ × ℝ => direction strip
      (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2 * regSolM P φm E p.1 p.2 + betaL P E φm p.1 p.2)
      ((1 : ℝ), (0 : ℝ)) p) (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    hcont.mono (fun p hp => ⟨hp.1, trivial⟩)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hmono
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have := hC (s, t) ⟨hs, rfl⟩
  simpa only [Real.norm_eq_abs] using this.trans (le_max_left C 0)
theorem Am_slice_continuousOn (i : Inputs P φm φp p₀ E) (t : ℝ) :
    ContinuousOn (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := by
  have h3 := i.sAm
  have hpath : ContDiffOn ℝ 3 (fun y : ℝ => (y, (P.x0 t, t))) (Icc P.stateLo P.stateHi) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmap : MapsTo (fun y : ℝ => (y, (P.x0 t, t))) (Icc P.stateLo P.stateHi)
      (Icc P.stateLo P.stateHi ×ˢ leftClosed P.x0) :=
    fun _ hy => ⟨hy, ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩⟩
  simpa only [Function.comp_def] using (h3.comp hpath hmap).continuousOn
theorem Am_primitive_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {φ u : ℝ}
    (hφ : φ ∈ Icc P.stateLo P.stateHi) (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun v => ∫ y in φ..v, P.Am y (P.x0 t) t 0)
      (P.Am u (P.x0 t) t 0) u := by
  have hcont := Am_slice_continuousOn (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hφint : IntervalIntegrable (fun y => P.Am y (P.x0 t) t 0) volume P.stateLo φ :=
    (hcont.mono (Icc_subset_Icc le_rfl hφ.2)).intervalIntegrable_of_Icc hφ.1
  have hFTC : HasDerivWithinAt (fun v => ∫ y in P.stateLo..v, P.Am y (P.x0 t) t 0)
      (P.Am u (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u :=
    let _ : Fact (u ∈ Icc P.stateLo P.stateHi) := ⟨⟨hu.1.le, hu.2.le⟩⟩
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
      (hcont.continuousWithinAt ⟨hu.1.le, hu.2.le⟩)
  have hbase : HasDerivAt
      (fun v => (∫ y in P.stateLo..v, P.Am y (P.x0 t) t 0)
        - (∫ y in P.stateLo..φ, P.Am y (P.x0 t) t 0)) (P.Am u (P.x0 t) t 0) u :=
    (hFTC.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).sub_const _
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  have hvint : IntervalIntegrable (fun y => P.Am y (P.x0 t) t 0) volume P.stateLo v :=
    (hcont.mono (Icc_subset_Icc le_rfl hv.2.le)).intervalIntegrable_of_Icc hv.1.le
  exact (intervalIntegral.integral_interval_sub_left hvint hφint).symm
theorem Qm_second_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    HasDerivAt (fun z => deriv (fun w => Qm w t) z)
      (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 * deriv (fun w => Qm w t) ξ) ξ := by
  have hLP : LeftProfile (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t)
      (fun x => Qm x t) := q.L t
  have hmem := A1Loc.k1V0_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hφmem : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
    have := i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    exact this
  have hF : HasDerivAt (fun v => FF (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t) v)
      (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0) (φm (P.x0 t) t + Qm ξ t) :=
    Am_primitive_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
      hφmem ⟨hmem.1, hmem.2⟩
  have hφd : HasDerivAt (fun v : ℝ => φm (P.x0 t) t + Qm v t)
      (FF (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t)
        (φm (P.x0 t) t + Qm ξ t)) ξ :=
    (hLP.first_integral ξ hξ.le).const_add _
  have h2 : HasDerivAt (fun v => FF (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t)
        (φm (P.x0 t) t + Qm v t))
      (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
        * FF (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t) (φm (P.x0 t) t + Qm ξ t)) ξ := by
    have hc := hF.comp ξ hφd
    simpa only [Function.comp_def] using hc
  have hEq : (fun z => deriv (fun w => Qm w t) z)
      =ᶠ[𝓝 ξ] (fun y => FF (fun u => P.Am u (P.x0 t) t 0) (φm (P.x0 t) t)
        (φm (P.x0 t) t + Qm y t)) := by
    filter_upwards [Iio_mem_nhds hξ] with y hy
    exact (hLP.first_integral y hy.le).deriv
  rw [(hLP.first_integral ξ hξ.le).deriv]
  exact h2.congr_of_eventuallyEq hEq
noncomputable def chartRatioL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => -FL P φm s t / AL P φm s t
noncomputable def regJetL (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => alphaL P E φm s t * regSolM P φm E s t + betaL P E φm s t
noncomputable def regRatioL (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => regJetL P φm E s t / (P.x0 t + 1)
theorem chartMapL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      ((φm (coordinate (-1) P.x0 p.1 p.2) p.2, coordinate (-1) P.x0 p.1 p.2, p.2),
        (0 : ℝ))) strip := by
  have hφ1 : ContDiffOn ℝ 1 (Function.uncurry φm) (leftClosed P.x0) :=
    (JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le (by norm_num)
  have hcoord : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinate (-1) P.x0 p.1 p.2) strip := by
    have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le (by norm_num)
    unfold coordinate
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.x0 p.2) strip :=
      (hx1.comp contDiff_snd).contDiffOn
    exact contDiffOn_const.add (contDiffOn_fst.mul (h1.sub contDiffOn_const))
  have hmap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2)) strip :=
    hcoord.prodMk contDiffOn_snd
  have hmem : MapsTo (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2)) strip
      (leftClosed P.x0) :=
    fun p hp => coordinate_left_closed P.x0 p.1 p.2 (i.h.geometry.interface_inside p.2).1 hp.1
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φm (coordinate (-1) P.x0 p.1 p.2) p.2) strip :=
    hφ1.comp hmap hmem
  exact (h1.prodMk (hcoord.prodMk contDiffOn_snd)).prodMk contDiffOn_const
theorem FL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => FL P φm p.1 p.2) strip :=
  (i.hfm.of_le (by norm_num)).comp (chartMapL_contDiffOn_one i) (chartMapL_mem i)
theorem AL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => AL P φm p.1 p.2) strip :=
  (i.hAm.of_le (by norm_num)).comp (chartMapL_contDiffOn_one i) (chartMapL_mem i)
theorem chartRatioL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => chartRatioL P φm p.1 p.2) strip :=
  (FL_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).neg.div
    (AL_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
    (fun p hp => AL_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i p.1 hp.1 p.2)
theorem regJetL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => regJetL P φm E p.1 p.2) strip := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact (hab.1.mul (regSolM_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i)).add hab.2
theorem regRatioL_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => regRatioL P φm E p.1 p.2) strip :=
  (regJetL_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).div
    ((i.hx.of_le (by norm_num)).comp contDiff_snd |>.add contDiff_const |>.contDiffOn)
    (fun p _ => by
      have h := (i.h.geometry.interface_inside p.2).1
      intro h0
      linarith)
theorem strip_section_hasDerivAt {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F strip) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun z => F (z, t)) (direction strip F ((1 : ℝ), (0 : ℝ)) (s, t)) s := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hm : (s, t) ∈ strip := ⟨⟨hs.1.le, hs.2.le⟩, trivial⟩
  have H : HasFDerivWithinAt F (fderivWithin ℝ F strip (s, t)) strip (s, t) :=
    (hF.differentiableOn one_ne_zero _ hm).hasFDerivWithinAt
  have hpath : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hmem : ∀ᶠ z in 𝓝 s, (z, t) ∈ strip := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
    exact ⟨⟨hz.1.le, hz.2.le⟩, trivial⟩
  have c := H.comp_hasDerivAt s hpath hmem
  simpa only [direction, Function.comp_def] using c
theorem strip_dir_bound {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F strip) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ spatialInterval,
      |direction strip F ((1 : ℝ), (0 : ℝ)) (s, t)| ≤ C := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => direction strip F ((1 : ℝ), (0 : ℝ)) p) strip :=
    (direction_smooth (n := 0) hu hF ((1 : ℝ), (0 : ℝ))).continuousOn
  have hcomp : IsCompact (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hmono : ContinuousOn (fun p : ℝ × ℝ => direction strip F ((1 : ℝ), (0 : ℝ)) p)
      (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    hcont.mono (fun p hp => ⟨hp.1, trivial⟩)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hmono
  exact ⟨max C 0, le_max_right _ _, fun s hs => by
    simpa only [Real.norm_eq_abs] using (hC (s, t) ⟨hs, rfl⟩).trans (le_max_left C 0)⟩
theorem physRatio_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun y : ℝ => -P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)
      (direction strip (fun p : ℝ × ℝ => chartRatioL P φm p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((x - (-1)) / (P.x0 t - (-1))), t) * (1 / (P.x0 t - (-1)))) x := by
  have hden : (0:ℝ) < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hχ : HasDerivAt (fun y : ℝ => (y - (-1)) / (P.x0 t - (-1)))
      (1 / (P.x0 t - (-1))) x :=
    ((hasDerivAt_id x).sub_const (-1)).div_const _
  have hs : ((x - (-1)) / (P.x0 t - (-1))) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith [hx.1]) hden
    · rw [div_lt_one hden]; linarith [hx.2]
  have hsec := strip_section_hasDerivAt (chartRatioL_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) hs t
  refine (hsec.comp x hχ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hh := chartL_phiRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
  show -P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0
      = -FL P φm ((y - (-1)) / (P.x0 t - (-1))) t / AL P φm ((y - (-1)) / (P.x0 t - (-1))) t
  rw [neg_div, neg_div, ← hh]
theorem physRegRatio_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun y : ℝ => (RegularData.source P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (y, t)
        - RegularData.weightW P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t) * regM P φm E y t)
        / RegularData.weightA P.Am (Function.uncurry φm) (y, t))
      (direction strip (fun p : ℝ × ℝ => regRatioL P φm E p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((x - (-1)) / (P.x0 t - (-1))), t) * (1 / (P.x0 t - (-1)))) x := by
  have hden : (0:ℝ) < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hχ : HasDerivAt (fun y : ℝ => (y - (-1)) / (P.x0 t - (-1)))
      (1 / (P.x0 t - (-1))) x :=
    ((hasDerivAt_id x).sub_const (-1)).div_const _
  have hs : ((x - (-1)) / (P.x0 t - (-1))) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith [hx.1]) hden
    · rw [div_lt_one hden]; linarith [hx.2]
  have hsec := strip_section_hasDerivAt (regRatioL_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) hs t
  refine (hsec.comp x hχ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hh := reg_quot_chart (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
  show (RegularData.source P.Am P.fm
        (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (y, t)
      - RegularData.weightW P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (y, t) * regM P φm E y t)
      / RegularData.weightA P.Am (Function.uncurry φm) (y, t)
    = regRatioL P φm E ((y - (-1)) / (P.x0 t - (-1))) t
  rw [regRatioL, regJetL, hh]
@[reducible] noncomputable def pathA (P : EquationData) (φm : ℝ → ℝ → ℝ) (t : ℝ) (s : ℝ) : ℝ → ℝ :=
  fun ξ' => -P.fm (φm (P.x0 t + s * ξ') t) (P.x0 t + s * ξ') t 0
    / P.Am (φm (P.x0 t + s * ξ') t) (P.x0 t + s * ξ') t 0
@[reducible] noncomputable def pathB (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) (s : ℝ) : ℝ → ℝ :=
  fun ξ' => s * ((RegularData.source P.Am P.fm
        (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (P.x0 t + s * ξ', t)
      - RegularData.weightW P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (P.x0 t + s * ξ', t) * regM P φm E (P.x0 t + s * ξ') t)
      / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ', t))
@[reducible] noncomputable def pathL (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) : ℝ → ℝ :=
  fun ξ' => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ' t
theorem path_hasDerivAt (P : EquationData) (t s ξ : ℝ) :
    HasDerivAt (fun ξ' : ℝ => P.x0 t + s * ξ') s ξ := by
  simpa using ((hasDerivAt_id ξ).const_mul s).const_add (P.x0 t)
theorem eventually_strict_side (P : EquationData) (t : ℝ) {ξ s : ℝ}
    (hξ : ξ < 0) (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    ∀ᶠ ξ' in 𝓝 ξ, ξ' < 0 ∧ P.x0 t + s * ξ' ∈ Ioo (-1 : ℝ) (P.x0 t) := by
  have hcont : Continuous (fun ξ' : ℝ => P.x0 t + s * ξ') := by fun_prop
  filter_upwards [Iio_mem_nhds hξ,
    hcont.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)] with ξ' hξ' hx'
  exact ⟨hξ', hx'⟩
theorem Uxixi_diff_quot_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    (Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      - Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s
    = deriv (fun ξ' => pathA P φm t s ξ' + pathB P φm E t s ξ'
        + pathL P φm φp Qm Qp E t ξ') ξ := by
  have haff := path_hasDerivAt P t s ξ

  have hA : DifferentiableAt ℝ (pathA P φm t s) ξ := by
    have h := (physRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff
    exact h.differentiableAt
  have hB : DifferentiableAt ℝ (pathB P φm E t s) ξ := by
    have h := ((physRegRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff).const_mul s
    exact h.differentiableAt
  have hL : DifferentiableAt ℝ (pathL P φm φp Qm Qp E t) ξ :=
    (((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ξ hξ.le).2.hasDerivAt
      (Iic_mem_nhds hξ)).differentiableAt

  have hdef : Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun ξ' => Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s) ξ := rfl
  have heq : (fun ξ' => Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s)
      =ᶠ[𝓝 ξ] (fun ξ' => deriv (fun z => Qm z t) ξ'
        + s * (pathA P φm t s ξ' + pathB P φm E t s ξ' + pathL P φm φp Qm Qp E t ξ')) := by
    filter_upwards [eventually_strict_side P t hξ hx] with ξ' hξx
    obtain ⟨hξ', hx'⟩ := hξx
    have h1 := Uxi_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hs hξ' hx'
    have h2 := DiplomPhysical.Pullback.A1UxiZero.Uxi_zero (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) t ξ'
    show Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s
      = deriv (fun z => Qm z t) ξ'
        + s * (pathA P φm t s ξ' + pathB P φm E t s ξ' + pathL P φm φp Qm Qp E t ξ')
    rw [h2] at h1
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hsne] at h1
    simp only [pathA, pathB, pathL, neg_div]
    ring_nf at h1 ⊢
    linarith [h1]
  have hQdiff : DifferentiableAt ℝ (fun z => deriv (fun w => Qm w t) z) ξ :=
    (Qm_second_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hξ).differentiableAt
  have hGs : DifferentiableAt ℝ (fun ξ' => pathA P φm t s ξ' + pathB P φm E t s ξ'
      + pathL P φm φp Qm Qp E t ξ') ξ := (hA.add hB).add hL
  have hsplit : (fun ξ' => deriv (fun z => Qm z t) ξ'
      + s * (pathA P φm t s ξ' + pathB P φm E t s ξ' + pathL P φm φp Qm Qp E t ξ'))
      = ((fun ξ' => deriv (fun z => Qm z t) ξ')
        + fun ξ' => s * (pathA P φm t s ξ' + pathB P φm E t s ξ'
            + pathL P φm φp Qm Qp E t ξ')) := rfl
  rw [hdef, heq.deriv_eq, hsplit, deriv_add hQdiff (hGs.const_mul s),
    deriv_const_mul s hGs, DiplomPhysical.Pullback.A1UxiZero.Uxixi_zero]
  have hsne : s ≠ 0 := hs.ne'
  field_simp [hsne]
  ring
theorem pathA_deriv_eq (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    deriv (pathA P φm t s) ξ
      = direction strip (fun p : ℝ × ℝ => chartRatioL P φm p.1 p.2) ((1 : ℝ), (0 : ℝ))
          ((((P.x0 t + s * ξ) - (-1)) / (P.x0 t - (-1))), t)
        * (1 / (P.x0 t - (-1))) * s := by
  change deriv (((fun y : ℝ => -P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)
    ∘ fun ξ' => P.x0 t + s * ξ')) ξ = _
  exact ((physRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hx).comp
    ξ (path_hasDerivAt P t s ξ)).deriv
theorem pathB_deriv_eq (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    deriv (pathB P φm E t s) ξ
      = s * (direction strip (fun p : ℝ × ℝ => regRatioL P φm E p.1 p.2) ((1 : ℝ), (0 : ℝ))
          ((((P.x0 t + s * ξ) - (-1)) / (P.x0 t - (-1))), t)
        * (1 / (P.x0 t - (-1))) * s) := by
  change deriv (fun y : ℝ => s * (((fun z : ℝ => (RegularData.source P.Am P.fm
        (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (z, t)
      - RegularData.weightW P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (z, t) * regM P φm E z t)
      / RegularData.weightA P.Am (Function.uncurry φm) (z, t)))
      ((fun ξ' => P.x0 t + s * ξ') y))) ξ = _
  exact (((physRegRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hx).comp ξ (path_hasDerivAt P t s ξ)).const_mul s).deriv
theorem pathA_deriv_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv (pathA P φm t s) ξ| ≤ s * K := by
  obtain ⟨C, hC0, hC⟩ := strip_dir_bound (chartRatioL_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) t
  refine ⟨C * |1 / (P.x0 t - (-1))|, by positivity, ?_⟩
  filter_upwards [eventually_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have hd := pathA_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hx
  have hmem : ((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))) ∈ spatialInterval :=
    (chartL_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hb := hC _ hmem
  have hqpos : (0:ℝ) < 1 / (P.x0 t - (-1)) := by
    have hx1 := (i.h.geometry.interface_inside t).1
    have h : (0:ℝ) < P.x0 t - (-1) := by linarith
    positivity
  rw [hd, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hqpos]
  have hstep : |direction strip (fun p : ℝ × ℝ => chartRatioL P φm p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))), t)| * (1 / (P.x0 t - (-1))) * s
      ≤ C * (1 / (P.x0 t - (-1))) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hqpos.le) hs0.le
  have heq : C * (1 / (P.x0 t - (-1))) * s = s * (C * |1 / (P.x0 t - (-1))|) := by
    rw [abs_of_pos hqpos]; ring
  linarith [hstep, heq]
theorem pathB_deriv_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv (pathB P φm E t s) ξ| ≤ s ^ 2 * K := by
  obtain ⟨C, hC0, hC⟩ := strip_dir_bound (regRatioL_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) t
  refine ⟨C * |1 / (P.x0 t - (-1))|, by positivity, ?_⟩
  filter_upwards [eventually_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have hd := pathB_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hx
  have hmem : ((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))) ∈ spatialInterval :=
    (chartL_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hb := hC _ hmem
  have hqpos : (0:ℝ) < 1 / (P.x0 t - (-1)) := by
    have hx1 := (i.h.geometry.interface_inside t).1
    have h : (0:ℝ) < P.x0 t - (-1) := by linarith
    positivity
  have habs : |deriv (pathB P φm E t s) ξ|
      = s * (|direction strip (fun p : ℝ × ℝ => regRatioL P φm E p.1 p.2) ((1 : ℝ), (0 : ℝ))
          (((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))), t)| * (1 / (P.x0 t - (-1))) * s) := by
    rw [hd]
    simp only [abs_mul, abs_of_pos hs0, abs_of_pos hqpos]
  rw [habs]
  calc s * (|direction strip (fun p : ℝ × ℝ => regRatioL P φm E p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))), t)| * (1 / (P.x0 t - (-1))) * s)
      ≤ s * (C * (1 / (P.x0 t - (-1))) * s) := by
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hb hqpos.le) hs0.le
    _ = s ^ 2 * (C * |1 / (P.x0 t - (-1))|) := by
        rw [abs_of_pos hqpos]; ring
theorem path_remainder_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => deriv (pathA P φm t s) ξ + deriv (pathB P φm E t s) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨Ka, hKa0, hKa⟩ := pathA_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hξ
  obtain ⟨Kb, hKb0, hKb⟩ := pathB_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hξ
  set K : ℝ := Ka + Kb with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsK : Tendsto (fun s : ℝ => s * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const K
  have hneg : Tendsto (fun s : ℝ => -(s * K)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsK.neg
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 ∧ 0 < s := by
    have h1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (inter_mem_nhdsWithin (Ioi (0:ℝ)) (Iio_mem_nhds one_pos))
        (fun s hs => hs.2)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
    exact ⟨hs.le, hs0⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hsK ?_ ?_
  · filter_upwards [hKa, hKb, hsmall] with s ha hb hs
    obtain ⟨hs1, hs0⟩ := hs
    have hsq : s ^ 2 ≤ s := by nlinarith
    have hb' : |deriv (pathB P φm E t s) ξ| ≤ s * Kb :=
      hb.trans (mul_le_mul_of_nonneg_right hsq hKb0)
    have hsum : |deriv (pathA P φm t s) ξ + deriv (pathB P φm E t s) ξ|
        ≤ s * Ka + s * Kb := (abs_add_le _ _).trans (add_le_add ha hb')
    have hK : s * Ka + s * Kb = s * K := by rw [hKdef]; ring
    exact neg_le_of_abs_le (by rw [← hK]; exact hsum)
  · filter_upwards [hKa, hKb, hsmall] with s ha hb hs
    obtain ⟨hs1, hs0⟩ := hs
    have hsq : s ^ 2 ≤ s := by nlinarith
    have hb' : |deriv (pathB P φm E t s) ξ| ≤ s * Kb :=
      hb.trans (mul_le_mul_of_nonneg_right hsq hKb0)
    have hle : deriv (pathA P φm t s) ξ + deriv (pathB P φm E t s) ξ
        ≤ s * Ka + s * Kb := by
      have h1 : deriv (pathA P φm t s) ξ ≤ |deriv (pathA P φm t s) ξ| := le_abs_self _
      have h2 : deriv (pathB P φm E t s) ξ ≤ |deriv (pathB P φm E t s) ξ| := le_abs_self _
      linarith
    have hK : s * Ka + s * Kb = s * K := by rw [hKdef]; ring
    have hAbs : |deriv (pathA P φm t s) ξ + deriv (pathB P φm E t s) ξ| ≤ s * K := by
      rw [← hK]
      exact (abs_add_le _ _).trans (add_le_add ha hb')
    exact le_of_abs_le hAbs
theorem Uxixi_diff_quot_tendsto (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => (Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL P φm φp Qm Qp E t) ξ)) := by
  have hrem := path_remainder_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ
  have hsum : Tendsto (fun s : ℝ => deriv (pathA P φm t s) ξ
        + deriv (pathB P φm E t s) ξ + deriv (pathL P φm φp Qm Qp E t) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL P φm φp Qm Qp E t) ξ)) := by
    simpa using hrem.add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => deriv (pathL P φm φp Qm Qp E t) ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL P φm φp Qm Qp E t) ξ)))
  refine hsum.congr' ?_
  filter_upwards [eventually_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have haff := path_hasDerivAt P t s ξ
  have hA : DifferentiableAt ℝ (pathA P φm t s) ξ := by
    have h := (physRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff
    exact h.differentiableAt
  have hB : DifferentiableAt ℝ (pathB P φm E t s) ξ := by
    have h := ((physRegRatio_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff).const_mul s
    exact h.differentiableAt
  have hL : DifferentiableAt ℝ (pathL P φm φp Qm Qp E t) ξ :=
    (((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ξ hξ.le).2.hasDerivAt
      (Iic_mem_nhds hξ)).differentiableAt
  have hsplit : (fun ξ' => pathA P φm t s ξ' + pathB P φm E t s ξ'
        + pathL P φm φp Qm Qp E t ξ')
      = (pathA P φm t s + pathB P φm E t s + pathL P φm φp Qm Qp E t) := rfl
  rw [Uxixi_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q t hs0 hξ hx, hsplit, deriv_add (hA.add hB) hL, deriv_add hA hB]
theorem Uxixi_hasDerivWithinAt_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ∀ δ' : ℝ, δ' ≤ δ →
      HasDerivWithinAt
        (Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t)
        (deriv (fun z => deriv (fun z' => QlayM P φm φp Qm Qp E 1 z' t) z) ξ)
        (Icc (0 : ℝ) δ') 0 := by
  have hlim := Uxixi_diff_quot_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hj := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t
  have hYV : deriv (pathL P φm φp Qm Qp E t) ξ
      = deriv (fun z => deriv (fun z' => QlayM P φm φp Qm Qp E 1 z' t) z) ξ := by
    have hnear : (fun z : ℝ => deriv (fun z' => QlayM P φm φp Qm Qp E 1 z' t) z)
        =ᶠ[𝓝 ξ] pathL P φm φp Qm Qp E t := by
      filter_upwards [Iio_mem_nhds hξ] with z (hz : z < 0)
      exact ((hj z (Set.mem_Iic.mpr hz.le)).1.hasDerivAt (Iic_mem_nhds hz)).deriv
    exact hnear.deriv_eq.symm
  refine ⟨min E 1, lt_min i.hE one_pos, min_le_left _ _, ?_⟩
  intro δ' hδ'
  refine hasDerivWithinAt_Icc_zero_of_tendsto ?_
  rw [← hYV]
  exact hlim
end DiplomPhysical.Pullback.A1UxixiLimit
