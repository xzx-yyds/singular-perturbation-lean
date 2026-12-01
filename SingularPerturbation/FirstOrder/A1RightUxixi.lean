import SingularPerturbation.FirstOrder.A1RightUxi
import SingularPerturbation.FirstOrder.R52RightReg
import SingularPerturbation.FirstOrder.R57Q0MovingPrep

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
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR52
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1RightSlope
open DiplomPhysical.Pullback.A1RightUxi
open DiplomPhysical.Pullback.A1UxiLimit
open DiplomPhysical.Pullback.A1UxixiLimit
open ParameterDerivativeContract
open DiplomEngine.FirstOrderGeneral.Phase
namespace DiplomPhysical.Pullback.A1RightUxixi
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Ap_slice_continuousOn (i : Inputs P φm φp p₀ E) (t : ℝ) :
    ContinuousOn (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := by
  have h3 := i.sAp
  have hpath : ContDiffOn ℝ 3 (fun y : ℝ => (y, (P.x0 t, t))) (Icc P.stateLo P.stateHi) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmap : MapsTo (fun y : ℝ => (y, (P.x0 t, t))) (Icc P.stateLo P.stateHi)
      (Icc P.stateLo P.stateHi ×ˢ rightClosed P.x0) :=
    fun _ hy => ⟨hy, ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩⟩
  simpa only [Function.comp_def] using (h3.comp hpath hmap).continuousOn
theorem Ap_primitive_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {φ u : ℝ}
    (hφ : φ ∈ Icc P.stateLo P.stateHi) (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun v => ∫ y in φ..v, P.Ap y (P.x0 t) t 0)
      (P.Ap u (P.x0 t) t 0) u := by
  have hcont := Ap_slice_continuousOn (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hφint : IntervalIntegrable (fun y => P.Ap y (P.x0 t) t 0) volume P.stateLo φ :=
    (hcont.mono (Icc_subset_Icc le_rfl hφ.2)).intervalIntegrable_of_Icc hφ.1
  have hFTC : HasDerivWithinAt (fun v => ∫ y in P.stateLo..v, P.Ap y (P.x0 t) t 0)
      (P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u :=
    let _ : Fact (u ∈ Icc P.stateLo P.stateHi) := ⟨⟨hu.1.le, hu.2.le⟩⟩
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
      (hcont.continuousWithinAt ⟨hu.1.le, hu.2.le⟩)
  have hbase : HasDerivAt
      (fun v => (∫ y in P.stateLo..v, P.Ap y (P.x0 t) t 0)
        - (∫ y in P.stateLo..φ, P.Ap y (P.x0 t) t 0)) (P.Ap u (P.x0 t) t 0) u :=
    (hFTC.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).sub_const _
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  have hvint : IntervalIntegrable (fun y => P.Ap y (P.x0 t) t 0) volume P.stateLo v :=
    (hcont.mono (Icc_subset_Icc le_rfl hv.2.le)).intervalIntegrable_of_Icc hv.1.le
  exact (intervalIntegral.integral_interval_sub_left hvint hφint).symm
theorem Qp_second_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun z => deriv (fun w => Qp w t) z)
      (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 * deriv (fun w => Qp w t) ξ) ξ := by
  have hRP : RightProfile (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t)
      (fun x => Qp x t) := q.R t
  have hmem := k1V0_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hφmem : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hF : HasDerivAt (fun v => FF (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t) v)
      (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0) (φp (P.x0 t) t + Qp ξ t) :=
    Ap_primitive_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
      hφmem ⟨hmem.1, hmem.2⟩
  have hφd : HasDerivAt (fun v : ℝ => φp (P.x0 t) t + Qp v t)
      (FF (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t)
        (φp (P.x0 t) t + Qp ξ t)) ξ :=
    (hRP.first_integral ξ hξ.le).const_add _
  have h2 : HasDerivAt (fun v => FF (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t)
        (φp (P.x0 t) t + Qp v t))
      (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
        * FF (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t) (φp (P.x0 t) t + Qp ξ t)) ξ := by
    have hc := hF.comp ξ hφd
    simpa only [Function.comp_def] using hc
  have hEq : (fun z => deriv (fun w => Qp w t) z)
      =ᶠ[𝓝 ξ] (fun y => FF (fun u => P.Ap u (P.x0 t) t 0) (φp (P.x0 t) t)
        (φp (P.x0 t) t + Qp y t)) := by
    filter_upwards [Ioi_mem_nhds hξ] with y hy
    exact (hRP.first_integral y hy.le).deriv
  rw [(hRP.first_integral ξ hξ.le).deriv]
  exact h2.congr_of_eventuallyEq hEq
theorem regSolP_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => regSolP P φp E p.1 p.2) strip := by
  have hab := right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine (variation_c1 (α := alphaR P E φp) (β := betaR P E φp) 0 hab.1 hab.2).congr ?_
  intro p _
  exact regSolP_eq_variation P φp E p.1 p.2
theorem regSolP_section_hasDerivAt (i : Inputs P φm φp p₀ E) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun z => regSolP P φp E z t)
      (alphaR P E φp s t * regSolP P φp E s t + betaR P E φp s t) s := by
  have hab := right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hvar := variation_hasDerivWithinAt (α := fun z => alphaR P E φp z t)
    (β := fun z => betaR P E φp z t) (d := 0) (x := s)
    (strip_section_continuousOn hab.1 t) (strip_section_continuousOn hab.2 t) hsI
  have hreg : (fun z => regSolP P φp E z t)
      =ᶠ[𝓝 s] (variation (fun z => alphaR P E φp z t) (fun z => betaR P E φp z t) 0) := by
    filter_upwards with z
    exact regSolP_eq_variation P φp E z t
  have hval : alphaR P E φp s t * regSolP P φp E s t + betaR P E φp s t
      = alphaR P E φp s t * variation (fun z => alphaR P E φp z t)
          (fun z => betaR P E φp z t) 0 s + betaR P E φp s t := by
    rw [regSolP_eq_variation]
  rw [hval]
  exact (hvar.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq hreg
theorem regJetR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      alphaR P E φp p.1 p.2 * regSolP P φp E p.1 p.2 + betaR P E φp p.1 p.2) strip := by
  have hab := right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact (hab.1.mul (regSolP_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i)).add hab.2
theorem regSolP_second_bound (i : Inputs P φm φp p₀ E) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ spatialInterval,
      |direction strip (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2 * regSolP P φp E p.1 p.2
        + betaR P E φp p.1 p.2) ((1 : ℝ), (0 : ℝ)) (s, t)| ≤ C := by
  have hvp := regJetR_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hcont : ContinuousOn (fun p : ℝ × ℝ => direction strip
      (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2 * regSolP P φp E p.1 p.2 + betaR P E φp p.1 p.2)
      ((1 : ℝ), (0 : ℝ)) p) strip :=
    (direction_smooth (n := 0) (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) hvp
      ((1 : ℝ), (0 : ℝ))).continuousOn
  have hcomp : IsCompact (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hmono : ContinuousOn (fun p : ℝ × ℝ => direction strip
      (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2 * regSolP P φp E p.1 p.2 + betaR P E φp p.1 p.2)
      ((1 : ℝ), (0 : ℝ)) p) (spatialInterval ×ˢ ({t} : Set ℝ)) :=
    hcont.mono (fun p hp => ⟨hp.1, trivial⟩)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hmono
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have := hC (s, t) ⟨hs, rfl⟩
  simpa only [Real.norm_eq_abs] using this.trans (le_max_left C 0)
noncomputable def regJetR (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => alphaR P E φp s t * regSolP P φp E s t + betaR P E φp s t
noncomputable def regRatioR (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => regJetR P φp E s t / (P.x0 t - 1)
theorem regRatioR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => regRatioR P φp E p.1 p.2) strip :=
  (regJetR_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).div
    ((i.hx.of_le (by norm_num)).comp contDiff_snd |>.add contDiff_const |>.contDiffOn)
    (fun p _ => by
      have h := (i.h.geometry.interface_inside p.2).2
      intro h0
      linarith)
theorem physRegRatioRight_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y : ℝ => (RegularData.source P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (y, t)
        - RegularData.weightW P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (y, t) * regP P φp E y t)
        / RegularData.weightA P.Ap (Function.uncurry φp) (y, t))
      (direction strip (fun p : ℝ × ℝ => regRatioR P φp E p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((x - 1) / (P.x0 t - 1)), t) * (1 / (P.x0 t - 1))) x := by
  have hden : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  have hχ : HasDerivAt (fun y : ℝ => (y - 1) / (P.x0 t - 1))
      (1 / (P.x0 t - 1)) x :=
    ((hasDerivAt_id x).sub_const 1).div_const _
  have hs : ((x - 1) / (P.x0 t - 1)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos_of_neg_of_neg (by linarith [hx.2]) hden, ?_⟩
    rw [div_lt_one_of_neg hden]; linarith [hx.1]
  have hsec := strip_section_hasDerivAt (regRatioR_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) hs t
  refine (hsec.comp x hχ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hh := reg_quot_chart_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
  show (RegularData.source P.Ap P.fp
        (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (y, t)
      - RegularData.weightW P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (y, t) * regP P φp E y t)
      / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)
    = regRatioR P φp E ((y - 1) / (P.x0 t - 1)) t
  rw [regRatioR, regJetR, hh]
theorem pathA_R_deriv_eq (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    deriv (pathA_R P φp t s) ξ
      = direction strip (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2)
          ((1 : ℝ), (0 : ℝ)) ((((P.x0 t + s * ξ) - 1) / (P.x0 t - 1)), t)
        * (1 / (P.x0 t - 1)) * s := by
  change deriv (((fun y : ℝ => -P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)
    ∘ fun ξa => P.x0 t + s * ξa)) ξ = _
  exact ((physRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hx).comp ξ (path_hasDerivAt P t s ξ)).deriv
theorem pathB_R_deriv_eq (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    deriv (pathB_R P φp E t s) ξ
      = s * (direction strip (fun p : ℝ × ℝ => regRatioR P φp E p.1 p.2) ((1 : ℝ), (0 : ℝ))
          ((((P.x0 t + s * ξ) - 1) / (P.x0 t - 1)), t)
        * (1 / (P.x0 t - 1)) * s) := by
  change deriv (fun y : ℝ => s * (((fun z : ℝ => (RegularData.source P.Ap P.fp
        (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (z, t)
      - RegularData.weightW P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (z, t) * regP P φp E z t)
      / RegularData.weightA P.Ap (Function.uncurry φp) (z, t)))
      ((fun ξa => P.x0 t + s * ξa) y))) ξ = _
  exact (((physRegRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hx).comp ξ (path_hasDerivAt P t s ξ)).const_mul s).deriv
theorem eventually_strict_side_right (P : EquationData) (t : ℝ) {ξ s : ℝ}
    (hξ : 0 < ξ) (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    ∀ᶠ ξ' in 𝓝 ξ, 0 < ξ' ∧ P.x0 t + s * ξ' ∈ Ioo (P.x0 t) 1 := by
  have hcont : Continuous (fun ξ' : ℝ => P.x0 t + s * ξ') := by fun_prop
  filter_upwards [Ioi_mem_nhds hξ,
    hcont.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)] with ξ' hξ' hx'
  exact ⟨hξ', hx'⟩
theorem pathA_R_deriv_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv (pathA_R P φp t s) ξ| ≤ s * K := by
  obtain ⟨C, hC0, hC⟩ := strip_dir_bound (chartRatioR_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) t
  refine ⟨C * |1 / (P.x0 t - 1)|, by positivity, ?_⟩
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have hd := pathA_R_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hx
  have hmem : ((P.x0 t + s * ξ - 1) / (P.x0 t - 1)) ∈ spatialInterval :=
    (chartR_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hb := hC _ hmem
  have hqneg : 1 / (P.x0 t - 1) < 0 := by
    have h := (i.h.geometry.interface_inside t).2
    have h' : P.x0 t - 1 < 0 := by linarith
    exact div_neg_of_pos_of_neg one_pos h'
  rw [hd, abs_mul, abs_mul, abs_of_pos hs0, abs_of_neg hqneg]
  have hq' : (0:ℝ) < -(1 / (P.x0 t - 1)) := by linarith
  have hstep : |direction strip (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2)
        ((1 : ℝ), (0 : ℝ)) (((P.x0 t + s * ξ - 1) / (P.x0 t - 1)), t)|
        * (-(1 / (P.x0 t - 1))) * s ≤ C * (-(1 / (P.x0 t - 1))) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hq'.le) hs0.le
  have heq : C * (-(1 / (P.x0 t - 1))) * s = s * (C * |1 / (P.x0 t - 1)|) := by
    rw [abs_of_neg hqneg]; ring
  linarith [hstep, heq]
theorem pathB_R_deriv_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv (pathB_R P φp E t s) ξ| ≤ s ^ 2 * K := by
  obtain ⟨C, hC0, hC⟩ := strip_dir_bound (regRatioR_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) t
  refine ⟨C * |1 / (P.x0 t - 1)|, by positivity, ?_⟩
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have hd := pathB_R_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hx
  have hmem : ((P.x0 t + s * ξ - 1) / (P.x0 t - 1)) ∈ spatialInterval :=
    (chartR_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hb := hC _ hmem
  have hqneg : 1 / (P.x0 t - 1) < 0 := by
    have h := (i.h.geometry.interface_inside t).2
    have h' : P.x0 t - 1 < 0 := by linarith
    exact div_neg_of_pos_of_neg one_pos h'
  have habs : |deriv (pathB_R P φp E t s) ξ|
      = s * (|direction strip (fun p : ℝ × ℝ => regRatioR P φp E p.1 p.2) ((1 : ℝ), (0 : ℝ))
          (((P.x0 t + s * ξ - 1) / (P.x0 t - 1)), t)| * (-(1 / (P.x0 t - 1))) * s) := by
    rw [hd]
    simp only [abs_mul, abs_of_pos hs0, abs_of_neg hqneg]
  rw [habs]
  have hq' : (0:ℝ) < -(1 / (P.x0 t - 1)) := by linarith
  calc s * (|direction strip (fun p : ℝ × ℝ => regRatioR P φp E p.1 p.2) ((1 : ℝ), (0 : ℝ))
        (((P.x0 t + s * ξ - 1) / (P.x0 t - 1)), t)| * (-(1 / (P.x0 t - 1))) * s)
      ≤ s * (C * (-(1 / (P.x0 t - 1))) * s) := by
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hq'.le) hs0.le
    _ = s ^ 2 * (C * |1 / (P.x0 t - 1)|) := by
        rw [abs_of_neg hqneg]; ring
theorem UxixiR_zero (t ξ : ℝ) :
    Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = deriv (fun z => deriv (fun z' => Qp z' t) z) ξ := by
  unfold Uxixi
  have hin : (fun ξb => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξb t 0)
      = fun ξb => φp (P.x0 t) t + Qp ξb t := by
    funext ξb
    rw [UintFun_zero]
    rfl
  have h : (fun ξa => deriv (fun ξb => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E)
      1 P.x0 ξb t 0) ξa) = fun ξa => deriv (fun z => Qp z t) ξa := by
    funext ξa
    rw [hin, deriv_const_add]
  rw [h]
theorem UxixiR_diff_quot_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : 0 < ξ)
    (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    (Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s
    = deriv (fun ξa => pathA_R P φp t s ξa + pathB_R P φp E t s ξa
        + pathL_R P φm φp Qm Qp E t ξa) ξ := by
  have haff := path_hasDerivAt P t s ξ
  have hA : DifferentiableAt ℝ (pathA_R P φp t s) ξ := by
    have h := (physRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff
    exact h.differentiableAt
  have hB : DifferentiableAt ℝ (pathB_R P φp E t s) ξ := by
    have h := ((physRegRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff).const_mul s
    exact h.differentiableAt
  have hL : DifferentiableAt ℝ (pathL_R P φm φp Qm Qp E t) ξ :=
    (((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ
      (Set.mem_Ici.mpr hξ.le)).2.hasDerivAt (Ici_mem_nhds hξ)).differentiableAt
  have hdef : Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun ξa => Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξa t s) ξ := rfl
  have heq : (fun ξa => Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξa t s)
      =ᶠ[𝓝 ξ] (fun ξa => deriv (fun z => Qp z t) ξa
        + s * (pathA_R P φp t s ξa + pathB_R P φp E t s ξa
            + pathL_R P φm φp Qm Qp E t ξa)) := by
    filter_upwards [eventually_strict_side_right P t hξ hx] with ξa hξx
    obtain ⟨hξa, hxa⟩ := hξx
    have h1 := UxiR_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hs hξa hxa
    have h2 := DiplomPhysical.Pullback.A1RightUxi.UxiR_zero (P := P) (φm := φm)
      (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξa
    show Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξa t s
      = deriv (fun z => Qp z t) ξa
        + s * (pathA_R P φp t s ξa + pathB_R P φp E t s ξa
            + pathL_R P φm φp Qm Qp E t ξa)
    rw [h2] at h1
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hsne] at h1
    simp only [pathA_R, pathB_R, pathL_R, neg_div]
    ring_nf at h1 ⊢
    linarith [h1]
  have hQdiff : DifferentiableAt ℝ (fun z => deriv (fun w => Qp w t) z) ξ :=
    (Qp_second_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hξ).differentiableAt
  have hGs : DifferentiableAt ℝ (fun ξa => pathA_R P φp t s ξa + pathB_R P φp E t s ξa
      + pathL_R P φm φp Qm Qp E t ξa) ξ := (hA.add hB).add hL
  have hsplit : (fun ξa => deriv (fun z => Qp z t) ξa
      + s * (pathA_R P φp t s ξa + pathB_R P φp E t s ξa
          + pathL_R P φm φp Qm Qp E t ξa))
      = ((fun ξa => deriv (fun z => Qp z t) ξa)
        + fun ξa => s * (pathA_R P φp t s ξa + pathB_R P φp E t s ξa
            + pathL_R P φm φp Qm Qp E t ξa)) := rfl
  rw [hdef, heq.deriv_eq, hsplit, deriv_add hQdiff (hGs.const_mul s),
    deriv_const_mul s hGs, UxixiR_zero]
  have hsne : s ≠ 0 := hs.ne'
  field_simp [hsne]
  ring
theorem path_remainder_R_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => deriv (pathA_R P φp t s) ξ + deriv (pathB_R P φp E t s) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨Ka, hKa0, hKa⟩ := pathA_R_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hξ
  obtain ⟨Kb, hKb0, hKb⟩ := pathB_R_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hξ
  set K : ℝ := Ka + Kb with hKdef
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
    have hb' : |deriv (pathB_R P φp E t s) ξ| ≤ s * Kb :=
      hb.trans (mul_le_mul_of_nonneg_right hsq hKb0)
    have hsum : |deriv (pathA_R P φp t s) ξ + deriv (pathB_R P φp E t s) ξ|
        ≤ s * Ka + s * Kb := (abs_add_le _ _).trans (add_le_add ha hb')
    have hK : s * Ka + s * Kb = s * K := by rw [hKdef]; ring
    exact neg_le_of_abs_le (by rw [← hK]; exact hsum)
  · filter_upwards [hKa, hKb, hsmall] with s ha hb hs
    obtain ⟨hs1, hs0⟩ := hs
    have hsq : s ^ 2 ≤ s := by nlinarith
    have hb' : |deriv (pathB_R P φp E t s) ξ| ≤ s * Kb :=
      hb.trans (mul_le_mul_of_nonneg_right hsq hKb0)
    have hK : s * Ka + s * Kb = s * K := by rw [hKdef]; ring
    have hAbs : |deriv (pathA_R P φp t s) ξ + deriv (pathB_R P φp E t s) ξ| ≤ s * K := by
      rw [← hK]
      exact (abs_add_le _ _).trans (add_le_add ha hb')
    exact le_of_abs_le hAbs
theorem UxixiR_diff_quot_tendsto (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => (Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL_R P φm φp Qm Qp E t) ξ)) := by
  have hrem := path_remainder_R_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hsum : Tendsto (fun s : ℝ => deriv (pathA_R P φp t s) ξ
        + deriv (pathB_R P φp E t s) ξ + deriv (pathL_R P φm φp Qm Qp E t) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL_R P φm φp Qm Qp E t) ξ)) := by
    simpa using hrem.add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => deriv (pathL_R P φm φp Qm Qp E t) ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (pathL_R P φm φp Qm Qp E t) ξ)))
  refine hsum.congr' ?_
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have haff := path_hasDerivAt P t s ξ
  have hA : DifferentiableAt ℝ (pathA_R P φp t s) ξ := by
    have h := (physRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff
    exact h.differentiableAt
  have hB : DifferentiableAt ℝ (pathB_R P φp E t s) ξ := by
    have h := ((physRegRatioRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hx).comp ξ haff).const_mul s
    exact h.differentiableAt
  have hL : DifferentiableAt ℝ (pathL_R P φm φp Qm Qp E t) ξ :=
    (((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ
      (Set.mem_Ici.mpr hξ.le)).2.hasDerivAt (Ici_mem_nhds hξ)).differentiableAt
  have hsplit : (fun ξa => pathA_R P φp t s ξa + pathB_R P φp E t s ξa
      + pathL_R P φm φp Qm Qp E t ξa)
      = (pathA_R P φp t s + pathB_R P φp E t s + pathL_R P φm φp Qm Qp E t) := rfl
  rw [UxixiR_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q t hs0 hξ hx, hsplit, deriv_add (hA.add hB) hL, deriv_add hA hB]
theorem UxixiR_hasDerivWithinAt_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ ∀ δ' : ℝ, δ' ≤ δ →
      HasDerivWithinAt
        (Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (deriv (fun z => deriv (fun z' => QlayP P φm φp Qm Qp E 1 z' t) z) ξ)
        (Icc (0 : ℝ) δ') 0 := by
  have hlim := UxixiR_diff_quot_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hj := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t
  have hYV : deriv (pathL_R P φm φp Qm Qp E t) ξ
      = deriv (fun z => deriv (fun z' => QlayP P φm φp Qm Qp E 1 z' t) z) ξ := by
    have hnear : (fun z : ℝ => deriv (fun z' => QlayP P φm φp Qm Qp E 1 z' t) z)
        =ᶠ[𝓝 ξ] pathL_R P φm φp Qm Qp E t := by
      filter_upwards [Ioi_mem_nhds hξ] with z (hz : 0 < z)
      exact ((hj z (Set.mem_Ici.mpr hz.le)).1.hasDerivAt (Ici_mem_nhds hz)).deriv
    exact hnear.deriv_eq.symm
  refine ⟨min E 1, lt_min i.hE one_pos, min_le_left _ _, ?_⟩
  intro δ' hδ'
  refine hasDerivWithinAt_Icc_zero_of_tendsto ?_
  rw [← hYV]
  exact hlim
theorem common_window_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ) 0 ∧
      HasDerivWithinAt
        (Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (deriv (fun z => deriv (fun z' => QlayP P φm φp Qm Qp E 1 z' t) z) ξ)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ1, hδ1, hδ1E, h1⟩ := window_UxiR_jet_and_range (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  obtain ⟨δ2, hδ2, hδ2E, h2⟩ := UxixiR_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  refine ⟨min (min δ1 δ2) δ1, lt_min (lt_min hδ1 hδ2) hδ1, ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans hδ1E)
  · intro s hs
    exact h1.1 s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  · exact h1.2.mono (Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _)))
  · exact h2 _ ((min_le_left _ _).trans (min_le_right _ _))
end DiplomPhysical.Pullback.A1RightUxixi
