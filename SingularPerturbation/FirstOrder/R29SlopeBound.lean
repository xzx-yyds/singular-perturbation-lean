import SingularPerturbation.FirstOrder.R28Branches

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
namespace DiplomPhysical.Pullback.ProtoR29
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regSolM_one (i : Inputs P φm φp p₀ E) (t : ℝ) :
    regSolM P φm E 1 t = Vm P E φm t := by
  have hne : P.x0 t - (-1) ≠ 0 := by linarith [(i.h.geometry.interface_inside t).1]
  calc regSolM P φm E 1 t
      = regSolM P φm E ((P.x0 t - (-1)) / (P.x0 t - (-1))) t := by rw [div_self hne]
    _ = regM P φm E (P.x0 t) t :=
        (regM_eq_regSolM (P := P) (φm := φm) (E := E) (P.x0 t) t).symm
    _ = Vm P E φm t := regM_interface P φm E t
theorem regSolP_one (i : Inputs P φm φp p₀ E) (t : ℝ) :
    regSolP P φp E 1 t = Vp P E φp t := by
  have hne : P.x0 t - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).2]
  calc regSolP P φp E 1 t
      = regSolP P φp E ((P.x0 t - 1) / (P.x0 t - 1)) t := by rw [div_self hne]
    _ = regP P φp E (P.x0 t) t :=
        (regP_eq_regSolP (P := P) (φp := φp) (E := E) (P.x0 t) t).symm
    _ = Vp P E φp t := regP_interface P φp E t
theorem regHM_one_eq (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regHM P φm E 1 t = RegularData.source P.Am P.fm
      (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
      (Function.uncurry φm) (P.x0 t, t) := by
  simp only [regHM, coordinate]
  norm_num
theorem regWM_one_eq (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regWM P φm E 1 t = RegularData.weightW P.Am P.fm
      (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
      (Function.uncurry φm) (P.x0 t, t) := by
  simp only [regWM, coordinate]
  norm_num
theorem regAM_one_eq (P : EquationData) (φm : ℝ → ℝ → ℝ) (t : ℝ) :
    regAM P φm 1 t = RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t, t) := by
  simp only [regAM, coordinate]
  norm_num
theorem regHP_one_eq (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regHP P φp E 1 t = RegularData.source P.Ap P.fp
      (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
      (Function.uncurry φp) (P.x0 t, t) := by
  simp only [regHP, coordinate]
  norm_num
theorem regWP_one_eq (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regWP P φp E 1 t = RegularData.weightW P.Ap P.fp
      (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
      (Function.uncurry φp) (P.x0 t, t) := by
  simp only [regWP, coordinate]
  norm_num
theorem regAP_one_eq (P : EquationData) (φp : ℝ → ℝ → ℝ) (t : ℝ) :
    regAP P φp 1 t = RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t, t) := by
  simp only [regAP, coordinate]
  norm_num
set_option maxHeartbeats 8000000 in
theorem continuous_wLeft (i : Inputs P φm φp p₀ E) : Continuous (wLeft P φm E) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num

  have hg : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
    left_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAm)
      (sliceC2_of_data i.hE.le i.hfm) (i.hum.of_le h23)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm)
    (state_interval_nondegenerate i.h) i.hE
    (SideJets.uniqueDiff_left i.h.geometry (i.hx.of_le h13)) hg
    (fun _ hp => i.h.range_m _ hp) (i.hAm.of_le h12) (i.hfm.of_le h12)
  have hcurve : Continuous (fun t : ℝ => (P.x0 t, t)) :=
    i.h.geometry.interface_continuous.prodMk continuous_id
  have hmem : ∀ t : ℝ, (P.x0 t, t) ∈ leftClosed P.x0 :=
    fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hH : Continuous (fun t => regHM P φm E 1 t) := by
    have h := ch.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (leftClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regHM_one_eq] using h
  have hW : Continuous (fun t => regWM P φm E 1 t) := by
    have h := cw.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (leftClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regWM_one_eq] using h
  have hA : Continuous (fun t => regAM P φm 1 t) := by
    have h := ca.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (leftClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regAM_one_eq] using h

  have hV : Continuous (fun t => Vm P E φm t) :=
    left_correction_trace_continuous (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm
  have hS : Continuous (fun t => regSolM P φm E 1 t) := by
    simpa only [regSolM_one i] using hV

  have hne : ∀ t, regAM P φm 1 t ≠ 0 := by
    intro t
    rw [regAM_one_eq]
    exact (i.h.sign_m (P.x0 t, t) (hmem t)).ne'
  have hnum : Continuous (fun t => regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t) :=
    hH.sub (hW.mul hS)
  have h := hnum.div hA hne
  refine h.congr (fun t => ?_)
  simp only [wLeft, Pi.div_apply]
set_option maxHeartbeats 8000000 in
theorem periodic_wLeft (i : Inputs P φm φp p₀ E) : Function.Periodic (wLeft P φm E) P.T := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
    left_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAm)
      (sliceC2_of_data i.hE.le i.hfm) (i.hum.of_le h23)
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := fun p => by
    simp only [leftClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm) i.hE.le hd
    i.h.periodic_m (fun _ hp => i.h.range_m _ hp) i.pAm i.pfm
  have hmem : ∀ t : ℝ, (P.x0 t, t) ∈ leftClosed P.x0 :=
    fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hH : Function.Periodic (fun t => regHM P φm E 1 t) P.T := by
    intro t
    simpa only [regHM_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).2.2
  have hW : Function.Periodic (fun t => regWM P φm E 1 t) P.T := by
    intro t
    simpa only [regWM_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).2.1
  have hA : Function.Periodic (fun t => regAM P φm 1 t) P.T := by
    intro t
    simpa only [regAM_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).1
  have hV : Function.Periodic (fun t => Vm P E φm t) P.T := by
    have h := left_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm
    exact h.2.1
  have hS : Function.Periodic (fun t => regSolM P φm E 1 t) P.T := by
    simpa only [regSolM_one i] using hV
  have hne : ∀ t, regAM P φm 1 t ≠ 0 := by
    intro t
    rw [regAM_one_eq]
    exact (i.h.sign_m (P.x0 t, t) (hmem t)).ne'
  intro t
  show (regHM P φm E 1 (t + P.T) - regWM P φm E 1 (t + P.T) * regSolM P φm E 1 (t + P.T))
        / regAM P φm 1 (t + P.T)
      = (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t) / regAM P φm 1 t
  rw [show regHM P φm E 1 (t + P.T) = regHM P φm E 1 t from hH t,
    show regWM P φm E 1 (t + P.T) = regWM P φm E 1 t from hW t,
    show regSolM P φm E 1 (t + P.T) = regSolM P φm E 1 t from hS t,
    show regAM P φm 1 (t + P.T) = regAM P φm 1 t from hA t]
theorem continuous_wRight (i : Inputs P φm φp p₀ E) : Continuous (wRight P φp E) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) :=
    right_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAp)
      (sliceC2_of_data i.hE.le i.hfp) (i.hup.of_le h23)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp)
    (state_interval_nondegenerate i.h) i.hE
    (SideJets.uniqueDiff_right i.h.geometry (i.hx.of_le h13)) hg
    (fun _ hp => i.h.range_p _ hp) (i.hAp.of_le h12) (i.hfp.of_le h12)
  have hcurve : Continuous (fun t : ℝ => (P.x0 t, t)) :=
    i.h.geometry.interface_continuous.prodMk continuous_id
  have hmem : ∀ t : ℝ, (P.x0 t, t) ∈ rightClosed P.x0 :=
    fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hH : Continuous (fun t => regHP P φp E 1 t) := by
    have h := ch.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (rightClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regHP_one_eq] using h
  have hW : Continuous (fun t => regWP P φp E 1 t) := by
    have h := cw.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (rightClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regWP_one_eq] using h
  have hA : Continuous (fun t => regAP P φp 1 t) := by
    have h := ca.comp (hcurve.continuousOn (s := univ))
      (show MapsTo (fun t : ℝ => (P.x0 t, t)) univ (rightClosed P.x0) from fun t _ => hmem t)
    rw [continuousOn_univ] at h
    simpa only [Function.comp_def, regAP_one_eq] using h
  have hV : Continuous (fun t => Vp P E φp t) :=
    right_correction_trace_continuous (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp
  have hS : Continuous (fun t => regSolP P φp E 1 t) := by
    simpa only [regSolP_one i] using hV
  have hne : ∀ t, regAP P φp 1 t ≠ 0 := by
    intro t
    rw [regAP_one_eq]
    exact (i.h.sign_p (P.x0 t, t) (hmem t)).ne
  have hnum : Continuous (fun t => regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t) :=
    hH.sub (hW.mul hS)
  have h := hnum.div hA hne
  refine h.congr (fun t => ?_)
  simp only [wRight, Pi.div_apply]
theorem periodic_wRight (i : Inputs P φm φp p₀ E) : Function.Periodic (wRight P φp E) P.T := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := fun p => by
    simp only [rightClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp) i.hE.le hd
    i.h.periodic_p (fun _ hp => i.h.range_p _ hp) i.pAp i.pfp
  have hmem : ∀ t : ℝ, (P.x0 t, t) ∈ rightClosed P.x0 :=
    fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hH : Function.Periodic (fun t => regHP P φp E 1 t) P.T := by
    intro t
    simpa only [regHP_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).2.2
  have hW : Function.Periodic (fun t => regWP P φp E 1 t) P.T := by
    intro t
    simpa only [regWP_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).2.1
  have hA : Function.Periodic (fun t => regAP P φp 1 t) P.T := by
    intro t
    simpa only [regAP_one_eq, i.h.geometry.interface_periodic] using (hper (P.x0 t, t) (hmem t)).1
  have hV : Function.Periodic (fun t => Vp P E φp t) P.T := by
    have h := right_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp
    exact h.2.1
  have hS : Function.Periodic (fun t => regSolP P φp E 1 t) P.T := by
    simpa only [regSolP_one i] using hV
  intro t
  show (regHP P φp E 1 (t + P.T) - regWP P φp E 1 (t + P.T) * regSolP P φp E 1 (t + P.T))
        / regAP P φp 1 (t + P.T)
      = (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t) / regAP P φp 1 t
  rw [show regHP P φp E 1 (t + P.T) = regHP P φp E 1 t from hH t,
    show regWP P φp E 1 (t + P.T) = regWP P φp E 1 t from hW t,
    show regSolP P φp E 1 (t + P.T) = regSolP P φp E 1 t from hS t,
    show regAP P φp 1 (t + P.T) = regAP P φp 1 t from hA t]
theorem wDiff_bound (i : Inputs P φm φp p₀ E) :
    ∃ B > 0, ∀ t, |wRight P φp E t - wLeft P φm E t| ≤ B := by
  have hc : Continuous (fun t => wRight P φp E t - wLeft P φm E t) :=
    (continuous_wRight (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).sub
      (continuous_wLeft (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
  have hp : Function.Periodic (fun t => wRight P φp E t - wLeft P φm E t) P.T :=
    (periodic_wRight (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).sub
      (periodic_wLeft (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
  obtain ⟨B, hB, hb⟩ := bounded_phase i.h.geometry.period_pos hc hp
  exact ⟨B + 1, by linarith, fun t => (hb t).trans (le_add_of_nonneg_right zero_le_one)⟩
set_option maxHeartbeats 8000000 in
theorem jump_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε → ∀ t,
      |Wp P φm φp Qm Qp E ε t - Wm P φm φp Qm Qp E ε t| ≤ B * ε := by
  obtain ⟨B, hB, hb⟩ := wDiff_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨B, hB, fun ε hε t => ?_⟩
  have h := beyond_eps_only (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε t
  rw [h, abs_mul, abs_of_pos hε, mul_comm B ε]
  exact mul_le_mul_of_nonneg_left (hb t) hε.le
end DiplomPhysical.Pullback.ProtoR29
