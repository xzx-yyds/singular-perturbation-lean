import SingularPerturbation.FirstOrder.R6B

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.FirstLayerSource
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR8
open DiplomPhysical.Pullback.ProtoR6
open DiplomPhysical.Pullback.ProtoR6B
namespace DiplomPhysical.Pullback.ProtoR6C
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem sum_three_le {c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) :
    c₁ ≤ c₁ + c₂ + c₃ ∧ c₂ ≤ c₁ + c₂ + c₃ ∧ c₃ ≤ c₁ + c₂ + c₃ := by
  refine ⟨by linarith, by linarith, by linarith⟩
theorem Gv_three_bound (i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (huD : UniqueDiffOn ℝ D) (hi : ∀ t, (P.x0 t, t) ∈ D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pA : PeriodicData A P.stateLo P.stateHi E P.T D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D)) (v : BoxPoint) :
    ∃ C ≥ 0, ∀ y ∈ Icc P.stateLo P.stateHi, ∀ t,
      (abs (direction (box P.stateLo P.stateHi E D)
          (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
          (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ((y, P.x0 t, t), (0 : ℝ))) ≤ C
        ∧ abs (direction (box P.stateLo P.stateHi E D)
          (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
          (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) ((y, P.x0 t, t), (0 : ℝ))) ≤ C
        ∧ abs (direction (box P.stateLo P.stateHi E D)
          (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
          (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) ((y, P.x0 t, t), (0 : ℝ))) ≤ C) := by
  obtain ⟨c1, hc1, b1⟩ := Gv_second_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i huD hi hd pA hA v (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨c2, hc2, b2⟩ := Gv_second_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i huD hi hd pA hA v (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨c3, hc3, b3⟩ := Gv_second_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i huD hi hd pA hA v (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
  obtain ⟨e1, e2, e3⟩ := sum_three_le hc1 hc2 hc3
  exact ⟨c1 + c2 + c3, by linarith, fun y hy t =>
    ⟨(b1 y hy t).trans e1, (b2 y hy t).trans e2, (b3 y hy t).trans e3⟩⟩
set_option maxHeartbeats 4000000 in
theorem rateB_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ K ≥ 0, ∀ t,
      (∀ ξ, ξ ≤ 0 → |rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t| ≤ K * (1 + |ξ|))
      ∧ (∀ ξ, 0 ≤ ξ → |rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t| ≤ K * (1 + |ξ|)) := by
  have hl := state_interval_nondegenerate i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have hdm : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    intro p; have hp := i.h.geometry.interface_periodic p.2; simp only [leftClosed, mem_ofPred_eq, hp]
  have hdp : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    intro p; have hp := i.h.geometry.interface_periodic p.2; simp only [rightClosed, mem_ofPred_eq, hp]
  have him : ∀ t, (P.x0 t, t) ∈ leftClosed P.x0 := fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hip : ∀ t, (P.x0 t, t) ∈ rightClosed P.x0 := fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩

  obtain ⟨Ce, hCe, be⟩ := bounded_phase i.h.geometry.period_pos
    ((left_trace_c3 i.h i.hx i.sAm i.sfm i.hum).continuous_deriv (by norm_num))
    (period_deriv (left_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i))
  obtain ⟨Ce', hCe', bep⟩ := bounded_phase i.h.geometry.period_pos
    ((right_trace_c3 i.h i.hx i.sAp i.sfp i.hup).continuous_deriv (by norm_num))
    (period_deriv (right_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i))
  have CeM : Ce ≤ max Ce Ce' := le_max_left _ _
  have CeM' : Ce' ≤ max Ce Ce' := le_max_right _ _
  obtain ⟨Cx, hCx, bx⟩ := bounded_phase i.h.geometry.period_pos
    (i.hx.continuous_deriv (by norm_num)) (period_deriv i.h.geometry.interface_periodic)
  have hx2 : ContDiff ℝ 2 (deriv P.x0) := by
    have e : ((2 : ℕ∞ω) + 1) = 3 := by norm_num
    exact ContDiff.deriv' (e ▸ i.hx)
  have hx3 : ContDiff ℝ 1 (deriv (deriv P.x0)) := by
    have e : ((1 : ℕ∞ω) + 1) = 2 := by norm_num
    exact ContDiff.deriv' (e ▸ hx2)
  have px0 : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
  have px1 : Function.Periodic (deriv P.x0) P.T := period_deriv px0
  have px2 : Function.Periodic (deriv (deriv P.x0)) P.T := period_deriv px1
  obtain ⟨Cxx, hCxx, bxx⟩ := bounded_phase i.h.geometry.period_pos
    hx3.continuous px2
  obtain ⟨Cq, hCq, lam, hlam, hdt⟩ :=
    TailComparison.physical_dt_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2
      i.tr q.L q.R q.pm q.pp i.ph
  obtain ⟨Csm, hCsm, bsm⟩ := trace_slope_bound (A := P.Am) (f := P.fm) (e := fun t => φm (P.x0 t) t)
    (x₀ := P.x0) (D := leftClosed P.x0) (l := P.stateLo) (r := P.stateHi) (E := E)
    i.hE.le i.h.geometry.period_pos (left_trace_c3 i.h i.hx i.sAm i.sfm i.hum).continuous i.hx.continuous
    (left_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) i.h.geometry.interface_periodic
    (fun t => i.h.range_m (P.x0 t, t) (him t)) him
    (fun t => (i.h.sign_m (P.x0 t, t) (him t)).ne') i.hAm.continuousOn i.hfm.continuousOn i.pAm i.pfm
  obtain ⟨Csp, hCsp, bsp⟩ := trace_slope_bound (A := P.Ap) (f := P.fp) (e := fun t => φp (P.x0 t) t)
    (x₀ := P.x0) (D := rightClosed P.x0) (l := P.stateLo) (r := P.stateHi) (E := E)
    i.hE.le i.h.geometry.period_pos (right_trace_c3 i.h i.hx i.sAp i.sfp i.hup).continuous i.hx.continuous
    (right_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) i.h.geometry.interface_periodic
    (fun t => i.h.range_p (P.x0 t, t) (hip t)) hip
    (fun t => (i.h.sign_p (P.x0 t, t) (hip t)).ne) i.hAp.continuousOn i.hfp.continuousOn i.pAp i.pfp
  obtain ⟨Cam, hCam, bam⟩ := direction_bound (A := P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_left i.h.geometry hx1) him hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨Cap, hCap, bap⟩ := direction_bound (A := P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_right i.h.geometry hx1) hip hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨Ccm, hCcm, bcm⟩ := (left_correction i.h i.hE (i.hx.of_le h23) (i.hum.of_le h23)
    i.hAm i.hfm i.pAm i.pfm).2.2.1
  obtain ⟨Ccp, hCcp, bcp⟩ := (right_correction i.h i.hE (i.hx.of_le h23) (i.hup.of_le h23)
    i.hAp i.hfp i.pAp i.pfp).2.2.1
  obtain ⟨Cvm, hCvm, bvm⟩ := r7_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Crm, hCrm, brm⟩ := r8_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i

  obtain ⟨G1L, hG1L, bG1L⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_left i.h.geometry hx1) him hdm i.pAm i.hAm (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨G2L, hG2L, bG2L⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_left i.h.geometry hx1) him hdm i.pAm i.hAm (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨G3L, hG3L, bG3L⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_left i.h.geometry hx1) him hdm i.pAm i.hAm (0, 1)
  obtain ⟨G1R, hG1R, bG1R⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_right i.h.geometry hx1) hip hdp i.pAp i.hAp (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨G2R, hG2R, bG2R⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_right i.h.geometry hx1) hip hdp i.pAp i.hAp (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨G3R, hG3R, bG3R⟩ := Gv_three_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (uniqueDiff_right i.h.geometry hx1) hip hdp i.pAp i.hAp (0, 1)

  let M₀ : ℝ := Ce + Ce' + Cx + Cxx + Cq + Csm + Csp + Cam + Cap + Ccm + Ccp + Cvm + Crm
    + G1L + G2L + G3L + G1R + G2R + G3R + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; linarith
  have hM₀0 : (0 : ℝ) ≤ M₀ := by linarith
  let N : ℝ := max M₀ (M₀ * (3 * M₀ + 1))
  have hN1 : 1 ≤ N := le_trans hM₀1 (le_max_left _ _)
  have hNM : M₀ ≤ N := le_max_left _ _
  have hNd : M₀ * (3 * M₀ + 1) ≤ N := le_max_right _ _
  have leM : ∀ c ∈ ({Ce, Ce', Cx, Cxx, Cq, Csm, Csp, Cam, Cap, Ccm, Ccp, Cvm, Crm,
      G1L, G2L, G3L, G1R, G2R, G3R} : Finset ℝ), c ≤ M₀ := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [M₀] <;> linarith
  have hq : ∀ t ξ, ξ ≤ 0 → |deriv (Qm ξ) t| ≤ M₀ := by
    intro t ξ hξ
    have h := (hdt t ξ).1 hξ
    have hexp : Real.exp (-lam * |ξ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ, hlam])
    have : |deriv (Qm ξ) t| ≤ Cq := h.trans (by nlinarith only [hCq, hexp])
    exact this.trans (leM _ (by simp))
  have hq' : ∀ t ξ, 0 ≤ ξ → |deriv (Qp ξ) t| ≤ M₀ := by
    intro t ξ hξ
    have h := (hdt t ξ).2 hξ
    have hexp : Real.exp (-lam * |ξ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ, hlam])
    have : |deriv (Qp ξ) t| ≤ Cq := h.trans (by nlinarith only [hCq, hexp])
    exact this.trans (leM _ (by simp))
  refine ⟨2 * N * N + 3 * N, by positivity, fun t => ⟨?_, ?_⟩⟩
  · intro ξ hξ
    have hpt : (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)) ∈
        box P.stateLo P.stateHi E (leftClosed P.x0) := by
      have hlo : P.stateLo ≤ φm (P.x0 t) t := (i.h.range_m (P.x0 t, t) (him t)).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi := (i.h.range_p (P.x0 t, t) (hip t)).2
      obtain ⟨lo, up⟩ := (q.L t).amplitude ξ hξ
      exact ⟨⟨⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval t).2, hhi]⟩,
        (i.h.geometry.interface_inside t).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
    have hy : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := hpt.1.1
    have hE1 : |deriv (fun s => φm (P.x0 s) s) t| ≤ M₀ := (be t).trans (leM _ (by simp))
    have hX : |deriv P.x0 t| ≤ M₀ := (bx t).trans (leM _ (by simp))
    have d1 := ddir_linear_bound (P := P) (E := E) (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
      (v := (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG1L _ hy t).1.trans (leM _ (by simp)))
      ((bG1L _ hy t).2.1.trans (leM _ (by simp)))
      ((bG1L _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq t ξ hξ) hX
    have d2 := ddir_linear_bound (P := P) (E := E) (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
      (v := (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG2L _ hy t).1.trans (leM _ (by simp)))
      ((bG2L _ hy t).2.1.trans (leM _ (by simp)))
      ((bG2L _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq t ξ hξ) hX
    have d3 := ddir_linear_bound (P := P) (E := E) (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
      (v := (0, 1)) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG3L _ hy t).1.trans (leM _ (by simp)))
      ((bG3L _ hy t).2.1.trans (leM _ (by simp)))
      ((bG3L _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq t ξ hξ) hX
    have hdc : |dVm P E φm t| ≤ M₀ := by
      have hid : dVm P E φm t = deriv (fun s => Vm P E φm s) t :=
        ((left_Vm_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv).symm
      rw [hid]
      exact (bvm t).1.trans (leM _ (by simp))
    have hrt : |rate P E P.Am P.fm (leftClosed P.x0) φm t| ≤ M₀ := by
      have hid : rate P E P.Am P.fm (leftClosed P.x0) φm t =
          deriv (fun s => traceS P.Am P.fm P.x0 φm s) t :=
        ((left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv).symm
      rw [hid]
      exact (brm t).1.trans (leM _ (by simp))
    exact rateB_bound_generic (P := P) (E := E) (A := P.Am) (f := P.fm) (φ := φm) (Q := Qm)
      (D := leftClosed P.x0) (corr := Vm P E φm) (dcorr := dVm P E φm) (ξ := ξ) (t := t) (N := N) hN1
      ((bsm t).trans ((leM _ (by simp)).trans hNM)) ((bam _ hy t).trans ((leM _ (by simp)).trans hNM))
      (d1.trans hNd) (d2.trans hNd) (d3.trans hNd)
      (by simpa only [Vm, traceV] using (bcm t).trans ((leM _ (by simp)).trans hNM)) (hdc.trans hNM) (hrt.trans hNM)
      ((bxx t).trans ((leM _ (by simp)).trans hNM))
  · intro ξ hξ
    have hpt : (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)) ∈
        box P.stateLo P.stateHi E (rightClosed P.x0) := by
      have hlo : P.stateLo ≤ φp (P.x0 t) t := (i.h.range_p (P.x0 t, t) (hip t)).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi := (i.h.range_p (P.x0 t, t) (hip t)).2
      obtain ⟨lo, up⟩ := (q.R t).amplitude ξ hξ
      have hmem : P.stateLo ≤ φp (P.x0 t) t + Qp ξ t ∧ φp (P.x0 t) t + Qp ξ t ≤ P.stateHi :=
        ⟨by linarith only [(i.h.range_m (P.x0 t, t) (him t)).1, (i.tr.in_interval t).1, lo],
         by linarith only [up, hhi]⟩
      exact ⟨⟨hmem, le_rfl, (i.h.geometry.interface_inside t).2.le⟩, le_rfl, i.hE.le⟩
    have hy : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := hpt.1.1
    have hE1 : |deriv (fun s => φp (P.x0 s) s) t| ≤ M₀ := (bep t).trans (leM _ (by simp))
    have hX : |deriv P.x0 t| ≤ M₀ := (bx t).trans (leM _ (by simp))
    have d1 := ddir_linear_bound (P := P) (E := E) (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
      (v := (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG1R _ hy t).1.trans (leM _ (by simp)))
      ((bG1R _ hy t).2.1.trans (leM _ (by simp)))
      ((bG1R _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq' t ξ hξ) hX
    have d2 := ddir_linear_bound (P := P) (E := E) (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
      (v := (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG2R _ hy t).1.trans (leM _ (by simp)))
      ((bG2R _ hy t).2.1.trans (leM _ (by simp)))
      ((bG2R _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq' t ξ hξ) hX
    have d3 := ddir_linear_bound (P := P) (E := E) (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
      (v := (0, 1)) (ξ := ξ) (t := t) hM₀0 hpt
      ((bG3R _ hy t).1.trans (leM _ (by simp)))
      ((bG3R _ hy t).2.1.trans (leM _ (by simp)))
      ((bG3R _ hy t).2.2.trans (leM _ (by simp)))
      hE1 (hq' t ξ hξ) hX
    have hdc : |dVp P E φp t| ≤ M₀ := by
      have hid : dVp P E φp t = deriv (fun s => Vp P E φp s) t :=
        ((right_Vp_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv).symm
      rw [hid]
      exact (bvm t).2.trans (leM _ (by simp))
    have hrt : |rate P E P.Ap P.fp (rightClosed P.x0) φp t| ≤ M₀ := by
      have hid : rate P E P.Ap P.fp (rightClosed P.x0) φp t =
          deriv (fun s => traceS P.Ap P.fp P.x0 φp s) t :=
        ((right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv).symm
      rw [hid]
      exact (brm t).2.trans (leM _ (by simp))
    exact rateB_bound_generic (P := P) (E := E) (A := P.Ap) (f := P.fp) (φ := φp) (Q := Qp)
      (D := rightClosed P.x0) (corr := Vp P E φp) (dcorr := dVp P E φp) (ξ := ξ) (t := t) (N := N) hN1
      ((bsp t).trans ((leM _ (by simp)).trans hNM)) ((bap _ hy t).trans ((leM _ (by simp)).trans hNM))
      (d1.trans hNd) (d2.trans hNd) (d3.trans hNd)
      (by simpa only [Vp, traceV] using (bcp t).trans ((leM _ (by simp)).trans hNM)) (hdc.trans hNM) (hrt.trans hNM)
      ((bxx t).trans ((leM _ (by simp)).trans hNM))
set_option maxHeartbeats 2000000 in
theorem bHasDerivTarget_proved (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) :
    BHasDerivTarget P φm φp Qm Qp p₀ E := by
  intro i q
  obtain ⟨Kv, hKv, bv⟩ := coefB_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  obtain ⟨Kd, hKd, bd⟩ := rateB_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  refine ⟨max Kv Kd, le_trans hKv (le_max_left _ _), fun t => ⟨?_, ?_⟩⟩
  · intro ξ hξ
    have h1 : |coefBL P E φm Qm ξ t| ≤ Kv * (1 + |ξ|) := (bv t).1 ξ hξ
    have h2 : |deriv (fun s => coefBL P E φm Qm ξ s) t| ≤ max Kv Kd * (1 + |ξ|) := by
      have hid : deriv (fun s => coefBL P E φm Qm ξ s) t =
          rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t :=
        (coefBL_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
      rw [hid]
      exact ((bd t).1 ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact ⟨⟨_, coefBL_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ⟩,
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h2⟩
  · intro ξ hξ
    have h1 : |coefBR P E φp Qp ξ t| ≤ Kv * (1 + |ξ|) := (bv t).2 ξ hξ
    have h2 : |deriv (fun s => coefBR P E φp Qp ξ s) t| ≤ max Kv Kd * (1 + |ξ|) := by
      have hid : deriv (fun s => coefBR P E φp Qp ξ s) t =
          rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t :=
        (coefBR_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
      rw [hid]
      exact ((bd t).2 ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact ⟨⟨_, coefBR_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ⟩,
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h2⟩
end DiplomPhysical.Pullback.ProtoR6C
