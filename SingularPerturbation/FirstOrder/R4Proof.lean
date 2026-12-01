import SingularPerturbation.FirstOrder.R4Move

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.ProtoR4
namespace DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR4Move
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem r4_proved (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) :
    R4Statement P φm φp Qm Qp p₀ E := by
  intro i q

  obtain ⟨κ₀, hκ₀, dec⟩ := physical_profile_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Cd, hCd, lam, hlam, dtd⟩ := physical_dt_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr q.L q.R q.pm q.pp i.ph
  obtain ⟨Kf, hKf, fbd⟩ := physical_forcing_bound i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2

  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have hAm3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => P.Am p.1 (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) := sampled_Am_c3 i
  have hAp3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => P.Ap p.1 (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) := sampled_Ap_c3 i
  have hAm1 := hAm3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hAp1 := hAp3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)

  have hiM : ∀ t, (P.x0 t, t) ∈ leftClosed P.x0 := fun t =>
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hiP : ∀ t, (P.x0 t, t) ∈ rightClosed P.x0 := fun t =>
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have rangeM : ∀ s, P.stateLo ≤ φm (P.x0 s) s ∧ φm (P.x0 s) s ≤ P.stateHi :=
    fun s => i.h.range_m _ (hiM s)
  have rangeP : ∀ s, P.stateLo ≤ φp (P.x0 s) s ∧ φp (P.x0 s) s ≤ P.stateHi :=
    fun s => i.h.range_p _ (hiP s)

  have hperM : ∀ y ∈ Icc P.stateLo P.stateHi,
      Function.Periodic (fun t => P.Am y (P.x0 t) t 0) P.T := fun y hy t => by
    show P.Am y (P.x0 (t + P.T)) (t + P.T) 0 = P.Am y (P.x0 t) t 0
    rw [i.h.geometry.interface_periodic t]
    exact i.ip.1 y hy t
  have hperP : ∀ y ∈ Icc P.stateLo P.stateHi,
      Function.Periodic (fun t => P.Ap y (P.x0 t) t 0) P.T := fun y hy t => by
    show P.Ap y (P.x0 (t + P.T)) (t + P.T) 0 = P.Ap y (P.x0 t) t 0
    rw [i.h.geometry.interface_periodic t]
    exact i.ip.2 y hy t
  obtain ⟨Mm, hMm, bMm⟩ := phase_bound (F := fun y t => P.Am y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos hAm3.continuousOn hperM
  obtain ⟨Mp, hMp, bMp⟩ := phase_bound (F := fun y t => P.Ap y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos hAp3.continuousOn hperP
  let M : ℝ := max Mm Mp
  have hM : 0 ≤ M := hMm.trans (le_max_left _ _)

  let κ : ℝ := min lam κ₀
  have hκ : 0 < κ := by dsimp only [κ]; exact lt_min hlam hκ₀
  have hklam : κ ≤ lam := by dsimp only [κ]; exact min_le_left _ _
  have hκκ₀ : κ ≤ κ₀ := by dsimp only [κ]; exact min_le_right _ _
  have hD : 0 ≤ P.stateHi - P.stateLo := by linarith
  let C : ℝ := M * Cd + Kf * (P.stateHi - P.stateLo) + 1
  have hC : 0 < C := by
    have h1 : 0 ≤ M * Cd := mul_nonneg hM hCd.le
    have h2 : 0 ≤ Kf * (P.stateHi - P.stateLo) := mul_nonneg hKf hD
    dsimp only [C]
    linarith
  refine ⟨C, hC, κ, hκ, fun t => ⟨?_, ?_⟩⟩
  ·
    intro ξ hξ
    have emem : ∀ s, φm (P.x0 s) s ∈ Icc P.stateLo P.stateHi := fun s => rangeM s
    have rumem : ∀ s, φm (P.x0 s) s + Qm ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      obtain ⟨hpos, hz⟩ := (q.L s).amplitude ξ hξ
      have hpr := i.tr.in_interval s
      exact ⟨by linarith [(rangeM s).1, hpos], by linarith [hpr.2, (rangeP s).2, hz]⟩
    have hed : HasDerivAt (fun s => φm (P.x0 s) s) (deriv (fun s => φm (P.x0 s) s) t) t :=
      ((left_trace_c3 i.h i.hx i.sAm i.sfm i.hum).differentiable
        (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
    have hseg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2
      i.tr q.L q.R
    have hqd : HasDerivAt (fun s => Qm ξ s) (deriv (fun s => Qm ξ s) t) t :=
      ((endpoint_time_c1 (Q := Qm) (X := ξ) (hseg.1 ξ hξ)).differentiable
        (by norm_num : (1 : ℕ∞ω) ≠ 0) t).hasDerivAt

    have hud := hed.add hqd
    have hF := moving_endpoint_hasDerivAt (l := P.stateLo) (r := P.stateHi)
      (f := fun v s => P.Am v (P.x0 s) s 0) hl hAm1 emem rumem hed hud

    have hG : ∀ s, deriv (fun z => Qm z s) ξ
        = ∫ v in φm (P.x0 s) s..(φm (P.x0 s) s + Qm ξ s), P.Am v (P.x0 s) s 0 := by
      intro s
      have h := ((q.L s).first_integral ξ hξ).deriv
      simpa only [Diplom.FF] using h
    have hGd : HasDerivAt (fun s => deriv (fun z => Qm z s) ξ)
        (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
            * (deriv (fun s => φm (P.x0 s) s) t + deriv (fun s => Qm ξ s) t)
          - P.Am (φm (P.x0 t) t) (P.x0 t) t 0 * deriv (fun s => φm (P.x0 s) s) t
          + ∫ v in φm (P.x0 t) t..(φm (P.x0 t) t + Qm ξ t),
              deriv (fun s => P.Am v (P.x0 s) s 0) t) t :=
      hF.congr_of_eventuallyEq (Eventually.of_forall fun s => hG s)
    have hval : (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
            * (deriv (fun s => φm (P.x0 s) s) t + deriv (fun s => Qm ξ s) t)
          - P.Am (φm (P.x0 t) t) (P.x0 t) t 0 * deriv (fun s => φm (P.x0 s) s) t
          + ∫ v in φm (P.x0 t) t..(φm (P.x0 t) t + Qm ξ t),
              deriv (fun s => P.Am v (P.x0 s) s 0) t)
        = mixedLevel P.Am P.x0 φm Qm ξ t := by
      dsimp only [mixedLevel]
      ring
    refine ⟨?_, ?_⟩
    · rwa [hval] at hGd
    ·
      have hbM : |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0| ≤ M :=
        (bMm _ (rumem t) t).trans (le_max_left _ _)
      have hbq : |deriv (fun s => Qm ξ s) t| ≤ Cd * Real.exp (-lam * |ξ|) := (dtd t ξ).1 hξ
      have hbQ : |Qm ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ₀ * |ξ|) := by
        have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 ξ hξ
        have hexp : Real.exp (-κ₀ * |ξ|) = Real.exp (κ₀ * ξ) := by
          rw [abs_of_nonpos hξ]
          congr 1
          ring
        rw [hexp]
        exact h
      have hbF : |forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
          (φm (P.x0 t) t + Qm ξ t)| ≤ Kf * |Qm ξ t| := by
        have h := (fbd t (φm (P.x0 t) t + Qm ξ t) (rumem t)).1
        simpa only [add_sub_cancel_left] using h
      have hforce : mixedLevel P.Am P.x0 φm Qm ξ t
          = P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 * deriv (fun s => Qm ξ s) t
            + forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
                (φm (P.x0 t) t + Qm ξ t) := by
        have hfr := (frozen_endpoint_hasDerivAt (l := P.stateLo) (r := P.stateHi)
          (f := fun v s => P.Am v (P.x0 s) s 0) hl hAm1 (emem t) (rumem t) t).deriv
        dsimp only [mixedLevel, forcing, Diplom.FF]
        rw [hfr]
        ring
      calc |mixedLevel P.Am P.x0 φm Qm ξ t|
          = |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 * deriv (fun s => Qm ξ s) t
              + forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
                  (φm (P.x0 t) t + Qm ξ t)| := by rw [hforce]
        _ ≤ |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0| * |deriv (fun s => Qm ξ s) t|
              + |forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
                  (φm (P.x0 t) t + Qm ξ t)| := by
            calc |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 * deriv (fun s => Qm ξ s) t
                  + forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
                      (φm (P.x0 t) t + Qm ξ t)|
                ≤ |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 * deriv (fun s => Qm ξ s) t|
                  + |forcing (fun y z => P.Am y (P.x0 z) z 0) (fun s => φm (P.x0 s) s) t
                      (φm (P.x0 t) t + Qm ξ t)| := abs_add_le _ _
              _ = _ := by rw [abs_mul]
        _ ≤ M * (Cd * Real.exp (-lam * |ξ|))
              + Kf * ((P.stateHi - P.stateLo) * Real.exp (-κ₀ * |ξ|)) := by
            apply add_le_add
            · exact mul_le_mul hbM hbq (abs_nonneg _) hM
            · exact hbF.trans (mul_le_mul_of_nonneg_left hbQ hKf)
        _ = (M * Cd) * Real.exp (-lam * |ξ|) + (Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ₀ * |ξ|) := by
            ring
        _ ≤ (M * Cd) * Real.exp (-κ * |ξ|) + (Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ * |ξ|) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg ξ, hklam])) (by positivity)
            · exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg ξ, hκκ₀])) (by positivity)
        _ = (M * Cd + Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ * |ξ|) := by ring
        _ ≤ C * Real.exp (-κ * |ξ|) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp only [C]
            linarith
  ·
    intro ξ hξ
    have epmem : ∀ s, φp (P.x0 s) s ∈ Icc P.stateLo P.stateHi := fun s => rangeP s
    have rupem : ∀ s, φp (P.x0 s) s + Qp ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      obtain ⟨hz, hzneg⟩ := (q.R s).amplitude ξ hξ
      have hpr := i.tr.in_interval s
      exact ⟨by linarith [hpr.1, (rangeM s).1, hz], by linarith [(rangeP s).2, hzneg]⟩
    have hed : HasDerivAt (fun s => φp (P.x0 s) s) (deriv (fun s => φp (P.x0 s) s) t) t :=
      ((right_trace_c3 i.h i.hx i.sAp i.sfp i.hup).differentiable
        (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
    have hseg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2
      i.tr q.L q.R
    have hqd : HasDerivAt (fun s => Qp ξ s) (deriv (fun s => Qp ξ s) t) t :=
      ((endpoint_time_c1 (Q := Qp) (X := ξ) (hseg.2 ξ hξ)).differentiable
        (by norm_num : (1 : ℕ∞ω) ≠ 0) t).hasDerivAt
    have hud := hed.add hqd
    have hF := moving_endpoint_hasDerivAt (l := P.stateLo) (r := P.stateHi)
      (f := fun v s => P.Ap v (P.x0 s) s 0) hl hAp1 epmem rupem hed hud
    have hG : ∀ s, deriv (fun z => Qp z s) ξ
        = ∫ v in φp (P.x0 s) s..(φp (P.x0 s) s + Qp ξ s), P.Ap v (P.x0 s) s 0 := by
      intro s
      have h := ((q.R s).first_integral ξ hξ).deriv
      simpa only [Diplom.FF] using h
    have hGd : HasDerivAt (fun s => deriv (fun z => Qp z s) ξ)
        (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            * (deriv (fun s => φp (P.x0 s) s) t + deriv (fun s => Qp ξ s) t)
          - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 * deriv (fun s => φp (P.x0 s) s) t
          + ∫ v in φp (P.x0 t) t..(φp (P.x0 t) t + Qp ξ t),
              deriv (fun s => P.Ap v (P.x0 s) s 0) t) t :=
      hF.congr_of_eventuallyEq (Eventually.of_forall fun s => hG s)
    have hval : (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            * (deriv (fun s => φp (P.x0 s) s) t + deriv (fun s => Qp ξ s) t)
          - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 * deriv (fun s => φp (P.x0 s) s) t
          + ∫ v in φp (P.x0 t) t..(φp (P.x0 t) t + Qp ξ t),
              deriv (fun s => P.Ap v (P.x0 s) s 0) t)
        = mixedLevel P.Ap P.x0 φp Qp ξ t := by
      dsimp only [mixedLevel]
      ring
    refine ⟨?_, ?_⟩
    · rwa [hval] at hGd
    · have hbM : |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0| ≤ M :=
        (bMp _ (rupem t) t).trans (le_max_right _ _)
      have hbq : |deriv (fun s => Qp ξ s) t| ≤ Cd * Real.exp (-lam * |ξ|) := (dtd t ξ).2 hξ
      have hbQ : |Qp ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ₀ * |ξ|) := by
        have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 ξ hξ
        rw [abs_of_nonneg hξ]
        exact h
      have hbF : |forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
          (φp (P.x0 t) t + Qp ξ t)| ≤ Kf * |Qp ξ t| := by
        have h := (fbd t (φp (P.x0 t) t + Qp ξ t) (rupem t)).2
        simpa only [add_sub_cancel_left] using h
      have hforce : mixedLevel P.Ap P.x0 φp Qp ξ t
          = P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 * deriv (fun s => Qp ξ s) t
            + forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
                (φp (P.x0 t) t + Qp ξ t) := by
        have hfr := (frozen_endpoint_hasDerivAt (l := P.stateLo) (r := P.stateHi)
          (f := fun v s => P.Ap v (P.x0 s) s 0) hl hAp1 (epmem t) (rupem t) t).deriv
        dsimp only [mixedLevel, forcing, Diplom.FF]
        rw [hfr]
        ring
      calc |mixedLevel P.Ap P.x0 φp Qp ξ t|
          = |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 * deriv (fun s => Qp ξ s) t
              + forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
                  (φp (P.x0 t) t + Qp ξ t)| := by rw [hforce]
        _ ≤ |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0| * |deriv (fun s => Qp ξ s) t|
              + |forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
                  (φp (P.x0 t) t + Qp ξ t)| := by
            calc |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 * deriv (fun s => Qp ξ s) t
                  + forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
                      (φp (P.x0 t) t + Qp ξ t)|
                ≤ |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 * deriv (fun s => Qp ξ s) t|
                  + |forcing (fun y z => P.Ap y (P.x0 z) z 0) (fun s => φp (P.x0 s) s) t
                      (φp (P.x0 t) t + Qp ξ t)| := abs_add_le _ _
              _ = _ := by rw [abs_mul]
        _ ≤ M * (Cd * Real.exp (-lam * |ξ|))
              + Kf * ((P.stateHi - P.stateLo) * Real.exp (-κ₀ * |ξ|)) := by
            apply add_le_add
            · exact mul_le_mul hbM hbq (abs_nonneg _) hM
            · exact hbF.trans (mul_le_mul_of_nonneg_left hbQ hKf)
        _ = (M * Cd) * Real.exp (-lam * |ξ|) + (Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ₀ * |ξ|) := by
            ring
        _ ≤ (M * Cd) * Real.exp (-κ * |ξ|) + (Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ * |ξ|) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg ξ, hklam])) (by positivity)
            · exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg ξ, hκκ₀])) (by positivity)
        _ = (M * Cd + Kf * (P.stateHi - P.stateLo)) * Real.exp (-κ * |ξ|) := by ring
        _ ≤ C * Real.exp (-κ * |ξ|) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp only [C]
            linarith
end DiplomPhysical.Pullback.ProtoR4Proof
