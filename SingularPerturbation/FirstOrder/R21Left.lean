import SingularPerturbation.FirstOrder.R20Final

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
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
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
open DiplomPhysical.Pullback.ProtoR17
open DiplomPhysical.Pullback.ProtoR17b
open DiplomPhysical.Pullback.ProtoR17e
open DiplomPhysical.Pullback.ProtoR18
open DiplomPhysical.Pullback.ProtoR19
open DiplomPhysical.Pullback.ProtoR20
namespace DiplomPhysical.Pullback.ProtoR21
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 8000000 in
theorem left_integral_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ A > 0, ∃ lam > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |∫ s in (0:ℝ)..r,
          (leftK P φm Qm s r t
                * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
              * tailFlux (fun w => Hm P E φm Qm (-w) t) s
            + leftK P φm Qm s r t
                * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))|
        ≤ A * Real.exp (-lam * r) := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C', hC', kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨Mm, hMm, bMm⟩ := phase_bound (F := fun y t => P.Am y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Am_c3 i).continuousOn (by
      intro y hy t
      show P.Am y (P.x0 (t + P.T)) (t + P.T) 0 = P.Am y (P.x0 t) t 0
      rw [i.h.geometry.interface_periodic t]
      exact i.ip.1 y hy t)
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Ck, hCk, μk, hμk, hKbd⟩ := left_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  set Ck0 : ℝ := Real.exp ((Mm + μ0) * R) with hCk0
  set ν : ℝ := min μ0 (μk / 2) with hν
  set η : ℝ := min kB kD with hη
  set lam : ℝ := min (ν / 2) η with hlam
  have hν0 : 0 < ν := by rw [hν]; exact lt_min hμ0 (by linarith)
  have hνμ0 : ν ≤ μ0 := (min_le_left _ _)
  have hνμk2 : ν ≤ μk / 2 := (min_le_right _ _)
  have hηkB : η ≤ kB := (min_le_left _ _)
  have hηkD : η ≤ kD := (min_le_right _ _)
  have hlam0 : 0 < lam := by rw [hlam]; exact lt_min (by linarith) (by positivity)
  have hlamν : lam < ν := by
    rw [hlam]; nlinarith [min_le_left (ν/2) η, hν0]
  have hlamη : lam ≤ η := (min_le_right _ _)
  have hlamkB : lam ≤ kB := hlamη.trans hηkB
  have hlamkD : lam ≤ kD := hlamη.trans hηkD
  have hcap : ∀ t' z, 0 ≤ z → -layerA P.Am P.x0 φm Qm (-z) t' ≤ Mm := by
    intro t' z hz
    obtain ⟨hz1, hz2⟩ := (q.L t').amplitude (-z) (by linarith)
    have hpr := i.tr.in_interval t'
    have hrm := i.h.range_m (P.x0 t', t') ⟨(i.h.geometry.interface_inside t').1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t', t') ⟨le_rfl, (i.h.geometry.interface_inside t').2.le⟩
    have hstate : φm (P.x0 t') t' + Qm (-z) t' ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hpr.1, hrm.1, hz1], by linarith [hz2, hpr.2, hrp.2]⟩
    have hb : -Mm ≤ layerA P.Am P.x0 φm Qm (-z) t' := (abs_le.mp (bMm _ hstate t')).1
    linarith
  have htail : ∀ t' z, R ≤ z → -layerA P.Am P.x0 φm Qm (-z) t' ≤ -μ0 := by
    intro t' z hz
    have h : μ0 ≤ layerA P.Am P.x0 φm Qm (-z) t' :=
      (sgn t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-z)
        (by linarith)
    linarith
  have hbj : ContinuousOn (Function.uncurry (layerA P.Am P.x0 φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcontHj : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici 0 ×ˢ univ) := by
    refine ((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont).comp
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_
    intro p hp
    exact ⟨show -p.1 ≤ 0 by linarith [show (0:ℝ) ≤ p.1 from hp.1], hp.2⟩
  have hperH : ∀ y ≥ 0, Function.Periodic (fun v => Hm P E φm Qm (-y) v) P.T :=
    fun y hy =>
      (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per (-y)
        (neg_nonpos.mpr hy)
  have hGbd : ∀ t' x, 0 ≤ x → |Hm P E φm Qm (-x) t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-x)
      (by linarith)
    rw [abs_neg, abs_of_nonneg hx] at h
    exact h
  have hGderbd : ∀ t' x, 0 ≤ x →
      |deriv (fun v => Hm P E φm Qm (-x) v) t'| ≤ C' * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').1 (-x) (by linarith)
    rw [abs_neg, abs_of_nonneg hx] at h
    exact h
  refine ⟨(Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD)) / (ν - lam), ?_, lam, hlam0,
    fun r hr t => ?_⟩
  · have hd : 0 < ν - lam := by linarith
    positivity
  have hpt : ∀ s ∈ uIcc 0 r,
      ‖(leftK P φm Qm s r t
            * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
          * tailFlux (fun w => Hm P E φm Qm (-w) t) s
        + leftK P φm Qm s r t
            * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))‖
      ≤ (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
        * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)) := by
    intro s hs
    have hs' : s ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hs
    have hu : 0 ≤ r - s := by linarith [hs'.1, hs'.2]
    have hKt : |deriv (fun t'' => leftK P φm Qm s r t'') t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by
      have h := hKbd s r hs'.1 hs'.2 t
      have habs := absorb_linear hμk (r - s)
      have hle : (r - s) * Real.exp (-μk * (r - s))
          ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by
        have h1 : (r - s) * Real.exp (-μk * (r - s))
            ≤ (1 + |r - s|) * Real.exp (-μk * |r - s|) := by
          rw [abs_of_nonneg hu]
          nlinarith [Real.exp_pos (-μk * (r - s)), hu]
        calc (r - s) * Real.exp (-μk * (r - s))
            ≤ (1 + |r - s|) * Real.exp (-μk * |r - s|) := h1
          _ ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * |r - s|) := habs
          _ = (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by rw [abs_of_nonneg hu]
      calc |deriv (fun t'' => leftK P φm Qm s r t'') t|
          ≤ Ck * (r - s) * Real.exp (-μk * (r - s)) := h
        _ = Ck * ((r - s) * Real.exp (-μk * (r - s))) := by ring
        _ ≤ Ck * ((1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s))) :=
            mul_le_mul_of_nonneg_left hle hCk.le
        _ = Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by ring
    have hKt' : |deriv (fun t'' => leftK P φm Qm s r t'') t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s)) := by
      refine hKt.trans ?_
      have he : Real.exp (-(μk / 2) * (r - s)) ≤ Real.exp (-ν * (r - s)) := by
        apply Real.exp_le_exp.mpr; nlinarith [hu, hνμk2]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have hKv : |leftK P φm Qm s r t| ≤ Ck0 * Real.exp (-ν * (r - s)) := by
      have hbcont : ContinuousOn (fun z => -layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
        refine ((hbj.comp (f := fun z : ℝ => (-z, t))
          ((continuous_id.neg).prodMk continuous_const).continuousOn) ?_).neg
        intro z hz
        exact ⟨show -z ≤ 0 by linarith [show (0:ℝ) ≤ z from hz], trivial⟩
      have h := kernel_bound hbcont hMm hμ0.le hR.le (fun z hz => hcap t z hz)
        (fun z hz => htail t z hz) hs'.1 hs'.2
      have he : Real.exp (-μ0 * (r - s)) ≤ Real.exp (-ν * (r - s)) := by
        apply Real.exp_le_exp.mpr; nlinarith [hu, hνμ0]
      have hpos : 0 ≤ leftK P φm Qm s r t := (Real.exp_pos _).le
      rw [abs_of_nonneg hpos, hCk0]
      exact h.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    have hg : |tailFlux (fun w => Hm P E φm Qm (-w) t) s| ≤ B / kB * Real.exp (-η * s) := by
      have h := (family_flux (H := fun x v => Hm P E φm Qm (-x) v) hcontHj hkB hGbd hperH).2.2
        t s hs'.1
      have he : Real.exp (-kB * s) ≤ Real.exp (-η * s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hs'.1, hηkB]
      exact h.2.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hgt : |-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t)|
        ≤ C' / kD * Real.exp (-η * s) := by
      have hflux : HasDerivAt (fun t' => tailFlux (fun w => Hm P E φm Qm (-w) t') s)
          (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t)) t :=
        tailFlux_hasDerivAt (H := fun x v => Hm P E φm Qm (-x) v) (r := s) (B := B) (B' := C')
          (k := kB) (k' := kD) (hcontHj.mono (fun p hp => ⟨hs'.1.trans hp.1, hp.2⟩))
          (by
            intro x v hx
            have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              i q (r4_proved P φm φp Qm Qp p₀ E) (-x) v (by linarith [hs'.1.trans hx])
            simpa only [h.deriv] using h)
          (fun v x hx => hGbd v x (hs'.1.trans hx)) (fun v x hx => hGderbd v x (hs'.1.trans hx))
          hkB hkD t
      have h := tailFlux_deriv_bound (H := fun x v => Hm P E φm Qm (-x) v) (B := B) (B' := C')
        (k := kB) (k' := kD) (r := s)
        (hcontHj.mono (fun p hp => ⟨hs'.1.trans hp.1, hp.2⟩))
        (by
          intro x v hx
          have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            i q (r4_proved P φm φp Qm Qp p₀ E) (-x) v (by linarith [hs'.1.trans hx])
          simpa only [h.deriv] using h)
        (fun v x hx => hGbd v x (hs'.1.trans hx)) (fun v x hx => hGderbd v x (hs'.1.trans hx))
        hkB hkD t
      rw [hflux.deriv] at h
      have he : Real.exp (-kD * s) ≤ Real.exp (-η * s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hs'.1, hηkD]
      exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hKteq : deriv (fun t'' => leftK P φm Qm s r t'') t
        = leftK P φm Qm s r t
            * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t :=
      (left_kernel_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) i q (s := s) (r := r) hs'.1 hs'.2 t).deriv
    have hKt'' : |leftK P φm Qm s r t
        * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s)) := by
      rw [← hKteq]
      exact hKt'
    have h1 : |(leftK P φm Qm s r t
          * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
        * tailFlux (fun w => Hm P E φm Qm (-w) t) s|
        ≤ (Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s))) * (B / kB * Real.exp (-η * s)) := by
      rw [abs_mul]
      exact mul_le_mul hKt'' hg (abs_nonneg _) (by positivity)
    have h2 : |leftK P φm Qm s r t
        * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))|
        ≤ (Ck0 * Real.exp (-ν * (r - s))) * (C' / kD * Real.exp (-η * s)) := by
      rw [abs_mul]
      exact mul_le_mul hKv hgt (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    calc |(leftK P φm Qm s r t
            * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
            * tailFlux (fun w => Hm P E φm Qm (-w) t) s
          + leftK P φm Qm s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))|
        ≤ (Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s))) * (B / kB * Real.exp (-η * s))
            + (Ck0 * Real.exp (-ν * (r - s))) * (C' / kD * Real.exp (-η * s)) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
            * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s => (leftK P φm Qm s r t
          * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
        * tailFlux (fun w => Hm P E φm Qm (-w) t) s
      + leftK P φm Qm s r t * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t)))
    (g := fun s => (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
        * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)))
    hr (Filter.Eventually.of_forall (fun s hs => by
      have hs' : s ∈ Ioc 0 r := by
        simpa only [min_eq_left hr, max_eq_right hr] using hs
      refine hpt s ⟨?_, ?_⟩
      · rw [min_eq_left hr]; exact hs'.1.le
      · rw [max_eq_right hr]; exact hs'.2))
    ((by fun_prop : Continuous (fun s => (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
        * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)))).intervalIntegrable _ _)
  rw [Real.norm_eq_abs] at hint
  refine hint.trans ?_
  have hP : (0:ℝ) ≤ Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD) := by positivity
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (convolution_bound hr hlamν hlamη) hP).trans ?_
  have hd : (0:ℝ) < ν - lam := by linarith
  field_simp
  linarith
set_option maxHeartbeats 8000000 in
theorem left_uniform_decay_neg (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ lam > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) (-r) t') t|
        ≤ C * Real.exp (-lam * r) := by
  obtain ⟨Mm, hMm, bMm⟩ := phase_bound (F := fun y t => P.Am y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Am_c3 i).continuousOn (by
      intro y hy t'
      show P.Am y (P.x0 (t' + P.T)) (t' + P.T) 0 = P.Am y (P.x0 t') t' 0
      rw [i.h.geometry.interface_periodic t']
      exact i.ip.1 y hy t')
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Ck, hCk, μk, hμk, hKbd⟩ := left_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨D0, hD0, bd0⟩ := dMinus_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q
  obtain ⟨D1, hD1, bd1⟩ := dMinus_deriv_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm)
    (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨A, hA, lam0, hlam0, hint⟩ := left_integral_decay (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  set Ck0 : ℝ := Real.exp ((Mm + μ0) * R) with hCk0
  set lam : ℝ := min lam0 (min μ0 (μk / 2)) with hlamdef
  have hlampos : 0 < lam := by
    rw [hlamdef]; exact lt_min hlam0 (lt_min hμ0 (by linarith))
  have hlam_lam0 : lam ≤ lam0 := (min_le_left _ _)
  have hlamμ0 : lam ≤ μ0 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamμk : lam ≤ μk / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcap : ∀ t' z, 0 ≤ z → -layerA P.Am P.x0 φm Qm (-z) t' ≤ Mm := by
    intro t' z hz
    obtain ⟨hz1, hz2⟩ := (q.L t').amplitude (-z) (by linarith)
    have hpr := i.tr.in_interval t'
    have hrm := i.h.range_m (P.x0 t', t') ⟨(i.h.geometry.interface_inside t').1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t', t') ⟨le_rfl, (i.h.geometry.interface_inside t').2.le⟩
    have hstate : φm (P.x0 t') t' + Qm (-z) t' ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hpr.1, hrm.1, hz1], by linarith [hz2, hpr.2, hrp.2]⟩
    have hb : -Mm ≤ layerA P.Am P.x0 φm Qm (-z) t' := (abs_le.mp (bMm _ hstate t')).1
    linarith
  have htail : ∀ t' z, R ≤ z → -layerA P.Am P.x0 φm Qm (-z) t' ≤ -μ0 := by
    intro t' z hz
    have h : μ0 ≤ layerA P.Am P.x0 φm Qm (-z) t' :=
      (sgn t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-z)
        (by linarith)
    linarith
  refine ⟨D1 * Ck0 + D0 * (Ck * (1 + 2 / μk)) + A + 1, by positivity, lam, hlampos,
    fun r hr t => ?_⟩
  have hderiv := left_response_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr t
  rw [hderiv.deriv]
  have hA1 : |(physSlope P φm φp Qm Qp E t - dVm P E φm t) * leftK P φm Qm 0 r t|
      ≤ D1 * Ck0 * Real.exp (-lam * r) := by
    rw [abs_mul]
    have hbcont : ContinuousOn (fun z => -layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
      refine ((((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont).comp
        (f := fun z : ℝ => (-z, t))
        ((continuous_id.neg).prodMk continuous_const).continuousOn) ?_).neg
      intro z hz
      exact ⟨show -z ≤ 0 by linarith [show (0:ℝ) ≤ z from hz], trivial⟩
    have hK := kernel_bound hbcont hMm hμ0.le hR.le (fun z hz => hcap t z hz)
      (fun z hz => htail t z hz) le_rfl hr
    have hK' : |leftK P φm Qm 0 r t| ≤ Ck0 * Real.exp (-lam * r) := by
      simp only [sub_zero] at hK
      have he : Real.exp (-μ0 * r) ≤ Real.exp (-lam * r) := by
        apply Real.exp_le_exp.mpr
        have h1 := neg_le_neg (mul_le_mul_of_nonneg_right hlamμ0 hr)
        simpa only [neg_mul] using h1
      have hpos : 0 ≤ leftK P φm Qm 0 r t := (Real.exp_pos _).le
      rw [abs_of_nonneg hpos, hCk0]
      exact hK.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    calc |physSlope P φm φp Qm Qp E t - dVm P E φm t| * |leftK P φm Qm 0 r t|
        ≤ D1 * (Ck0 * Real.exp (-lam * r)) := mul_le_mul (bd1 t) hK' (abs_nonneg _) hD1
      _ = D1 * Ck0 * Real.exp (-lam * r) := by ring
  have hA2 : |dMinus P φm φp Qm Qp E t * (leftK P φm Qm 0 r t
      * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)|
      ≤ D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r) := by
    have hKt0 : HasDerivAt (fun t'' => leftK P φm Qm 0 r t'')
        (leftK P φm Qm 0 r t
          * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t) t :=
      left_kernel_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) i q (s := 0) (r := r) le_rfl hr t
    have h := hKbd 0 r le_rfl hr t
    have hKt0' : HasDerivAt (fun t'' =>
        kernel (fun z => -layerA P.Am P.x0 φm Qm (-z) t'') 0 r)
        (leftK P φm Qm 0 r t
          * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t) t := hKt0
    rw [hKt0'.deriv] at h
    simp only [sub_zero] at h
    have habs := absorb_linear hμk r
    have hle : r * Real.exp (-μk * r) ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by
      have h1 : r * Real.exp (-μk * r) ≤ (1 + |r|) * Real.exp (-μk * |r|) := by
        rw [abs_of_nonneg hr]
        nlinarith [Real.exp_pos (-μk * r), hr]
      calc r * Real.exp (-μk * r) ≤ (1 + |r|) * Real.exp (-μk * |r|) := h1
        _ ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * |r|) := habs
        _ = (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by rw [abs_of_nonneg hr]
    have hKt : |leftK P φm Qm 0 r t
        * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-lam * r) := by
      have h2 : Ck * r * Real.exp (-μk * r)
          ≤ Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by
        calc Ck * r * Real.exp (-μk * r) = Ck * (r * Real.exp (-μk * r)) := by ring
          _ ≤ Ck * ((1 + 2 / μk) * Real.exp (-(μk / 2) * r)) :=
              mul_le_mul_of_nonneg_left hle hCk.le
          _ = Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by ring
      have h3 : Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r)
          ≤ Ck * (1 + 2 / μk) * Real.exp (-lam * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have h1 := neg_le_neg (mul_le_mul_of_nonneg_right hlamμk hr)
        simpa only [neg_mul] using h1
      exact (h.trans h2).trans h3
    rw [abs_mul]
    calc |dMinus P φm φp Qm Qp E t| * |leftK P φm Qm 0 r t
            * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t|
        ≤ D0 * ((Ck * (1 + 2 / μk)) * Real.exp (-lam * r)) :=
          mul_le_mul (bd0 t) hKt (abs_nonneg _) hD0
      _ = D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r) := by ring
  have hA3 : |∫ s in (0:ℝ)..r,
        (leftK P φm Qm s r t
              * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
            * tailFlux (fun w => Hm P E φm Qm (-w) t) s
          + leftK P φm Qm s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))|
      ≤ A * Real.exp (-lam * r) := by
    have he : Real.exp (-lam0 * r) ≤ Real.exp (-lam * r) := by
      apply Real.exp_le_exp.mpr; nlinarith [hr, hlam_lam0]
    exact (hint r hr t).trans (mul_le_mul_of_nonneg_left he hA.le)
  have hsum : |((physSlope P φm φp Qm Qp E t - dVm P E φm t) * leftK P φm Qm 0 r t
        + dMinus P φm φp Qm Qp E t * (leftK P φm Qm 0 r t
            * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t))
      + ∫ s in (0:ℝ)..r,
          (leftK P φm Qm s r t
                * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
              * tailFlux (fun w => Hm P E φm Qm (-w) t) s
            + leftK P φm Qm s r t
                * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))|
      ≤ D1 * Ck0 * Real.exp (-lam * r) + D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r)
        + A * Real.exp (-lam * r) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hA3)
    exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
  have hfin : D1 * Ck0 * Real.exp (-lam * r) + D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r)
      + A * Real.exp (-lam * r)
      ≤ (D1 * Ck0 + D0 * (Ck * (1 + 2 / μk)) + A + 1) * Real.exp (-lam * r) := by
    have he : 0 < Real.exp (-lam * r) := Real.exp_pos _
    nlinarith [he]
  exact hsum.trans hfin
theorem left_uniform_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ lam > 0, ∀ ξ : ℝ, ξ ≤ 0 → ∀ t,
      |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ξ t') t|
        ≤ C * Real.exp (-lam * |ξ|) := by
  obtain ⟨C, hC, lam, hlam, hbd⟩ := left_uniform_decay_neg (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  refine ⟨C, hC, lam, hlam, fun ξ hξ t => ?_⟩
  have h := hbd (-ξ) (by linarith) t
  simpa only [neg_neg, abs_neg, abs_of_nonpos hξ] using h
end DiplomPhysical.Pullback.ProtoR21
