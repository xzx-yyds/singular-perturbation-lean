import SingularPerturbation.FirstOrder.R18Const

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
namespace DiplomPhysical.Pullback.ProtoR19
theorem convolution_majorant {x ν η l P : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x) (hlν : l < ν) (hlη : l ≤ η) :
    (∫ s in (0:ℝ)..x, P * (Real.exp (-ν*(x-s)) * Real.exp (-η*s)))
      ≤ P * (Real.exp (-l*x) / (ν - l)) := by
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (convolution_bound hx hlν hlη) hP
set_option maxHeartbeats 8000000 in
theorem right_integral_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ A > 0, ∃ lam > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |∫ s in (0:ℝ)..r,
          (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
              * tailFlux (fun z => Hp P E φp Qp z t) s
            + rightK P φp Qp s r t
                * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))|
        ≤ A * Real.exp (-lam * r) := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C', hC', kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  obtain ⟨Mp, hMp, bMp⟩ := phase_bound (F := fun y t => P.Ap y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Ap_c3 i).continuousOn (by
      intro y hy t'
      show P.Ap y (P.x0 (t' + P.T)) (t' + P.T) 0 = P.Ap y (P.x0 t') t' 0
      rw [i.h.geometry.interface_periodic t']
      exact i.ip.2 y hy t')
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Ck, hCk, μk, hμk, hKbd⟩ := right_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  set Ck0 : ℝ := Real.exp ((Mp + μ0) * R) with hCk0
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
  have hlamμ0 : lam ≤ μ0 := (le_of_lt hlamν).trans hνμ0
  have hcap : ∀ t' z, 0 ≤ z → layerA P.Ap P.x0 φp Qp z t' ≤ Mp := by
    intro t' z hz
    obtain ⟨hz1, hz2⟩ := (q.R t').amplitude z hz
    have hpr := i.tr.in_interval t'
    have hrm := i.h.range_m (P.x0 t', t') ⟨(i.h.geometry.interface_inside t').1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t', t') ⟨le_rfl, (i.h.geometry.interface_inside t').2.le⟩
    have hstate : φp (P.x0 t') t' + Qp z t' ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hpr.1, hrm.1, hz1], by linarith [hz2, hrp.2]⟩
    exact (le_abs_self _).trans (bMp _ hstate t')
  have htail : ∀ t' z, R ≤ z → layerA P.Ap P.x0 φp Qp z t' ≤ -μ0 :=
    fun t' z hz => (sgn t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 z hz
  have hbj : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcontHj : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hperH : ∀ y ≥ 0, Function.Periodic (Hp P E φp Qp y) P.T :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per
  have hGbd : ∀ t' x, 0 ≤ x → |Hp P E φp Qp x t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 x hx
    rwa [abs_of_nonneg hx] at h
  have hGderbd : ∀ t' x, 0 ≤ x → |deriv (fun v => Hp P E φp Qp x v) t'| ≤ C' * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').2 x hx
    rwa [abs_of_nonneg hx] at h
  refine ⟨(Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD)) / (ν - lam), ?_, lam, hlam0,
    fun r hr t => ?_⟩
  · have hd : 0 < ν - lam := by linarith
    positivity

  have hpt : ∀ s ∈ uIcc 0 r,
      ‖(rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
          * tailFlux (fun z => Hp P E φp Qp z t) s
        + rightK P φp Qp s r t
            * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))‖
      ≤ (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
        * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)) := by
    intro s hs
    have hs' : s ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hs
    have hu : 0 ≤ r - s := by linarith [hs'.1, hs'.2]

    have hKt : |deriv (fun t'' => rightK P φp Qp s r t'') t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by
      have h := hKbd s r hs'.1 hs'.2 t
      have habs := absorb_linear hμk (r - s)
      have hle : (r - s) * Real.exp (-μk * (r - s))
          ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by
        have h1 : (r - s) * Real.exp (-μk * (r - s)) ≤ (1 + |r - s|) * Real.exp (-μk * |r - s|) := by
          rw [abs_of_nonneg hu]
          nlinarith [Real.exp_pos (-μk * (r - s)), hu]
        calc (r - s) * Real.exp (-μk * (r - s))
            ≤ (1 + |r - s|) * Real.exp (-μk * |r - s|) := h1
          _ ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * |r - s|) := habs
          _ = (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by rw [abs_of_nonneg hu]
      calc |deriv (fun t'' => rightK P φp Qp s r t'') t|
          ≤ Ck * (r - s) * Real.exp (-μk * (r - s)) := h
        _ = Ck * ((r - s) * Real.exp (-μk * (r - s))) := by ring
        _ ≤ Ck * ((1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s))) :=
            mul_le_mul_of_nonneg_left hle hCk.le
        _ = Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * (r - s)) := by ring
    have hKt' : |deriv (fun t'' => rightK P φp Qp s r t'') t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s)) := by
      refine hKt.trans ?_
      have he : Real.exp (-(μk / 2) * (r - s)) ≤ Real.exp (-ν * (r - s)) := by
        apply Real.exp_le_exp.mpr; nlinarith [hu, hνμk2]
      exact mul_le_mul_of_nonneg_left he (by positivity)

    have hKv : |rightK P φp Qp s r t| ≤ Ck0 * Real.exp (-ν * (r - s)) := by
      have hbcont : ContinuousOn (fun z => layerA P.Ap P.x0 φp Qp z t) (Ici 0) :=
        hbj.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
          (continuousOn_const (s := Ici (0:ℝ)) (c := t))) (fun _ hz => ⟨hz, trivial⟩)
      have h := kernel_bound hbcont hMp hμ0.le hR.le (fun z hz => hcap t z hz)
        (fun z hz => htail t z hz) hs'.1 hs'.2
      have he : Real.exp (-μ0 * (r - s)) ≤ Real.exp (-ν * (r - s)) := by
        apply Real.exp_le_exp.mpr; nlinarith [hu, hνμ0]
      have hpos : 0 ≤ rightK P φp Qp s r t := (Real.exp_pos _).le
      rw [abs_of_nonneg hpos, hCk0]
      exact h.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

    have hg : |tailFlux (fun z => Hp P E φp Qp z t) s| ≤ B / kB * Real.exp (-η * s) := by
      have h := (family_flux (H := Hp P E φp Qp) hcontHj hkB hGbd hperH).2.2 t s hs'.1
      have he : Real.exp (-kB * s) ≤ Real.exp (-η * s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hs'.1, hηkB]
      exact h.2.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hgt : |-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t)|
        ≤ C' / kD * Real.exp (-η * s) := by
      have hflux : HasDerivAt (fun t' => tailFlux (fun w => Hp P E φp Qp w t') s)
          (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t)) t :=
        tailFlux_hasDerivAt (H := fun x v => Hp P E φp Qp x v) (r := s) (B := B) (B' := C')
          (k := kB) (k' := kD) (hcontHj.mono (fun p hp => ⟨hs'.1.trans hp.1, hp.2⟩))
          (by
            intro x v hx
            have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              i q (r4_proved P φm φp Qm Qp p₀ E) x v (hs'.1.trans hx)
            simpa only [h.deriv] using h)
          (fun v x hx => hGbd v x (hs'.1.trans hx)) (fun v x hx => hGderbd v x (hs'.1.trans hx))
          hkB hkD t
      have h := tailFlux_deriv_bound (H := fun x v => Hp P E φp Qp x v) (B := B) (B' := C')
        (k := kB) (k' := kD) (r := s)
        (hcontHj.mono (fun p hp => ⟨hs'.1.trans hp.1, hp.2⟩))
        (by
          intro x v hx
          have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            i q (r4_proved P φm φp Qm Qp p₀ E) x v (hs'.1.trans hx)
          simpa only [h.deriv] using h)
        (fun v x hx => hGbd v x (hs'.1.trans hx)) (fun v x hx => hGderbd v x (hs'.1.trans hx))
        hkB hkD t
      rw [hflux.deriv] at h
      have he : Real.exp (-kD * s) ≤ Real.exp (-η * s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hs'.1, hηkD]
      exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hKteq : deriv (fun t'' => rightK P φp Qp s r t'') t
        = rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t := by
      have hcont_seg : ContinuousOn (Function.uncurry (fun x v => layerA P.Ap P.x0 φp Qp x v))
          (uIcc s r ×ˢ univ) := by
        rw [uIcc_of_le hs'.2]
        exact hbj.mono (fun p hp => ⟨hs'.1.trans hp.1.1, hp.2⟩)
      have hder_seg : ∀ x v, x ∈ uIcc s r →
          HasDerivAt (fun w => layerA P.Ap P.x0 φp Qp x w)
            (deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v) v := by
        intro x v hx
        have hx' : x ∈ Icc s r := by simpa only [uIcc_of_le hs'.2] using hx
        have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) i q x v (hs'.1.trans hx'.1)
        simpa only [h.deriv] using h
      have hbd_seg : ∀ v x, x ∈ uIcc s r →
          |deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v| ≤ K5 := by
        intro v x hx
        have hx' : x ∈ Icc s r := by simpa only [uIcc_of_le hs'.2] using hx
        rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          i q x v (hs'.1.trans hx'.1)).deriv]
        exact (hdir v).2 x (hs'.1.trans hx'.1)
      exact (kernel_hasDerivAt (b := fun x v => layerA P.Ap P.x0 φp Qp x v) (s := s) (r := r)
        (B' := K5) hs'.2 hcont_seg hder_seg hbd_seg t).deriv
    have hKt'' : |rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s)) := by
      rw [← hKteq]
      exact hKt'
    have h1 : |(rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
        * tailFlux (fun z => Hp P E φp Qp z t) s|
        ≤ (Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s))) * (B / kB * Real.exp (-η * s)) := by
      rw [abs_mul]
      exact mul_le_mul hKt'' hg (abs_nonneg _) (by positivity)
    have h2 : |rightK P φp Qp s r t
        * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))|
        ≤ (Ck0 * Real.exp (-ν * (r - s))) * (C' / kD * Real.exp (-η * s)) := by
      rw [abs_mul]
      exact mul_le_mul hKv hgt (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    calc |(rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
            * tailFlux (fun z => Hp P E φp Qp z t) s
          + rightK P φp Qp s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))|
        ≤ (Ck * (1 + 2 / μk) * Real.exp (-ν * (r - s))) * (B / kB * Real.exp (-η * s))
            + (Ck0 * Real.exp (-ν * (r - s))) * (C' / kD * Real.exp (-η * s)) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (Ck * (1 + 2 / μk) * (B / kB) + Ck0 * (C' / kD))
            * (Real.exp (-ν * (r - s)) * Real.exp (-η * s)) := by ring

  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s => (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
          * tailFlux (fun z => Hp P E φp Qp z t) s
        + rightK P φp Qp s r t * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t)))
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
end DiplomPhysical.Pullback.ProtoR19
