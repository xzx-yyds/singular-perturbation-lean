import SingularPerturbation.FirstOrder.R17Response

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
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
open DiplomPhysical.Pullback.ProtoR17
namespace DiplomPhysical.Pullback.ProtoR17b
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 8000000 in
theorem rightF_hasDerivAt_exp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    HasDerivAt (fun v => rightK P φp Qp z r v * tailFlux (fun w => Hp P E φp Qp w v) z)
      ((rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
          * tailFlux (fun w => Hp P E φp Qp w u) z
        + rightK P φp Qp z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u))) u := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
  have hbj : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcontHj : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hGbd : ∀ t' x, 0 ≤ x → |Hp P E φp Qp x t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 x hx
    rwa [abs_of_nonneg hx] at h
  have hGderbd : ∀ t' x, 0 ≤ x → |deriv (fun v => Hp P E φp Qp x v) t'| ≤ C * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').2 x hx
    rwa [abs_of_nonneg hx] at h
  have hcont_seg : ContinuousOn (Function.uncurry (fun x v => layerA P.Ap P.x0 φp Qp x v))
      (uIcc z r ×ˢ univ) := by
    rw [uIcc_of_le hz'.2]
    exact hbj.mono (fun p hp => ⟨hz'.1.trans hp.1.1, hp.2⟩)
  have hder_seg : ∀ x v, x ∈ uIcc z r →
      HasDerivAt (fun w => layerA P.Ap P.x0 φp Qp x w)
        (deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v) v := by
    intro x v hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i q x v (hz'.1.trans hx'.1)
    simpa only [h.deriv] using h
  have hbd_seg : ∀ v x, x ∈ uIcc z r →
      |deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v| ≤ K5 := by
    intro v x hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q x v (hz'.1.trans hx'.1)).deriv]
    exact (hdir v).2 x (hz'.1.trans hx'.1)
  have hK : HasDerivAt (fun t => rightK P φp Qp z r t)
      (rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u) u :=
    kernel_hasDerivAt (b := fun x v => layerA P.Ap P.x0 φp Qp x v) (s := z) (r := r) (B' := K5)
      hz'.2 hcont_seg hder_seg hbd_seg u
  have hGcont_z : ContinuousOn (Function.uncurry (fun x v => Hp P E φp Qp x v))
      (Ici z ×ˢ univ) :=
    hcontHj.mono (fun p hp => ⟨hz'.1.trans hp.1, hp.2⟩)
  have hGder_z : ∀ x v, z ≤ x →
      HasDerivAt (fun w => Hp P E φp Qp x w) (deriv (fun w => Hp P E φp Qp x w) v) v := by
    intro x v hx
    have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x v (hz'.1.trans hx)
    simpa only [h.deriv] using h
  have hGbd_z : ∀ u' x, z ≤ x → |Hp P E φp Qp x u'| ≤ B * Real.exp (-kB * x) :=
    fun u' x hx => hGbd u' x (hz'.1.trans hx)
  have hGderbd_z : ∀ u' x, z ≤ x →
      |deriv (fun v => Hp P E φp Qp x v) u'| ≤ C * Real.exp (-kD * x) :=
    fun u' x hx => hGderbd u' x (hz'.1.trans hx)
  have hg : HasDerivAt (fun t => tailFlux (fun w => Hp P E φp Qp w t) z)
      (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u)) u :=
    tailFlux_hasDerivAt (H := fun x v => Hp P E φp Qp x v) (r := z) (B := B) (B' := C)
      (k := kB) (k' := kD) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u
  have hp : HasDerivAt (fun t => rightK P φp Qp z r t * tailFlux (fun w => Hp P E φp Qp w t) z)
      ((rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
          * tailFlux (fun w => Hp P E φp Qp w u) z
        + rightK P φp Qp z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u))) u :=
    hK.mul hg
  exact hp
theorem rightF_deriv_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    deriv (fun v => rightK P φp Qp z r v * tailFlux (fun w => Hp P E φp Qp w v) z) u
      = (rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
          * tailFlux (fun w => Hp P E φp Qp w u) z
        + rightK P φp Qp z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u)) :=
  (rightF_hasDerivAt_exp i q hr hz).deriv
theorem rightF_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    HasDerivAt (fun v => rightK P φp Qp z r v * tailFlux (fun w => Hp P E φp Qp w v) z)
      (deriv (fun v => rightK P φp Qp z r v * tailFlux (fun w => Hp P E φp Qp w v) z) u) u := by
  rw [rightF_deriv_eq i q hr hz]
  exact rightF_hasDerivAt_exp i q hr hz
set_option maxHeartbeats 8000000 in
theorem rightF_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ L ≥ 0, ∀ u z, z ∈ uIcc 0 r →
      |deriv (fun v => rightK P φp Qp z r v * tailFlux (fun w => Hp P E φp Qp w v) z) u| ≤ L := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨C1, hC1, μ1, hμ1, hKbd⟩ := right_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨Mp, hMp, bMp⟩ := phase_bound (F := fun y t => P.Ap y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Ap_c3 i).continuousOn (by
      intro y hy t'
      show P.Ap y (P.x0 (t' + P.T)) (t' + P.T) 0 = P.Ap y (P.x0 t') t' 0
      rw [i.h.geometry.interface_periodic t']
      exact i.ip.2 y hy t')
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  refine ⟨(C1 * r) * (B / kB) + Real.exp (Mp * r) * (C / kD), by positivity, fun u z hz => ?_⟩
  have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
  have hbj : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcontHj : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hGbd : ∀ t' x, 0 ≤ x → |Hp P E φp Qp x t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 x hx
    rwa [abs_of_nonneg hx] at h
  have hGderbd : ∀ t' x, 0 ≤ x → |deriv (fun v => Hp P E φp Qp x v) t'| ≤ C * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').2 x hx
    rwa [abs_of_nonneg hx] at h
  have hcont_seg : ContinuousOn (Function.uncurry (fun x v => layerA P.Ap P.x0 φp Qp x v))
      (uIcc z r ×ˢ univ) := by
    rw [uIcc_of_le hz'.2]
    exact hbj.mono (fun p hp => ⟨hz'.1.trans hp.1.1, hp.2⟩)
  have hder_seg : ∀ x v, x ∈ uIcc z r →
      HasDerivAt (fun w => layerA P.Ap P.x0 φp Qp x w)
        (deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v) v := by
    intro x v hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i q x v (hz'.1.trans hx'.1)
    simpa only [h.deriv] using h
  have hbd_seg : ∀ v x, x ∈ uIcc z r →
      |deriv (fun w => layerA P.Ap P.x0 φp Qp x w) v| ≤ K5 := by
    intro v x hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q x v (hz'.1.trans hx'.1)).deriv]
    exact (hdir v).2 x (hz'.1.trans hx'.1)
  have hK : HasDerivAt (fun t => rightK P φp Qp z r t)
      (rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u) u :=
    kernel_hasDerivAt (b := fun x v => layerA P.Ap P.x0 φp Qp x v) (s := z) (r := r) (B' := K5)
      hz'.2 hcont_seg hder_seg hbd_seg u
  have hGcont_z : ContinuousOn (Function.uncurry (fun x v => Hp P E φp Qp x v))
      (Ici z ×ˢ univ) :=
    hcontHj.mono (fun p hp => ⟨hz'.1.trans hp.1, hp.2⟩)
  have hGder_z : ∀ x v, z ≤ x →
      HasDerivAt (fun w => Hp P E φp Qp x w) (deriv (fun w => Hp P E φp Qp x w) v) v := by
    intro x v hx
    have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x v (hz'.1.trans hx)
    simpa only [h.deriv] using h
  have hGbd_z : ∀ u' x, z ≤ x → |Hp P E φp Qp x u'| ≤ B * Real.exp (-kB * x) :=
    fun u' x hx => hGbd u' x (hz'.1.trans hx)
  have hGderbd_z : ∀ u' x, z ≤ x →
      |deriv (fun v => Hp P E φp Qp x v) u'| ≤ C * Real.exp (-kD * x) :=
    fun u' x hx => hGderbd u' x (hz'.1.trans hx)
  have hg : HasDerivAt (fun t => tailFlux (fun w => Hp P E φp Qp w t) z)
      (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u)) u :=
    tailFlux_hasDerivAt (H := fun x v => Hp P E φp Qp x v) (r := z) (B := B) (B' := C)
      (k := kB) (k' := kD) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u
  have hp : HasDerivAt (fun t => rightK P φp Qp z r t * tailFlux (fun w => Hp P E φp Qp w t) z)
      ((rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
          * tailFlux (fun w => Hp P E φp Qp w u) z
        + rightK P φp Qp z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u))) u :=
    hK.mul hg

  have bkt : |deriv (fun t => rightK P φp Qp z r t) u| ≤ C1 * r := by
    have h := hKbd z r hz'.1 hz'.2 u
    have he : Real.exp (-μ1 * (r - z)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hz'.1, hz'.2, hμ1.le]
    have h1 : 0 ≤ r - z := by linarith [hz'.2]
    have h2a : C1 * (r - z) * Real.exp (-μ1 * (r - z)) ≤ C1 * (r - z) := by
      have hnn : 0 ≤ C1 * (r - z) := mul_nonneg hC1.le h1
      nlinarith [he, hnn]
    have h2b : C1 * (r - z) ≤ C1 * r := by nlinarith [h1, hz'.1, hC1.le]
    exact h.trans (h2a.trans h2b)
  rw [hK.deriv] at bkt
  have bgt : |deriv (fun t => tailFlux (fun w => Hp P E φp Qp w t) z) u| ≤ C / kD := by
    have h := tailFlux_deriv_bound (H := fun x v => Hp P E φp Qp x v) (B := B) (B' := C)
      (k := kB) (k' := kD) (r := z) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u
    have he : Real.exp (-kD * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hz'.1, hkD.le]
    calc |deriv (fun t' => tailFlux (fun w => Hp P E φp Qp w t') z) u|
        ≤ C / kD * Real.exp (-kD * z) := h
      _ ≤ C / kD * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = C / kD := by ring
  rw [hg.deriv] at bgt
  have hLg : |tailFlux (fun w => Hp P E φp Qp w u) z| ≤ B / kB := by
    have h := (family_flux (H := Hp P E φp Qp) hcontHj hkB hGbd
      (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per).2.2 u z hz'.1
    have h2 := h.2
    have he : Real.exp (-kB * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hz'.1, hkB.le]
    calc |tailFlux (fun w => Hp P E φp Qp w u) z| ≤ B / kB * Real.exp (-kB * z) := h2
      _ ≤ B / kB * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = B / kB := by ring
  have hLk : |rightK P φp Qp z r u| ≤ Real.exp (Mp * r) := by
    have hbcont : ContinuousOn (fun w => layerA P.Ap P.x0 φp Qp w u) (Ici 0) :=
      hbj.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
        (continuousOn_const (s := Ici (0:ℝ)) (c := u))) (fun _ hw => ⟨hw, trivial⟩)
    have hcap : ∀ w, 0 ≤ w → layerA P.Ap P.x0 φp Qp w u ≤ Mp := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := (q.R u).amplitude w hw
      have hpr := i.tr.in_interval u
      have hrm := i.h.range_m (P.x0 u, u) ⟨(i.h.geometry.interface_inside u).1.le, le_rfl⟩
      have hrp := i.h.range_p (P.x0 u, u) ⟨le_rfl, (i.h.geometry.interface_inside u).2.le⟩
      have hstate : φp (P.x0 u) u + Qp w u ∈ Icc P.stateLo P.stateHi :=
        ⟨by linarith [hpr.1, hrm.1, hw1], by linarith [hw2, hrp.2]⟩
      exact (le_abs_self _).trans (bMp _ hstate u)
    have h := kernel_le_exp (b := fun w => layerA P.Ap P.x0 φp Qp w u) hbcont hcap hz'.1 hz'.2
    have hpos : 0 ≤ rightK P φp Qp z r u := (Real.exp_pos _).le
    rw [abs_of_nonneg hpos]
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith [hz'.1, hMp]))
  rw [hp.deriv]
  calc |(rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
          * tailFlux (fun w => Hp P E φp Qp w u) z
        + rightK P φp Qp z r u * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u))|
      ≤ |rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u|
            * |tailFlux (fun w => Hp P E φp Qp w u) z|
          + |rightK P φp Qp z r u|
            * |(-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u))| := by
        simpa only [abs_mul] using abs_add_le
          ((rightK P φp Qp z r u * ∫ w in z..r, deriv (fun v => layerA P.Ap P.x0 φp Qp w v) u)
            * tailFlux (fun w => Hp P E φp Qp w u) z)
          (rightK P φp Qp z r u * (-(∫ w in Ioi z, deriv (fun v => Hp P E φp Qp w v) u)))
    _ ≤ (C1 * r) * (B / kB) + Real.exp (Mp * r) * (C / kD) :=
        add_le_add (mul_le_mul bkt hLg (abs_nonneg _) (mul_nonneg hC1.le hr))
          (mul_le_mul hLk bgt (abs_nonneg _) (Real.exp_pos _).le)
end DiplomPhysical.Pullback.ProtoR17b
