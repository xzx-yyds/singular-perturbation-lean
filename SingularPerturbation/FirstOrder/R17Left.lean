import SingularPerturbation.FirstOrder.R17Integral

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
namespace DiplomPhysical.Pullback.ProtoR17e
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem left_b_joint (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ContinuousOn (Function.uncurry (fun z v => -layerA P.Am P.x0 φm Qm (-z) v))
      (Ici 0 ×ˢ univ) := by
  refine ((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont.comp
    (f := fun p : ℝ × ℝ => (-p.1, p.2))
    ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_).neg
  intro p hp
  refine ⟨?_, hp.2⟩
  have hp0 : 0 ≤ p.1 := hp.1
  show -p.1 ≤ 0
  linarith
theorem leftK_continuousOn (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => leftK P φm Qm p.1 r p.2) (Ici 0 ×ˢ univ) := by
  have hbj := left_b_joint (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hA := half_primitive hbj
  have hAr : Continuous (fun t : ℝ => ∫ z in (0:ℝ)..r, -layerA P.Am P.x0 φm Qm (-z) t) :=
    hA.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hr, trivial⟩)
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => Real.exp ((∫ z in (0:ℝ)..r, -layerA P.Am P.x0 φm Qm (-z) p.2)
        - (∫ z in (0:ℝ)..p.1, -layerA P.Am P.x0 φm Qm (-z) p.2))) (Ici 0 ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (((hAr.comp continuous_snd).continuousOn).sub hA)
  refine hcont.congr ?_
  intro p hp
  have hs : 0 ≤ p.1 := hp.1
  have hint1 : IntervalIntegrable (fun z => -layerA P.Am P.x0 φm Qm (-z) p.2) volume 0 r := by
    refine (hbj.comp ((continuousOn_id (s := uIcc 0 r)).prodMk
      (continuousOn_const (s := uIcc 0 r) (c := p.2))) ?_).intervalIntegrable
    intro z hz
    have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
    exact ⟨hz'.1, trivial⟩
  have hint2 : IntervalIntegrable (fun z => -layerA P.Am P.x0 φm Qm (-z) p.2) volume 0 p.1 := by
    refine (hbj.comp ((continuousOn_id (s := uIcc 0 p.1)).prodMk
      (continuousOn_const (s := uIcc 0 p.1) (c := p.2))) ?_).intervalIntegrable
    intro z hz
    have hz' : z ∈ Icc 0 p.1 := by simpa only [uIcc_of_le hs] using hz
    exact ⟨hz'.1, trivial⟩
  show leftK P φm Qm p.1 r p.2 = Real.exp ((∫ z in (0:ℝ)..r, -layerA P.Am P.x0 φm Qm (-z) p.2)
    - (∫ z in (0:ℝ)..p.1, -layerA P.Am P.x0 φm Qm (-z) p.2))
  unfold leftK kernel
  congr 1
  have h := intervalIntegral.integral_interval_sub_left hint1 hint2
  linarith
set_option maxHeartbeats 8000000 in
theorem leftF_hasDerivAt_exp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    HasDerivAt (fun v => leftK P φm Qm z r v * tailFlux (fun w => Hm P E φm Qm (-w) v) z)
      ((leftK P φm Qm z r u
          * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
          * tailFlux (fun w => Hm P E φm Qm (-w) u) z
        + leftK P φm Qm z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u))) u := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
  have hbj := left_b_joint (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hcontHj : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici 0 ×ˢ univ) := by
    refine ((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont.comp
      (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_)
    intro p hp
    refine ⟨?_, hp.2⟩
    have hp0 : 0 ≤ p.1 := hp.1
    show -p.1 ≤ 0
    linarith
  have hGbd : ∀ t' x, 0 ≤ x → |Hm P E φm Qm (-x) t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-x) (by linarith)
    rwa [abs_of_nonpos (by linarith : -x ≤ 0), neg_neg] at h
  have hGderbd : ∀ t' x, 0 ≤ x →
      |deriv (fun v => Hm P E φm Qm (-x) v) t'| ≤ C * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').1 (-x) (by linarith)
    rwa [abs_of_nonpos (by linarith : -x ≤ 0), neg_neg] at h
  have hcont_seg : ContinuousOn (Function.uncurry (fun x v => -layerA P.Am P.x0 φm Qm (-x) v))
      (uIcc z r ×ˢ univ) := by
    rw [uIcc_of_le hz'.2]
    exact hbj.mono (fun p hp => ⟨hz'.1.trans hp.1.1, hp.2⟩)
  have hder_seg : ∀ x v, x ∈ uIcc z r →
      HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
        (deriv (fun w => -layerA P.Am P.x0 φm Qm (-x) w) v) v := by
    intro x v hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    have hneg : HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) v + deriv (Qm (-x)) v), deriv P.x0 v, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 v) v + Qm (-x) v), P.x0 v, v), (0 : ℝ)))) v := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-x) v (by linarith [hz'.1.trans hx'.1])).neg
      convert h using 1
    simpa only [hneg.deriv] using hneg
  have hbd_seg : ∀ v x, x ∈ uIcc z r →
      |deriv (fun w => -layerA P.Am P.x0 φm Qm (-x) w) v| ≤ K5 := by
    intro v x hx
    have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
    have hneg : HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) v + deriv (Qm (-x)) v), deriv P.x0 v, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 v) v + Qm (-x) v), P.x0 v, v), (0 : ℝ)))) v := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-x) v (by linarith [hz'.1.trans hx'.1])).neg
      convert h using 1
    rw [hneg.deriv, abs_neg]
    exact (hdir v).1 (-x) (by linarith [hz'.1.trans hx'.1])
  have hK : HasDerivAt (fun t => leftK P φm Qm z r t)
      (leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u) u :=
    kernel_hasDerivAt (b := fun x v => -layerA P.Am P.x0 φm Qm (-x) v) (s := z) (r := r) (B' := K5)
      hz'.2 hcont_seg hder_seg hbd_seg u
  have hGcont_z : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici z ×ˢ univ) :=
    hcontHj.mono (fun p hp => ⟨hz'.1.trans hp.1, hp.2⟩)
  have hGder_z : ∀ x v, z ≤ x →
      HasDerivAt (fun w => Hm P E φm Qm (-x) w) (deriv (fun w => Hm P E φm Qm (-x) w) v) v := by
    intro x v hx
    have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) (-x) v (by linarith [hz'.1, hx])
    simpa only [h.deriv] using h
  have hGbd_z : ∀ u' x, z ≤ x → |Hm P E φm Qm (-x) u'| ≤ B * Real.exp (-kB * x) :=
    fun u' x hx => hGbd u' x (hz'.1.trans hx)
  have hGderbd_z : ∀ u' x, z ≤ x →
      |deriv (fun v => Hm P E φm Qm (-x) v) u'| ≤ C * Real.exp (-kD * x) :=
    fun u' x hx => hGderbd u' x (hz'.1.trans hx)
  have hg : HasDerivAt (fun t => tailFlux (fun w => Hm P E φm Qm (-w) t) z)
      (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u)) u := by
    have h := tailFlux_hasDerivAt (H := fun x v => Hm P E φm Qm (-x) v) (r := z) (B := B) (B' := C)
      (k := kB) (k' := kD) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u

    simpa only using h
  have hp : HasDerivAt (fun t => leftK P φm Qm z r t * tailFlux (fun w => Hm P E φm Qm (-w) t) z)
      ((leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
          * tailFlux (fun w => Hm P E φm Qm (-w) u) z
        + leftK P φm Qm z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u))) u :=
    hK.mul hg
  exact hp
theorem leftF_deriv_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    deriv (fun v => leftK P φm Qm z r v * tailFlux (fun w => Hm P E φm Qm (-w) v) z) u
      = (leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
          * tailFlux (fun w => Hm P E φm Qm (-w) u) z
        + leftK P φm Qm z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u)) :=
  (leftF_hasDerivAt_exp i q hr hz).deriv
theorem leftF_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) {z u : ℝ} (hz : z ∈ uIcc 0 r) :
    HasDerivAt (fun v => leftK P φm Qm z r v * tailFlux (fun w => Hm P E φm Qm (-w) v) z)
      (deriv (fun v => leftK P φm Qm z r v * tailFlux (fun w => Hm P E φm Qm (-w) v) z) u) u := by
  rw [leftF_deriv_eq i q hr hz]
  exact leftF_hasDerivAt_exp i q hr hz
set_option maxHeartbeats 8000000 in
theorem leftF_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ L ≥ 0, ∀ u z, z ∈ uIcc 0 r →
      |deriv (fun v => leftK P φm Qm z r v * tailFlux (fun w => Hm P E φm Qm (-w) v) z) u| ≤ L := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbdD⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  obtain ⟨C1, hC1, μ1, hμ1, hKbd⟩ := left_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨Mm, hMm, bMm⟩ := phase_bound (F := fun y t => P.Am y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Am_c3 i).continuousOn (by
      intro y hy t'
      show P.Am y (P.x0 (t' + P.T)) (t' + P.T) 0 = P.Am y (P.x0 t') t' 0
      rw [i.h.geometry.interface_periodic t']
      exact i.ip.1 y hy t')
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  refine ⟨(C1 * r) * (B / kB) + Real.exp (Mm * r) * (C / kD), by positivity, fun u z hz => ?_⟩
  have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
  have hbj := left_b_joint (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hcontHj : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici 0 ×ˢ univ) := by
    refine ((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont.comp
      (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_)
    intro p hp
    refine ⟨?_, hp.2⟩
    have hp0 : 0 ≤ p.1 := hp.1
    show -p.1 ≤ 0
    linarith
  have hperH : ∀ y ≥ 0, Function.Periodic (fun v => Hm P E φm Qm (-y) v) P.T := by
    intro y hy
    have h := (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per (-y)
      (show -y ≤ 0 by linarith)
    simpa only using h
  have hGbd : ∀ t' x, 0 ≤ x → |Hm P E φm Qm (-x) t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-x) (by linarith)
    rwa [abs_of_nonpos (by linarith : -x ≤ 0), neg_neg] at h
  have hGderbd : ∀ t' x, 0 ≤ x →
      |deriv (fun v => Hm P E φm Qm (-x) v) t'| ≤ C * Real.exp (-kD * x) := by
    intro t' x hx
    have h := (hbdD t').1 (-x) (by linarith)
    rwa [abs_of_nonpos (by linarith : -x ≤ 0), neg_neg] at h
  have hGcont_z : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici z ×ˢ univ) :=
    hcontHj.mono (fun p hp => ⟨hz'.1.trans hp.1, hp.2⟩)
  have hGder_z : ∀ x v, z ≤ x →
      HasDerivAt (fun w => Hm P E φm Qm (-x) w) (deriv (fun w => Hm P E φm Qm (-x) w) v) v := by
    intro x v hx
    have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) (-x) v (by linarith [hz'.1, hx])
    simpa only [h.deriv] using h
  have hGbd_z : ∀ u' x, z ≤ x → |Hm P E φm Qm (-x) u'| ≤ B * Real.exp (-kB * x) :=
    fun u' x hx => hGbd u' x (hz'.1.trans hx)
  have hGderbd_z : ∀ u' x, z ≤ x →
      |deriv (fun v => Hm P E φm Qm (-x) v) u'| ≤ C * Real.exp (-kD * x) :=
    fun u' x hx => hGderbd u' x (hz'.1.trans hx)
  have hg : HasDerivAt (fun t => tailFlux (fun w => Hm P E φm Qm (-w) t) z)
      (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u)) u :=
    tailFlux_hasDerivAt (H := fun x v => Hm P E φm Qm (-x) v) (r := z) (B := B) (B' := C)
      (k := kB) (k' := kD) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u
  have hK : HasDerivAt (fun t => leftK P φm Qm z r t)
      (leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u) u := by
    have hcont_seg : ContinuousOn (Function.uncurry (fun x v => -layerA P.Am P.x0 φm Qm (-x) v))
        (uIcc z r ×ˢ univ) := by
      rw [uIcc_of_le hz'.2]
      exact hbj.mono (fun p hp => ⟨hz'.1.trans hp.1.1, hp.2⟩)
    have hder_seg : ∀ x v, x ∈ uIcc z r →
        HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
          (deriv (fun w => -layerA P.Am P.x0 φm Qm (-x) w) v) v := by
      intro x v hx
      have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
      have hneg : HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
          (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
            (((deriv (fun s => φm (P.x0 s) s) v + deriv (Qm (-x)) v), deriv P.x0 v, (1 : ℝ)), (0 : ℝ))
            (((φm (P.x0 v) v + Qm (-x) v), P.x0 v, v), (0 : ℝ)))) v := by
        have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) i q (-x) v (by linarith [hz'.1.trans hx'.1])).neg
        convert h using 1
      simpa only [hneg.deriv] using hneg
    have hbd_seg : ∀ v x, x ∈ uIcc z r →
        |deriv (fun w => -layerA P.Am P.x0 φm Qm (-x) w) v| ≤ K5 := by
      intro v x hx
      have hx' : x ∈ Icc z r := by simpa only [uIcc_of_le hz'.2] using hx
      have hneg : HasDerivAt (fun w => -layerA P.Am P.x0 φm Qm (-x) w)
          (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
            (((deriv (fun s => φm (P.x0 s) s) v + deriv (Qm (-x)) v), deriv P.x0 v, (1 : ℝ)), (0 : ℝ))
            (((φm (P.x0 v) v + Qm (-x) v), P.x0 v, v), (0 : ℝ)))) v := by
        have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) i q (-x) v (by linarith [hz'.1.trans hx'.1])).neg
        convert h using 1
      rw [hneg.deriv, abs_neg]
      exact (hdir v).1 (-x) (by linarith [hz'.1.trans hx'.1])
    exact kernel_hasDerivAt (b := fun x v => -layerA P.Am P.x0 φm Qm (-x) v) (s := z) (r := r)
      (B' := K5) hz'.2 hcont_seg hder_seg hbd_seg u
  have hp : HasDerivAt (fun t => leftK P φm Qm z r t * tailFlux (fun w => Hm P E φm Qm (-w) t) z)
      ((leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
          * tailFlux (fun w => Hm P E φm Qm (-w) u) z
        + leftK P φm Qm z r u
            * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u))) u :=
    hK.mul hg
  have bkt : |deriv (fun t => leftK P φm Qm z r t) u| ≤ C1 * r := by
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
  have bgt : |deriv (fun t => tailFlux (fun w => Hm P E φm Qm (-w) t) z) u| ≤ C / kD := by
    have h := tailFlux_deriv_bound (H := fun x v => Hm P E φm Qm (-x) v) (B := B) (B' := C)
      (k := kB) (k' := kD) (r := z) hGcont_z hGder_z hGbd_z hGderbd_z hkB hkD u
    have he : Real.exp (-kD * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hz'.1, hkD.le]
    calc |deriv (fun t' => tailFlux (fun w => Hm P E φm Qm (-w) t') z) u|
        ≤ C / kD * Real.exp (-kD * z) := h
      _ ≤ C / kD * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = C / kD := by ring
  rw [hg.deriv] at bgt
  have hLg : |tailFlux (fun w => Hm P E φm Qm (-w) u) z| ≤ B / kB := by
    have h := (family_flux (H := fun x v => Hm P E φm Qm (-x) v) hcontHj hkB hGbd hperH).2.2 u z hz'.1
    have h2 := h.2
    have he : Real.exp (-kB * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hz'.1, hkB.le]
    calc |tailFlux (fun w => Hm P E φm Qm (-w) u) z| ≤ B / kB * Real.exp (-kB * z) := h2
      _ ≤ B / kB * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = B / kB := by ring
  have hLk : |leftK P φm Qm z r u| ≤ Real.exp (Mm * r) := by
    have hbcont : ContinuousOn (fun w => -layerA P.Am P.x0 φm Qm (-w) u) (Ici 0) :=
      hbj.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
        (continuousOn_const (s := Ici (0:ℝ)) (c := u))) (fun _ hw => ⟨hw, trivial⟩)
    have hcap : ∀ w, 0 ≤ w → -layerA P.Am P.x0 φm Qm (-w) u ≤ Mm := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := (q.L u).amplitude (-w) (by linarith)
      have hpr := i.tr.in_interval u
      have hrm := i.h.range_m (P.x0 u, u) ⟨(i.h.geometry.interface_inside u).1.le, le_rfl⟩
      have hrp := i.h.range_p (P.x0 u, u) ⟨le_rfl, (i.h.geometry.interface_inside u).2.le⟩
      have hstate : φm (P.x0 u) u + Qm (-w) u ∈ Icc P.stateLo P.stateHi :=
        ⟨by linarith [hrm.1, hw1], by linarith [hpr.2, hrp.2, hw2]⟩
      have h1 : |layerA P.Am P.x0 φm Qm (-w) u| ≤ Mm := bMm _ hstate u
      have h2 := neg_abs_le (layerA P.Am P.x0 φm Qm (-w) u)
      linarith
    have h := kernel_le_exp (b := fun w => -layerA P.Am P.x0 φm Qm (-w) u) hbcont hcap hz'.1 hz'.2
    have hpos : 0 ≤ leftK P φm Qm z r u := (Real.exp_pos _).le
    rw [abs_of_nonneg hpos]
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith [hz'.1, hMm]))
  rw [hp.deriv]
  calc |(leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
          * tailFlux (fun w => Hm P E φm Qm (-w) u) z
        + leftK P φm Qm z r u * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u))|
      ≤ |leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u|
            * |tailFlux (fun w => Hm P E φm Qm (-w) u) z|
          + |leftK P φm Qm z r u|
            * |(-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u))| := by
        simpa only [abs_mul] using abs_add_le
          ((leftK P φm Qm z r u * ∫ w in z..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-w) v) u)
            * tailFlux (fun w => Hm P E φm Qm (-w) u) z)
          (leftK P φm Qm z r u * (-(∫ w in Ioi z, deriv (fun v => Hm P E φm Qm (-w) v) u)))
    _ ≤ (C1 * r) * (B / kB) + Real.exp (Mm * r) * (C / kD) :=
        add_le_add (mul_le_mul bkt hLg (abs_nonneg _) (mul_nonneg hC1.le hr))
          (mul_le_mul hLk bgt (abs_nonneg _) (Real.exp_pos _).le)
set_option maxHeartbeats 8000000 in
theorem left_integral_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt
      (fun t' => ∫ s in (0:ℝ)..r, leftK P φm Qm s r t'
        * tailFlux (fun w => Hm P E φm Qm (-w) t') s)
      (∫ s in (0:ℝ)..r,
        (leftK P φm Qm s r t * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
            * tailFlux (fun w => Hm P E φm Qm (-w) t) s
          + leftK P φm Qm s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))) t := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  have hbj := left_b_joint (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hcontHj : ContinuousOn (Function.uncurry (fun x v => Hm P E φm Qm (-x) v))
      (Ici 0 ×ˢ univ) := by
    refine ((left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont.comp
      (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_)
    intro p hp
    refine ⟨?_, hp.2⟩
    have hp0 : 0 ≤ p.1 := hp.1
    show -p.1 ≤ 0
    linarith
  have hperH : ∀ y ≥ 0, Function.Periodic (fun v => Hm P E φm Qm (-y) v) P.T := by
    intro y hy
    have h := (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per (-y)
      (show -y ≤ 0 by linarith)
    simpa only using h
  have hGbd : ∀ t' x, 0 ≤ x → |Hm P E φm Qm (-x) t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).1 (-x) (by linarith)
    rwa [abs_of_nonpos (by linarith : -x ≤ 0), neg_neg] at h
  have hKcont : ContinuousOn (fun p : ℝ × ℝ => leftK P φm Qm p.1 r p.2) (Ici 0 ×ˢ univ) :=
    leftK_continuousOn i q hr
  have hGcont : ContinuousOn (fun p : ℝ × ℝ => tailFlux (fun z => Hm P E φm Qm (-z) p.2) p.1)
      (Ici 0 ×ˢ univ) :=
    (family_flux (H := fun x v => Hm P E φm Qm (-x) v) hcontHj hkB hGbd hperH).1
  have hcont : ContinuousOn
      (Function.uncurry (fun s t' => leftK P φm Qm s r t'
        * tailFlux (fun z => Hm P E φm Qm (-z) t') s)) (uIcc 0 r ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => leftK P φm Qm p.1 r p.2) (uIcc 0 r ×ˢ univ) := by
      rw [uIcc_of_le hr]
      exact hKcont.mono (fun p hp => ⟨hp.1.1, hp.2⟩)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => tailFlux (fun z => Hm P E φm Qm (-z) p.2) p.1)
        (uIcc 0 r ×ˢ univ) := by
      rw [uIcc_of_le hr]
      exact hGcont.mono (fun p hp => ⟨hp.1.1, hp.2⟩)
    exact h1.mul h2
  obtain ⟨L, hL, hbdL⟩ := leftF_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr
  have hmain := segment_integral_hasDerivAt
    (b := fun s t' => leftK P φm Qm s r t' * tailFlux (fun z => Hm P E φm Qm (-z) t') s)
    (s := 0) (r := r) (B' := L) hr hcont
    (fun z u hz => leftF_hasDerivAt i q hr hz) hbdL t
  convert hmain using 1
  · funext t'
    exact intervalIntegral.integral_of_le hr
  · rw [intervalIntegral.integral_of_le hr]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    have hs' : s ∈ Icc 0 r := ⟨hs.1.le, hs.2⟩
    exact (leftF_deriv_eq i q hr (by simpa only [uIcc_of_le hr] using hs')).symm
set_option maxHeartbeats 8000000 in
theorem left_response_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt
      (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) (-r) t')
      ((physSlope P φm φp Qm Qp E t - dVm P E φm t) * leftK P φm Qm 0 r t
        + dMinus P φm φp Qm Qp E t
            * (leftK P φm Qm 0 r t
                * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
        + ∫ s in (0:ℝ)..r,
            (leftK P φm Qm s r t * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
                * tailFlux (fun w => Hm P E φm Qm (-w) t) s
              + leftK P φm Qm s r t
                  * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))) t := by
  have h1 := left_dK_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q hr t
  have h2 := left_integral_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr t
  have h := h1.add h2
  have heq : (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) (-r) t')
      = (fun t' => dMinus P φm φp Qm Qp E t' * leftK P φm Qm 0 r t'
          + ∫ s in (0:ℝ)..r, leftK P φm Qm s r t'
              * tailFlux (fun z => Hm P E φm Qm (-z) t') s) := by
    funext t'
    exact leftY_decomp (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q hr t'
  rw [heq]
  exact h
set_option maxHeartbeats 8000000 in
theorem leftY_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ : ℝ} (hξ : ξ ≤ 0) (t : ℝ) :
    HasDerivAt
      (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t')
      ((physSlope P φm φp Qm Qp E t - dVm P E φm t) * leftK P φm Qm 0 (-ξ) t
        + dMinus P φm φp Qm Qp E t
            * (leftK P φm Qm 0 (-ξ) t
                * ∫ z in (0:ℝ)..(-ξ), deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
        + ∫ s in (0:ℝ)..(-ξ),
            (leftK P φm Qm s (-ξ) t
                * ∫ z in s..(-ξ), deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)
                * tailFlux (fun w => Hm P E φm Qm (-w) t) s
              + leftK P φm Qm s (-ξ) t
                  * (-(∫ x in Ioi s, deriv (fun v => Hm P E φm Qm (-x) v) t))) t := by
  have h := left_response_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q (r := -ξ) (by linarith) t
  convert h using 1
  · funext t'
    rw [neg_neg]
end DiplomPhysical.Pullback.ProtoR17e
