import SingularPerturbation.FirstOrder.R13Tail
import SingularPerturbation.FirstOrder.R5Proto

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
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR5
namespace DiplomPhysical.Pullback.ProtoR15
variable {b : ℝ → ℝ → ℝ} {B' A μ R s r : ℝ}
theorem segment_integral_hasDerivAt (hsr : s ≤ r)
    (hcont : ContinuousOn (Function.uncurry b) (uIcc s r ×ˢ univ))
    (hder : ∀ z u, z ∈ uIcc s r → HasDerivAt (fun v => b z v) (deriv (fun v => b z v) u) u)
    (hbd : ∀ u z, z ∈ uIcc s r → |deriv (fun v => b z v) u| ≤ B')
    (t : ℝ) :
    HasDerivAt (fun t => ∫ z in Ioc s r, b z t) (∫ z in Ioc s r, deriv (fun v => b z v) t) t := by
  have hmono : ContinuousOn (Function.uncurry b) (Ioc s r ×ˢ univ) :=
    hcont.mono (fun p hp => ⟨uIoc_subset_uIcc (by rw [uIoc_of_le hsr]; exact hp.1), hp.2⟩)
  have hmeas : AEStronglyMeasurable (fun z => deriv (fun v => b z v) t)
      (volume.restrict (Ioc s r)) :=
    mass_deriv_aestronglyMeasurable (Ioc s r) measurableSet_Ioc hmono
      (fun z u hz => hder z u (uIoc_subset_uIcc (by rw [uIoc_of_le hsr]; exact hz))) t
  have hcontOn : ∀ u : ℝ, ContinuousOn (fun z => b z u) (Ioc s r) := fun u =>
    hmono.comp ((continuousOn_id (s := Ioc s r)).prodMk
      (continuousOn_const (s := Ioc s r) (c := u))) (fun z hz => ⟨hz, trivial⟩)
  have hF_meas : ∀ᶠ u : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun z => b z u) (volume.restrict (Ioc s r)) := by
    filter_upwards with u
    exact (hcontOn u).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (fun z => b z t) (volume.restrict (Ioc s r)) := by
    have hc : ContinuousOn (fun z => b z t) (uIcc s r) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, trivial⟩)
    exact hc.intervalIntegrable.1
  have hbound_int : Integrable (fun _ : ℝ => B') (volume.restrict (Ioc s r)) :=
    (intervalIntegrable_const (c := B') (a := s) (b := r) (μ := volume)).1
  have hbd_ae : ∀ᵐ a ∂(volume.restrict (Ioc s r)), ∀ u ∈ univ,
      ‖deriv (fun v => b a v) u‖ ≤ B' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    intro u _
    simpa only [Real.norm_eq_abs] using hbd u a (uIoc_subset_uIcc (by rw [uIoc_of_le hsr]; exact ha))
  have hdiff : ∀ᵐ a ∂(volume.restrict (Ioc s r)), ∀ u ∈ univ,
      HasDerivAt (fun v => b a v) (deriv (fun v => b a v) u) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    intro u _
    exact hder a u (uIoc_subset_uIcc (by rw [uIoc_of_le hsr]; exact ha))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc s r)) (F := fun u z => b z u)
    (F' := fun u z => deriv (fun v => b z v) u) (bound := fun _ => B')
    (x₀ := t) (s := univ) univ_mem hF_meas hF_int hmeas hbd_ae hbound_int hdiff).2
theorem kernel_hasDerivAt (hsr : s ≤ r)
    (hcont : ContinuousOn (Function.uncurry b) (uIcc s r ×ˢ univ))
    (hder : ∀ z u, z ∈ uIcc s r → HasDerivAt (fun v => b z v) (deriv (fun v => b z v) u) u)
    (hbd : ∀ u z, z ∈ uIcc s r → |deriv (fun v => b z v) u| ≤ B')
    (t : ℝ) :
    HasDerivAt (fun t => kernel (fun z => b z t) s r)
      (kernel (fun z => b z t) s r * ∫ z in s..r, deriv (fun v => b z v) t) t := by
  have hI := segment_integral_hasDerivAt (b := b) hsr hcont hder hbd t
  have hI' : HasDerivAt (fun u => ∫ z in s..r, b z u)
      (∫ z in s..r, deriv (fun v => b z v) t) t := by
    convert hI using 1
    · funext u
      exact intervalIntegral.integral_of_le hsr
    · exact intervalIntegral.integral_of_le hsr
  have h := hI'.exp
  convert h using 1
  · funext u
    simp only [kernel]
  · simp only [kernel]
theorem kernel_deriv_bound
    (hcont : ContinuousOn (Function.uncurry b) (uIcc s r ×ˢ univ))
    (hder : ∀ z u, z ∈ uIcc s r → HasDerivAt (fun v => b z v) (deriv (fun v => b z v) u) u)
    (hbd : ∀ u z, z ∈ uIcc s r → |deriv (fun v => b z v) u| ≤ B')
    (hA : 0 ≤ A) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (cap : ∀ t z, 0 ≤ z → b z t ≤ A) (tail : ∀ t z, R ≤ z → b z t ≤ -μ)
    (hb : ContinuousOn (fun z => b z t) (Ici 0)) (hs : 0 ≤ s) (hsr : s ≤ r) :
    |deriv (fun t => kernel (fun z => b z t) s r) t|
      ≤ (B' * Real.exp ((A + μ) * R)) * (r - s) * Real.exp (-μ * (r - s)) := by
  have hkpos : (0 : ℝ) < kernel (fun z => b z t) s r := Real.exp_pos _
  rw [(kernel_hasDerivAt (b := b) hsr hcont hder hbd t).deriv, abs_mul, abs_of_pos hkpos]
  have hK : kernel (fun z => b z t) s r ≤ Real.exp ((A + μ) * R) * Real.exp (-μ * (r - s)) :=
    kernel_bound hb hA hμ hR (fun z hz => cap t z hz) (fun z hz => tail t z hz) hs hsr
  have hI : |∫ z in s..r, deriv (fun v => b z v) t| ≤ B' * (r - s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun z => deriv (fun v => b z v) t) (a := s) (b := r) (C := B') (fun z hz => by
        rw [Real.norm_eq_abs]
        exact hbd t z (uIoc_subset_uIcc hz))
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ r - s)] at h
  have h0 : 0 ≤ kernel (fun z => b z t) s r := (Real.exp_pos _).le
  calc kernel (fun z => b z t) s r * |∫ z in s..r, deriv (fun v => b z v) t|
      ≤ (Real.exp ((A + μ) * R) * Real.exp (-μ * (r - s))) * (B' * (r - s)) :=
        mul_le_mul hK hI (abs_nonneg _)
          (by positivity : (0:ℝ) ≤ Real.exp ((A + μ) * R) * Real.exp (-μ * (r - s)))
    _ = (B' * Real.exp ((A + μ) * R)) * (r - s) * Real.exp (-μ * (r - s)) := by ring
set_option maxHeartbeats 2000000 in
theorem right_kernel_hasDerivAt {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {s r : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ r) (t : ℝ) :
    HasDerivAt (fun t => kernel (fun z => layerA P.Ap P.x0 φp Qp z t) s r)
      (kernel (fun z => layerA P.Ap P.x0 φp Qp z t) s r
        * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t) t := by
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcont : ContinuousOn (Function.uncurry (fun z v => layerA P.Ap P.x0 φp Qp z v))
      (uIcc s r ×ˢ univ) := by
    refine hcont0.mono (fun p hp => ⟨?_, hp.2⟩)
    have hp1 : p.1 ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hp.1
    exact hs.trans hp1.1
  have hder : ∀ z u, z ∈ uIcc s r →
      HasDerivAt (fun v => layerA P.Ap P.x0 φp Qp z v)
        (deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hz0 : 0 ≤ z := hs.trans hz'.1
    have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i q z u hz0
    simpa only [h.deriv] using h
  have hbd : ∀ u z, z ∈ uIcc s r →
      |deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hz0 : 0 ≤ z := hs.trans hz'.1
    rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q z u hz0).deriv]
    exact (hdir u).2 z hz0
  exact kernel_hasDerivAt (b := fun z v => layerA P.Ap P.x0 φp Qp z v) hsr hcont hder hbd t
set_option maxHeartbeats 2000000 in
theorem right_kernel_deriv_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ}
    {p₀ : ℝ → ℝ} {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ μ > 0, ∀ s r : ℝ, 0 ≤ s → s ≤ r → ∀ t,
      |deriv (fun t => kernel (fun z => layerA P.Ap P.x0 φp Qp z t) s r) t|
        ≤ C * (r - s) * Real.exp (-μ * (r - s)) := by
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Mp, hMp, bMp⟩ := phase_bound (F := fun y t => P.Ap y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Ap_c3 i).continuousOn (by
      intro y hy t
      show P.Ap y (P.x0 (t + P.T)) (t + P.T) 0 = P.Ap y (P.x0 t) t 0
      rw [i.h.geometry.interface_periodic t]
      exact i.ip.2 y hy t)
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  refine ⟨(K5 + 1) * Real.exp ((Mp + μ0) * R), by positivity, μ0, hμ0, fun s r hs hsr t => ?_⟩
  have hcont' : ContinuousOn (Function.uncurry (fun z v => layerA P.Ap P.x0 φp Qp z v))
      (uIcc s r ×ˢ univ) := by
    refine hcont0.mono (fun p hp => ⟨?_, hp.2⟩)
    have hp1 : p.1 ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hp.1
    exact hs.trans hp1.1
  have hder : ∀ z u, z ∈ uIcc s r →
      HasDerivAt (fun v => layerA P.Ap P.x0 φp Qp z v)
        (deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hz0 : 0 ≤ z := hs.trans hz'.1
    have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i q z u hz0
    simpa only [h.deriv] using h
  have hbd : ∀ u z, z ∈ uIcc s r →
      |deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hz0 : 0 ≤ z := hs.trans hz'.1
    rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q z u hz0).deriv]
    exact (hdir u).2 z hz0
  have hcap : ∀ t z, 0 ≤ z → layerA P.Ap P.x0 φp Qp z t ≤ Mp := by
    intro t z hz
    obtain ⟨hz1, hz2⟩ := (q.R t).amplitude z hz
    have hpr := i.tr.in_interval t
    have hrm := i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    have hstate : φp (P.x0 t) t + Qp z t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hpr.1, hrm.1, hz1], by linarith [hz2, hrp.2]⟩
    exact (le_abs_self _).trans (bMp _ hstate t)
  have htail : ∀ t z, R ≤ z → layerA P.Ap P.x0 φp Qp z t ≤ -μ0 := by
    intro t z hz
    exact (sgn t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 z hz
  have hb : ContinuousOn (fun z => layerA P.Ap P.x0 φp Qp z t) (Ici 0) :=
    hcont0.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
      (continuousOn_const (s := Ici (0:ℝ)) (c := t))) (fun z hz => ⟨hz, trivial⟩)
  have hbound := kernel_deriv_bound (b := fun z v => layerA P.Ap P.x0 φp Qp z v) (B' := K5)
    (A := Mp) (μ := μ0) (R := R) hcont' hder hbd hMp hμ0.le hR.le hcap htail hb hs hsr
  refine hbound.trans ?_
  have hrs : 0 ≤ r - s := by linarith
  have hexp0 : 0 ≤ Real.exp (-μ0 * (r - s)) := (Real.exp_pos _).le
  have hMpos : 0 < Real.exp ((Mp + μ0) * R) := Real.exp_pos _
  gcongr
  linarith
set_option maxHeartbeats 2000000 in
theorem left_kernel_hasDerivAt {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {s r : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ r) (t : ℝ) :
    HasDerivAt (fun t => kernel (fun z => -layerA P.Am P.x0 φm Qm (-z) t) s r)
      (kernel (fun z => -layerA P.Am P.x0 φm Qm (-z) t) s r
        * ∫ z in s..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t) t := by
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Am P.x0 φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcont : ContinuousOn (Function.uncurry (fun z v => -layerA P.Am P.x0 φm Qm (-z) v))
      (uIcc s r ×ˢ univ) := by
    refine (hcont0.comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_).neg
    intro p hp
    have hp1 : p.1 ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hp.1
    exact ⟨show -p.1 ≤ 0 by linarith [hs.trans hp1.1], hp.2⟩
  have hder : ∀ z u, z ∈ uIcc s r →
      HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hs.trans hz'.1])).neg
      convert h using 1
    simpa only [hneg.deriv] using hneg
  have hbd : ∀ u z, z ∈ uIcc s r →
      |deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hs.trans hz'.1])).neg
      convert h using 1
    rw [hneg.deriv, abs_neg]
    exact (hdir u).1 (-z) (by linarith [hs.trans hz'.1])
  exact kernel_hasDerivAt (b := fun z v => -layerA P.Am P.x0 φm Qm (-z) v) hsr hcont hder hbd t
set_option maxHeartbeats 2000000 in
theorem left_kernel_deriv_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ}
    {p₀ : ℝ → ℝ} {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ μ > 0, ∀ s r : ℝ, 0 ≤ s → s ≤ r → ∀ t,
      |deriv (fun t => kernel (fun z => -layerA P.Am P.x0 φm Qm (-z) t) s r) t|
        ≤ C * (r - s) * Real.exp (-μ * (r - s)) := by
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Mm, hMm, bMm⟩ := phase_bound (F := fun y t => P.Am y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Am_c3 i).continuousOn (by
      intro y hy t
      show P.Am y (P.x0 (t + P.T)) (t + P.T) 0 = P.Am y (P.x0 t) t 0
      rw [i.h.geometry.interface_periodic t]
      exact i.ip.1 y hy t)
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Am P.x0 φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  refine ⟨(K5 + 1) * Real.exp ((Mm + μ0) * R), by positivity, μ0, hμ0, fun s r hs hsr t => ?_⟩
  have hcont' : ContinuousOn (Function.uncurry (fun z v => -layerA P.Am P.x0 φm Qm (-z) v))
      (uIcc s r ×ˢ univ) := by
    refine (hcont0.comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_).neg
    intro p hp
    have hp1 : p.1 ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hp.1
    exact ⟨show -p.1 ≤ 0 by linarith [hs.trans hp1.1], hp.2⟩
  have hder : ∀ z u, z ∈ uIcc s r →
      HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hs.trans hz'.1])).neg
      convert h using 1
    simpa only [hneg.deriv] using hneg
  have hbd : ∀ u z, z ∈ uIcc s r →
      |deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc s r := by simpa only [uIcc_of_le hsr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hs.trans hz'.1])).neg
      convert h using 1
    rw [hneg.deriv, abs_neg]
    exact (hdir u).1 (-z) (by linarith [hs.trans hz'.1])
  have hcap : ∀ t z, 0 ≤ z → -layerA P.Am P.x0 φm Qm (-z) t ≤ Mm := by
    intro t z hz
    obtain ⟨hz1, hz2⟩ := (q.L t).amplitude (-z) (by linarith)
    have hpr := i.tr.in_interval t
    have hrm := i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    have hstate : φm (P.x0 t) t + Qm (-z) t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hrm.1, hz1], by linarith [hpr.2, hrp.2, hz2]⟩
    have h1 : |layerA P.Am P.x0 φm Qm (-z) t| ≤ Mm := bMm _ hstate t
    have h2 := neg_abs_le (layerA P.Am P.x0 φm Qm (-z) t)
    linarith
  have htail : ∀ t z, R ≤ z → -layerA P.Am P.x0 φm Qm (-z) t ≤ -μ0 := by
    intro t z hz
    have h := (sgn t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 (-z) (by linarith)
    have hh : layerA P.Am P.x0 φm Qm (-z) t
        = P.Am (φm (P.x0 t) t + Qm (-z) t) (P.x0 t) t 0 := rfl
    rw [hh]
    linarith
  have hb : ContinuousOn (fun z => -layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
    have h0 : ContinuousOn (fun z => layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
      refine hcont0.comp (f := fun z : ℝ => (-z, t)) ?_ ?_
      · exact (((continuous_neg.comp continuous_id).prodMk continuous_const)).continuousOn
      · intro z hz
        refine ⟨?_, trivial⟩
        have hz0 : 0 ≤ z := hz
        show -z ≤ 0
        linarith
    have hneg := h0.neg
    simpa only [Pi.neg_def] using hneg
  have hbound := kernel_deriv_bound (b := fun z v => -layerA P.Am P.x0 φm Qm (-z) v) (B' := K5)
    (A := Mm) (μ := μ0) (R := R) hcont' hder hbd hMm hμ0.le hR.le hcap htail hb hs hsr
  refine hbound.trans ?_
  have hrs : 0 ≤ r - s := by linarith
  have hexp0 : 0 ≤ Real.exp (-μ0 * (r - s)) := (Real.exp_pos _).le
  have hMpos : 0 < Real.exp ((Mm + μ0) * R) := Real.exp_pos _
  gcongr
  linarith
end DiplomPhysical.Pullback.ProtoR15
