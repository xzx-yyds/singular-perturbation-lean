/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.LinearComparison

/-! Nonlinear comparison and barrier enclosures for the general two-region RDA operator. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularPerturbation.ReactionDiffusion
open scoped Topology Interval intervalIntegral ContDiff

namespace SingularPerturbation.ReactionDiffusion.Comparison

private theorem dx_sub_value {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y => u y t) x) (hv : DifferentiableAt ℝ (fun y => v y t) x) :
    dx (fun x t => u x t - v x t) x t = dx u x t - dx v x t := by
  exact deriv_sub hu hv

private theorem dt_sub_value {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s => u x s) t) (hv : DifferentiableAt ℝ (fun s => v x s) t) :
    dt (fun x t => u x t - v x t) x t = dt u x t - dt v x t := by
  exact deriv_sub hu hv

private theorem mem_nhds_slice {S : Set (ℝ × ℝ)} (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S) :
    {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds hp)

private theorem dxx_sub_on {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx (fun x t => u x t - v x t) p.1 p.2 = dxx u p.1 p.2 - dxx v p.1 p.2 := by
  have heq : (fun x => dx (fun x t => u x t - v x t) x p.2) =ᶠ[𝓝 p.1]
      ((fun x => dx u x p.2) - fun x => dx v x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact dx_sub_value (hu.has_dx (x,p.2) hx).differentiableAt
      (hv.has_dx (x,p.2) hx).differentiableAt
  change deriv (fun x => dx (fun x t => u x t - v x t) x p.2) p.1 = _
  rw [heq.deriv_eq]
  exact deriv_sub (hu.has_dxx p hp).differentiableAt (hv.has_dxx p hp).differentiableAt

private theorem spatial_sub {S : Set (ℝ × ℝ)} {u v : Function2}
    (hu : GeneralSpatialClassOn u S) (hv : GeneralSpatialClassOn v S) :
    GeneralSpatialClassOn (fun x t => u x t - v x t) S where
  continuous := hu.continuous.sub hv.continuous
  has_dx := by
    intro p hp
    rw [dx_sub_value (hu.has_dx p hp).differentiableAt (hv.has_dx p hp).differentiableAt]
    exact (hu.has_dx p hp).sub (hv.has_dx p hp)
  continuous_dx := by
    apply (hu.continuous_dx.sub hv.continuous_dx).congr
    intro p hp
    exact dx_sub_value (hu.has_dx p hp).differentiableAt (hv.has_dx p hp).differentiableAt

private theorem parabolic_sub {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S) :
    GeneralParabolicClassOn (fun x t => u x t - v x t) S where
  toGeneralSpatialClassOn := spatial_sub hu.toGeneralSpatialClassOn hv.toGeneralSpatialClassOn
  has_dxx := by
    intro p hp
    have heq : (fun x => dx (fun x t => u x t - v x t) x p.2) =ᶠ[𝓝 p.1]
        ((fun x => dx u x p.2) - fun x => dx v x p.2) := by
      filter_upwards [mem_nhds_slice hS hp] with x hx
      exact dx_sub_value (hu.has_dx (x,p.2) hx).differentiableAt
        (hv.has_dx (x,p.2) hx).differentiableAt
    rw [dxx_sub_on hS hu hv hp]
    exact heq.hasDerivAt_iff.mpr ((hu.has_dxx p hp).sub (hv.has_dxx p hp))
  has_dt := by
    intro p hp
    rw [dt_sub_value (hu.has_dt p hp).differentiableAt (hv.has_dt p hp).differentiableAt]
    exact (hu.has_dt p hp).sub (hv.has_dt p hp)
  continuous_dxx := by
    apply (hu.continuous_dxx.sub hv.continuous_dxx).congr
    intro p hp
    exact dxx_sub_on hS hu hv hp
  continuous_dt := by
    apply (hu.continuous_dt.sub hv.continuous_dt).congr
    intro p hp
    exact dt_sub_value (hu.has_dt p hp).differentiableAt (hv.has_dt p hp).differentiableAt

private theorem traces_sub {x0 : ℝ → ℝ} {times : Set ℝ} {u v : Function2}
    (hu : FutureTracesOn x0 times u) (hv : FutureTracesOn x0 times v) :
    FutureTracesOn x0 times (fun x t => u x t - v x t) where
  left := by
    intro t ht
    have h1 := hu.left t ht
    have h2 := hv.left t ht
    have hval : derivWithin (fun x => u x t-v x t) (Iio (x0 t)) (x0 t) =
        derivWithin (fun x => u x t) (Iio (x0 t)) (x0 t) -
          derivWithin (fun x => v x t) (Iio (x0 t)) (x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2
  right := by
    intro t ht
    have h1 := hu.right t ht
    have h2 := hv.right t ht
    have hval : derivWithin (fun x => u x t-v x t) (Ioi (x0 t)) (x0 t) =
        derivWithin (fun x => u x t) (Ioi (x0 t)) (x0 t) -
          derivWithin (fun x => v x t) (Ioi (x0 t)) (x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2

private theorem isOpen_side {P : GeneralRDAProblem} (hP : GoodGeometry P) (side : Side) :
    IsOpen (sideOpenOn P.a P.b P.x0 side) := by
  cases side
  · exact isOpen_leftOpenOn hP.cont
  · exact isOpen_rightOpenOn hP.cont

private theorem isOpen_future (τ : ℝ) : IsOpen (futureOpenOn τ) :=
  isOpen_lt continuous_const continuous_snd

private theorem ibClass_sub {P : GeneralRDAProblem} (hP : GoodGeometry P) {τ : ℝ}
    {u v : Function2} (hu : IBClassOn hP.geom τ u) (hv : IBClassOn hP.geom τ v) :
    IBClassOn hP.geom τ (fun x t => u x t - v x t) where
  continuous := hu.continuous.sub hv.continuous
  parabolic_m := parabolic_sub ((isOpen_side hP .minus).inter (isOpen_future τ)) hu.parabolic_m hv.parabolic_m
  parabolic_p := parabolic_sub ((isOpen_side hP .plus).inter (isOpen_future τ)) hu.parabolic_p hv.parabolic_p
  traces := traces_sub hu.traces hv.traces

private theorem periodicClass_sub {P : GeneralRDAProblem} (hP : GoodGeometry P) {u v : Function2}
    (hu : PeriodicClassOn hP.geom u) (hv : PeriodicClassOn hP.geom v) :
    PeriodicClassOn hP.geom (fun x t => u x t - v x t) where
  continuous := hu.continuous.sub hv.continuous
  parabolic_m := parabolic_sub (isOpen_side hP .minus) hu.parabolic_m hv.parabolic_m
  parabolic_p := parabolic_sub (isOpen_side hP .plus) hu.parabolic_p hv.parabolic_p
  traces := traces_sub hu.traces hv.traces
  periodic := by
    intro x hx t
    rw [hu.periodic x hx t, hv.periodic x hx t]

private theorem parabolic_mono {u : Function2} {S T : Set (ℝ × ℝ)}
    (h : GeneralParabolicClassOn u S) (hST : T ⊆ S) : GeneralParabolicClassOn u T where
  toGeneralSpatialClassOn :=
    ⟨h.continuous.mono hST, fun p hp => h.has_dx p (hST hp), h.continuous_dx.mono hST⟩
  has_dxx := fun p hp => h.has_dxx p (hST hp)
  has_dt := fun p hp => h.has_dt p (hST hp)
  continuous_dxx := h.continuous_dxx.mono hST
  continuous_dt := h.continuous_dt.mono hST

private theorem traces_mono {x0 : ℝ → ℝ} {S T : Set ℝ} {u : Function2}
    (h : FutureTracesOn x0 S u) (hTS : T ⊆ S) : FutureTracesOn x0 T u where
  left := fun t ht => h.left t (hTS ht)
  right := fun t ht => h.right t (hTS ht)

private theorem sideOpen_subset_closed {P : GeneralRDAProblem} {side : Side} :
    sideOpenOn P.a P.b P.x0 side ⊆ sideClosedOn P.a P.b P.x0 side := by
  cases side <;> intro p hp <;> exact ⟨hp.1.le,hp.2.le⟩

private theorem strip_future_subset {P : GeneralRDAProblem} {τ : ℝ} :
    futureClosedOn P.a P.b τ ⊆ stripOn P.a P.b := by
  intro p hp
  exact ⟨hp.1,mem_univ _⟩

private theorem interfaceJump_sub {x0 : ℝ → ℝ} {u v : Function2} {t : ℝ}
    (huR : DifferentiableWithinAt ℝ (fun x => u x t) (Ioi (x0 t)) (x0 t))
    (huL : DifferentiableWithinAt ℝ (fun x => u x t) (Iio (x0 t)) (x0 t))
    (hvR : DifferentiableWithinAt ℝ (fun x => v x t) (Ioi (x0 t)) (x0 t))
    (hvL : DifferentiableWithinAt ℝ (fun x => v x t) (Iio (x0 t)) (x0 t)) :
    interfaceJumpOn x0 (fun x t => u x t - v x t) t =
      interfaceJumpOn x0 u t - interfaceJumpOn x0 v t := by
  have hR : derivWithin (fun x => u x t-v x t) (Ioi (x0 t)) (x0 t) =
      derivWithin (fun x => u x t) (Ioi (x0 t)) (x0 t) -
        derivWithin (fun x => v x t) (Ioi (x0 t)) (x0 t) := derivWithin_sub huR hvR
  have hL : derivWithin (fun x => u x t-v x t) (Iio (x0 t)) (x0 t) =
      derivWithin (fun x => u x t) (Iio (x0 t)) (x0 t) -
        derivWithin (fun x => v x t) (Iio (x0 t)) (x0 t) := derivWithin_sub huL hvL
  unfold interfaceJumpOn
  rw [hR,hL]
  ring

/-- FTC along the state segment, using only one-sided state derivatives and their continuity. -/
private theorem stateMean_sub_aux {P : GeneralRDAProblem} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    {e x t ul vl : ℝ}
    (hd : ∀ z ∈ Icc P.lo P.hi, HasDerivWithinAt (fun v => F v x t e)
      (derivWithin (fun v => F v x t e) (Icc P.lo P.hi) z) (Icc P.lo P.hi) z)
    (hc : ContinuousOn (derivWithin (fun v => F v x t e) (Icc P.lo P.hi)) (Icc P.lo P.hi))
    (hu : ul ∈ Icc P.lo P.hi) (hv : vl ∈ Icc P.lo P.hi) :
    F vl x t e - F ul x t e =
      (∫ s in (0 : ℝ)..1, derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
        (ul + s * (vl-ul))) * (vl-ul) := by
  by_cases hsame : ul = vl
  · rw [hsame,sub_self,sub_self,mul_zero]
  have hst : P.lo < P.hi := by
    rcases lt_or_gt_of_ne hsame with h | h
    · exact hu.1.trans_lt (h.trans_le hv.2)
    · exact hv.1.trans_lt (h.trans_le hu.2)
  have hlincont : ContinuousOn (fun s : ℝ => ul+s*(vl-ul)) (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hlinmap : MapsTo (fun s : ℝ => ul+s*(vl-ul)) (Icc (0 : ℝ) 1) (Icc P.lo P.hi) := by
    intro s hs
    have hs0 : 0 ≤ 1-s := by linarith [hs.2]
    have heq : (1-s)*ul+s*vl = ul+s*(vl-ul) := by ring
    change ul+s*(vl-ul) ∈ Icc P.lo P.hi
    rw [← heq]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 hs0,mul_le_mul_of_nonneg_left hv.1 hs.1],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 hs0,mul_le_mul_of_nonneg_left hv.2 hs.1]⟩
  have hFcont : ContinuousOn (fun s : ℝ => F (ul+s*(vl-ul)) x t e) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.comp (fun z hz => (hd z hz).continuousWithinAt) hlincont hlinmap
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => F (ul+s*(vl-ul)) x t e)
        (derivWithin (fun z => F z x t e) (Icc P.lo P.hi) (ul+s*(vl-ul))*(vl-ul)) s := by
    intro s hs
    have hys : ul+s*(vl-ul) ∈ Ioo P.lo P.hi := by
      rcases lt_or_gt_of_ne hsame with h | h
      · have h1 : 0 < s*(vl-ul) := mul_pos hs.1 (sub_pos.mpr h)
        have h2 : s*(vl-ul) < vl-ul := by
          have := mul_lt_mul_of_pos_right hs.2 (sub_pos.mpr h)
          linarith
        exact ⟨by linarith [hu.1],by linarith [hv.2]⟩
      · have heq : ul+s*(vl-ul) = vl+(1-s)*(ul-vl) := by ring
        rw [heq]
        have h1 : 0 < (1-s)*(ul-vl) := mul_pos (by linarith [hs.2]) (sub_pos.mpr h)
        have h2 : (1-s)*(ul-vl) < ul-vl := by
          have := mul_lt_mul_of_pos_right (by linarith [hs.1] : 1-s < 1) (sub_pos.mpr h)
          linarith
        exact ⟨by linarith [hv.1],by linarith [hu.2]⟩
    have hmem := Ioo_subset_Icc_self hys
    have hnhd : Icc P.lo P.hi ∈ 𝓝 (ul+s*(vl-ul)) :=
      mem_of_superset (Ioo_mem_nhds hys.1 hys.2) Ioo_subset_Icc_self
    have hinner : HasDerivAt (fun z => F z x t e)
        (derivWithin (fun z => F z x t e) (Icc P.lo P.hi) (ul+s*(vl-ul))) (ul+s*(vl-ul)) :=
      (hd _ hmem).hasDerivAt hnhd
    have hlinD : HasDerivAt (fun s : ℝ => ul+s*(vl-ul)) (vl-ul) s := by
      simpa using (((hasDerivAt_id s).mul_const (vl-ul)).const_add ul)
    exact hinner.comp s hlinD
  have hdcont : ContinuousOn
      (fun s : ℝ => derivWithin (fun z => F z x t e) (Icc P.lo P.hi) (ul+s*(vl-ul)))
      (Icc (0 : ℝ) 1) := hc.comp hlincont hlinmap
  have hint : IntervalIntegrable
      (fun s : ℝ => derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
        (ul+s*(vl-ul))*(vl-ul)) MeasureTheory.volume 0 1 := by
    have hh : ContinuousOn
        (fun s : ℝ => derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
          (ul+s*(vl-ul))*(vl-ul)) (Icc (0 : ℝ) 1) :=
      hdcont.mul (continuousOn_const (c := vl-ul))
    have hh' : ContinuousOn
        (fun s : ℝ => derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
          (ul+s*(vl-ul))*(vl-ul)) (uIcc (0 : ℝ) 1) := by
      simpa [uIcc] using hh
    exact hh'.intervalIntegrable
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
    zero_le_one hFcont hderiv hint
  rw [show ul+1*(vl-ul)=vl by ring,show ul+0*(vl-ul)=ul by ring] at H
  rw [← intervalIntegral.integral_mul_const]
  exact H.symm

private theorem stateMean_A_sub {P : GeneralRDAProblem} {e : ℝ}
    (hreg : GeneralCoeffRegularity P e) {side : Side} {x t ul vl : ℝ}
    (hp : (x,t) ∈ sideClosedOn P.a P.b P.x0 side)
    (hu : ul ∈ Icc P.lo P.hi) (hv : vl ∈ Icc P.lo P.hi) :
    P.A side vl x t e-P.A side ul x t e = stateMeanOn P (P.A side) e
      (fun _ _ => ul) (fun _ _ => vl) x t*(vl-ul) := by
  exact stateMean_sub_aux (fun z hz => (hreg.state_deriv side x t hp z hz).1)
    (hreg.state_deriv_continuous side x t hp).1 hu hv

private theorem stateMean_f_sub {P : GeneralRDAProblem} {e : ℝ}
    (hreg : GeneralCoeffRegularity P e) {side : Side} {x t ul vl : ℝ}
    (hp : (x,t) ∈ sideClosedOn P.a P.b P.x0 side)
    (hu : ul ∈ Icc P.lo P.hi) (hv : vl ∈ Icc P.lo P.hi) :
    P.f side vl x t e-P.f side ul x t e = stateMeanOn P (P.f side) e
      (fun _ _ => ul) (fun _ _ => vl) x t*(vl-ul) := by
  exact stateMean_sub_aux (fun z hz => (hreg.state_deriv side x t hp z hz).2)
    (hreg.state_deriv_continuous side x t hp).2 hu hv

private theorem stateMean_abs_le {P : GeneralRDAProblem} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    {e C x t ul vl : ℝ}
    (hC : ∀ z ∈ Icc P.lo P.hi,
      |derivWithin (fun v => F v x t e) (Icc P.lo P.hi) z| ≤ C)
    (hu : ul ∈ Icc P.lo P.hi) (hv : vl ∈ Icc P.lo P.hi) :
    |∫ s in (0 : ℝ)..1, derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
      (ul+s*(vl-ul))| ≤ C := by
  have hbnd : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖derivWithin (fun z => F z x t e) (Icc P.lo P.hi) (ul+s*(vl-ul))‖ ≤ C := by
    intro s hs
    have hs' : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc] using hs
    have hs0 : 0 ≤ 1-s := by linarith [hs'.2]
    have hmem : ul+s*(vl-ul) ∈ Icc P.lo P.hi := by
      have heq : (1-s)*ul+s*vl = ul+s*(vl-ul) := by ring
      rw [← heq]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 hs0,
          mul_le_mul_of_nonneg_left hv.1 hs'.1.le],
        by nlinarith [mul_le_mul_of_nonneg_left hu.2 hs0,
          mul_le_mul_of_nonneg_left hv.2 hs'.1.le]⟩
    exact hC _ hmem
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  simpa [Real.norm_eq_abs] using H

/-- Exact residual linearization with the drift evaluated at the upper state. -/
theorem rdaResidual_sub_left {P : GeneralRDAProblem} {side : Side} {e : ℝ}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S)
    {p : ℝ × ℝ} (hp : p ∈ S)
    (hA : P.A side (v p.1 p.2) p.1 p.2 e-P.A side (u p.1 p.2) p.1 p.2 e =
      stateMeanOn P (P.A side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2))
    (hf : P.f side (v p.1 p.2) p.1 p.2 e-P.f side (u p.1 p.2) p.1 p.2 e =
      stateMeanOn P (P.f side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2)) :
    rdaResidual P side e v p.1 p.2-rdaResidual P side e u p.1 p.2 =
      generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e v)
        (secantZeroOn P side e u v u) (fun x t => v x t-u x t) p.1 p.2 := by
  simp only [rdaResidual,generalLinearOp,driftOn,secantZeroOn]
  rw [dxx_sub_on hS hv hu hp,
    dx_sub_value (hv.has_dx p hp).differentiableAt (hu.has_dx p hp).differentiableAt,
    dt_sub_value (hv.has_dt p hp).differentiableAt (hu.has_dt p hp).differentiableAt]
  have hA' : P.A side (v p.1 p.2) p.1 p.2 e = P.A side (u p.1 p.2) p.1 p.2 e +
      stateMeanOn P (P.A side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2) := by linarith
  have hf' : P.f side (v p.1 p.2) p.1 p.2 e = P.f side (u p.1 p.2) p.1 p.2 e +
      stateMeanOn P (P.f side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2) := by linarith
  rw [hA',hf']
  ring

/-- Exact residual linearization with the drift evaluated at the lower state. -/
theorem rdaResidual_sub_right {P : GeneralRDAProblem} {side : Side} {e : ℝ}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S)
    {p : ℝ × ℝ} (hp : p ∈ S)
    (hA : P.A side (v p.1 p.2) p.1 p.2 e-P.A side (u p.1 p.2) p.1 p.2 e =
      stateMeanOn P (P.A side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2))
    (hf : P.f side (v p.1 p.2) p.1 p.2 e-P.f side (u p.1 p.2) p.1 p.2 e =
      stateMeanOn P (P.f side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2)) :
    rdaResidual P side e v p.1 p.2-rdaResidual P side e u p.1 p.2 =
      generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e u)
        (secantZeroOn P side e u v v) (fun x t => v x t-u x t) p.1 p.2 := by
  simp only [rdaResidual,generalLinearOp,driftOn,secantZeroOn]
  rw [dxx_sub_on hS hv hu hp,
    dx_sub_value (hv.has_dx p hp).differentiableAt (hu.has_dx p hp).differentiableAt,
    dt_sub_value (hv.has_dt p hp).differentiableAt (hu.has_dt p hp).differentiableAt]
  have hA' : P.A side (v p.1 p.2) p.1 p.2 e = P.A side (u p.1 p.2) p.1 p.2 e +
      stateMeanOn P (P.A side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2) := by linarith
  have hf' : P.f side (v p.1 p.2) p.1 p.2 e = P.f side (u p.1 p.2) p.1 p.2 e +
      stateMeanOn P (P.f side) e u v p.1 p.2*(v p.1 p.2-u p.1 p.2) := by linarith
  rw [hA',hf']
  ring

private theorem finite_horizon_nonlinear {P : GeneralRDAProblem} (hP : GoodGeometry P)
    {e τ : ℝ} (hreg : GeneralCoeffRegularity P e) {lo hi ref bref : Function2}
    (hRlo : StateRangeOn P lo (futureClosedOn P.a P.b τ))
    (hRhi : StateRangeOn P hi (futureClosedOn P.a P.b τ))
    (hRb : StateRangeOn P bref (futureClosedOn P.a P.b τ))
    (href : FiniteHorizonGradientBoundOn hP.geom τ ref) :
    FiniteHorizonBoundsOn hP.geom τ (driftOn P .minus e bref) (driftOn P .plus e bref)
      (secantZeroOn P .minus e lo hi ref) (secantZeroOn P .plus e lo hi ref) := by
  obtain ⟨C,hC,hb⟩ := hreg.bounded
  intro S hτS
  obtain ⟨K,hK,hgrad⟩ := href S hτS
  let M := |e^P.advPow| * C + |e^P.advPow| * C * K + C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hM,?_,?_⟩
  · intro p hp hpS
    have hpc : p ∈ futureClosedOn P.a P.b τ :=
      ⟨⟨hp.1.1.le,(hp.1.2.trans (hP.inside _).2).le⟩,(show τ ≤ p.2 from le_of_lt hp.2)⟩
    have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 .minus := ⟨hp.1.1.le,hp.1.2.le⟩
    have hd := hb .minus p.1 p.2 (bref p.1 p.2) hps (hRb p hpc)
    have hma : |stateMeanOn P (P.A .minus) e lo hi p.1 p.2| ≤ C :=
      stateMean_abs_le (fun z hz => (hb .minus p.1 p.2 z hps hz).2.2.1) (hRlo p hpc) (hRhi p hpc)
    have hmf : |stateMeanOn P (P.f .minus) e lo hi p.1 p.2| ≤ C :=
      stateMean_abs_le (fun z hz => (hb .minus p.1 p.2 z hps hz).2.2.2) (hRlo p hpc) (hRhi p hpc)
    have hg : |dx ref p.1 p.2| ≤ K := hgrad p ⟨Or.inl hp.1,hp.2⟩ hpS
    have hb' : |driftOn P .minus e bref p.1 p.2| ≤ |e^P.advPow| * C := by
      simp only [driftOn,abs_mul]
      exact mul_le_mul_of_nonneg_left hd.1 (abs_nonneg _)
    have hs' : |secantZeroOn P .minus e lo hi ref p.1 p.2| ≤ |e^P.advPow| * C * K + C := by
      simp only [secantZeroOn]
      apply (abs_add_le _ _).trans
      have hm : |e^P.advPow*stateMeanOn P (P.A .minus) e lo hi p.1 p.2*dx ref p.1 p.2| ≤
          |e^P.advPow| * C * K := by
        rw [abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hma (abs_nonneg _)) hg (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) hC)
      exact add_le_add hm hmf
    have hq : 0 ≤ |e^P.advPow| * C := mul_nonneg (abs_nonneg _) hC
    have hqk : 0 ≤ |e^P.advPow| * C * K := mul_nonneg hq hK
    have hn : -(|e^P.advPow| * C * K + C) ≤ secantZeroOn P .minus e lo hi ref p.1 p.2 :=
      neg_le_of_abs_le hs'
    exact ⟨hb'.trans (by dsimp [M]; linarith),by dsimp [M]; linarith⟩
  · intro p hp hpS
    have hpc : p ∈ futureClosedOn P.a P.b τ :=
      ⟨⟨((hP.inside _).1.trans hp.1.1).le,hp.1.2.le⟩,(show τ ≤ p.2 from le_of_lt hp.2)⟩
    have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 .plus := ⟨hp.1.1.le,hp.1.2.le⟩
    have hd := hb .plus p.1 p.2 (bref p.1 p.2) hps (hRb p hpc)
    have hma : |stateMeanOn P (P.A .plus) e lo hi p.1 p.2| ≤ C :=
      stateMean_abs_le (fun z hz => (hb .plus p.1 p.2 z hps hz).2.2.1) (hRlo p hpc) (hRhi p hpc)
    have hmf : |stateMeanOn P (P.f .plus) e lo hi p.1 p.2| ≤ C :=
      stateMean_abs_le (fun z hz => (hb .plus p.1 p.2 z hps hz).2.2.2) (hRlo p hpc) (hRhi p hpc)
    have hg : |dx ref p.1 p.2| ≤ K := hgrad p ⟨Or.inr hp.1,hp.2⟩ hpS
    have hb' : |driftOn P .plus e bref p.1 p.2| ≤ |e^P.advPow| * C := by
      simp only [driftOn,abs_mul]
      exact mul_le_mul_of_nonneg_left hd.1 (abs_nonneg _)
    have hs' : |secantZeroOn P .plus e lo hi ref p.1 p.2| ≤ |e^P.advPow| * C * K + C := by
      simp only [secantZeroOn]
      apply (abs_add_le _ _).trans
      have hm : |e^P.advPow*stateMeanOn P (P.A .plus) e lo hi p.1 p.2*dx ref p.1 p.2| ≤
          |e^P.advPow| * C * K := by
        rw [abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hma (abs_nonneg _)) hg (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) hC)
      exact add_le_add hm hmf
    have hq : 0 ≤ |e^P.advPow| * C := mul_nonneg (abs_nonneg _) hC
    have hqk : 0 ≤ |e^P.advPow| * C * K := mul_nonneg hq hK
    have hn : -(|e^P.advPow| * C * K + C) ≤ secantZeroOn P .plus e lo hi ref p.1 p.2 :=
      neg_le_of_abs_le hs'
    exact ⟨hb'.trans (by dsimp [M]; linarith),by dsimp [M]; linarith⟩

private theorem periodic_drift_nonlinear {P : GeneralRDAProblem} (hP : GoodGeometry P)
    {e : ℝ} (hreg : GeneralCoeffRegularity P e) {u : Function2}
    (hu : StateRangeOn P u (stripOn P.a P.b)) :
    PeriodicDriftBoundOn hP.geom (driftOn P .minus e u) (driftOn P .plus e u) := by
  obtain ⟨C,hC,hb⟩ := hreg.bounded
  refine ⟨|e^P.advPow| * C,mul_nonneg (abs_nonneg _) hC,?_,?_⟩
  · intro p hp
    have hs : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 .minus := ⟨hp.1.le,hp.2.le⟩
    have H := (hb .minus p.1 p.2 (u p.1 p.2) hs
      (hu p ⟨⟨hp.1.le,(hp.2.trans (hP.inside _).2).le⟩,mem_univ _⟩)).1
    simp only [driftOn,abs_mul]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
  · intro p hp
    have hs : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 .plus := ⟨hp.1.le,hp.2.le⟩
    have H := (hb .plus p.1 p.2 (u p.1 p.2) hs
      (hu p ⟨⟨((hP.inside _).1.trans hp.1).le,hp.2.le⟩,mem_univ _⟩)).1
    simp only [driftOn,abs_mul]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)

/-- Weak comparison for the actual nonlinear residual on a finite future horizon. -/
theorem ib_nonlinear_weak_on : ∀ (P : GeneralRDAProblem) (hP : GoodGeometry P)
    (e τ : ℝ) (lo hi : Function2), 0 < e → GeneralCoeffRegularity P e →
    IBClassOn hP.geom τ lo → IBClassOn hP.geom τ hi →
    StateRangeOn P lo (futureClosedOn P.a P.b τ) →
    StateRangeOn P hi (futureClosedOn P.a P.b τ) →
    (FiniteHorizonGradientBoundOn hP.geom τ lo ∨ FiniteHorizonGradientBoundOn hP.geom τ hi) →
    NegativeJumpOn P.x0 (fun x t => hi x t-lo x t) (Ioi τ) →
    (∀ x ∈ Icc P.a P.b, lo x τ ≤ hi x τ) →
    (∀ t : ℝ, τ ≤ t → lo P.a t ≤ hi P.a t ∧ lo P.b t ≤ hi P.b t) →
    (∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ →
      rdaResidual P side e hi p.1 p.2 ≤ rdaResidual P side e lo p.1 p.2) →
    ∀ p ∈ futureClosedOn P.a P.b τ, lo p.1 p.2 ≤ hi p.1 p.2 := by
  intro P hP e τ lo hi he hreg hlo hhi hRlo hRhi hgrad hjump hinit hbdy hres
  have hcls : IBClassOn hP.geom τ (fun x t => hi x t-lo x t) := ibClass_sub hP hhi hlo
  have hi0 : ∀ x ∈ Icc P.a P.b, 0 ≤ hi x τ-lo x τ := by intro x hx; linarith [hinit x hx]
  have hb0 : ∀ t : ℝ, τ ≤ t → 0 ≤ hi P.a t-lo P.a t ∧ 0 ≤ hi P.b t-lo P.b t := by
    intro t ht
    exact ⟨by linarith [(hbdy t ht).1],by linarith [(hbdy t ht).2]⟩
  rcases hgrad with hg | hg
  · have hFin := finite_horizon_nonlinear hP hreg hRlo hRhi hRhi hg
    have hsign : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ →
        generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e hi)
          (secantZeroOn P side e lo hi lo) (fun x t => hi x t-lo x t) p.1 p.2 ≤ 0 := by
      intro side p hp
      have ht : τ ≤ p.2 := le_of_lt hp.2
      have hpc : p ∈ futureClosedOn P.a P.b τ := by
        cases side
        · exact ⟨⟨hp.1.1.le,(hp.1.2.trans (hP.inside _).2).le⟩,ht⟩
        · exact ⟨⟨((hP.inside _).1.trans hp.1.1).le,hp.1.2.le⟩,ht⟩
      have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 side := sideOpen_subset_closed hp.1
      have hA := stateMean_A_sub hreg hps (hRlo p hpc) (hRhi p hpc)
      have hf := stateMean_f_sub hreg hps (hRlo p hpc) (hRhi p hpc)
      have hu : GeneralParabolicClassOn lo (sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ) := by
        cases side
        · exact hlo.parabolic_m
        · exact hlo.parabolic_p
      have hv : GeneralParabolicClassOn hi (sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ) := by
        cases side
        · exact hhi.parabolic_m
        · exact hhi.parabolic_p
      have H := rdaResidual_sub_left (isOpen_side hP side |>.inter (isOpen_future τ)) hu hv hp hA hf
      have hr := hres side p hp
      linarith
    intro p hp
    have H := ib_weak_on hP.geom (e^P.diffPow) (e^P.timePow) τ
      (driftOn P .minus e hi) (driftOn P .plus e hi)
      (secantZeroOn P .minus e lo hi lo) (secantZeroOn P .plus e lo hi lo)
      (fun x t => hi x t-lo x t) hreg.x0_c1 (pow_pos he _) (pow_pos he _) hcls hFin hjump hi0 hb0
      (hsign .minus) (hsign .plus) p hp
    linarith
  · have hFin := finite_horizon_nonlinear hP hreg hRlo hRhi hRlo hg
    have hsign : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ →
        generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e lo)
          (secantZeroOn P side e lo hi hi) (fun x t => hi x t-lo x t) p.1 p.2 ≤ 0 := by
      intro side p hp
      have ht : τ ≤ p.2 := le_of_lt hp.2
      have hpc : p ∈ futureClosedOn P.a P.b τ := by
        cases side
        · exact ⟨⟨hp.1.1.le,(hp.1.2.trans (hP.inside _).2).le⟩,ht⟩
        · exact ⟨⟨((hP.inside _).1.trans hp.1.1).le,hp.1.2.le⟩,ht⟩
      have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 side := sideOpen_subset_closed hp.1
      have hA := stateMean_A_sub hreg hps (hRlo p hpc) (hRhi p hpc)
      have hf := stateMean_f_sub hreg hps (hRlo p hpc) (hRhi p hpc)
      have hu : GeneralParabolicClassOn lo (sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ) := by
        cases side
        · exact hlo.parabolic_m
        · exact hlo.parabolic_p
      have hv : GeneralParabolicClassOn hi (sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ) := by
        cases side
        · exact hhi.parabolic_m
        · exact hhi.parabolic_p
      have H := rdaResidual_sub_right (isOpen_side hP side |>.inter (isOpen_future τ)) hu hv hp hA hf
      have hr := hres side p hp
      linarith
    intro p hp
    have H := ib_weak_on hP.geom (e^P.diffPow) (e^P.timePow) τ
      (driftOn P .minus e lo) (driftOn P .plus e lo)
      (secantZeroOn P .minus e lo hi hi) (secantZeroOn P .plus e lo hi hi)
      (fun x t => hi x t-lo x t) hreg.x0_c1 (pow_pos he _) (pow_pos he _) hcls hFin hjump hi0 hb0
      (hsign .minus) (hsign .plus) p hp
    linarith

private theorem ibClass_barrier_lower {P : GeneralRDAProblem} {e τ : ℝ} {α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) : IBClassOn hpair.geometry.geom τ α where
  continuous := hpair.continuous_lower.mono strip_future_subset
  parabolic_m := parabolic_mono (hpair.parabolic_lower .minus) inter_subset_left
  parabolic_p := parabolic_mono (hpair.parabolic_lower .plus) inter_subset_left
  traces := traces_mono hpair.traces_lower (fun _ _ => mem_univ _)

private theorem ibClass_barrier_upper {P : GeneralRDAProblem} {e τ : ℝ} {α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) : IBClassOn hpair.geometry.geom τ β where
  continuous := hpair.continuous_upper.mono strip_future_subset
  parabolic_m := parabolic_mono (hpair.parabolic_upper .minus) inter_subset_left
  parabolic_p := parabolic_mono (hpair.parabolic_upper .plus) inter_subset_left
  traces := traces_mono hpair.traces_upper (fun _ _ => mem_univ _)

private theorem periodicClass_barrier_lower {P : GeneralRDAProblem} {e : ℝ} {α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) : PeriodicClassOn hpair.geometry.geom α where
  continuous := hpair.continuous_lower
  parabolic_m := hpair.parabolic_lower .minus
  parabolic_p := hpair.parabolic_lower .plus
  traces := hpair.traces_lower
  periodic := hpair.periodic_lower

private theorem periodicClass_barrier_upper {P : GeneralRDAProblem} {e : ℝ} {α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) : PeriodicClassOn hpair.geometry.geom β where
  continuous := hpair.continuous_upper
  parabolic_m := hpair.parabolic_upper .minus
  parabolic_p := hpair.parabolic_upper .plus
  traces := hpair.traces_upper
  periodic := hpair.periodic_upper

private theorem finite_gradient_of_barrier {P : GeneralRDAProblem} (hP : GoodGeometry P)
    {τ : ℝ} {α β : Function2} (h : BarrierGradientBoundOn hP.geom α β) :
    FiniteHorizonGradientBoundOn hP.geom τ α ∧ FiniteHorizonGradientBoundOn hP.geom τ β := by
  obtain ⟨K,hK,H⟩ := h
  constructor <;> intro S hS <;> refine ⟨K,hK,?_⟩ <;> intro p hp hpS
  · exact (H p hp.1).1
  · exact (H p hp.1).2

private theorem negativeJump_lower_ib {P : GeneralRDAProblem} {e τ : ℝ} {u0 : ℝ → ℝ} {u α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) (hsol : GeneralIBSolutionAt P e τ u0 u) :
    NegativeJumpOn P.x0 (fun x t => u x t-α x t) (Ioi τ) := by
  intro t ht hneg
  have hu := hsol.regular.traces
  have ha := hpair.traces_lower
  rw [interfaceJump_sub (x0 := P.x0) (hu.right t ht).differentiableWithinAt
    (hu.left t ht).differentiableWithinAt
    (ha.right t (mem_univ _)).differentiableWithinAt (ha.left t (mem_univ _)).differentiableWithinAt,
    hsol.interface_jump t ht]
  linarith [(hpair.jumps t).1]

private theorem negativeJump_upper_ib {P : GeneralRDAProblem} {e τ : ℝ} {u0 : ℝ → ℝ} {u α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) (hsol : GeneralIBSolutionAt P e τ u0 u) :
    NegativeJumpOn P.x0 (fun x t => β x t-u x t) (Ioi τ) := by
  intro t ht hneg
  have hu := hsol.regular.traces
  have hb := hpair.traces_upper
  rw [interfaceJump_sub (x0 := P.x0) (hb.right t (mem_univ _)).differentiableWithinAt
    (hb.left t (mem_univ _)).differentiableWithinAt (hu.right t ht).differentiableWithinAt
    (hu.left t ht).differentiableWithinAt,hsol.interface_jump t ht]
  linarith [(hpair.jumps t).2]

private theorem negativeJump_lower_periodic {P : GeneralRDAProblem} {e : ℝ} {u α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) (hsol : GeneralPeriodicSolution P e u) :
    NegativeJumpOn P.x0 (fun x t => u x t-α x t) univ := by
  intro t ht hneg
  have hu := hsol.regular.traces
  have ha := hpair.traces_lower
  rw [interfaceJump_sub (x0 := P.x0) (hu.right t ht).differentiableWithinAt
    (hu.left t ht).differentiableWithinAt
    (ha.right t (mem_univ _)).differentiableWithinAt (ha.left t (mem_univ _)).differentiableWithinAt,
    hsol.interface_jump t]
  linarith [(hpair.jumps t).1]

private theorem negativeJump_upper_periodic {P : GeneralRDAProblem} {e : ℝ} {u α β : Function2}
    (hpair : GeneralOrderedBarrierPair P e α β) (hsol : GeneralPeriodicSolution P e u) :
    NegativeJumpOn P.x0 (fun x t => β x t-u x t) univ := by
  intro t ht hneg
  have hu := hsol.regular.traces
  have hb := hpair.traces_upper
  rw [interfaceJump_sub (x0 := P.x0) (hb.right t (mem_univ _)).differentiableWithinAt
    (hb.left t (mem_univ _)).differentiableWithinAt (hu.right t ht).differentiableWithinAt
    (hu.left t ht).differentiableWithinAt,hsol.interface_jump t]
  linarith [(hpair.jumps t).2]

/-- A priori enclosure of any classical initial-boundary solution by an ordered barrier pair. -/
theorem ib_barrier_enclosure_on : ∀ (P : GeneralRDAProblem) (e τ : ℝ)
    (u0 : ℝ → ℝ) (u α β : Function2), GeneralCoeffRegularity P e →
    (hpair : GeneralOrderedBarrierPair P e α β) → (hsol : GeneralIBSolutionAt P e τ u0 u) →
    BarrierGradientBoundOn hpair.geometry.geom α β →
    (∀ x ∈ Icc P.a P.b, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    ∀ p ∈ futureClosedOn P.a P.b τ, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 := by
  intro P e τ u0 u α β hreg hpair hsol hgrad hinit
  obtain ⟨hga,hgb⟩ := finite_gradient_of_barrier hpair.geometry hgrad
  have hrange : StateRangeOn P α (futureClosedOn P.a P.b τ) :=
    fun p hp => hpair.range_lower p (strip_future_subset hp)
  have hrange' : StateRangeOn P β (futureClosedOn P.a P.b τ) :=
    fun p hp => hpair.range_upper p (strip_future_subset hp)
  have lower : ∀ p ∈ futureClosedOn P.a P.b τ, α p.1 p.2 ≤ u p.1 p.2 := by
    apply ib_nonlinear_weak_on P hpair.geometry e τ α u hpair.eps_pos hreg
      (ibClass_barrier_lower hpair) hsol.regular hrange hsol.range (Or.inl hga)
      (negativeJump_lower_ib hpair (u0 := u0) hsol)
    · intro x hx
      rw [hsol.initial x hx]
      exact (hinit x hx).1
    · intro t ht
      rw [(hsol.boundary t ht).1,(hsol.boundary t ht).2]
      exact ⟨(hpair.boundary t).1.1,(hpair.boundary t).2.1⟩
    · intro side p hp
      rw [hsol.equation side p hp]
      exact (hpair.residual side p hp.1).1
  have upper : ∀ p ∈ futureClosedOn P.a P.b τ, u p.1 p.2 ≤ β p.1 p.2 := by
    apply ib_nonlinear_weak_on P hpair.geometry e τ u β hpair.eps_pos hreg
      hsol.regular (ibClass_barrier_upper hpair) hsol.range hrange' (Or.inr hgb)
      (negativeJump_upper_ib hpair hsol)
    · intro x hx
      rw [hsol.initial x hx]
      exact (hinit x hx).2
    · intro t ht
      rw [(hsol.boundary t ht).1,(hsol.boundary t ht).2]
      exact ⟨(hpair.boundary t).1.2,(hpair.boundary t).2.2⟩
    · intro side p hp
      rw [hsol.equation side p hp]
      exact (hpair.residual side p hp.1).2
  exact fun p hp => ⟨lower p hp,upper p hp⟩

/-- A priori enclosure of any classical periodic solution by two genuine secant weights. -/
theorem periodic_barrier_enclosure_on : ∀ (P : GeneralRDAProblem) (e : ℝ)
    (u α β θlo θhi : Function2), GeneralCoeffRegularity P e →
    (hpair : GeneralOrderedBarrierPair P e α β) → (hsol : GeneralPeriodicSolution P e u) →
    PeriodicWeightOn hpair.geometry.geom (e^P.diffPow) (e^P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e α u α) (secantZeroOn P .plus e α u α) θlo →
    PeriodicWeightOn hsol.geometry.geom (e^P.diffPow) (e^P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e u β β) (secantZeroOn P .plus e u β β) θhi →
    ∀ p ∈ stripOn P.a P.b, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 := by
  intro P e u α β θlo θhi hreg hpair hsol hwlo hwhi
  have hdb := periodic_drift_nonlinear hpair.geometry hreg hsol.range
  have lower : ∀ p ∈ stripOn P.a P.b, α p.1 p.2 ≤ u p.1 p.2 := by
    have hsign : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
        generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e u)
          (secantZeroOn P side e α u α) (fun x t => u x t-α x t) p.1 p.2 ≤ 0 := by
      intro side p hp
      have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 side := sideOpen_subset_closed hp
      have hsp : p ∈ stripOn P.a P.b := by
        cases side
        · exact ⟨⟨hp.1.le,(hp.2.trans (hpair.geometry.inside _).2).le⟩,mem_univ _⟩
        · exact ⟨⟨((hpair.geometry.inside _).1.trans hp.1).le,hp.2.le⟩,mem_univ _⟩
      have hA := stateMean_A_sub hreg hps (hpair.range_lower p hsp) (hsol.range p hsp)
      have hf := stateMean_f_sub hreg hps (hpair.range_lower p hsp) (hsol.range p hsp)
      have hu : GeneralParabolicClassOn α (sideOpenOn P.a P.b P.x0 side) := hpair.parabolic_lower side
      have hv : GeneralParabolicClassOn u (sideOpenOn P.a P.b P.x0 side) := by
        cases side
        · exact hsol.regular.parabolic_m
        · exact hsol.regular.parabolic_p
      have H := rdaResidual_sub_left (isOpen_side hpair.geometry side) hu hv hp hA hf
      rw [hsol.equation side p hp] at H
      have hr := (hpair.residual side p hp).1
      linarith
    have H := periodic_weighted_on hpair.geometry.geom (e^P.diffPow) (e^P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e α u α) (secantZeroOn P .plus e α u α)
      (fun x t => u x t-α x t) θlo hreg.x0_c1 (pow_pos hpair.eps_pos _) (pow_pos hpair.eps_pos _)
      (periodicClass_sub hpair.geometry hsol.regular (periodicClass_barrier_lower hpair)) hdb hwlo
      (negativeJump_lower_periodic hpair hsol) (by
        intro t
        change 0 ≤ u P.a t-α P.a t ∧ 0 ≤ u P.b t-α P.b t
        rw [(hsol.boundary t).1,(hsol.boundary t).2]
        exact ⟨by linarith [(hpair.boundary t).1.1],by linarith [(hpair.boundary t).2.1]⟩)
      (hsign .minus) (hsign .plus)
    intro p hp
    linarith [H p hp]
  have upper : ∀ p ∈ stripOn P.a P.b, u p.1 p.2 ≤ β p.1 p.2 := by
    have hsign : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
        generalLinearOp (e^P.diffPow) (e^P.timePow) (driftOn P side e u)
          (secantZeroOn P side e u β β) (fun x t => β x t-u x t) p.1 p.2 ≤ 0 := by
      intro side p hp
      have hps : (p.1,p.2) ∈ sideClosedOn P.a P.b P.x0 side := sideOpen_subset_closed hp
      have hsp : p ∈ stripOn P.a P.b := by
        cases side
        · exact ⟨⟨hp.1.le,(hp.2.trans (hpair.geometry.inside _).2).le⟩,mem_univ _⟩
        · exact ⟨⟨((hpair.geometry.inside _).1.trans hp.1).le,hp.2.le⟩,mem_univ _⟩
      have hA := stateMean_A_sub hreg hps (hsol.range p hsp) (hpair.range_upper p hsp)
      have hf := stateMean_f_sub hreg hps (hsol.range p hsp) (hpair.range_upper p hsp)
      have hu : GeneralParabolicClassOn u (sideOpenOn P.a P.b P.x0 side) := by
        cases side
        · exact hsol.regular.parabolic_m
        · exact hsol.regular.parabolic_p
      have hv : GeneralParabolicClassOn β (sideOpenOn P.a P.b P.x0 side) := hpair.parabolic_upper side
      have H := rdaResidual_sub_right (isOpen_side hpair.geometry side) hu hv hp hA hf
      rw [hsol.equation side p hp] at H
      have hr := (hpair.residual side p hp).2
      linarith
    have H := periodic_weighted_on hpair.geometry.geom (e^P.diffPow) (e^P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e u β β) (secantZeroOn P .plus e u β β)
      (fun x t => β x t-u x t) θhi hreg.x0_c1 (pow_pos hpair.eps_pos _) (pow_pos hpair.eps_pos _)
      (periodicClass_sub hpair.geometry (periodicClass_barrier_upper hpair) hsol.regular) hdb hwhi
      (negativeJump_upper_periodic hpair hsol) (by
        intro t
        change 0 ≤ β P.a t-u P.a t ∧ 0 ≤ β P.b t-u P.b t
        rw [(hsol.boundary t).1,(hsol.boundary t).2]
        exact ⟨by linarith [(hpair.boundary t).1.2],by linarith [(hpair.boundary t).2.2]⟩)
      (hsign .minus) (hsign .plus)
    intro p hp
    linarith [H p hp]
  exact fun p hp => ⟨lower p hp,upper p hp⟩

/-- The generalized order-`m` residual budget gives strict barrier signs. -/
theorem strict_budget_signs_on : ∀ (P : GeneralRDAProblem) (m : ℕ) (e : ℝ) (α β : Function2),
    0 < e → GeneralStrictResidualBudget P m e α β →
    ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
      0 < rdaResidual P side e α p.1 p.2 ∧ rdaResidual P side e β p.1 p.2 < 0 := by
  intro P m e α β he H side p hp
  obtain ⟨c,hc,C,hC,Rα,Rβ,hsmall,hb⟩ := H
  obtain ⟨hRα,hRβ,hα,hβ⟩ := hb side p hp
  have hpow : 0 < e^m := pow_pos he _
  have hCe : C*e^(m+1) ≤ (c/2)*e^m := by
    rw [pow_succ]
    have H' := mul_le_mul_of_nonneg_right hsmall (pow_nonneg he.le m)
    nlinarith
  have ha1 := neg_abs_le (rdaResidual P side e α p.1 p.2-e^m*Rα side p.1 p.2)
  have hb1 := le_abs_self (rdaResidual P side e β p.1 p.2+e^m*Rβ side p.1 p.2)
  constructor <;> nlinarith

/-- All seven general comparison obligations, proved without specialized equation data. -/
theorem nonlinearComparison : NonlinearComparisonResult where
  ib_weak := ib_weak_on
  periodic_damped := periodic_damped_on
  periodic_weighted := periodic_weighted_on
  ib_nonlinear_weak := ib_nonlinear_weak_on
  ib_barrier_enclosure := ib_barrier_enclosure_on
  periodic_barrier_enclosure := periodic_barrier_enclosure_on
  strict_budget_signs := strict_budget_signs_on

/-! ### Machine-checked sharpness probes -/

private theorem parabolic_of_contDiff {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u : Function2}
    (hs : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) S) : GeneralParabolicClassOn u S := by
  let f := fun p : ℝ × ℝ => u p.1 p.2
  let ux := fun p => fderiv ℝ f p (1,0)
  let ut := fun p => fderiv ℝ f p (0,1)
  have hx : ContDiffOn ℝ 1 ux S := (hs.fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ 1 ut S := (hs.fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
  have xder (x t : ℝ) (h : (x,t) ∈ S) : HasDerivAt (fun z => u z t) (ux (x,t)) x := by
    have H : HasFDerivAt f (fderiv ℝ f (x,t)) (x,t) :=
      ((hs.contDiffAt (hS.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    exact H.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have tder (x t : ℝ) (h : (x,t) ∈ S) : HasDerivAt (u x) (ut (x,t)) t :=
    ((hs.contDiffAt (hS.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have xxder (x t : ℝ) (h : (x,t) ∈ S) :
      HasDerivAt (fun z => dx u z t) (fderiv ℝ ux (x,t) (1,0)) x := by
    have H := ((hx.contDiffAt (hS.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    apply H.congr_of_eventuallyEq
    have hF : ∀ᶠ z : ℝ in 𝓝 x, (z,t) ∈ S :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds h)
    exact hF.mono (fun z hz => (xder z t hz).deriv)
  have hC : ContinuousOn (fun p => fderiv ℝ ux p (1,0)) S :=
    ((hx.fderiv_of_isOpen hS (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)).clm_apply contDiffOn_const).continuousOn
  exact ⟨⟨hs.continuousOn,fun p hp => (xder p.1 p.2 hp).congr_deriv ((xder p.1 p.2 hp).deriv).symm,
      hx.continuousOn.congr (fun p hp => (xder p.1 p.2 hp).deriv)⟩,
    fun p hp => (xxder p.1 p.2 hp).congr_deriv ((xxder p.1 p.2 hp).deriv).symm,
    fun p hp => (tder p.1 p.2 hp).congr_deriv ((tder p.1 p.2 hp).deriv).symm,
    hC.congr (fun p hp => (xxder p.1 p.2 hp).deriv),
    ht.continuousOn.congr (fun p hp => (tder p.1 p.2 hp).deriv)⟩

private noncomputable def probeJumpGeom : GeneralIntervalGeom where
  a := 0
  b := 1
  T := 1
  x0 := fun _ => 1/2
  hab := by norm_num
  hT := by norm_num
  cont := continuous_const
  per := fun _ => rfl
  inside := by intro t; constructor <;> norm_num

private noncomputable def probeJumpW : Function2 := fun x _ =>
  if x ≤ 1/2 then 6*x-16*x^2 else -16*x^2+26*x-10

private theorem probeJumpW_continuous : Continuous (fun p : ℝ × ℝ => probeJumpW p.1 p.2) := by
  apply continuous_if_le (f := fun p : ℝ × ℝ => p.1) (g := fun _ => (1/2 : ℝ))
    continuous_fst continuous_const
  · exact (by fun_prop : Continuous (fun p : ℝ × ℝ => 6*p.1-16*p.1^2)).continuousOn
  · exact (by fun_prop : Continuous (fun p : ℝ × ℝ => -16*p.1^2+26*p.1-10)).continuousOn
  · intro p hp
    change 6*p.1-16*p.1^2 = -16*p.1^2+26*p.1-10
    rw [hp]
    norm_num

private theorem probeJumpW_parabolic (side : Side) :
    GeneralParabolicClassOn probeJumpW (sideOpenOn probeJumpGeom.a probeJumpGeom.b probeJumpGeom.x0 side) := by
  apply parabolic_of_contDiff (by
    cases side
    · exact isOpen_leftOpenOn probeJumpGeom.cont
    · exact isOpen_rightOpenOn probeJumpGeom.cont)
  cases side
  · apply ContDiffOn.congr (f := fun p : ℝ × ℝ => 6*p.1-16*p.1^2) (by fun_prop)
    intro p hp
    simp only [probeJumpW]
    rw [ite_eq_left (show p.1 ≤ (1/2 : ℝ) from hp.2.le)]
  · apply ContDiffOn.congr (f := fun p : ℝ × ℝ => -16*p.1^2+26*p.1-10) (by fun_prop)
    intro p hp
    simp only [probeJumpW]
    rw [ite_eq_right (show ¬p.1 ≤ (1/2 : ℝ) from not_le.mpr hp.1)]

private theorem probeJumpW_left_trace (t : ℝ) :
    HasDerivWithinAt (fun x => probeJumpW x t) (-10) (Iio (1/2 : ℝ)) (1/2) := by
  have hp : HasDerivAt (fun x : ℝ => 6*x-16*x^2) (-10) (1/2 : ℝ) := by
    convert ((hasDerivAt_id (1/2 : ℝ)).const_mul 6).sub
      (((hasDerivAt_id (1/2 : ℝ)).pow 2).const_mul 16) using 1
    · funext y
      simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq]
  apply hp.hasDerivWithinAt.congr
  · intro x hx
    simp only [probeJumpW]
    rw [ite_eq_left hx.le]
  · norm_num [probeJumpW]

private theorem probeJumpW_right_trace (t : ℝ) :
    HasDerivWithinAt (fun x => probeJumpW x t) 10 (Ioi (1/2 : ℝ)) (1/2) := by
  have hp : HasDerivAt (fun x : ℝ => -16*x^2+26*x-10) 10 (1/2 : ℝ) := by
    convert ((((hasDerivAt_id (1/2 : ℝ)).pow 2).const_mul 16).neg.add
      ((hasDerivAt_id (1/2 : ℝ)).const_mul 26)).sub_const 10 using 1
    · funext y
      simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply,id_eq]
      ring
    · norm_num [id_eq]
  apply hp.hasDerivWithinAt.congr
  · intro x hx
    simp only [probeJumpW]
    rw [ite_eq_right (not_le.mpr hx)]
  · norm_num [probeJumpW]

private theorem probeJumpW_traces : FutureTracesOn probeJumpGeom.x0 univ probeJumpW where
  left := by
    intro t _
    have h := probeJumpW_left_trace t
    change HasDerivWithinAt (fun x => probeJumpW x t)
      (derivWithin (fun x => probeJumpW x t) (Iio (1/2 : ℝ)) (1/2)) (Iio (1/2 : ℝ)) (1/2)
    rw [h.derivWithin (uniqueDiffWithinAt_Iio _)]
    exact h
  right := by
    intro t _
    have h := probeJumpW_right_trace t
    change HasDerivWithinAt (fun x => probeJumpW x t)
      (derivWithin (fun x => probeJumpW x t) (Ioi (1/2 : ℝ)) (1/2)) (Ioi (1/2 : ℝ)) (1/2)
    rw [h.derivWithin (uniqueDiffWithinAt_Ioi _)]
    exact h

private theorem probeJumpW_class : PeriodicClassOn probeJumpGeom probeJumpW where
  continuous := probeJumpW_continuous.continuousOn
  parabolic_m := probeJumpW_parabolic .minus
  parabolic_p := probeJumpW_parabolic .plus
  traces := probeJumpW_traces
  periodic := fun _ _ _ => rfl

private theorem probeJumpW_jump : interfaceJumpOn probeJumpGeom.x0 probeJumpW 0 = 20 := by
  have hl := (probeJumpW_left_trace 0).derivWithin (uniqueDiffWithinAt_Iio _)
  have hr := (probeJumpW_right_trace 0).derivWithin (uniqueDiffWithinAt_Ioi _)
  simp only [interfaceJumpOn,probeJumpGeom,hl,hr]
  norm_num

private theorem probeJumpW_dxx_left {x t : ℝ} (hx : x < 1/2) : dxx probeJumpW x t = -32 := by
  have hder (y : ℝ) (hy : y < 1/2) : dx probeJumpW y t = 6-32*y := by
    have heq : (fun z => probeJumpW z t) =ᶠ[𝓝 y] fun z => 6*z-16*z^2 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp only [probeJumpW]
      rw [ite_eq_left hz.le]
    have hp : HasDerivAt (fun z : ℝ => 6*z-16*z^2) (6-32*y) y := by
      convert ((hasDerivAt_id y).const_mul 6).sub (((hasDerivAt_id y).pow 2).const_mul 16) using 1
      · funext z
        simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
      · norm_num [id_eq]
        ring
    exact (hp.congr_of_eventuallyEq heq).deriv
  have heq : (fun y => dx probeJumpW y t) =ᶠ[𝓝 x] fun y => 6-32*y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hder y hy
  have hp : HasDerivAt (fun y : ℝ => 6-32*y) (-32) x := by
    convert ((hasDerivAt_id x).const_mul 32).neg.const_add 6 using 1
    · funext y
      simp only [Pi.neg_apply,id_eq]
      ring
    · norm_num [id_eq]
  exact (hp.congr_of_eventuallyEq heq).deriv

private theorem probeJumpW_dxx_right {x t : ℝ} (hx : 1/2 < x) : dxx probeJumpW x t = -32 := by
  have hder (y : ℝ) (hy : 1/2 < y) : dx probeJumpW y t = -32*y+26 := by
    have heq : (fun z => probeJumpW z t) =ᶠ[𝓝 y] fun z => -16*z^2+26*z-10 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp only [probeJumpW]
      rw [ite_eq_right (not_le.mpr hz)]
    have hp : HasDerivAt (fun z : ℝ => -16*z^2+26*z-10) (-32*y+26) y := by
      convert ((((hasDerivAt_id y).pow 2).const_mul 16).neg.add
        ((hasDerivAt_id y).const_mul 26)).sub_const 10 using 1
      · funext z
        simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply,id_eq]
        ring
      · norm_num [id_eq]
        ring
    exact (hp.congr_of_eventuallyEq heq).deriv
  have heq : (fun y => dx probeJumpW y t) =ᶠ[𝓝 x] fun y => -32*y+26 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hder y hy
  have hp : HasDerivAt (fun y : ℝ => -32*y+26) (-32) x := by
    convert (((hasDerivAt_id x).const_mul 32).neg.add_const 26) using 1
    · funext y
      simp only [Pi.neg_apply,id_eq]
      ring
    · norm_num [id_eq]
  exact (hp.congr_of_eventuallyEq heq).deriv

private theorem probeJumpW_neg_one_le {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -1 ≤ probeJumpW x t := by
  simp only [probeJumpW]
  split
  · rename_i h
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr h)]
  · rename_i h
    have hl : (1/2 : ℝ) ≤ x := le_of_not_ge h
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx.2)]

/-- All hypotheses of periodic damped comparison except the interface jump condition hold,
yet the conclusion fails. The lower-barrier sign at the interface is exactly what is missing. -/
theorem negative_jump_sharpness_probe :
    ∃ (g : GeneralIntervalGeom) (ν μ : ℝ) (bm bp cm cp w : Function2),
      ContDiff ℝ 1 g.x0 ∧ 0 < ν ∧ 0 < μ ∧ PeriodicClassOn g w ∧
      PeriodicDriftBoundOn g bm bp ∧ PositiveZeroOrderOn g cm cp ∧
      (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) ∧
      (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) ∧
      (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) ∧
      ¬ NegativeJumpOn g.x0 w univ ∧ ∃ p ∈ stripOn g.a g.b, w p.1 p.2 < 0 := by
  let z : Function2 := fun _ _ => 0
  let o : Function2 := fun _ _ => 1
  refine ⟨probeJumpGeom,1,1,z,z,o,o,probeJumpW,by fun_prop,by norm_num,by norm_num,
    probeJumpW_class,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨0,le_rfl,?_,?_⟩ <;> intro p hp <;> simp [z]
  · exact ⟨1,by norm_num,by intro p hp; simp [o],by intro p hp; simp [o]⟩
  · intro t
    constructor <;> norm_num [probeJumpGeom,probeJumpW]
  · intro p hp
    have hw := probeJumpW_neg_one_le (t := p.2) ⟨hp.1.le,(hp.2.trans (probeJumpGeom.inside _).2).le⟩
    have hd := probeJumpW_dxx_left (t := p.2) hp.2
    have hdt : dt probeJumpW p.1 p.2 = 0 := by simp [dt,probeJumpW]
    simp only [generalLinearOp,z,o,zero_mul,sub_zero,one_mul]
    rw [hd,hdt]
    nlinarith only [hw]
  · intro p hp
    have hw := probeJumpW_neg_one_le (t := p.2) ⟨((probeJumpGeom.inside _).1.trans hp.1).le,hp.2.le⟩
    have hd := probeJumpW_dxx_right (t := p.2) hp.1
    have hdt : dt probeJumpW p.1 p.2 = 0 := by simp [dt,probeJumpW]
    simp only [generalLinearOp,z,o,zero_mul,sub_zero,one_mul]
    rw [hd,hdt]
    nlinarith only [hw]
  · intro H
    have hh := H 0 (mem_univ _) (by norm_num [probeJumpGeom,probeJumpW])
    rw [probeJumpW_jump] at hh
    norm_num at hh
  · exact ⟨(1/2,0),⟨by norm_num [probeJumpGeom],mem_univ _⟩,by norm_num [probeJumpW]⟩

private noncomputable def probeDampingGeom : GeneralIntervalGeom where
  a := 0
  b := Real.pi
  T := 1
  x0 := fun _ => Real.pi/2
  hab := Real.pi_pos
  hT := by norm_num
  cont := continuous_const
  per := fun _ => rfl
  inside := by intro t; constructor <;> linarith [Real.pi_pos]

private noncomputable def probeDampingW : Function2 := fun x _ => -Real.sin x

private theorem probeDampingW_hasDeriv (x t : ℝ) :
    HasDerivAt (fun y => probeDampingW y t) (-Real.cos x) x := by
  exact (Real.hasDerivAt_sin x).neg

private theorem probeDampingW_dxx (x t : ℝ) : dxx probeDampingW x t = Real.sin x := by
  have heq : (fun y => dx probeDampingW y t) = fun y => -Real.cos y := by
    funext y
    exact (probeDampingW_hasDeriv y t).deriv
  change deriv (fun y => dx probeDampingW y t) x = _
  rw [heq]
  change deriv (-Real.cos) x = Real.sin x
  simpa only [neg_neg] using (Real.hasDerivAt_cos x).neg.deriv

private theorem probeDampingW_class : PeriodicClassOn probeDampingGeom probeDampingW where
  continuous := (Real.continuous_sin.neg.comp continuous_fst).continuousOn
  parabolic_m := parabolic_of_contDiff (isOpen_leftOpenOn probeDampingGeom.cont)
    ((Real.contDiff_sin.neg.comp contDiff_fst).contDiffOn.of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))
  parabolic_p := parabolic_of_contDiff (isOpen_rightOpenOn probeDampingGeom.cont)
    ((Real.contDiff_sin.neg.comp contDiff_fst).contDiffOn.of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))
  traces := by
    constructor <;> intro t _
    · have h := (probeDampingW_hasDeriv (Real.pi/2) t).hasDerivWithinAt (s := Iio (Real.pi/2))
      change HasDerivWithinAt (fun x => probeDampingW x t)
        (derivWithin (fun x => probeDampingW x t) (Iio (Real.pi/2)) (Real.pi/2))
        (Iio (Real.pi/2)) (Real.pi/2)
      rw [h.derivWithin (uniqueDiffWithinAt_Iio _)]
      exact h
    · have h := (probeDampingW_hasDeriv (Real.pi/2) t).hasDerivWithinAt (s := Ioi (Real.pi/2))
      change HasDerivWithinAt (fun x => probeDampingW x t)
        (derivWithin (fun x => probeDampingW x t) (Ioi (Real.pi/2)) (Real.pi/2))
        (Ioi (Real.pi/2)) (Real.pi/2)
      rw [h.derivWithin (uniqueDiffWithinAt_Ioi _)]
      exact h
  periodic := fun _ _ _ => rfl

private theorem probeDampingW_jump (t : ℝ) : interfaceJumpOn probeDampingGeom.x0 probeDampingW t = 0 := by
  have h := probeDampingW_hasDeriv (Real.pi/2) t
  have hl := h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)
  have hr := h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  simp only [interfaceJumpOn,probeDampingGeom,hl,hr,sub_self]

/-- Periodic comparison without a positive zero-order coefficient or coercive weight is false. -/
theorem periodic_damping_sharpness_probe :
    ∃ (g : GeneralIntervalGeom) (ν μ : ℝ) (bm bp cm cp w : Function2),
      ContDiff ℝ 1 g.x0 ∧ 0 < ν ∧ 0 < μ ∧ PeriodicClassOn g w ∧
      PeriodicDriftBoundOn g bm bp ∧ NegativeJumpOn g.x0 w univ ∧
      (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) ∧
      (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) ∧
      (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) ∧
      ¬ PositiveZeroOrderOn g cm cp ∧ ∃ p ∈ stripOn g.a g.b, w p.1 p.2 < 0 := by
  let z : Function2 := fun _ _ => 0
  let c : Function2 := fun _ _ => -1
  refine ⟨probeDampingGeom,1,1,z,z,c,c,probeDampingW,by fun_prop,by norm_num,by norm_num,
    probeDampingW_class,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨0,le_rfl,?_,?_⟩ <;> intro p hp <;> simp [z]
  · intro t ht hneg
    rw [probeDampingW_jump]
  · intro t
    norm_num [probeDampingGeom,probeDampingW,Real.sin_pi]
  · intro p hp
    have hd := probeDampingW_dxx p.1 p.2
    have hdt : dt probeDampingW p.1 p.2 = 0 := by simp [dt,probeDampingW]
    simp only [generalLinearOp,z,c,zero_mul,sub_zero,one_mul]
    rw [hd,hdt]
    simp [probeDampingW]
  · intro p hp
    have hd := probeDampingW_dxx p.1 p.2
    have hdt : dt probeDampingW p.1 p.2 = 0 := by simp [dt,probeDampingW]
    simp only [generalLinearOp,z,c,zero_mul,sub_zero,one_mul]
    rw [hd,hdt]
    simp [probeDampingW]
  · rintro ⟨γ,hγ,H⟩
    have hp : (Real.pi/4,0) ∈ leftOpenOn probeDampingGeom.a probeDampingGeom.x0 := by
      constructor
      · change 0 < Real.pi/4
        positivity
      · change Real.pi/4 < Real.pi/2
        linarith [Real.pi_pos]
    have hm := H.1 _ hp
    simp only [c] at hm
    linarith
  · refine ⟨(Real.pi/2,0),⟨?_,mem_univ _⟩,?_⟩
    · constructor
      · change 0 ≤ Real.pi/2
        positivity
      · change Real.pi/2 ≤ Real.pi
        linarith [Real.pi_pos]
    · simp [probeDampingW]

end SingularPerturbation.ReactionDiffusion.Comparison
