/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Physical
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace DiplomPhysical.FiniteInterval

theorem recover_on_Icc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (x : ℝ) (hx : x ∈ Icc a b) : f x = f a + ∫ s in a..x, g s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.mono (Icc_subset_Icc le_rfl hx.2))
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
    ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
  linarith

theorem within_derivative_of_interior {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt f (g x) (Icc a b) x := by
  let _ : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hp : HasDerivWithinAt (fun u => ∫ s in a..u, g s) (g x) (Icc a b) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)
  exact (hp.const_add (f a)).congr (fun y hy => recover_on_Icc hf hg hd y hy)
    (recover_on_Icc hf hg hd x hx)

theorem gronwall_from_interior {f g : ℝ → ℝ} {a b η K e : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hinit : |f a| ≤ η) (hbound : ∀ x ∈ Icc a b, |g x| ≤ K * |f x| + e) :
    ∀ x ∈ Icc a b, |f x| ≤ gronwallBound η K e (x - a) := by
  have hright : ∀ x ∈ Ico a b, HasDerivWithinAt f (g x) (Ici x) x := by
    intro x hx
    exact (within_derivative_of_interior hf hg hd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))
  intro x hx
  simpa only [Real.norm_eq_abs] using
    norm_le_gronwallBound_of_norm_deriv_right_le hf hright
      (by simpa only [Real.norm_eq_abs] using hinit)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hbound y ⟨hy.1, hy.2.le⟩) x hx
end DiplomPhysical.FiniteInterval
namespace DiplomPhysical.Pullback.HalfLineResponse
noncomputable def tailFlux (H : ℝ → ℝ) (x : ℝ) := -(∫ y in Ioi x, H y)
theorem tail_integrable {H : ℝ → ℝ} {B k : ℝ} (hc : ContinuousOn H (Ici 0)) (hk : 0 < k)
    (h : ∀ y ≥ 0, |H y| ≤ B*Real.exp (-k*y)) {x : ℝ} (hx : 0 ≤ x) : IntegrableOn H (Ioi x) := by
  have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) x).const_mul B
  have sub : Ioi x ⊆ Ici (0:ℝ) := fun _ hy => hx.trans hy.le
  apply he.mono' ((hc.mono sub).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  exact h y (sub hy)
theorem tail_derivative {H : ℝ → ℝ} {B k : ℝ} (hc : ContinuousOn H (Ici 0)) (hk : 0 < k)
    (h : ∀ y ≥ 0, |H y| ≤ B*Real.exp (-k*y)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (tailFlux H) (H x) (Ici 0) x := by
  have eqv (y : ℝ) (hy : 0 ≤ y) : tailFlux H y = (∫ z in (0:ℝ)..y, H z) + tailFlux H 0 := by
    have hi := intervalIntegral.integral_interval_add_Ioi (tail_integrable hc hk h (le_refl 0)) (tail_integrable hc hk h hy)
    unfold tailFlux; linarith only [hi]
  let F := fun z : ℝ => H (max 0 z)
  have cf : Continuous F := hc.comp_continuous (continuous_const.max continuous_id) (fun z => le_max_left 0 z)
  have Id (y : ℝ) (hy : 0 ≤ y) : tailFlux H y = (∫ z in (0:ℝ)..y, F z) + tailFlux H 0 := by
    rw [eqv y hy]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy] at hz
    simp [F,max_eq_right hz.1]
  have d := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) (cf.intervalIntegrable ..) cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).add_const (tailFlux H 0)
  have Hd : HasDerivWithinAt (tailFlux H) (F x) (Ici 0) x := d.hasDerivWithinAt.congr (fun y (hy : y ∈ Ici 0) => Id y hy) (Id x hx)
  rw [show F x = H x by simp [F,max_eq_right hx]] at Hd
  exact Hd
noncomputable def anti (f : ℝ → ℝ) (x : ℝ) := ∫ s in (0:ℝ)..x, f s

theorem anti_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (anti f) (f x) (Ici 0) x := by
  let F := fun z : ℝ => f (max 0 z)
  have cf : Continuous F := hf.comp_continuous (continuous_const.max continuous_id) (fun z => le_max_left 0 z)
  have e (y : ℝ) (hy : 0 ≤ y) : anti f y = anti F y := by
    apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le hy] at hs; simp [F,max_eq_right hs.1]
  have H : HasDerivAt (anti F) (F x) x := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..) cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have Hd : HasDerivWithinAt (anti f) (F x) (Ici 0) x := H.hasDerivWithinAt.congr (fun y hy => e y hy) (e x hx)
  simpa [F,max_eq_right hx] using Hd

noncomputable def response (b g : ℝ → ℝ) (d x : ℝ) := Real.exp (anti b x) * (d + anti (fun s => Real.exp (-anti b s) * g s) x)
theorem response_initial (b g : ℝ → ℝ) (d : ℝ) : response b g d 0 = d := by simp [response,anti]
theorem response_deriv {b g : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) (hg : ContinuousOn g (Ici 0)) (d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (response b g d) (b x * response b g d x + g x) (Ici 0) x := by
  have c : ContinuousOn (anti b) (Ici 0) := fun y hy => (anti_deriv hb hy).continuousWithinAt
  have cg : ContinuousOn (fun s => Real.exp (-anti b s) * g s) (Ici 0) := (Real.continuous_exp.comp_continuousOn c.neg).mul hg
  have H := (anti_deriv hb hx).exp.mul ((anti_deriv cg hx).const_add d)
  convert! H using 1
  unfold response; rw [Real.exp_neg]; field_simp

theorem decaying_response_unique {b bx H y v : ℝ → ℝ} {B k A d : ℝ}
    (ch : ContinuousOn H (Ici 0)) (hk : 0 < k) (h : ∀ z ≥ 0, |H z| ≤ B*Real.exp (-k*z)) (cap : ∀ z ≥ 0, |b z| ≤ A)
    (db : ∀ z ≥ 0, HasDerivWithinAt b (bx z) (Ici 0) z) (dy : ∀ z ≥ 0, HasDerivWithinAt y (v z) (Ici 0) z)
    (dv : ∀ z ≥ 0, HasDerivWithinAt v (bx z*y z+b z*v z+H z) (Ici 0) z) (yd : y 0 = d)
    (ly : Tendsto y atTop (𝓝 0)) (lv : Tendsto v atTop (𝓝 0)) :
    ∀ x ≥ 0, y x = response b (tailFlux H) d x ∧ v x = b x*y x+tailFlux H x := by
  let q := fun z => v z-b z*y z
  have dq (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt q (H z) (Ici 0) z := by
    convert! (dv z hz).sub ((db z hz).mul (dy z hz)) using 1; ring
  have bdd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b) := by
    apply isBoundedUnder_of_eventually_le (a := A); filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz; exact cap z hz
  have lq : Tendsto q atTop (𝓝 0) := by simpa only [sub_zero] using lv.sub (isBoundedUnder_le_mul_tendsto_zero bdd ly)
  have flux (z : ℝ) (hz : 0 ≤ z) : q z = tailFlux H z := by
    have eqv := integral_Ioi_of_hasDerivAt_of_tendsto ((dq z hz).continuousWithinAt.mono (Ici_subset_Ici.mpr hz))
      (fun w (hw : w ∈ Ioi z) => (dq w (hz.trans hw.le)).hasDerivAt (Ici_mem_nhds (hz.trans_lt hw))) (tail_integrable ch hk h hz) lq
    unfold tailFlux; linarith only [eqv]
  have cb : ContinuousOn b (Ici 0) := fun z hz => (db z hz).continuousWithinAt
  have cg : ContinuousOn (tailFlux H) (Ici 0) := fun z hz => (tail_derivative ch hk h hz).continuousWithinAt
  let w := fun z => y z-response b (tailFlux H) d z
  have dw (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt w (b z*w z) (Ici 0) z := by
    have F := flux z hz; change v z-b z*y z = tailFlux H z at F
    convert! (dy z hz).sub (response_deriv cb cg d hz) using 1; dsimp [w]; linarith only [F]
  have cw : ContinuousOn w (Ici 0) := fun z hz => (dw z hz).continuousWithinAt
  have init : w 0 = 0 := by simp [w,yd,response_initial]
  intro x hx
  have sub : Icc 0 x ⊆ Ici 0 := Icc_subset_Ici_self
  have Hx := FiniteInterval.gronwall_from_interior (η := 0) (K := A) (e := 0) (cw.mono sub) ((cb.mul cw).mono sub)
    (fun z hz => (dw z hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)) (by simp [init]) (fun z hz => by
      change |b z*w z| ≤ A*|w z|+0; rw [abs_mul,add_zero]; exact mul_le_mul_of_nonneg_right (cap z hz.1) (abs_nonneg _)) x ⟨hx,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at Hx
  have wf := abs_nonpos_iff.mp Hx
  have F := flux x hx; change v x-b x*y x = tailFlux H x at F
  exact ⟨sub_eq_zero.mp wf,by linarith only [F]⟩
end DiplomPhysical.Pullback.HalfLineResponse
