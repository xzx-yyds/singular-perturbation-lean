/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.GeometryAndScaling
import SingularPerturbation.Analysis.MovingEndpointIntegral
import SingularPerturbation.Analysis.HalfLineRegularity
import SingularPerturbation.Analysis.NonlinearVolterra

/-! Outer equations, normalized half-line layers, and solution predicates for general RDA data. -/

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace SingularPerturbation.ReactionDiffusion

inductive OuterRegime
  | algebraic
  | spatialODE
  | periodicODE
  | transport

def physicalOpenOn (P : GeneralRDAProblem) : Set (ℝ × ℝ) := Ioo P.a P.b ×ˢ univ

def outerClosedSide (P : GeneralRDAProblem) : Side → Set (ℝ × ℝ)
  | .minus => leftClosedOn P.a P.x0
  | .plus => rightClosedOn P.b P.x0

def outerOpenSide (P : GeneralRDAProblem) : Side → Set (ℝ × ℝ)
  | .minus => leftOpenOn P.a P.x0
  | .plus => rightOpenOn P.b P.x0

def StateRangeOn (P : GeneralRDAProblem) (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, u p.1 p.2 ∈ Icc P.lo P.hi

/-- Stationary spatial and transport branches carry the prescribed outer inflow data.
The algebraic and time-only branches have no spatial boundary equation. -/
def IsOuter (P : GeneralRDAProblem) (regime : OuterRegime) (φ : Side → ℝ → ℝ → ℝ) : Prop :=
  GoodGeometry P ∧ ∀ i,
    (∀ t, ContinuousOn (fun x => φ i x t) (match i with
      | .minus => Icc P.a (P.x0 t)
      | .plus => Icc (P.x0 t) P.b)) ∧
    StateRangeOn P (φ i) (outerClosedSide P i) ∧
    (∀ p ∈ outerClosedSide P i, φ i p.1 (p.2 + P.T) = φ i p.1 p.2) ∧
    (match regime with
    | .algebraic | .periodicODE => True
    | .spatialODE | .transport => match i with
      | .minus => ∀ t, φ i P.a t = P.ga t
      | .plus => ∀ t, φ i P.b t = P.gb t) ∧
    ∀ p ∈ outerOpenSide P i,
      let u := φ i p.1 p.2
      let a := P.A i u p.1 p.2 0
      let f := P.f i u p.1 p.2 0
      match regime with
      | .algebraic => f = 0
      | .spatialODE => ∃ vx, HasDerivAt (fun x => φ i x p.2) vx p.1 ∧ a * vx + f = 0
      | .periodicODE => ∃ vt, HasDerivAt (φ i p.1) vt p.2 ∧ vt + f = 0
      | .transport => ∃ vx vt, HasDerivAt (fun x => φ i x p.2) vx p.1 ∧
          HasDerivAt (φ i p.1) vt p.2 ∧ vt + a * vx + f = 0

noncomputable def phaseInt (a : Side → ℝ → ℝ → ℝ) (i : Side) (e : ℝ → ℝ) (v t : ℝ) : ℝ :=
  ∫ u in e t..v, a i u t

noncomputable def phaseMatchH (a : Side → ℝ → ℝ → ℝ) (ℓ r : ℝ → ℝ) (v t : ℝ) : ℝ :=
  phaseInt a .plus r v t - phaseInt a .minus ℓ v t

theorem phaseMatchH_hasDerivAt {a : Side → ℝ → ℝ → ℝ} (ℓ r : ℝ → ℝ) (v t : ℝ)
    (hm : Continuous (fun u => a .minus u t)) (hp : Continuous (fun u => a .plus u t)) :
    HasDerivAt (fun u => phaseMatchH a ℓ r u t) (a .plus v t - a .minus v t) v := by
  have h (i : Side) (e : ℝ → ℝ) (hc : Continuous (fun u => a i u t)) :
      HasDerivAt (fun u => phaseInt a i e u t) (a i v t) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (h .plus r hp).sub (h .minus ℓ hm)

/-- Local form: only the two base integrals, measurability at the evaluation filter,
and continuity at the selected state are needed for the true root derivative. -/
theorem phaseMatchH_hasDerivAt_local {a : Side → ℝ → ℝ → ℝ} (ℓ r : ℝ → ℝ) (v t : ℝ)
    (im : IntervalIntegrable (fun u => a .minus u t) volume (ℓ t) v)
    (ip : IntervalIntegrable (fun u => a .plus u t) volume (r t) v)
    (mm : StronglyMeasurableAtFilter (fun u => a .minus u t) (𝓝 v) volume)
    (mp : StronglyMeasurableAtFilter (fun u => a .plus u t) (𝓝 v) volume)
    (hm : ContinuousAt (fun u => a .minus u t) v) (hp : ContinuousAt (fun u => a .plus u t) v) :
    HasDerivAt (fun u => phaseMatchH a ℓ r u t) (a .plus v t - a .minus v t) v :=
  (intervalIntegral.integral_hasDerivAt_right ip mp hp).sub
    (intervalIntegral.integral_hasDerivAt_right im mm hm)

theorem phaseInt_eq_unit_integral (a : Side → ℝ → ℝ → ℝ) (i : Side)
    (e : ℝ → ℝ) (v t : ℝ) :
    phaseInt a i e v t = (v - e t) * ∫ q in (0 : ℝ)..1, a i (e t + q * (v - e t)) t := by
  simpa [phaseInt, mul_comm, one_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (fun u => a i u t) (a := 0) (b := 1)
      (v - e t) (e t)).symm

theorem phaseInt_contDiffOn {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {U J : Set (ℝ × ℝ)}
    (k : ℕ) (i : Side) (hU : IsOpen U)
    (he : ContDiffOn ℝ k (fun p : ℝ × ℝ => e p.2) U)
    (ha : ContDiffOn ℝ k (fun p : ℝ × ℝ => a i p.1 p.2) J)
    (hseg : ∀ p ∈ U, ∀ q ∈ Icc (0 : ℝ) 1, (e p.2 + q * (p.1 - e p.2), p.2) ∈ J) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => phaseInt a i e p.1 p.2) U := by
  have hproj : MapsTo (fun z : ℝ × (ℝ × ℝ) => z.2) (Icc 0 1 ×ˢ U) U := fun _ h => h.2
  have hb := he.comp contDiff_snd.contDiffOn hproj
  have hz : ContDiffOn ℝ k (fun z : ℝ × (ℝ × ℝ) => z.2.1) (Icc 0 1 ×ˢ U) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have ht : ContDiffOn ℝ k (fun z : ℝ × (ℝ × ℝ) => z.2.2) (Icc 0 1 ×ˢ U) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hg := ha.comp ((hb.add (contDiff_fst.contDiffOn.mul (hz.sub hb))).prodMk ht)
    (fun z (hz : z ∈ Icc 0 1 ×ˢ U) => hseg z.2 hz.2 z.1 hz.1)
  exact ((contDiff_fst.contDiffOn.sub he).mul
    (SingularPerturbation.Analysis.contDiffOn_integral_unit hU hg)).congr
    (fun p _ => phaseInt_eq_unit_integral a i e p.1 p.2)

theorem phaseMatchH_contDiffOn {a : Side → ℝ → ℝ → ℝ} {ℓ r : ℝ → ℝ}
    {U Jm Jp : Set (ℝ × ℝ)} (k : ℕ) (hU : IsOpen U)
    (hℓ : ContDiffOn ℝ k (fun p : ℝ × ℝ => ℓ p.2) U)
    (hr : ContDiffOn ℝ k (fun p : ℝ × ℝ => r p.2) U)
    (hm : ContDiffOn ℝ k (fun p : ℝ × ℝ => a .minus p.1 p.2) Jm)
    (hp : ContDiffOn ℝ k (fun p : ℝ × ℝ => a .plus p.1 p.2) Jp)
    (hsegm : ∀ p ∈ U, ∀ q ∈ Icc (0 : ℝ) 1, (ℓ p.2 + q * (p.1 - ℓ p.2), p.2) ∈ Jm)
    (hsegp : ∀ p ∈ U, ∀ q ∈ Icc (0 : ℝ) 1, (r p.2 + q * (p.1 - r p.2), p.2) ∈ Jp) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => phaseMatchH a ℓ r p.1 p.2) U :=
  (phaseInt_contDiffOn k .plus hU hr hp hsegp).sub (phaseInt_contDiffOn k .minus hU hℓ hm hsegm)

theorem phaseMatchH_relative_sub_absolute (a : Side → ℝ → ℝ → ℝ) (s ℓ r : ℝ → ℝ) (v t : ℝ)
    (hm : Continuous (fun u => a .minus u t)) (hp : Continuous (fun u => a .plus u t)) :
    phaseMatchH (fun i u t => a i u t - s t) ℓ r v t - phaseMatchH a ℓ r v t =
      s t * (r t - ℓ t) := by
  unfold phaseMatchH phaseInt
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (intervalIntegrable_const)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- A specified interior transverse root; only the spatial ODE branch asks for uniqueness on the full fiber. -/
def PhaseOnBranch (regime : OuterRegime) (a : Side → ℝ → ℝ → ℝ)
    (ℓ r p₀ : ℝ → ℝ) (T : ℝ) : Prop :=
  Function.Periodic p₀ T ∧ (∀ t, p₀ t ∈ Ioo (ℓ t) (r t) ∧ phaseMatchH a ℓ r (p₀ t) t = 0 ∧
    a .plus (p₀ t) t - a .minus (p₀ t) t ≠ 0) ∧
  match regime with
  | .spatialODE => ∀ t v, v ∈ Ioo (ℓ t) (r t) → phaseMatchH a ℓ r v t = 0 → v = p₀ t
  | _ => True

section AxisUniqueness

private theorem limit_of_slope_eq_zero {y v : ℝ → ℝ} {L : ℝ}
    (dy : ∀ z ≥ 0, HasDerivWithinAt y (v z) (Ici 0) z)
    (hy : Tendsto y atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 L)) : L = 0 := by
  by_contra hn
  have hL : 0 < |L| := abs_pos.mpr hn
  have he := (Metric.tendsto_nhds.mp hy) (|L| / 4) (by linarith)
  have hf := (Metric.tendsto_nhds.mp hv) (|L| / 2) (by linarith)
  obtain ⟨a, ha⟩ := eventually_atTop.1 he
  obtain ⟨b, hb⟩ := eventually_atTop.1 hf
  let x := max 0 (max a b)
  have hx : 0 ≤ x := le_max_left ..
  have hax : a ≤ x := (le_max_left a b).trans (le_max_right ..)
  have hbx : b ≤ x := (le_max_right a b).trans (le_max_right ..)
  have hsub : Icc x (x+1) ⊆ Ici 0 := fun _ hz => hx.trans hz.1
  have dc : ∀ z ∈ Ioo x (x+1), HasDerivAt y (v z) z := fun z hz =>
    (dy z (hx.trans hz.1.le)).hasDerivAt (Ici_mem_nhds (hx.trans_lt hz.1))
  have cy : ContinuousOn y (Ici 0) := fun z hz => (dy z hz).continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (f := y) (a := x) (b := x+1) (by linarith)
    (cy.mono hsub)
    (fun z hz => (dc z hz).differentiableAt.differentiableWithinAt)
  rw [(dc c hc).deriv, show x+1-x = 1 by ring, div_one] at hcd
  have h₀ := ha x hax
  have h₁ := ha (x+1) (hax.trans (by linarith))
  have h₂ := hb c (hbx.trans hc.1.le)
  rw [Real.dist_eq, sub_zero] at h₀ h₁
  rw [Real.dist_eq] at h₂
  have h₃ := abs_sub (y (x+1)) (y x)
  have h₄ := abs_sub (v c) (v c - L)
  rw [show v c - (v c - L) = L by ring, hcd] at h₄
  rw [hcd] at h₂
  linarith

/-- The conservative flux has a finite limit; a nonzero limiting slope contradicts value decay. -/
theorem slope_tendsTo_zero_of_value {b bx H y v : ℝ → ℝ} {A B κ d : ℝ}
    (ch : ContinuousOn H (Ici 0)) (hκ : 0 < κ)
    (src : ∀ z ≥ 0, |H z| ≤ B * Real.exp (-κ*z)) (cap : ∀ z ≥ 0, |b z| ≤ A)
    (db : ∀ z ≥ 0, HasDerivWithinAt b (bx z) (Ici 0) z)
    (h : SingularPerturbation.HalfLine.HasHalfLineJets (Ici 0) b bx H d y v) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  let j := fun z => v z - b z * y z
  have dj (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt j (H z) (Ici 0) z := by
    convert (h.2 z hz).2.sub ((db z hz).mul (h.2 z hz).1) using 1
    ring
  have cj : ContinuousOn j (Ici 0) := fun z hz => (dj z hz).continuousWithinAt
  have hi := DiplomPhysical.Pullback.HalfLineResponse.tail_integrable ch hκ src (x := 0) le_rfl
  have hft (z : ℝ) (hz : 0 ≤ z) : (∫ x in (0 : ℝ)..z, H x) = j z - j 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz (cj.mono Icc_subset_Ici_self)
      (fun x hx => (dj x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
      ((ch.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hz)
  have hj : Tendsto j atTop (𝓝 (j 0 + ∫ x in Ioi (0 : ℝ), H x)) := by
    refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [id_eq, hft z hz]; abel
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b) := by
    apply isBoundedUnder_of_eventually_le (a := A)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact cap z hz
  have hv : Tendsto v atTop (𝓝 (j 0 + ∫ x in Ioi (0 : ℝ), H x)) := by
    simpa [j] using hj.add (isBoundedUnder_le_mul_tendsto_zero hb hy)
  rwa [limit_of_slope_eq_zero (fun z hz => (h.2 z hz).1) hy hv] at hv

/-- Native left slope bridge, by reflection of the conservative flux equation. -/
theorem left_slope_tendsTo_zero_of_value {b bx H y v : ℝ → ℝ} {A B κ d : ℝ}
    (ch : ContinuousOn H (Iic 0)) (hκ : 0 < κ)
    (src : ∀ z ≤ 0, |H z| ≤ B * Real.exp (-κ*|z|)) (cap : ∀ z ≤ 0, |b z| ≤ A)
    (db : ∀ z ≤ 0, HasDerivWithinAt b (bx z) (Iic 0) z)
    (h : SingularPerturbation.HalfLine.HasHalfLineJets (Iic 0) b bx H d y v) (hy : Tendsto y atBot (𝓝 0)) :
    Tendsto v atBot (𝓝 0) := by
  have hm : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := fun _ hz => mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.mp hz))
  have hr : SingularPerturbation.HalfLine.HasHalfLineJets (Ici 0) (fun z => -b (-z)) (fun z => bx (-z))
      (fun z => H (-z)) d (fun z => y (-z)) (fun z => -v (-z)) := by
    refine ⟨by simpa using h.1, fun z hz => ?_⟩
    have dn := (hasDerivAt_id z).neg.hasDerivWithinAt (s := Ici 0)
    obtain ⟨dy, dv⟩ := h.2 (-z) (hm hz)
    exact ⟨by simpa [Function.comp_def] using dy.comp z dn hm,
      by simpa [Function.comp_def, Pi.neg_def] using (dv.comp z dn hm).neg⟩
  have ht := slope_tendsTo_zero_of_value (ch.comp continuous_neg.continuousOn hm) hκ
    (fun z hz => by simpa [abs_of_nonneg hz] using src (-z) (hm hz))
    (fun z hz => by simpa using cap (-z) (hm hz))
    (fun z hz => by
      simpa [Function.comp_def, Pi.neg_def] using
        ((db (-z) (hm hz)).comp z (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg)
    hr (hy.comp tendsto_neg_atTop_atBot)
  simpa [Function.comp_def] using (ht.comp tendsto_neg_atBot_atTop).neg

def nativeAxis : Side → Set ℝ
  | .minus => Iic 0
  | .plus => Ici 0

def nativeInfinity : Side → Filter ℝ
  | .minus => atBot
  | .plus => atTop

open SingularPerturbation.HalfLine in
/-- Value-decaying competitors are identified with the specific response and its true slope. -/
theorem unique_response_on_axis {E : Type} [NormedAddCommGroup E] {U : Set E}
    {b bx H : ℝ × E → ℝ} {d : E → ℝ} {y v : ℝ → ℝ} {w : E} (hw : w ∈ U)
    {A B κ : ℝ} (hκ : 0 < κ) (i : Side)
    (hH : ContinuousOn H (nativeAxis i ×ˢ U))
    (src : ∀ x ∈ nativeAxis i, |H (x,w)| ≤ B * Real.exp (-κ*|x|))
    (cap : ∀ x ∈ nativeAxis i, |b (x,w)| ≤ A)
    (db : ∀ x ∈ nativeAxis i,
      HasDerivWithinAt (fun z => b (z,w)) (bx (x,w)) (nativeAxis i) x)
    (h : SingularPerturbation.HalfLine.HasHalfLineJets (nativeAxis i)
      (fun x => b (x,w)) (fun x => bx (x,w)) (fun x => H (x,w)) (d w) y v)
    (hy : Tendsto y (nativeInfinity i) (𝓝 0)) :
    match i with
    | .plus => ∀ x ≥ 0, y x = outwardResponse b H d (x,w) ∧ v x = outwardSlope b H d (x,w)
    | .minus => ∀ x ≤ 0, y x = leftResponse b H d (x,w) ∧ v x = leftSlope b H d (x,w) := by
  cases i
  · simp only [nativeAxis, nativeInfinity] at hH src cap db h hy
    have ch := hH.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x (hx : x ∈ Iic (0 : ℝ)) => ⟨hx,hw⟩)
    exact left_unique_at hw hH hκ src cap db h hy
      (left_slope_tendsTo_zero_of_value ch hκ src cap db h hy)
  · simp only [nativeAxis, nativeInfinity] at hH src cap db h hy
    have ch := hH.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x (hx : x ∈ Ici (0 : ℝ)) => ⟨hx,hw⟩)
    have src' (x : ℝ) (hx : 0 ≤ x) : |H (x,w)| ≤ B * Real.exp (-κ*x) := by
      simpa only [abs_of_nonneg hx] using src x hx
    exact outward_unique_at hw hH hκ src' cap db h hy
      (slope_tendsTo_zero_of_value ch hκ src' cap db h hy)

end AxisUniqueness

def outwardSign : Side → ℝ
  | .minus => -1
  | .plus => 1

section NonlinearOrbit

structure NormalizedOrbitOn (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (p t : ℝ) (Q : ℝ → ℝ) : Prop where
  initial : Q 0 = p - e t
  first_integral : ∀ x ∈ nativeAxis i, HasDerivAt Q (phaseInt a i e (e t + Q x) t) x
  second_order : ∀ x ∈ interior (nativeAxis i), HasDerivAt (deriv Q) (a i (e t + Q x) t * deriv Q x) x
  range : ∀ x ∈ nativeAxis i, e t + Q x ∈ uIcc (e t) p
  amplitude : ∀ x ∈ nativeAxis i, 0 < -(outwardSign i) * Q x ∧ |Q x| ≤ |p - e t|
  tends_zero : Tendsto Q (nativeInfinity i) (𝓝 0)
  exp_tail : ∃ C > 0, ∃ η > 0, ∀ x ∈ nativeAxis i, |Q x| ≤ C * Real.exp (-η*|x|)

/-- The extension is continuous globally; only the original drift is used on the connecting segment. -/
theorem normalized_orbit (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ) (p t : ℝ)
    (ha : ContinuousOn (fun u => a i u t) (uIcc (e t) p))
    (hp : 0 < -(outwardSign i) * (p - e t)) (he : outwardSign i * a i (e t) t < 0)
    (hphase : ∀ u ∈ uIcc (e t) p, u ≠ e t → 0 < phaseInt a i e u t) :
    ∃ Q, NormalizedOrbitOn i a e p t Q := by
  let l := min (e t) p
  let r := max (e t) p
  let clip := fun v : ℝ => max l (min r v)
  let A := fun u => a i (clip u) t
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hmap : MapsTo clip univ (uIcc (e t) p) := fun z _ =>
    ⟨le_max_left .., max_le (min_le_max ..) (min_le_left r z)⟩
  have hA : Continuous A := continuousOn_univ.mp (ha.comp hc.continuousOn hmap)
  have same (u : ℝ) (hu : u ∈ uIcc (e t) p) : A u = a i u t := by
    change l ≤ u ∧ u ≤ r at hu
    simp [A, clip, min_eq_right hu.2, max_eq_right hu.1]
  have eqInt (u : ℝ) (hu : u ∈ uIcc (e t) p) : Diplom.FF A (e t) u = phaseInt a i e u t :=
    intervalIntegral.integral_congr (fun _ hz => same _ (uIcc_subset_uIcc left_mem_uIcc hu hz))
  have hAend := same (e t) left_mem_uIcc
  cases i
  · have hlt : e t < p := by simp [outwardSign] at hp; linarith
    have hend : 0 < A (e t) := by simpa [hAend, outwardSign] using he
    obtain ⟨Q,hQ⟩ := DiplomEngine.FirstOrderGeneral.Phase.leftProfile_exists A (e t) p hA hlt hend
      (fun u hu => by
        have hm : u ∈ uIcc (e t) p := by rw [uIcc_of_le hlt.le]; exact ⟨hu.1.le,hu.2⟩
        exact (eqInt u hm).symm ▸ hphase u hm (ne_of_gt hu.1))
    have hW (x : ℝ) (hx : x ≤ 0) : e t + Q x ∈ uIcc (e t) p := by
      obtain ⟨h₁,h₂⟩ := hQ.amplitude x hx
      rw [uIcc_of_le hlt.le]
      exact ⟨by linarith, by linarith⟩
    refine ⟨Q,⟨by linarith [hQ.match_value],?_,?_,hW,?_,hQ.decay,?_⟩⟩
    · intro x hx
      simpa only [eqInt _ (hW x hx)] using hQ.first_integral x hx
    · intro x hx
      have hx' : x < 0 := by simpa [nativeAxis,interior_Iic] using hx
      simpa only [same _ (hW x hx'.le)] using hQ.second_order hA x hx'
    · intro x hx
      obtain ⟨h₁,h₂⟩ := hQ.amplitude x hx
      simpa [outwardSign,abs_of_pos h₁,abs_of_pos (sub_pos.mpr hlt)] using And.intro h₁ h₂
    · obtain ⟨C,η,hC,hη,hdec⟩ := hQ.exp_bound
      refine ⟨C,hC,η,hη,fun x hx => ?_⟩
      have hx' : x ≤ 0 := hx
      simpa [abs_of_nonpos hx',mul_neg,neg_mul] using hdec x hx'
  · have hlt : p < e t := by simp [outwardSign] at hp; linarith
    have hend : A (e t) < 0 := by simpa [hAend, outwardSign] using he
    obtain ⟨Q,hQ⟩ := DiplomEngine.FirstOrderGeneral.Phase.rightProfile_exists A (e t) p hA hlt hend
      (fun u hu => by
        have hm : u ∈ uIcc (e t) p := by rw [uIcc_comm,uIcc_of_le hlt.le]; exact ⟨hu.1,hu.2.le⟩
        exact (eqInt u hm).symm ▸ hphase u hm (ne_of_lt hu.2))
    have hW (x : ℝ) (hx : 0 ≤ x) : e t + Q x ∈ uIcc (e t) p := by
      obtain ⟨h₁,h₂⟩ := hQ.amplitude x hx
      rw [uIcc_comm,uIcc_of_le hlt.le]
      exact ⟨by linarith, by linarith⟩
    refine ⟨Q,⟨by linarith [hQ.match_value],?_,?_,hW,?_,hQ.decay,?_⟩⟩
    · intro x hx
      simpa only [eqInt _ (hW x hx)] using hQ.first_integral x hx
    · intro x hx
      have hx' : 0 < x := by simpa [nativeAxis,interior_Ici] using hx
      simpa only [same _ (hW x hx'.le)] using hQ.second_order hA x hx'
    · intro x hx
      obtain ⟨h₁,h₂⟩ := hQ.amplitude x hx
      simp only [outwardSign, neg_mul, one_mul, abs_of_neg h₂, abs_of_neg (sub_neg.mpr hlt)]
      exact ⟨neg_pos.mpr h₂, neg_le_neg h₁⟩
    · obtain ⟨C,η,hC,hη,hdec⟩ := hQ.exp_bound
      refine ⟨C,hC,η,hη,fun x hx => ?_⟩
      have hx' : 0 ≤ x := hx
      simpa only [abs_of_nonneg hx'] using hdec x hx'

theorem normalized_orbit_slope_match {a : Side → ℝ → ℝ → ℝ} {ℓ r Qm Qp : ℝ → ℝ} {p t : ℝ}
    (hm : NormalizedOrbitOn .minus a ℓ p t Qm) (hp : NormalizedOrbitOn .plus a r p t Qp)
    (h : phaseMatchH a ℓ r p t = 0) : deriv Qp 0 - deriv Qm 0 = 0 := by
  have dm := (hm.first_integral 0 (mem_Iic.mpr (le_refl 0))).deriv
  have dp := (hp.first_integral 0 (mem_Ici.mpr (le_refl 0))).deriv
  rw [dm,dp,hm.initial,hp.initial,show ℓ t + (p - ℓ t) = p by ring,
    show r t + (p - r t) = p by ring]
  exact h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def orbitRhs (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (phase : E → ℝ) (s : ℝ × ℝ × E) : ℝ :=
  outwardSign i * phaseInt a i e s.1 (phase s.2.2)

noncomputable def orbitOutward (i : Side) (e : ℝ → ℝ) (phase : E → ℝ)
    (Q : E → ℝ → ℝ) (s : ℝ × E) : ℝ := e (phase s.2) + Q s.2 (outwardSign i * s.1)

private theorem outward_mem (i : Side) {z : ℝ} (hz : 0 ≤ z) : outwardSign i * z ∈ nativeAxis i := by
  cases i
  · simpa [nativeAxis,outwardSign] using hz
  · simpa [nativeAxis,outwardSign] using hz

omit [NormedSpace ℝ E] in
/-- Turn the very same selected profiles into Volterra solutions, using the original drift. -/
theorem normalized_orbit_volterra {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    {phase : E → ℝ} {p : E → ℝ} {Q : E → ℝ → ℝ} {U : Set E} {W : Set (ℝ × ℝ × E)} {R : ℝ}
    (hQ : ∀ w ∈ U, NormalizedOrbitOn i a e (p w) (phase w) (Q w))
    (hF : ContinuousOn (orbitRhs i a e phase) W)
    (hgraph : ∀ w ∈ U, ∀ z ∈ Icc 0 R, (orbitOutward i e phase Q (z,w),z,w) ∈ W) :
    SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p (orbitOutward i e phase Q) := by
  have hd (w : E) (hw : w ∈ U) (z : ℝ) (hz : 0 ≤ z) :
      HasDerivAt (fun x => orbitOutward i e phase Q (x,w))
        (orbitRhs i a e phase (orbitOutward i e phase Q (z,w),z,w)) z := by
    have H := (((hQ w hw).first_integral _ (outward_mem i hz)).comp z
      ((hasDerivAt_id z).const_mul (outwardSign i))).const_add (e (phase w))
    simpa [orbitOutward, orbitRhs, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using H
  exact SingularPerturbation.Volterra.isVolterraSolution_of_ivp hF
    (fun w hw z hz => (hd w hw z hz.1).continuousAt.continuousWithinAt) hgraph
    (fun w hw => by simp [orbitOutward,(hQ w hw).initial])
    (fun w hw z hz => hd w hw z hz.1.le)

/-- The order concerns the original ODE on an open buffered state tube, never the clipped extension. -/
theorem orbit_eqOn_segment {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) {U : Set E}
    {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ} {p : E → ℝ}
    {W : Set (ℝ × ℝ × E)} {u v : ℝ × E → ℝ}
    (hW : IsOpen W) (hF : ContDiffOn ℝ k (orbitRhs i a e phase) W)
    (hu : SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p u)
    (hv : SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p v) :
    EqOn v u (Icc 0 R ×ˢ U) :=
  fun _ hz => SingularPerturbation.Volterra.volterra_unique_of_contDiffOn hk hR hW hF hu hv hz.2 hz.1

theorem orbit_eqOn_halfAxis {k : ℕ} (hk : 1 ≤ k) {U : Set E}
    {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ} {p : E → ℝ}
    {W : Set (ℝ × ℝ × E)} {u v : ℝ × E → ℝ}
    (hW : IsOpen W) (hF : ContDiffOn ℝ k (orbitRhs i a e phase) W)
    (hu : ∀ R ≥ 0, SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p u)
    (hv : ∀ R ≥ 0, SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p v) :
    EqOn v u (Ici 0 ×ˢ U) := by
  intro z hz
  have h : 0 ≤ z.1 := hz.1
  exact orbit_eqOn_segment hk h hW hF (hu z.1 h) (hv z.1 h) ⟨⟨h,le_rfl⟩,hz.2⟩

theorem orbit_contDiffOn_slab [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {U : Set E} {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ} {p : E → ℝ}
    {W : Set (ℝ × ℝ × E)} {u : ℝ × E → ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hF : ContDiffOn ℝ k (orbitRhs i a e phase) W)
    (hp : ContDiffOn ℝ k p U) (hu : SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p u) :
    ContDiffOn ℝ k u (Icc 0 R ×ˢ U) ∧
    ContDiffOn ℝ k (fun z : ℝ × E => orbitRhs i a e phase (u z,z)) (Icc 0 R ×ˢ U) :=
  ⟨SingularPerturbation.Volterra.contDiffOn_volterraSolution k hk hR hU hW hF hp hu,
    SingularPerturbation.Volterra.contDiffOn_volterraSlope k hk hR hU hW hF hp hu⟩

theorem orbit_invariant_of_shift {k : ℕ} (hk : 1 ≤ k) {U : Set E}
    {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ} {p : E → ℝ}
    {W : Set (ℝ × ℝ × E)} {u : ℝ × E → ℝ}
    (hW : IsOpen W) (hF : ContDiffOn ℝ k (orbitRhs i a e phase) W)
    (hu : ∀ R ≥ 0, SingularPerturbation.Volterra.IsVolterraSolution R U W (orbitRhs i a e phase) p u)
    {σ : E → E} (hσ : MapsTo σ U U) (hp : ∀ w ∈ U, p (σ w) = p w)
    (hper : ∀ w ∈ U, ∀ v, phaseInt a i e v (phase (σ w)) = phaseInt a i e v (phase w)) :
    ∀ z ≥ 0, ∀ w ∈ U, u (z,σ w) = u (z,w) := by
  intro z hz w hw
  exact SingularPerturbation.Volterra.volterra_invariant_of_shift hk hz hW hF (hu z hz) hσ hp
    (fun w hw _ _ v => by simp only [orbitRhs,hper w hw v]) hw ⟨hz,le_rfl⟩

noncomputable def phaseAverage (a : Side → ℝ → ℝ → ℝ) (i : Side) (e : ℝ → ℝ)
    (v t : ℝ) : ℝ := ∫ q in (0 : ℝ)..1, a i (e t + q * (v - e t)) t

@[simp] theorem phaseAverage_at_end (a : Side → ℝ → ℝ → ℝ) (i : Side) (e : ℝ → ℝ) (t : ℝ) :
    phaseAverage a i e (e t) t = a i (e t) t := by simp [phaseAverage]

def connectingGraph (e p : E → ℝ) (K : Set E) : Set (ℝ × E) :=
  {z | z.2 ∈ K ∧ z.1 ∈ uIcc (e z.2) (p z.2)}

private theorem segment_mem {u v : ℝ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    u + q * (v-u) ∈ uIcc u v := by
  rcases le_total u v with h | h
  · rw [uIcc_of_le h]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hq.1 (sub_nonneg.mpr h)),
      by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) hq.2]⟩
  · rw [uIcc_comm,uIcc_of_le h]
    exact ⟨by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) hq.2],
      by linarith [mul_nonneg hq.1 (sub_nonneg.mpr h)]⟩

omit [NormedSpace ℝ E] in
private theorem connectingGraph_compact {K : Set E} {e p : E → ℝ} (hK : IsCompact K)
    (he : ContinuousOn e K) (hp : ContinuousOn p K) : IsCompact (connectingGraph e p K) := by
  let f := fun z : ℝ × E => (e z.2 + z.1 * (p z.2 - e z.2),z.2)
  have hf : ContinuousOn f (Icc 0 1 ×ˢ K) := by
    have hs : MapsTo (Prod.snd : ℝ × E → E) (Icc 0 1 ×ˢ K) K := fun _ hz => hz.2
    exact (((he.comp continuous_snd.continuousOn hs).add (continuous_fst.continuousOn.mul
      ((hp.sub he).comp continuous_snd.continuousOn hs))).prodMk continuous_snd.continuousOn)
  convert (isCompact_Icc.prod hK).image_of_continuousOn hf using 1
  ext ⟨v,w⟩
  constructor
  · rintro ⟨hw,hv⟩
    by_cases h : p w = e w
    · have hve : v = e w := by simpa [h] using hv
      exact ⟨(0,w),⟨⟨le_rfl,zero_le_one⟩,hw⟩,by simp [f,hve]⟩
    · let q := (v-e w)/(p w-e w)
      have hn : p w-e w ≠ 0 := sub_ne_zero.mpr h
      have hq : q * (p w-e w) = v-e w := div_mul_cancel₀ _ hn
      have hb : q ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne h with h | h
        · rw [uIcc_comm,uIcc_of_le h.le] at hv
          exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hv.2) (sub_nonpos.mpr h.le),
            (div_le_iff_of_neg (sub_neg.mpr h)).2 (by linarith [hv.1])⟩
        · rw [uIcc_of_le h.le] at hv
          exact ⟨div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr h.le),
            (div_le_iff₀ (sub_pos.mpr h)).2 (by linarith [hv.2])⟩
      exact ⟨(q,w),⟨hb,hw⟩,by simp [f,hq]⟩
  · rintro ⟨⟨q,y⟩,hy,hz⟩
    have heq : y = w := congrArg Prod.snd hz
    subst y
    have heq : e w + q * (p w - e w) = v := congrArg Prod.fst hz
    exact ⟨hy.2,heq ▸ segment_mem hy.1⟩

omit [NormedSpace ℝ E] in
/-- Continuity of the divided phase, including the point where the division would be by zero. -/
theorem phaseAverage_continuousOn {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    {phase : E → ℝ} {p : E → ℝ} {K : Set E} (he : ContinuousOn (e ∘ phase) K)
    (ha : ContinuousOn (fun s : ℝ × E => a i s.1 (phase s.2)) (connectingGraph (e ∘ phase) p K)) :
    ContinuousOn (fun s : ℝ × E => phaseAverage a i e s.1 (phase s.2)) (connectingGraph (e ∘ phase) p K) := by
  let S := connectingGraph (e ∘ phase) p K
  have hpr : MapsTo (fun q : ℝ × (ℝ × E) => q.2.2) (Icc 0 1 ×ˢ S) K := fun _ h => h.2.1
  have he' := he.comp (continuous_snd.comp continuous_snd).continuousOn hpr
  have hv : Continuous (fun q : ℝ × (ℝ × E) => q.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun q : ℝ × (ℝ × E) => q.2.2) := continuous_snd.comp continuous_snd
  let g := fun q : ℝ × (ℝ × E) => a i (e (phase q.2.2) + q.1*(q.2.1-e (phase q.2.2))) (phase q.2.2)
  have hg : ContinuousOn g (Icc 0 1 ×ˢ S) := ha.comp
    ((he'.add (continuous_fst.continuousOn.mul (hv.continuousOn.sub he'))).prodMk ht.continuousOn)
    (fun q (hq : q ∈ Icc 0 1 ×ˢ S) => ⟨hq.2.1,
      uIcc_subset_uIcc left_mem_uIcc hq.2.2 (segment_mem hq.1)⟩)
  exact (SingularPerturbation.Parametric.continuousOn_upperIntegral hg).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨⟨zero_le_one,le_rfl⟩,hz⟩)

private theorem decay_of_differential_inequality {Y Yz : ℝ → ℝ} {c : ℝ}
    (dY : ∀ z ≥ 0, HasDerivAt Y (Yz z) z) (h : ∀ z ≥ 0, Yz z ≤ -c * Y z) :
    ∀ z ≥ 0, Y z ≤ Y 0 * Real.exp (-c*z) := by
  let f := fun z => Y z * Real.exp (c*z)
  have df (z : ℝ) (hz : 0 ≤ z) :
      HasDerivAt f (Yz z * Real.exp (c*z) + Y z * (Real.exp (c*z)*c)) z := by
    simpa only [f,id_eq,mul_one] using (dY z hz).fun_mul (((hasDerivAt_id z).const_mul c).exp)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (D := Ici (0 : ℝ)) (f := f) (convex_Ici 0)
    (fun z hz => (df z hz).continuousAt.continuousWithinAt)
    (fun z hz => (df z (interior_subset hz)).hasDerivWithinAt) (fun z hz => by
      have hh := mul_le_mul_of_nonneg_right (h z (interior_subset hz)) (Real.exp_pos (c*z)).le
      linarith only [hh,show -c * Y z * Real.exp (c*z) = -(Y z * (Real.exp (c*z)*c)) by ring])
  intro z hz
  have hh := hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hz) hz
  have hh' : Y z * Real.exp (c*z) ≤ Y 0 := by simpa [f] using hh
  have hg := mul_le_mul_of_nonneg_right hh' (Real.exp_pos (-c*z)).le
  rwa [mul_assoc, ← Real.exp_add, show c*z + -c*z = 0 by ring,Real.exp_zero,mul_one] at hg

private theorem exponential_limit (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun z : ℝ => C * Real.exp (-c*z)) atTop (𝓝 0) := by
  have hl : Tendsto (fun z : ℝ => -c*z) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc) tendsto_id
  simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hl)

omit [NormedSpace ℝ E] in
/-- A compact parameter set (e.g. a closed phase/root tube over one period) controls both the
whole orbit tail and the native drift on it. No bounds are inferred on a larger open tube. -/
theorem common_orbit_decay {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    {phase : E → ℝ} {p : E → ℝ} {Q : E → ℝ → ℝ} {K : Set E}
    (hK : IsCompact K) (he : ContinuousOn (e ∘ phase) K) (hp : ContinuousOn p K)
    (ha : ContinuousOn (fun s : ℝ × E => a i s.1 (phase s.2)) (connectingGraph (e ∘ phase) p K))
    (hend : ∀ w ∈ K, outwardSign i * a i (e (phase w)) (phase w) < 0)
    (hphase : ∀ w ∈ K, ∀ v ∈ uIcc (e (phase w)) (p w), v ≠ e (phase w) → 0 < phaseInt a i e v (phase w))
    (hQ : ∀ w ∈ K, NormalizedOrbitOn i a e (p w) (phase w) (Q w)) :
    ∃ C > 0, ∃ c > 0, ∃ R ≥ 0, ∃ μ > 0, ∃ A ≥ 0,
      ∀ w ∈ K, ∀ x ∈ nativeAxis i,
        |Q w x| ≤ C * Real.exp (-c*|x|) ∧
        |a i (e (phase w) + Q w x) (phase w)| ≤ A ∧
        (R ≤ |x| → outwardSign i * a i (e (phase w) + Q w x) (phase w) ≤ -μ) := by
  let S := connectingGraph (e ∘ phase) p K
  have hS : IsCompact S := connectingGraph_compact hK he hp
  let av := fun s : ℝ × E => -(outwardSign i) * phaseAverage a i e s.1 (phase s.2)
  have hsAbs : |outwardSign i| = 1 := by cases i <;> norm_num [outwardSign]
  have hav : ContinuousOn av S := continuousOn_const.mul (phaseAverage_continuousOn he ha)
  obtain ⟨c,hc,hcl⟩ := hS.exists_forall_le' hav (a := 0) (fun s hs => by
    change 0 < -(outwardSign i) * phaseAverage a i e s.1 (phase s.2)
    have hw : s.2 ∈ K := hs.1
    have hv : s.1 ∈ uIcc (e (phase s.2)) (p s.2) := hs.2
    by_cases hz : s.1 = e (phase s.2)
    · rw [hz, phaseAverage_at_end, neg_mul]; linarith [hend s.2 hw]
    · have hg := hphase _ hw _ hv hz
      rw [phaseInt_eq_unit_integral] at hg
      change 0 < (s.1 - e (phase s.2)) * phaseAverage a i e s.1 (phase s.2) at hg
      have hzero : (0 : ℝ) ∈ nativeAxis i := by simpa only [mul_zero] using outward_mem i (le_refl 0)
      have hh := ((hQ s.2 hw).amplitude 0 hzero).1
      rw [(hQ s.2 hw).initial] at hh
      cases i
      · simp [outwardSign] at hh ⊢
        rw [uIcc_of_le hh.le] at hv
        exact pos_of_mul_pos_right hg (sub_nonneg.mpr hv.1)
      · simp [outwardSign] at hh ⊢
        rw [uIcc_comm,uIcc_of_le hh.le] at hv
        exact neg_of_mul_pos_right hg (sub_nonpos.mpr hv.2))
  obtain ⟨C₀,hC₀⟩ := (hK.image_of_continuousOn (hp.sub he).abs).bddAbove
  obtain ⟨A₀,hA₀⟩ := (hS.image_of_continuousOn ha.abs).bddAbove
  let C := max C₀ 1
  let A := max A₀ 0
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  have hA : 0 ≤ A := le_max_right ..
  have hCb (w : E) (hw : w ∈ K) : |p w - e (phase w)| ≤ C :=
    (hC₀ (mem_image_of_mem _ hw)).trans (le_max_left ..)
  have hAb (s : ℝ × E) (hs : s ∈ S) : |a i s.1 (phase s.2)| ≤ A :=
    (hA₀ (mem_image_of_mem _ hs)).trans (le_max_left ..)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous ha) (c/2) (half_pos hc)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((exponential_limit C c hc).eventually (gt_mem_nhds hδ))
  refine ⟨C,hC,c,hc,max R 0,le_max_right ..,c/2,half_pos hc,A,hA,fun w hw x hx => ?_⟩
  let W := fun x => e (phase w) + Q w x
  have orbit_mem (x : ℝ) (hx : x ∈ nativeAxis i) : (W x,w) ∈ S := ⟨hw,(hQ w hw).range x hx⟩
  let Y := fun z => -(outwardSign i) * Q w (outwardSign i * z)
  have hyEq (z : ℝ) (hz : 0 ≤ z) : Y z = |Q w (outwardSign i*z)| := by
    have hsg := ((hQ w hw).amplitude _ (outward_mem i hz)).1
    calc
      Y z = |Y z| := (abs_of_pos hsg).symm
      _ = _ := by simp [Y,abs_mul,hsAbs]
  have dY (z : ℝ) (hz : 0 ≤ z) : HasDerivAt Y
      (-phaseInt a i e (W (outwardSign i*z)) (phase w)) z := by
    have H := (((hQ w hw).first_integral _ (outward_mem i hz)).comp z
      ((hasDerivAt_id z).const_mul (outwardSign i))).const_mul (-(outwardSign i))
    cases i <;> simpa [Y,W,outwardSign,Function.comp_def] using H
  have hdiff (z : ℝ) (hz : 0 ≤ z) :
      -phaseInt a i e (W (outwardSign i*z)) (phase w) ≤ -c * Y z := by
    have hb := hcl (W (outwardSign i*z),w) (orbit_mem _ (outward_mem i hz))
    have hY : 0 ≤ Y z := (by rw [hyEq z hz]; exact abs_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hb hY
    rw [phaseInt_eq_unit_integral]
    change c * Y z ≤ (-(outwardSign i) * phaseAverage a i e (W (outwardSign i*z)) (phase w)) * Y z at hh
    change -((W (outwardSign i*z) - e (phase w)) * phaseAverage a i e (W (outwardSign i*z)) (phase w)) ≤ _
    have hs : -(outwardSign i) * -(outwardSign i) = 1 := by cases i <;> norm_num [outwardSign]
    have heq : (-(outwardSign i) * phaseAverage a i e (W (outwardSign i*z)) (phase w)) * Y z =
        (W (outwardSign i*z) - e (phase w)) * phaseAverage a i e (W (outwardSign i*z)) (phase w) := by
      dsimp [Y,W]
      rw [add_sub_cancel_left,show ∀ m n k : ℝ, (m*n)*(m*k) = (m*m)*(k*n) from fun _ _ _ => by ring,hs,one_mul]
    linarith only [hh,heq]
  have hd := decay_of_differential_inequality dY hdiff |x| (abs_nonneg x)
  have hx' : outwardSign i * |x| = x := by
    cases i
    · have h : x ≤ 0 := hx
      simp [outwardSign,abs_of_nonpos h]
    · have h : 0 ≤ x := hx
      simp [outwardSign,abs_of_nonneg h]
  rw [hyEq _ (abs_nonneg x),hx',hyEq 0 le_rfl,mul_zero,(hQ w hw).initial] at hd
  have hdec := hd.trans (mul_le_mul_of_nonneg_right (hCb w hw) (Real.exp_pos _).le)
  refine ⟨hdec,hAb (W x,w) (orbit_mem x hx),fun hxR => ?_⟩
  have hde : |Q w x| < δ := hdec.trans_lt (hR _ ((le_max_left R 0).trans hxR))
  have hew : (e (phase w),w) ∈ S := ⟨hw,left_mem_uIcc⟩
  have hdist : dist (W x,w) (e (phase w),w) < δ := by
    simpa [dist_prod_same_right,Real.dist_eq,W,add_sub_cancel_left] using hde
  have hab := hu _ (orbit_mem x hx) _ hew hdist
  have hbase := hcl (e (phase w),w) hew
  change c ≤ -(outwardSign i) * phaseAverage a i e (e (phase w)) (phase w) at hbase
  rw [phaseAverage_at_end] at hbase
  change dist (a i (W x) (phase w)) (a i (e (phase w)) (phase w)) < c/2 at hab
  rw [Real.dist_eq,abs_lt] at hab
  cases i <;> simp only [outwardSign,neg_neg,neg_one_mul,one_mul] at hbase ⊢ <;> linarith

/-- One compact period suffices for the uniform bounds on the entire phase line. -/
theorem common_orbit_decay_periodic {i : Side} {a : Side → ℝ → ℝ → ℝ} {e p : ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (he : ContinuousOn e (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (ha : ContinuousOn (fun s : ℝ × ℝ => a i s.1 s.2) (connectingGraph e p (Icc 0 T)))
    (hend : ∀ t ∈ Icc 0 T, outwardSign i * a i (e t) t < 0)
    (hphase : ∀ t ∈ Icc 0 T, ∀ v ∈ uIcc (e t) (p t), v ≠ e t → 0 < phaseInt a i e v t)
    (hQ : ∀ t ∈ Icc 0 T, NormalizedOrbitOn i a e (p t) t (Q t))
    (hper_e : Function.Periodic e T) (hper_a : ∀ v, Function.Periodic (a i v) T)
    (hper_Q : ∀ x ∈ nativeAxis i, Function.Periodic (fun t => Q t x) T) :
    ∃ C > 0, ∃ c > 0, ∃ R ≥ 0, ∃ μ > 0, ∃ A ≥ 0,
      ∀ t, ∀ x ∈ nativeAxis i,
        |Q t x| ≤ C * Real.exp (-c*|x|) ∧
        |a i (e t + Q t x) t| ≤ A ∧
        (R ≤ |x| → outwardSign i * a i (e t + Q t x) t ≤ -μ) := by
  obtain ⟨C,hC,c,hc,R,hR,μ,hμ,A,hA,h⟩ := common_orbit_decay (phase := id) isCompact_Icc
    he hp ha hend hphase hQ
  refine ⟨C,hC,c,hc,R,hR,μ,hμ,A,hA,fun t x hx => ?_⟩
  have hper : Function.Periodic (fun t => (Q t x,a i (e t + Q t x) t)) T := fun s => by
    change (Q (s+T) x,a i (e (s+T) + Q (s+T) x) (s+T)) = _
    have qeq : Q (s+T) x = Q s x := hper_Q x hx s
    rw [qeq,hper_e s,hper_a _ s]
  obtain ⟨s,hs,eq⟩ := hper.exists_mem_Ico₀ hT t
  have e₁ : Q t x = Q s x := congrArg Prod.fst eq
  have e₂ : a i (e t + Q t x) t = a i (e s + Q s x) s := congrArg Prod.snd eq
  rw [e₂,e₁]
  exact h s (Ico_subset_Icc_self hs) x hx

end NonlinearOrbit

section OrbitVariations
open SingularPerturbation.Parametric SingularPerturbation.HalfLine

section SlabJets

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set V} {j : ℕ}

theorem orbit_paramSmooth_of_slabs (hU : IsOpen U) {f : ℝ × V → G}
    (hf : ∀ R > 0, ContDiffOn ℝ j f (Icc 0 R ×ˢ U)) : ParamSmooth j (Ici 0) U f := by
  refine ⟨?_, ?_⟩
  · intro x hx
    change 0 ≤ x at hx
    exact (hf (x+1) (by linarith)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨⟨hx,by linarith⟩,hz⟩)
  · intro k hk p hp
    let R := p.1 + 1
    have hR : p.1 < R := by dsimp [R]; linarith
    have hR0 : 0 < R := (show 0 ≤ p.1 from hp.1).trans_lt hR
    have hJ := hf R hR0
    let L := ContinuousLinearMap.inr ℝ ℝ V
    let C : ((ℝ × V) [×k]→L[ℝ] G) → (V [×k]→L[ℝ] G) := fun a =>
      a.compContinuousLinearMap (fun _ => L)
    have he (q : ℝ × V) (hq : q ∈ Icc 0 R ×ˢ U) : pjet k U f q =
        C (iteratedFDerivWithin ℝ k f (Icc 0 R ×ˢ U) q) := by
      let a : V →ᴬ[ℝ] (ℝ × V) := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ V (q.1,0)
      have ha (z : V) : a z = (q.1,z) := by change (0,z) + (q.1,0) = _; simp
      have hm : MapsTo a U (Icc 0 R ×ˢ U) := fun z hz => by rw [ha]; exact ⟨hq.1,hz⟩
      have taylor := ((hJ.ftaylorSeriesWithin ((uniqueDiffOn_Icc hR0).prod hU.uniqueDiffOn)).comp_continuousAffineMap a).mono hm
      have H := taylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk : (k : ℕ∞ω) ≤ j) hU.uniqueDiffOn hq.2
      have hL : a.contLinear = L := by ext x <;> simp [a, L]
      simpa only [ha, pjet, ftaylorSeriesWithin, Function.comp_def, C, hL, Prod.eta] using H.symm
    have hc : ContinuousOn (fun q => C (iteratedFDerivWithin ℝ k f (Icc 0 R ×ˢ U) q)) (Icc 0 R ×ˢ U) :=
      (isBoundedLinearMap_continuousMultilinearMap_comp_linear L).continuous.comp_continuousOn
        (hJ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) ((uniqueDiffOn_Icc hR0).prod hU.uniqueDiffOn))
    have hC := hc.congr he p ⟨⟨hp.1,hR.le⟩,hp.2⟩
    apply hC.congr_set
    filter_upwards [(continuous_fst.continuousAt (x := p)).preimage_mem_nhds (gt_mem_nhds hR)] with q hq
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(show q.1 < R from hq).le⟩,h.2⟩⟩

variable [FiniteDimensional ℝ V] [CompleteSpace G]

theorem orbit_spatial_jet_of_integral (hU : IsOpen U) {f v : ℝ × V → G}
    (hf : ParamSmooth j (Ici 0) U f) (hv : ParamSmooth j (Ici 0) U v)
    (hEq : ∀ x ≥ 0, ∀ z ∈ U, f (x,z) = f (0,z) + upperIntegral v (x,z))
    {k : ℕ} (hk : k ≤ j) {x : ℝ} (hx : 0 ≤ x) {z : V} (hz : z ∈ U) :
    HasDerivWithinAt (fun y => pjet k U f (y,z)) (pjet k U v (x,z)) (Ici 0) x := by
  have hI := paramSmooth_upperIntegral hU hv
  have he (y : ℝ) (hy : 0 ≤ y) :
      pjet k U f (y,z) = pjet k U f (0,z) + upperIntegral (pjet k U v) (y,z) := by
    change iteratedFDerivWithin ℝ k (fun t => f (y,t)) U z = _
    rw [iteratedFDerivWithin_congr (fun t ht => hEq y hy t ht) hz,
      fun_iteratedFDerivWithin_add_apply
        ((hf.1 0 (mem_Ici.mpr le_rfl)).contDiffWithinAt hz |>.of_le (by exact_mod_cast hk))
        ((hI.1.1 y hy).contDiffWithinAt hz |>.of_le (by exact_mod_cast hk)) hU.uniqueDiffOn hz]
    exact congrArg (pjet k U f (0,z) + ·) (hI.2 k hk y hy z hz)
  let R : ℝ := x+1
  have hR : x < R := by dsimp [R]; linarith
  have dI := hasDerivWithinAt_upperIntegral ((hv.2 k hk).mono (prod_mono_left Icc_subset_Ici_self))
    hz (show x ∈ Icc 0 R from ⟨hx,hR.le⟩)
  have H := (dI.const_add (pjet k U f (0,z))).congr
    (fun y hy => he y (Icc_subset_Ici_self hy)) (he x hx)
  apply H.congr_set
  filter_upwards [gt_mem_nhds hR] with y hy
  exact propext ⟨fun h => h.1,fun h => ⟨h,hy.le⟩⟩

end SlabJets

private theorem jet_open_restrict {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U W : Set V} {z : V} {f : V → G}
    (hW : IsOpen W) (hz : z ∈ W) (hs : W ⊆ U) (k : ℕ) :
    iteratedFDerivWithin ℝ k f W z = iteratedFDerivWithin ℝ k f U z := by
  rw [← inter_eq_right.mpr hs]
  exact iteratedFDerivWithin_inter_open hW hz

private theorem jet_norm_prod {V F G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set V} {z : V} (hU : IsOpen U) (hz : z ∈ U) {N k : ℕ} (hk : k ≤ N)
    {f : V → F} {g : V → G} (hf : ContDiffOn ℝ N f U) (hg : ContDiffOn ℝ N g U) {D : ℝ}
    (hF : ‖iteratedFDerivWithin ℝ k f U z‖ ≤ D) (hG : ‖iteratedFDerivWithin ℝ k g U z‖ ≤ D) :
    ‖iteratedFDerivWithin ℝ k (fun x => (f x,g x)) U z‖ ≤ D := by
  rw [iteratedFDerivWithin_prodMk (hf.contDiffWithinAt hz) (hg.contDiffWithinAt hz)
    hU.uniqueDiffOn hz (by exact_mod_cast hk)]
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans hF)
  intro v
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def, max_le_iff]
  exact ⟨ContinuousMultilinearMap.le_of_opNorm_le hF _,ContinuousMultilinearMap.le_of_opNorm_le hG _⟩

private theorem jet_norm_linear {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set V} {z : V} (hU : IsOpen U) (hz : z ∈ U)
    (L : V →L[ℝ] G) {k : ℕ} (hk : 0 < k) : ‖iteratedFDerivWithin ℝ k L U z‖ ≤ ‖L‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : EqOn (fderivWithin ℝ L U) (fun _ => L) U := fun w hw =>
    L.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn w hw)
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [iteratedFDerivWithin_succ_apply_right hU.uniqueDiffOn hz, iteratedFDerivWithin_congr he hz]
  cases j with
  | zero =>
    rw [iteratedFDerivWithin_zero_apply, Fin.prod_univ_one]
    exact L.le_opNorm _
  | succ j =>
    simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem jet_succ_sub_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} {z : V} (hU : IsOpen U) (hz : z ∈ U) {N k : ℕ} (hk : k ≤ N) (hk0 : 0 < k)
    {f : V → ℝ} (hf : ContDiffOn ℝ N f U) (c : ℝ) :
    iteratedFDerivWithin ℝ k (fun v => f v - c) U z = iteratedFDerivWithin ℝ k f U z := by
  rw [fun_iteratedFDerivWithin_sub_apply ((hf.contDiffWithinAt hz).of_le (by exact_mod_cast hk))
    contDiffWithinAt_const hU.uniqueDiffOn hz]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  rw [iteratedFDerivWithin_succ_const, Pi.zero_apply, sub_zero]

private theorem jet_norm_centered_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {z : V} (hU : IsOpen U) (hz : z ∈ U)
    {k N : ℕ} (hk : k ≤ N) {a q : V → ℝ} (ha : ContDiffOn ℝ N a U) (hq : ContDiffOn ℝ N q U)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hA : ∀ j, 0 < j → j < k → ‖iteratedFDerivWithin ℝ j a U z‖ ≤ D)
    (hQ : ∀ j, 0 < j → j < k → ‖iteratedFDerivWithin ℝ j q U z‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ k (fun w => (a w-a z)*(q w-q z)) U z‖ ≤ (2:ℝ)^k * D * C := by
  refine (norm_iteratedFDerivWithin_mul_le (ha.sub contDiffOn_const) (hq.sub contDiffOn_const)
    hU.uniqueDiffOn hz (by exact_mod_cast hk : (k : ℕ∞ω) ≤ N)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (D*C) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := by simpa using hj
      by_cases hj0 : j = 0
      · subst j
        simp only [norm_iteratedFDerivWithin_zero, sub_self, norm_zero, mul_zero, zero_mul]
        positivity
      by_cases hjk : j = k
      · have hk' : k-j = 0 := by omega
        rw [hk', norm_iteratedFDerivWithin_zero, sub_self, norm_zero, mul_zero]
        positivity
      rw [jet_succ_sub_const hU hz (hj'.trans hk) (by omega) ha,
        jet_succ_sub_const hU hz (by omega) (by omega) hq, mul_assoc]
      gcongr
      · exact hA j (by omega) (by omega)
      · exact hQ (k-j) (by omega) (by omega)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; ring

section FactorBound
open DiplomPhysical.Pullback.HalfLineResponse (kernel)
variable {V G : Type} [NormedAddCommGroup V] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set V}

/- The frozen half-line Duhamel argument, used here for a single multilinear jet. -/
private theorem orbit_factor_duhamel {b : ℝ × V → ℝ} {g : ℝ × V → G} {d : V → G}
    (hb : ContinuousOn b (Ici 0 ×ˢ U)) {w : V} (hw : w ∈ U) {x : ℝ} (hx : 0 ≤ x) :
    factorSolution b g d (x,w) = kernel (fun z => b (z,w)) 0 x • d w +
      ∫ z in (0:ℝ)..x, kernel (fun y => b (y,w)) z x • g (z,w) := by
  unfold factorSolution
  rw [smul_add]
  congr 1
  unfold upperIntegral
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hx] at hz
  have hb' : ContinuousOn (fun y => b (y,w)) (Ici 0) :=
    hb.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,hw⟩)
  have int {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) :=
    (hb'.mono (show uIcc a c ⊆ Ici 0 by rw [uIcc_of_le hc]; exact fun _ ht => ha.trans ht.1)).intervalIntegrable (μ := volume)
  have hs := intervalIntegral.integral_add_adjacent_intervals (int le_rfl hz.1) (int hz.1 hz.2)
  dsimp only [factorIntegrand, upperIntegral, kernel]
  rw [smul_smul, ← Real.exp_add]
  congr 2
  linarith

private theorem orbit_factor_decay {b : ℝ × V → ℝ} {g : ℝ × V → G} {d : V → G}
    {A μ R D M κ : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hκ : 0 < κ)
    (hb : ContinuousOn b (Ici 0 ×ˢ U))
    (hcap : ∀ z ≥ 0, ∀ w ∈ U, |b (z,w)| ≤ A) (htail : ∀ z ≥ R, ∀ w ∈ U, b (z,w) ≤ -μ)
    (hd : ∀ w ∈ U, ‖d w‖ ≤ D) (hg : ∀ z ≥ 0, ∀ w ∈ U, ‖g (z,w)‖ ≤ M * Real.exp (-κ*z))
    {x : ℝ} (hx : 0 ≤ x) {w : V} (hw : w ∈ U) :
    let l := min μ κ / 2
    ‖factorSolution b g d (x,w)‖ ≤ Real.exp ((A+μ)*R) * (D + M/(μ-l)) * Real.exp (-l*x) := by
  dsimp only
  let l := min μ κ / 2
  have hμl : l < μ := (half_lt_self (lt_min hμ hκ)).trans_le (min_le_left _ _)
  let K := kernel (fun z => b (z,w))
  let C := Real.exp ((A+μ)*R)
  let W := fun z : ℝ => Real.exp (-μ*(x-z)) * Real.exp (-κ*z)
  have cap {z : ℝ} (hz : 0 ≤ z) (hzx : z ≤ x) : K z x ≤ C * Real.exp (-μ*(x-z)) :=
    outward_kernel_bound hw hb hA hμ hR hcap htail hz hzx
  have h₀ : ‖K 0 x • d w‖ ≤ C*D*Real.exp (-l*x) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < K 0 x from Real.exp_pos _)]
    calc
      _ ≤ (C * Real.exp (-μ*x)) * D := mul_le_mul (by simpa only [sub_zero] using cap le_rfl hx)
        (hd w hw) (norm_nonneg _) (by positivity)
      _ ≤ (C * Real.exp (-l*x)) * D := by
        gcongr
      _ = _ := by ring
  have hc : Continuous (fun z => C*M*W z) := by dsimp [W]; fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun z => K z x • g (z,w))
    hx (g := fun z => C*M*W z) (Eventually.of_forall (fun z hz => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < K z x from Real.exp_pos _)]
      calc
        _ ≤ (C * Real.exp (-μ*(x-z))) * (M * Real.exp (-κ*z)) :=
          mul_le_mul (cap hz.1.le hz.2) (hg z hz.1.le w hw) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [W]; ring)) (hc.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at hi
  have hW : (∫ z in 0..x, W z) ≤ Real.exp (-l*x)/(μ-l) := (outward_convolution_bound hx hμ hκ).2
  rw [orbit_factor_duhamel hb hw hx]
  exact (norm_add_le ..).trans ((add_le_add h₀
    (hi.trans (mul_le_mul_of_nonneg_left hW (by positivity)))).trans_eq (by dsimp [C]; ring))

end FactorBound

section Secants
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {J : Set ℝ}

private theorem norm_jet_id (hU : IsOpen U) {w : E} (hw : w ∈ U) {j : ℕ} (hj : 0 < j) :
    ‖iteratedFDerivWithin ℝ j (id : E → E) U w‖ ≤ 1 :=
  (jet_norm_linear hU hw (ContinuousLinearMap.id ℝ E) hj).trans (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))

private theorem secant_graph_bound {N k : ℕ} (hk : k ≤ N)
    {g : ℝ × ℝ × E → ℝ} {a b : E → ℝ} {w : E} {V : Set E} (hV : IsOpen V) (hw : w ∈ V)
    (hJ : IsOpen J) (hU : IsOpen U) (hg : ContDiffOn ℝ N g (J ×ˢ (J ×ˢ U)))
    (ha : ContDiffOn ℝ N a V) (hb : ContDiffOn ℝ N b V)
    (hmap : MapsTo (fun z => (a z,b z,z)) V (J ×ˢ (J ×ˢ U))) {B D : ℝ} (hD : 1 ≤ D)
    (hB : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j g (J ×ˢ (J ×ˢ U)) (a w,b w,w)‖ ≤ B)
    (hA : ∀ j, 0 < j → j ≤ k → ‖iteratedFDerivWithin ℝ j a V w‖ ≤ D)
    (hB' : ∀ j, 0 < j → j ≤ k → ‖iteratedFDerivWithin ℝ j b V w‖ ≤ D) :
    ‖iteratedFDerivWithin ℝ k (fun z => g (a z,b z,z)) V w‖ ≤ (k.factorial : ℝ) * B * D^k := by
  have hC := ha.prodMk (hb.prodMk (contDiff_id.contDiffOn : ContDiffOn ℝ N id V))
  apply norm_iteratedFDerivWithin_comp_le (g := g) hg hC (by exact_mod_cast hk)
    (hJ.prod (hJ.prod hU)).uniqueDiffOn hV.uniqueDiffOn hmap hw hB
  intro j hj hjk
  refine (jet_norm_prod hV hw (hjk.trans hk) ha (hb.prodMk contDiff_id.contDiffOn) (hA j hj hjk) ?_).trans
    (le_self_pow₀ hD (by omega))
  exact jet_norm_prod hV hw (hjk.trans hk) hb contDiff_id.contDiffOn (hB' j hj hjk)
    ((norm_jet_id hV hw hj).trans hD)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The signed secant of the centered, outward first integral, before evaluation on an orbit. -/
noncomputable def centeredPhaseSecant (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (phase : E → ℝ) (z : ℝ × ℝ × E) : ℝ :=
  outwardSign i * ∫ q in (0 : ℝ)..1,
    a i (e (phase z.2.2) + z.1 + q * (z.2.1 - z.1)) (phase z.2.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem centeredPhaseSecant_diag (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (phase : E → ℝ) (y : ℝ) (w : E) :
    centeredPhaseSecant i a e phase (y,y,w) = outwardSign i * a i (e (phase w) + y) (phase w) := by
  simp [centeredPhaseSecant]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- FTC subtraction is over the legal connecting segment, with either orientation. -/
theorem centeredPhaseSecant_sub (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (phase : E → ℝ) (y v x : ℝ) (w : E)
    (hy : IntervalIntegrable (fun u => a i u (phase w)) volume (e (phase w)) (e (phase w) + y))
    (hv : IntervalIntegrable (fun u => a i u (phase w)) volume (e (phase w) + y) (e (phase w) + v)) :
    orbitRhs i a e phase (e (phase w) + v,x,w) - orbitRhs i a e phase (e (phase w) + y,x,w) =
      (v-y) * centeredPhaseSecant i a e phase (y,v,w) := by
  have h := phaseInt_eq_unit_integral a i (fun t => e t+y) (e (phase w)+v) (phase w)
  unfold phaseInt at h
  rw [show e (phase w) + v - (e (phase w)+y) = v-y by ring] at h
  simp only [orbitRhs,phaseInt,centeredPhaseSecant]
  rw [← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals hy hv,add_sub_cancel_left, h]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The identity used in the triangular parameter estimate, with the highest state frozen at `y`. -/
theorem orbitRhs_eq_centered_secants (i : Side) (a : Side → ℝ → ℝ → ℝ) (e : ℝ → ℝ)
    (phase : E → ℝ) (y v x : ℝ) (w : E)
    (hy : IntervalIntegrable (fun u => a i u (phase w)) volume (e (phase w)) (e (phase w) + y))
    (hv : IntervalIntegrable (fun u => a i u (phase w)) volume (e (phase w) + y) (e (phase w) + v)) :
    orbitRhs i a e phase (e (phase w) + v,x,w) =
      y * centeredPhaseSecant i a e phase (0,y,w) + (v-y) * centeredPhaseSecant i a e phase (y,v,w) := by
  have h := centeredPhaseSecant_sub i a e phase 0 y x w (by simp) (by simpa using hy)
  simp only [add_zero,sub_zero,orbitRhs,phaseInt,intervalIntegral.integral_same,mul_zero] at h
  have h' := centeredPhaseSecant_sub i a e phase y v x w hy hv
  change outwardSign i * phaseInt a i e (e (phase w)+y) (phase w) = _ at h
  unfold orbitRhs at h' ⊢
  linarith only [h,h']

theorem centeredPhaseSecant_contDiffOn [FiniteDimensional ℝ E] {n : ℕ}
    {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ}
    {S : Set (ℝ × ℝ × E)} {D : Set (ℝ × E)} (hS : IsOpen S)
    (he : ContDiffOn ℝ n (fun z : ℝ × ℝ × E => e (phase z.2.2)) S)
    (ha : ContDiffOn ℝ n (fun z : ℝ × E => a i z.1 (phase z.2)) D)
    (hseg : ∀ z ∈ S, ∀ q ∈ Icc (0 : ℝ) 1,
      (e (phase z.2.2) + z.1 + q * (z.2.1-z.1),z.2.2) ∈ D) :
    ContDiffOn ℝ n (centeredPhaseSecant i a e phase) S := by
  have hpr : MapsTo (fun z : ℝ × (ℝ × ℝ × E) => z.2) (Icc 0 1 ×ˢ S) S := fun _ h => h.2
  have he' := he.comp contDiff_snd.contDiffOn hpr
  have hu : ContDiff ℝ n (fun z : ℝ × (ℝ × ℝ × E) => z.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ n (fun z : ℝ × (ℝ × ℝ × E) => z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ n (fun z : ℝ × (ℝ × ℝ × E) => z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact contDiffOn_const.mul (contDiffOn_integral_unit n hS (ha.comp
    (((he'.add hu.contDiffOn).add (contDiff_fst.contDiffOn.mul (hv.sub hu).contDiffOn)).prodMk hw.contDiffOn)
    (fun z (hz : z ∈ Icc 0 1 ×ˢ S) => hseg z.2 hz.2 z.1 hz.1)))

private theorem orbit_force_bound {N k : ℕ} (hk0 : 0 < k) (hk : k ≤ N)
    {K : Set E} {Cstate : Set ℝ} {g : ℝ × ℝ × E → ℝ} {Q V : E → ℝ} {w : E}
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hU : IsOpen U) (hJ : IsOpen J) (hK : K ⊆ U) (hC : Cstate ⊆ J) (hw : w ∈ K) (h0 : 0 ∈ Cstate)
    (hg : ContDiffOn ℝ N g (J ×ˢ (J ×ˢ U)))
    (hqb : MapsTo Q U J) (hQ : ContDiffOn ℝ N Q U) (hq : Q w ∈ Cstate)
    (hsec : EqOn V (fun u => Q w * g (0,Q w,u) + (Q u-Q w)*g (Q w,Q u,u)) U)
    (hGb : ∀ j ≤ N, ∀ z ∈ Cstate ×ˢ (Cstate ×ˢ K),
      ‖iteratedFDerivWithin ℝ j g (J ×ˢ (J ×ˢ U)) z‖ ≤ B)
    (hQb : ∀ j < k, ‖iteratedFDerivWithin ℝ j Q U w‖ ≤ M) :
    let L := (N.factorial : ℝ) * B * (max 1 M)^N
    ‖iteratedFDerivWithin ℝ k V U w - g (Q w,Q w,w) • iteratedFDerivWithin ℝ k Q U w‖ ≤
      (1+(2:ℝ)^k) * L * M := by
  dsimp only
  let D := max 1 M
  let L := (N.factorial : ℝ) * B * D^N
  let G := fun u => g (0,Q w,u)
  let H := fun u => g (Q w,Q u,u)
  have hw' := hK hw
  have hD : 1 ≤ D := le_max_left ..
  have hL : 0 ≤ L := by dsimp [L,D]; positivity
  have hmG : MapsTo (fun u => (0,Q w,u)) U (J ×ˢ (J ×ˢ U)) := fun _ hu => ⟨hC h0,hC hq,hu⟩
  have hmH : MapsTo (fun u => (Q w,Q u,u)) U (J ×ˢ (J ×ˢ U)) := fun _ hu => ⟨hC hq,hqb hu,hu⟩
  have hGc : ContDiffOn ℝ N G U := hg.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn hmG
  have hHc : ContDiffOn ℝ N H U := hg.comp (contDiffOn_const.prodMk (hQ.prodMk contDiff_id.contDiffOn)) hmH
  have hLm (j : ℕ) (hj : j ≤ N) : (j.factorial : ℝ)*B*D^j ≤ L := by dsimp [L]; gcongr
  have hb₀ {v : ℝ} (j : ℕ) (hj : 0 < j) :
      ‖iteratedFDerivWithin ℝ j (fun _ : E => v) U w‖ ≤ D := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp [iteratedFDerivWithin_succ_const,show 0 ≤ D from zero_le_one.trans hD]
  have hG : ‖iteratedFDerivWithin ℝ k G U w‖ ≤ L :=
    (secant_graph_bound hk hU hw' hJ hU hg contDiffOn_const contDiffOn_const hmG hD
      (fun j hj => hGb j (hj.trans hk) _ ⟨h0,hq,hw⟩) (fun j hj _ => hb₀ j hj) (fun j hj _ => hb₀ j hj)).trans
      (hLm k hk)
  have hH (j : ℕ) (_hj : 0 < j) (hjk : j < k) : ‖iteratedFDerivWithin ℝ j H U w‖ ≤ L :=
    (secant_graph_bound (hjk.le.trans hk) hU hw' hJ hU hg contDiffOn_const hQ hmH hD
      (fun l hl => hGb l (hl.trans (hjk.le.trans hk)) _ ⟨hq,hq,hw⟩) (fun l hl _ => hb₀ l hl)
      (fun l _ hl => (hQb l (hl.trans_lt hjk)).trans (le_max_right ..))).trans (hLm j (hjk.le.trans hk))
  have hV : EqOn V (fun u => Q w * G u + H w * (Q u-Q w) + (H u-H w)*(Q u-Q w)) U :=
    fun u hu => (hsec hu).trans (by dsimp [G,H]; ring)
  have hC₁ : ContDiffOn ℝ N (fun u => Q w * G u) U := contDiffOn_const.mul hGc
  have hC₂ : ContDiffOn ℝ N (fun u => H w * (Q u - Q w)) U := contDiffOn_const.mul (hQ.sub contDiffOn_const)
  have hC₃ : ContDiffOn ℝ N (fun u => (H u - H w) * (Q u - Q w)) U :=
    (hHc.sub contDiffOn_const).mul (hQ.sub contDiffOn_const)
  have hd {f : E → ℝ} (hf : ContDiffOn ℝ N f U) : ContDiffWithinAt ℝ (k : ℕ) f U w :=
    (hf.contDiffWithinAt hw').of_le (by exact_mod_cast hk)
  have hforce : iteratedFDerivWithin ℝ k V U w - H w • iteratedFDerivWithin ℝ k Q U w =
      Q w • iteratedFDerivWithin ℝ k G U w +
        iteratedFDerivWithin ℝ k (fun u => (H u-H w)*(Q u-Q w)) U w := by
    rw [iteratedFDerivWithin_congr hV hw',
      fun_iteratedFDerivWithin_add_apply (hd (hC₁.add hC₂)) (hd hC₃) hU.uniqueDiffOn hw',
      fun_iteratedFDerivWithin_add_apply (hd hC₁) (hd hC₂) hU.uniqueDiffOn hw']
    change iteratedFDerivWithin ℝ k (Q w • G) U w +
      iteratedFDerivWithin ℝ k (H w • fun u => Q u-Q w) U w + _ - _ = _
    rw [iteratedFDerivWithin_const_smul_apply (hd hGc) hU.uniqueDiffOn hw',
      iteratedFDerivWithin_const_smul_apply (hd (hQ.sub contDiffOn_const)) hU.uniqueDiffOn hw',
      jet_succ_sub_const hU hw' hk hk0 hQ]
    abel
  change ‖iteratedFDerivWithin ℝ k V U w - H w • iteratedFDerivWithin ℝ k Q U w‖ ≤ _
  rw [hforce]
  have hQ0 : ‖Q w‖ ≤ M := by simpa only [norm_iteratedFDerivWithin_zero] using hQb 0 hk0
  have h₁ : ‖Q w • iteratedFDerivWithin ℝ k G U w‖ ≤ M*L := by
    rw [norm_smul]
    exact mul_le_mul hQ0 hG (norm_nonneg _) hM
  have h₂ := jet_norm_centered_mul hU hw' hk hHc hQ hL hM hH (fun j _ hj => hQb j hj)
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem compact_jet_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : Set E} {N : ℕ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ N f U) : ∃ B ≥ 0, ∀ j ≤ N, ∀ w ∈ K,
      ‖iteratedFDerivWithin ℝ j f U w‖ ≤ B := by
  have one (j : ℕ) (hj : j ≤ N) : ∃ B ≥ 0, ∀ w ∈ K, ‖iteratedFDerivWithin ℝ j f U w‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hK.image_of_continuousOn
      (((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).mono hKU).norm)).bddAbove
    exact ⟨max B 0,le_max_right ..,fun w hw => (hB (mem_image_of_mem _ hw)).trans (le_max_left ..)⟩
  suffices hh : ∀ k ≤ N, ∃ B ≥ 0, ∀ j ≤ k, ∀ w ∈ K, ‖iteratedFDerivWithin ℝ j f U w‖ ≤ B from hh N le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨B,hB,h⟩ := one 0 (Nat.zero_le _)
    exact ⟨B,hB,fun j hj => by interval_cases j; exact h⟩
  | succ k ih =>
    intro hk
    obtain ⟨B,hB,hb⟩ := ih (by omega)
    obtain ⟨D,_hD,hd⟩ := one (k+1) hk
    refine ⟨max B D,hB.trans (le_max_left ..),fun j hj w hw => ?_⟩
    by_cases hj' : j ≤ k
    · exact (hb j hj' w hw).trans (le_max_left ..)
    · have h : j = k+1 := by omega
      exact (h ▸ hd w hw).trans (le_max_right ..)

/-- Finite-order triangular variations of the same outward orbit. Bounds are on `K`,
while the derivatives are taken in the open tube `U`. The secant law handles the highest jet
exactly; the remaining source involves only decaying lower jets. -/
theorem orbit_variation_exp_tail [FiniteDimensional ℝ E] {N : ℕ}
    {K : Set E} {Cstate : Set ℝ} {g : ℝ × ℝ × E → ℝ} {Q V b : ℝ × E → ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hK : IsCompact K) (hKU : K ⊆ U)
    (hC : IsCompact Cstate) (hCJ : Cstate ⊆ J) (h0 : 0 ∈ Cstate)
    (hg : ContDiffOn ℝ N g (J ×ˢ (J ×ˢ U)))
    (hQ : ParamSmooth N (Ici 0) U Q) (hV : ParamSmooth N (Ici 0) U V)
    (hEq : ∀ x ≥ 0, ∀ w ∈ U, Q (x,w) = Q (0,w) + upperIntegral V (x,w))
    (hstate : ∀ x ≥ 0, ∀ w ∈ U, Q (x,w) ∈ J)
    (hcompact : ∀ x ≥ 0, ∀ w ∈ K, Q (x,w) ∈ Cstate)
    (hsec : ∀ x ≥ 0, ∀ u ∈ U, ∀ v ∈ U,
      V (x,u) = Q (x,v) * g (0,Q (x,v),u) + (Q (x,u)-Q (x,v)) * g (Q (x,v),Q (x,u),u))
    (hb : ∀ x ≥ 0, ∀ w ∈ U, b (x,w) = g (Q (x,w),Q (x,w),w))
    {A μ R M₀ c₀ : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) (hc₀ : 0 < c₀)
    (hcap : ∀ x ≥ 0, ∀ w ∈ K, |b (x,w)| ≤ A)
    (htail : ∀ x ≥ R, ∀ w ∈ K, b (x,w) ≤ -μ)
    (hzero : ∀ x ≥ 0, ∀ w ∈ K, |Q (x,w)| ≤ M₀ * Real.exp (-c₀*x)) :
    ∃ c > 0, ∃ M ≥ 0, ∀ j ≤ N, ∀ x ≥ 0, ∀ w ∈ K, ‖pjet j U Q (x,w)‖ ≤ M * Real.exp (-c*x) := by
  obtain ⟨B,hB,hGb⟩ := compact_jet_bound (hJ.prod (hJ.prod hU)) (hC.prod (hC.prod hK))
    (prod_mono hCJ (prod_mono hCJ hKU)) hg
  obtain ⟨D,hD,hDb⟩ := compact_jet_bound hU hK hKU (hQ.1 0 (mem_Ici.mpr le_rfl))
  have hmap : MapsTo (fun z : ℝ × E => (Q z,Q z,z.2)) (Ici 0 ×ˢ U) (J ×ˢ (J ×ˢ U)) :=
    fun z hz => ⟨hstate z.1 hz.1 z.2 hz.2,hstate z.1 hz.1 z.2 hz.2,hz.2⟩
  have hbc : ContinuousOn b (Ici 0 ×ˢ U) :=
    (hg.continuousOn.comp (hQ.continuousOn.prodMk (hQ.continuousOn.prodMk continuous_snd.continuousOn)) hmap).congr
      (fun z hz => hb z.1 hz.1 z.2 hz.2)
  suffices h : ∀ k ≤ N, ∃ c > 0, ∃ M ≥ 0, ∀ j ≤ k, ∀ x ≥ 0, ∀ w ∈ K,
      ‖pjet j U Q (x,w)‖ ≤ M * Real.exp (-c*x) from h N le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨c₀,hc₀,M₀,hM₀,fun j hj x hx w hw => ?_⟩
    interval_cases j
    simpa only [pjet,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using hzero x hx w hw
  | succ k ih =>
    intro hk
    obtain ⟨c,hc,M,hM,hOld⟩ := ih (by omega)
    let j := k+1
    let L := (N.factorial : ℝ) * B * (max 1 M)^N
    let F := fun z : ℝ × E => pjet j U V z - b z • pjet j U Q z
    let S := (1+(2:ℝ)^j)*L*M
    have hS : 0 ≤ S := by dsimp [S,L]; positivity
    have hf : ContinuousOn F (Ici 0 ×ˢ U) :=
      (hV.2 j hk).sub (hbc.smul (hQ.2 j hk))
    have hfb (x : ℝ) (hx : 0 ≤ x) (w : E) (hw : w ∈ K) : ‖F (x,w)‖ ≤ S * Real.exp (-c*x) := by
      have hm : 0 ≤ M * Real.exp (-c*x) := by positivity
      have hN := orbit_force_bound (J := J) (k := j) (by omega) hk hB hm hU hJ hKU hCJ hw h0 hg
        (fun z hz => hstate x hx z hz) (hQ.1 x hx) (hcompact x hx w hw)
        (fun z hz => hsec x hx z hz w (hKU hw)) hGb (fun l hl => hOld l (by omega) x hx w hw)
      have he : Real.exp (-c*x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hx)
      have hle : max 1 (M * Real.exp (-c*x)) ≤ max 1 M :=
        max_le_max le_rfl (mul_le_of_le_one_right hM he)
      have hl' : (N.factorial : ℝ) * B * (max 1 (M*Real.exp (-c*x)))^N ≤ L := by
        dsimp [L]; gcongr
      change ‖pjet j U V (x,w) - b (x,w) • pjet j U Q (x,w)‖ ≤ _
      rw [hb x hx w (hKU hw)]
      exact hN.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl' (by positivity)) hm).trans_eq (by dsimp [S]; ring))
    let l := min μ c / 2
    let M' := Real.exp ((A+μ)*R) * (D + S/(μ-l))
    have hmin : 0 < min μ c := lt_min hμ hc
    have hlc : l ≤ c := (half_lt_self hmin).le.trans (min_le_right ..)
    refine ⟨l,half_pos hmin,max M M',hM.trans (le_max_left ..),fun n hn x hx w hw => ?_⟩
    by_cases hnk : n ≤ k
    · exact (hOld n hnk x hx w hw).trans (mul_le_mul (le_max_left ..)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlc) hx)) (Real.exp_pos _).le
        (hM.trans (le_max_left ..)))
    · have he : n = j := by omega
      subst n
      have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt (fun y => pjet j U Q (y,w))
          (b (z,w) • pjet j U Q (z,w) + F (z,w)) (Ici 0) z := by
        have he : b (z,w) • pjet j U Q (z,w) + F (z,w) = pjet j U V (z,w) := by dsimp [F]; abel
        rw [he]
        exact orbit_spatial_jet_of_integral hU hQ hV hEq hk hz (hKU hw)
      have hsub : Icc (0 : ℝ) x ×ˢ K ⊆ Ici 0 ×ˢ U := prod_mono Icc_subset_Ici_self hKU
      have hY : ContinuousOn (fun z => pjet j U Q (z,w)) (Icc 0 x) := (hQ.2 j hk).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z (hz : z ∈ Icc (0 : ℝ) x) => ⟨hz.1,hKU hw⟩)
      rw [factorSolution_unique (d := fun w => pjet j U Q (0,w)) (hbc.mono hsub) (hf.mono hsub) hw hY rfl
        (fun z hz => (hd z hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)) x ⟨hx,le_rfl⟩]
      have hSK : Ici (0 : ℝ) ×ˢ K ⊆ Ici 0 ×ˢ U := prod_mono_right hKU
      exact (orbit_factor_decay hA hR hμ hD hS hc (hbc.mono hSK) hcap htail
        (hDb j hk) hfb hx hw).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)

/-- The variational estimate for the actual outward phase integral and its true centered drift.
Smoothness of the secant follows from `centeredPhaseSecant_contDiffOn` on a legal tube. -/
theorem normalized_orbit_variation_exp_tail [FiniteDimensional ℝ E] {N : ℕ}
    {K : Set E} {Cstate : Set ℝ} {Q : ℝ × E → ℝ}
    {i : Side} {a : Side → ℝ → ℝ → ℝ} {e : ℝ → ℝ} {phase : E → ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hK : IsCompact K) (hKU : K ⊆ U)
    (hC : IsCompact Cstate) (hCJ : Cstate ⊆ J) (h0 : 0 ∈ Cstate)
    (hg : ContDiffOn ℝ N (centeredPhaseSecant i a e phase) (J ×ˢ (J ×ˢ U)))
    (hint : ∀ w ∈ U, ∀ y ∈ J, ∀ z ∈ J,
      IntervalIntegrable (fun u => a i u (phase w)) volume (e (phase w)+y) (e (phase w)+z))
    (hQ : ∀ L > 0, ContDiffOn ℝ N Q (Icc 0 L ×ˢ U))
    (hstate : ∀ x ≥ 0, ∀ w ∈ U, Q (x,w) ∈ J)
    (hcompact : ∀ x ≥ 0, ∀ w ∈ K, Q (x,w) ∈ Cstate)
    {A μ R M₀ c₀ : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) (hc₀ : 0 < c₀)
    (hcap : ∀ x ≥ 0, ∀ w ∈ K, |outwardSign i * a i (e (phase w)+Q (x,w)) (phase w)| ≤ A)
    (htail : ∀ x ≥ R, ∀ w ∈ K, outwardSign i * a i (e (phase w)+Q (x,w)) (phase w) ≤ -μ)
    (hzero : ∀ x ≥ 0, ∀ w ∈ K, |Q (x,w)| ≤ M₀ * Real.exp (-c₀*x)) :
    let V := fun z : ℝ × E => orbitRhs i a e phase (e (phase z.2)+Q z,z)
    (∀ x ≥ 0, ∀ w ∈ U, Q (x,w) = Q (0,w) + upperIntegral V (x,w)) →
    ∃ c > 0, ∃ M ≥ 0, ∀ j ≤ N, ∀ x ≥ 0, ∀ w ∈ K, ‖pjet j U Q (x,w)‖ ≤ M * Real.exp (-c*x) := by
  dsimp only
  intro hEq
  let V := fun z : ℝ × E => orbitRhs i a e phase (e (phase z.2)+Q z,z)
  let b := fun z : ℝ × E => outwardSign i * a i (e (phase z.2)+Q z) (phase z.2)
  let g := centeredPhaseSecant i a e phase
  have hs : ∀ x ≥ 0, ∀ u ∈ U, ∀ v ∈ U,
      V (x,u) = Q (x,v) * g (0,Q (x,v),u) + (Q (x,u)-Q (x,v)) * g (Q (x,v),Q (x,u),u) := by
    intro x hx u hu v hv
    have H := orbitRhs_eq_centered_secants i a e phase (Q (x,v)) (Q (x,u)) x u
    exact H (by simpa only [add_zero] using hint u hu 0 (hCJ h0) (Q (x,v)) (hstate x hx v hv))
      (hint u hu _ (hstate x hx v hv) _ (hstate x hx u hu))
  have hV : ParamSmooth N (Ici 0) U V := by
    apply orbit_paramSmooth_of_slabs hU
    intro L hL
    have hG := hg.comp (contDiffOn_const.prodMk ((hQ L hL).prodMk contDiff_snd.contDiffOn))
      (fun z (hz : z ∈ Icc 0 L ×ˢ U) => ⟨hCJ h0,hstate z.1 hz.1.1 z.2 hz.2,hz.2⟩)
    refine ((hQ L hL).mul hG).congr (fun z hz => ?_)
    simpa only [sub_self,zero_mul,add_zero,g,Function.comp_apply,Prod.eta] using hs z.1 hz.1.1 z.2 hz.2 z.2 hz.2
  exact orbit_variation_exp_tail (b := b) hU hJ hK hKU hC hCJ h0 hg (orbit_paramSmooth_of_slabs hU hQ)
    hV hEq hstate hcompact hs
    (fun x _ w _ => by simp [b]) hA hμ hR hM₀ hc₀ hcap htail hzero

end Secants

end OrbitVariations

section LinearLayer
open SingularPerturbation.HalfLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def axisResponse (i : Side) (b H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  match i with
  | .minus => leftResponse b H d
  | .plus => outwardResponse b H d

noncomputable def axisSlope (i : Side) (b H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  match i with
  | .minus => leftSlope b H d
  | .plus => outwardSlope b H d

noncomputable def axisSecond (i : Side) (b bx H : ℝ × E → ℝ) (d : E → ℝ) : ℝ × E → ℝ :=
  match i with
  | .minus => leftSecond b bx H d
  | .plus => outwardSecond b bx H d

noncomputable def axisFlux (i : Side) (H : ℝ × E → ℝ) (w : E) : ℝ :=
  -(outwardSign i) * ∫ z in nativeAxis i, H (z,w)

structure LinearLayerBudget (i : Side) (k : ℕ) (U : Set E)
    (b bx H : ℝ × E → ℝ) (d : E → ℝ) (A R B Bx D μ κ : ℝ)
    (C : ℕ → ℝ) (q : ℕ → ℕ) : Prop where
  smooth_b : ParamSmooth k (nativeAxis i) U b
  smooth_bx : ParamSmooth k (nativeAxis i) U bx
  smooth_H : ParamSmooth k (nativeAxis i) U H
  smooth_d : ContDiffOn ℝ k d U
  db : ∀ x ∈ nativeAxis i, ∀ w ∈ U,
    HasDerivWithinAt (fun z => b (z,w)) (bx (x,w)) (nativeAxis i) x
  nonneg_A : 0 ≤ A
  nonneg_R : 0 ≤ R
  nonneg_B : 0 ≤ B
  nonneg_Bx : 0 ≤ Bx
  nonneg_D : 0 ≤ D
  pos_μ : 0 < μ
  pos_κ : 0 < κ
  nonneg_C : ∀ j ≤ k, 0 ≤ C j
  cap : ∀ x ∈ nativeAxis i, ∀ w ∈ U, |b (x,w)| ≤ A
  damping : ∀ x ∈ nativeAxis i, R ≤ |x| → ∀ w ∈ U, outwardSign i * b (x,w) ≤ -μ
  jets_b : ∀ j ≤ k, ∀ x ∈ nativeAxis i, ∀ w ∈ U, ‖pjet j U b (x,w)‖ ≤ B
  jets_bx : ∀ j ≤ k, ∀ x ∈ nativeAxis i, ∀ w ∈ U, ‖pjet j U bx (x,w)‖ ≤ Bx
  tail_H : ∀ j ≤ k, ∀ x ∈ nativeAxis i, ∀ w ∈ U,
    ‖pjet j U H (x,w)‖ ≤ C j * polyExp κ (q j) |x|
  jets_d : ∀ j ≤ k, ∀ w ∈ U, ‖iteratedFDerivWithin ℝ j d U w‖ ≤ D

structure LinearLayerOn (i : Side) (k : ℕ) (U : Set E)
    (b bx H : ℝ × E → ℝ) (d : E → ℝ) (Y V W : ℝ × E → ℝ) : Prop where
  smooth_value : ParamSmooth k (nativeAxis i) U Y
  smooth_slope : ParamSmooth k (nativeAxis i) U V
  smooth_second : ParamSmooth k (nativeAxis i) U W
  derivatives : ∀ x ∈ nativeAxis i, ∀ w ∈ U,
    HasDerivWithinAt (fun z => Y (z,w)) (V (x,w)) (nativeAxis i) x ∧
    HasDerivWithinAt (fun z => V (z,w)) (W (x,w)) (nativeAxis i) x
  jets : ∀ j ≤ k, ∀ x ∈ nativeAxis i, ∀ w ∈ U,
    HasDerivWithinAt (fun z => pjet j U Y (z,w)) (pjet j U V (x,w)) (nativeAxis i) x ∧
    HasDerivWithinAt (fun z => pjet j U V (z,w)) (pjet j U W (x,w)) (nativeAxis i) x
  decay : ∃ η > 0, ∃ M ≥ 0, ∀ j ≤ k, ∀ x ∈ nativeAxis i, ∀ w ∈ U,
    ‖pjet j U Y (x,w)‖ ≤ M * Real.exp (-η*|x|) ∧
    ‖pjet j U V (x,w)‖ ≤ M * Real.exp (-η*|x|) ∧
    ‖pjet j U W (x,w)‖ ≤ M * Real.exp (-η*|x|)
  equation : ∀ p, W p - bx p * Y p - b p * V p = H p
  boundary : ∀ w, Y (0,w) = d w ∧ V (0,w) = b (0,w) * d w + axisFlux i H w

/-- The left input is native; reflection is internal to the frozen left solver. -/
theorem solve_linear_layer [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U)
    {b bx H : ℝ × E → ℝ} {d : E → ℝ} {A R B Bx D μ κ : ℝ} {C : ℕ → ℝ} {q : ℕ → ℕ}
    (i : Side) (h : LinearLayerBudget i k U b bx H d A R B Bx D μ κ C q) :
    LinearLayerOn i k U b bx H d (axisResponse i b H d) (axisSlope i b H d) (axisSecond i b bx H d) := by
  cases i
  · obtain ⟨hY,hV,hW,hD,hJ,l,hl,M,hM,eY,eV,eW⟩ :=
      leftSecond_paramReg hU h.smooth_b h.smooth_H h.smooth_d h.smooth_bx h.db
        h.nonneg_A h.nonneg_R h.pos_μ h.nonneg_B h.nonneg_Bx h.nonneg_D h.pos_κ h.nonneg_C h.cap
        (fun x hx w hw => by
          have hx' : x ≤ 0 := hx.trans (neg_nonpos.mpr h.nonneg_R)
          have t := h.damping x hx' (by rw [abs_of_nonpos hx']; linarith) w hw
          change -1 * b (x,w) ≤ -μ at t
          linarith)
        h.jets_b h.jets_bx (fun j hj x hx w hw => by
          simpa only [abs_of_nonpos hx] using h.tail_H j hj x hx w hw) h.jets_d
    refine ⟨hY,hV,hW,hD,hJ,⟨l,hl,M,hM,?_⟩,left_equation b bx H d,fun w => ⟨leftResponse_zero b H d w,?_⟩⟩
    · intro j hj x hx w hw
      have hx' : x ≤ 0 := hx
      simpa only [abs_of_nonpos hx',axisResponse,axisSlope,axisSecond] using
        And.intro (eY j hj x hx w hw) (And.intro (eV j hj x hx w hw) (eW j hj x hx w hw))
    · simpa [axisSlope,axisFlux,outwardSign,nativeAxis] using leftSlope_zero b H d w
  · obtain ⟨hY,hV,hW,hD,hJ,l,hl,M,hM,eY,eV,eW⟩ :=
      outwardSecond_paramReg hU h.smooth_b h.smooth_H h.smooth_d h.smooth_bx h.db
        h.nonneg_A h.nonneg_R h.pos_μ h.nonneg_B h.nonneg_Bx h.nonneg_D h.pos_κ h.nonneg_C h.cap
        (fun x hx w hw => by
          have hx' : 0 ≤ x := h.nonneg_R.trans hx
          have t := h.damping x hx' (by rwa [abs_of_nonneg hx']) w hw
          simpa [outwardSign] using t)
        h.jets_b h.jets_bx (fun j hj x hx w hw => by
          simpa only [abs_of_nonneg hx] using h.tail_H j hj x hx w hw) h.jets_d
    refine ⟨hY,hV,hW,hD,hJ,⟨l,hl,M,hM,?_⟩,outward_equation b bx H d,fun w => ⟨outwardResponse_zero b H d w,?_⟩⟩
    · intro j hj x hx w hw
      have hx' : 0 ≤ x := hx
      simpa only [abs_of_nonneg hx',axisResponse,axisSlope,axisSecond] using
        And.intro (eY j hj x hx w hw) (And.intro (eV j hj x hx w hw) (eW j hj x hx w hw))
    · simpa [axisSlope,axisFlux,outwardSign,nativeAxis,sub_eq_add_neg] using outwardSlope_zero b H d w

/-- Minimum of the rates and maximum of the amplitudes, for all six jet families. -/
theorem common_linear_layer_decay {k : ℕ} {U : Set E}
    {b bx H : Side → ℝ × E → ℝ} {d : Side → E → ℝ} {Y V W : Side → ℝ × E → ℝ}
    (h : ∀ i, LinearLayerOn i k U (b i) (bx i) (H i) (d i) (Y i) (V i) (W i)) :
    ∃ η > 0, ∃ M ≥ 0, ∀ i j, j ≤ k → ∀ x ∈ nativeAxis i, ∀ w ∈ U,
      ‖pjet j U (Y i) (x,w)‖ ≤ M * Real.exp (-η*|x|) ∧
      ‖pjet j U (V i) (x,w)‖ ≤ M * Real.exp (-η*|x|) ∧
      ‖pjet j U (W i) (x,w)‖ ≤ M * Real.exp (-η*|x|) := by
  obtain ⟨l,hl,L,hL,eL⟩ := (h .minus).decay
  obtain ⟨r,hr,R,hR,eR⟩ := (h .plus).decay
  have enlarge (a M x : ℝ) (ha : min l r ≤ a) (hM : 0 ≤ M) (hM' : M ≤ max L R) :
      M * Real.exp (-a*|x|) ≤ max L R * Real.exp (-(min l r)*|x|) :=
    mul_le_mul hM' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg x)))
      (Real.exp_pos _).le (hM.trans hM')
  refine ⟨min l r,lt_min hl hr,max L R,hL.trans (le_max_left ..),fun i j hj x hx w hw => ?_⟩
  cases i
  · obtain ⟨eY,eV,eW⟩ := eL j hj x hx w hw
    have e := enlarge l L x (min_le_left ..) hL (le_max_left ..)
    exact ⟨eY.trans e,eV.trans e,eW.trans e⟩
  · obtain ⟨eY,eV,eW⟩ := eR j hj x hx w hw
    have e := enlarge r R x (min_le_right ..) hR (le_max_right ..)
    exact ⟨eY.trans e,eV.trans e,eW.trans e⟩

end LinearLayer

section Physical

def futureClosedOn (P : GeneralRDAProblem) (τ : ℝ) : Set (ℝ × ℝ) := Icc P.a P.b ×ˢ Ici τ

def futureOpenOn (P : GeneralRDAProblem) (τ : ℝ) : Set (ℝ × ℝ) := Ioo P.a P.b ×ˢ Ioi τ

structure PeriodicOnProblem (P : GeneralRDAProblem) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < ε
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (stripOn P.a P.b)
  range : StateRangeOn P u (stripOn P.a P.b)
  periodic : ∀ x ∈ Icc P.a P.b, ∀ t, u x (t + P.T) = u x t
  spatial : SpatialC1On u (physicalOpenOn P)
  parabolic_m : ParabolicC21On u (leftOpenOn P.a P.x0)
  parabolic_p : ParabolicC21On u (rightOpenOn P.b P.x0)
  equation_m : ∀ p ∈ leftOpenOn P.a P.x0, rdaResidual P .minus ε u p.1 p.2 = 0
  equation_p : ∀ p ∈ rightOpenOn P.b P.x0, rdaResidual P .plus ε u p.1 p.2 = 0
  boundary_m : ∀ t, u P.a t = P.ga t
  boundary_p : ∀ t, u P.b t = P.gb t

structure OrderedPairOn (P : GeneralRDAProblem) (ε : ℝ) (α β : ℝ → ℝ → ℝ) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < ε
  continuous_lower : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) (stripOn P.a P.b)
  continuous_upper : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) (stripOn P.a P.b)
  range_lower : StateRangeOn P α (stripOn P.a P.b)
  range_upper : StateRangeOn P β (stripOn P.a P.b)
  periodic_lower : ∀ x ∈ Icc P.a P.b, ∀ t, α x (t + P.T) = α x t
  periodic_upper : ∀ x ∈ Icc P.a P.b, ∀ t, β x (t + P.T) = β x t
  parabolic_lower : ParabolicC21On α (leftOpenOn P.a P.x0 ∪ rightOpenOn P.b P.x0)
  parabolic_upper : ParabolicC21On β (leftOpenOn P.a P.x0 ∪ rightOpenOn P.b P.x0)
  traces_lower : InterfaceTraces α P.x0
  traces_upper : InterfaceTraces β P.x0
  ordered : ∀ p ∈ (stripOn P.a P.b), α p.1 p.2 ≤ β p.1 p.2
  operator_lower_m : ∀ p ∈ leftOpenOn P.a P.x0, 0 ≤ rdaResidual P .minus ε α p.1 p.2
  operator_lower_p : ∀ p ∈ rightOpenOn P.b P.x0, 0 ≤ rdaResidual P .plus ε α p.1 p.2
  operator_upper_m : ∀ p ∈ leftOpenOn P.a P.x0, rdaResidual P .minus ε β p.1 p.2 ≤ 0
  operator_upper_p : ∀ p ∈ rightOpenOn P.b P.x0, rdaResidual P .plus ε β p.1 p.2 ≤ 0
  boundary_m : ∀ t, α P.a t ≤ P.ga t ∧ P.ga t ≤ β P.a t
  boundary_p : ∀ t, α P.b t ≤ P.gb t ∧ P.gb t ≤ β P.b t
  jump_lower : ∀ t,
    0 ≤ derivWithin (fun x => α x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => α x t) (Iio (P.x0 t)) (P.x0 t)
  jump_upper : ∀ t,
    derivWithin (fun x => β x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => β x t) (Iio (P.x0 t)) (P.x0 t) ≤ 0

structure InitialDataOnProblem (P : GeneralRDAProblem) (τ : ℝ) (u0 : ℝ → ℝ) : Prop where
  continuous : ContinuousOn u0 (Icc P.a P.b)
  range : ∀ x ∈ Icc P.a P.b, u0 x ∈ Icc P.lo P.hi
  left : u0 P.a = P.ga τ
  right : u0 P.b = P.gb τ

structure InitialBoundaryOnProblem (P : GeneralRDAProblem) (ε τ : ℝ) (u0 : ℝ → ℝ)
    (v : ℝ → ℝ → ℝ) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < ε
  initial : InitialDataOnProblem P τ u0
  continuous : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (futureClosedOn P τ)
  range : StateRangeOn P v (futureClosedOn P τ)
  spatial : SpatialC1On v (futureOpenOn P τ)
  parabolic_m : ParabolicC21On v (leftOpenOn P.a P.x0 ∩ futureOpenOn P τ)
  parabolic_p : ParabolicC21On v (rightOpenOn P.b P.x0 ∩ futureOpenOn P τ)
  equation_m : ∀ p ∈ leftOpenOn P.a P.x0 ∩ futureOpenOn P τ,
    rdaResidual P .minus ε v p.1 p.2 = 0
  equation_p : ∀ p ∈ rightOpenOn P.b P.x0 ∩ futureOpenOn P τ,
    rdaResidual P .plus ε v p.1 p.2 = 0
  boundary_m : ∀ t, τ ≤ t → v P.a t = P.ga t
  boundary_p : ∀ t, τ ≤ t → v P.b t = P.gb t
  initial_value : ∀ x ∈ Icc P.a P.b, v x τ = u0 x

/-- Equality only on the meaningful future domain, not on arbitrary total-function extensions. -/
def SameOnFutureOn (P : GeneralRDAProblem) (τ : ℝ) (v w : ℝ → ℝ → ℝ) : Prop :=
  EqOn (Function.uncurry v) (Function.uncurry w) (futureClosedOn P τ)

def WellPosedOnProblem (P : GeneralRDAProblem) (ε τ : ℝ) (u0 : ℝ → ℝ) : Prop :=
  (∃ v, InitialBoundaryOnProblem P ε τ u0 v) ∧
    ∀ v w, InitialBoundaryOnProblem P ε τ u0 v → InitialBoundaryOnProblem P ε τ u0 w → SameOnFutureOn P τ v w

/-- A uniform pointwise tolerance, avoiding an unproved boundedness premise for a supremum. -/
def CloseAtOn (P : GeneralRDAProblem) (v u : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  ∀ x ∈ Icc P.a P.b, |v x t - u x t| < r

def ConvergesAfterOn (P : GeneralRDAProblem) (τ : ℝ) (v u : ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ S ≥ τ, ∀ t ≥ S, CloseAtOn P v u t η

def LocallyUniqueOnProblem (P : GeneralRDAProblem) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ r > 0, ∀ v, PeriodicOnProblem P ε v →
    (∀ t, CloseAtOn P v u t r) → ∀ p ∈ (stripOn P.a P.b), v p.1 p.2 = u p.1 p.2

/-- Fixed ε; δ may depend on ε, the initial phase τ and the requested tolerance η. -/
def LyapunovStableOnProblem (P : GeneralRDAProblem) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ, ∀ η > 0, ∃ δ > 0, ∀ u0, InitialDataOnProblem P τ u0 →
    (∀ x ∈ Icc P.a P.b, |u0 x - u x τ| < δ) →
    WellPosedOnProblem P ε τ u0 ∧
      ∀ v, InitialBoundaryOnProblem P ε τ u0 v → ∀ t ≥ τ, CloseAtOn P v u t η

def AttractsBetweenOnProblem (P : GeneralRDAProblem) (ε : ℝ) (u α β : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ u0, InitialDataOnProblem P τ u0 →
    (∀ x ∈ Icc P.a P.b, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    WellPosedOnProblem P ε τ u0 ∧
      ∀ v, InitialBoundaryOnProblem P ε τ u0 v → ConvergesAfterOn P τ v u

/-- Fixed witnesses: the construction must later supply THIS u, α and β.
This structure states the obligations; it does not prove them. -/
structure StableForSamePairOn (P : GeneralRDAProblem) (ε : ℝ)
    (u α β : ℝ → ℝ → ℝ) : Prop where
  periodic_solution : PeriodicOnProblem P ε u
  barriers : OrderedPairOn P ε α β
  trapped : ∀ p ∈ (stripOn P.a P.b), α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2
  locally_unique : LocallyUniqueOnProblem P ε u
  lyapunov : LyapunovStableOnProblem P ε u
  attracts : AttractsBetweenOnProblem P ε u α β

end Physical

end SingularPerturbation.ReactionDiffusion
