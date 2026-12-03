/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.ParameterIntegral
import SingularPerturbation.Analysis.MovingInterval

/-! Integration factors on a finite slab and their signed moving-coordinate specialization. -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace SingularPerturbation.Parametric

section Slab
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable def factorIntegrand (P : ℝ × E → ℝ) (N : ℝ × E → G) (p : ℝ × E) : G :=
  Real.exp (-upperIntegral P p) • N p

noncomputable def factorSolution (P : ℝ × E → ℝ) (N : ℝ × E → G) (d : E → G) (p : ℝ × E) : G :=
  Real.exp (upperIntegral P p) • (d p.2 + upperIntegral (factorIntegrand P N) p)

/-- The integration factor preserves every finite order of joint relative regularity. -/
theorem contDiffOn_factorSolution [FiniteDimensional ℝ E] (r : ℕ) {R : ℝ} {U : Set E}
    {P : ℝ × E → ℝ} {N : ℝ × E → G} {d : E → G} (hR : 0 < R) (hU : IsOpen U)
    (hP : ContDiffOn ℝ r P (Icc 0 R ×ˢ U)) (hN : ContDiffOn ℝ r N (Icc 0 R ×ˢ U))
    (hd : ContDiffOn ℝ r d U) : ContDiffOn ℝ r (factorSolution P N d) (Icc 0 R ×ˢ U) := by
  have hJ := contDiffOn_upperIntegral r hR hU hP
  exact hJ.exp.smul ((hd.comp contDiff_snd.contDiffOn (fun _ hp => hp.2 : MapsTo Prod.snd (Icc 0 R ×ˢ U) U)).add
    (contDiffOn_upperIntegral r hR hU (hJ.neg.exp.smul hN)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace G] in
@[simp] theorem factorSolution_zero (P : ℝ × E → ℝ) (N : ℝ × E → G) (d : E → G) (t : E) :
    factorSolution P N d (0,t) = d t := by simp [factorSolution, upperIntegral]

omit [NormedSpace ℝ E] in
/-- No differentiability of the coefficients is needed for the closed-slab equation. -/
theorem hasDerivWithinAt_factorSolution {R : ℝ} {U : Set E} {P : ℝ × E → ℝ}
    {N : ℝ × E → G} {d : E → G} (hP : ContinuousOn P (Icc 0 R ×ˢ U))
    (hN : ContinuousOn N (Icc 0 R ×ˢ U)) {t : E} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R) :
    HasDerivWithinAt (fun z => factorSolution P N d (z,t))
      (P (y,t) • factorSolution P N d (y,t) + N (y,t)) (Icc 0 R) y := by
  have hJ := hasDerivWithinAt_upperIntegral hP ht hy
  have hC : ContinuousOn (upperIntegral P) (Icc 0 R ×ˢ U) := continuousOn_upperIntegral hP
  have hQ : ContinuousOn (factorIntegrand P N) (Icc 0 R ×ˢ U) :=
    (Real.continuous_exp.comp_continuousOn hC.neg).smul hN
  have hI := hasDerivWithinAt_upperIntegral hQ ht hy
  convert hJ.exp.smul (hI.const_add (d t)) using 1
  · rfl
  · simp only [factorSolution, factorIntegrand, smul_smul]
    rw [← Real.exp_add (upperIntegral P (y,t)), add_neg_cancel, Real.exp_zero,
      one_smul, mul_comm (P (y,t))]
    abel

omit [NormedSpace ℝ E] in
/-- Uniqueness by the integrating factor, requiring the ordinary derivative only in the open interval. -/
theorem factorSolution_unique {R : ℝ} {U : Set E} {P : ℝ × E → ℝ} {N : ℝ × E → G}
    {d : E → G} {v : ℝ → G} (hP : ContinuousOn P (Icc 0 R ×ˢ U)) (hN : ContinuousOn N (Icc 0 R ×ˢ U))
    {t : E} (ht : t ∈ U) (hv : ContinuousOn v (Icc 0 R)) (h0 : v 0 = d t)
    (hder : ∀ y ∈ Ioo 0 R, HasDerivAt v (P (y,t) • v y + N (y,t)) y) :
    ∀ y ∈ Icc 0 R, v y = factorSolution P N d (y,t) := by
  intro y hy
  let J := fun z => upperIntegral P (z,t)
  let w := fun z => factorSolution P N d (z,t)
  let f := fun z => Real.exp (-J z) • (v z - w z)
  have hJc : ContinuousOn J (Icc 0 R) := (continuousOn_upperIntegral hP).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hwc : ContinuousOn w (Icc 0 R) := fun z hz => (hasDerivWithinAt_factorSolution
    (d := d) hP hN ht hz).continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 R) := (Real.continuous_exp.comp_continuousOn hJc.neg).smul (hv.sub hwc)
  have hf' : ∀ z ∈ Ioo 0 R, HasDerivAt f 0 z := by
    intro z hz
    have hmem : Icc 0 R ∈ 𝓝 z := mem_of_superset (isOpen_Ioo.mem_nhds hz) Ioo_subset_Icc_self
    have hj := (hasDerivWithinAt_upperIntegral hP ht (Ioo_subset_Icc_self hz)).hasDerivAt hmem
    have hw := (hasDerivWithinAt_factorSolution (d := d) hP hN ht (Ioo_subset_Icc_self hz)).hasDerivAt hmem
    convert hj.neg.exp.smul ((hder z hz).sub hw) using 1
    simp only [← smul_sub, add_sub_add_right_eq_sub, smul_smul, mul_neg]
    simp only [Pi.sub_apply, neg_smul, add_neg_cancel]
  have hf0 : f 0 = 0 := by simp [f,w,h0]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (hfc.mono (Icc_subset_Icc_right hy.2)) (fun z hz => hf' z ⟨hz.1,hz.2.trans_le hy.2⟩)
    (intervalIntegrable_const (c := (0 : G)))
  have he : f y = f 0 := sub_eq_zero.mp (by simpa using hh.symm)
  have hz : Real.exp (-J y) • (v y - w y) = 0 := he.trans hf0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _))

end Slab

section Moving

variable {a : ℝ → ℝ} {b : ℝ} {A W h : ℝ × ℝ → ℝ} {d : ℝ → ℝ}

noncomputable def chartP (a : ℝ → ℝ) (b : ℝ) (A W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(a p.2 - b) * W (chartFwd a b p) / A (chartFwd a b p)

noncomputable def chartN (a : ℝ → ℝ) (b : ℝ) (A h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (a p.2 - b) * h (chartFwd a b p) / A (chartFwd a b p)

noncomputable def linearSideSolution (a : ℝ → ℝ) (b : ℝ) (A W h : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := factorSolution (chartP a b A W) (chartN a b A h) d (chartInv a b p)

noncomputable def linearSideSlope (a : ℝ → ℝ) (b : ℝ) (A W h : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := (h p - W p * linearSideSolution a b A W h d p) / A p

private theorem chart_coeffs (r : ℕ) (ha : ContDiff ℝ r a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContDiffOn ℝ r A (closedSide a b)) (hW : ContDiffOn ℝ r W (closedSide a b))
    (hh : ContDiffOn ℝ r h (closedSide a b)) (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) :
    ContDiffOn ℝ r (chartP a b A W) unitStrip ∧ ContDiffOn ℝ r (chartN a b A h) unitStrip := by
  have H := fun {f : ℝ × ℝ → ℝ} => (contDiffOn_closedSide_iff (u := f) ha hn).1
  have hL : ContDiffOn ℝ r (fun p : ℝ × ℝ => a p.2 - b) unitStrip :=
    ((ha.comp contDiff_snd).sub contDiff_const).contDiffOn
  have hne : ∀ p ∈ unitStrip, (A ∘ chartFwd a b) p ≠ 0 := fun p hp =>
    hAn _ ((chartFwd_mem_closedSide hn p).2 hp)
  exact ⟨(hL.neg.mul (H hW)).div (H hA) hne, (hL.mul (H hh)).div (H hA) hne⟩

theorem contDiffOn_linearSideSolution (r : ℕ) (ha : ContDiff ℝ r a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContDiffOn ℝ r A (closedSide a b)) (hW : ContDiffOn ℝ r W (closedSide a b))
    (hh : ContDiffOn ℝ r h (closedSide a b)) (hd : ContDiff ℝ r d)
    (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) :
    ContDiffOn ℝ r (linearSideSolution a b A W h d) (closedSide a b) := by
  obtain ⟨hP,hN⟩ := chart_coeffs r ha hn hA hW hh hAn
  exact (contDiffOn_factorSolution r zero_lt_one isOpen_univ hP hN hd.contDiffOn).comp
    (contDiff_chartInv ha hn).contDiffOn (fun p hp => (chartInv_mem_unitStrip hn p).2 hp)

theorem contDiffOn_linearSideSlope (r : ℕ) (ha : ContDiff ℝ r a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContDiffOn ℝ r A (closedSide a b)) (hW : ContDiffOn ℝ r W (closedSide a b))
    (hh : ContDiffOn ℝ r h (closedSide a b)) (hd : ContDiff ℝ r d)
    (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) :
    ContDiffOn ℝ r (linearSideSlope a b A W h d) (closedSide a b) :=
  (hh.sub (hW.mul (contDiffOn_linearSideSolution r ha hn hA hW hh hd hAn))).div hA hAn

theorem linearSideSolution_initial (t : ℝ) : linearSideSolution a b A W h d (b,t) = d t := by
  simp [linearSideSolution, chartInv]

theorem linearSide_equation (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ closedSide a b) :
    A p * linearSideSlope a b A W h d p + W p * linearSideSolution a b A W h d p = h p := by
  unfold linearSideSlope
  field_simp [hAn p hp]
  ring

theorem hasDerivWithinAt_linearSideSolution (ha : Continuous a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContinuousOn A (closedSide a b)) (hW : ContinuousOn W (closedSide a b))
    (hh : ContinuousOn h (closedSide a b)) (hAn : ∀ p ∈ closedSide a b, A p ≠ 0)
    {x t : ℝ} (hx : x ∈ uIcc b (a t)) :
    HasDerivWithinAt (fun z => linearSideSolution a b A W h d (z,t))
      (linearSideSlope a b A W h d (x,t)) (uIcc b (a t)) x := by
  obtain ⟨hP,hN⟩ := chart_coeffs 0 (contDiff_zero.2 ha) hn (contDiffOn_zero.2 hA)
    (contDiffOn_zero.2 hW) (contDiffOn_zero.2 hh) hAn
  let P := chartP a b A W
  let N := chartN a b A h
  let p := chartInv a b (x,t)
  have hp := (chartInv_mem_unitStrip hn (x,t)).2 hx
  have hd := hasDerivWithinAt_factorSolution (P := P) (N := N) (d := d)
    hP.continuousOn hN.continuousOn (mem_univ t) hp.1
  have hd' : HasDerivWithinAt (fun y => linearSideSolution a b A W h d (chartFwd a b (y,t)))
      (P p * factorSolution P N d p + N p) (Icc 0 1) p.1 := by
    have he : (p.1,t) = p := Prod.eta p
    have H := hd
    change HasDerivWithinAt (fun z => factorSolution P N d (z,t))
      (P (p.1,t) * factorSolution P N d (p.1,t) + N (p.1,t)) (Icc 0 1) p.1 at H
    rw [he] at H
    have hf : (fun y => linearSideSolution a b A W h d (chartFwd a b (y,t))) =
        fun z => factorSolution P N d (z,t) := by
      funext y
      simp only [linearSideSolution, chartInv_chartFwd hn, P, N]
    rw [hf]
    exact H
  convert chart_space_derivWithin hn hd' using 1
  dsimp only [P,N,chartP,chartN]
  have hf : chartFwd a b p = (x,t) := chartFwd_chartInv hn _
  rw [hf]
  change _ = (a t-b)⁻¹ * (-(a t-b)* W (x,t) / A (x,t) * linearSideSolution a b A W h d (x,t)
    + (a t-b)*h (x,t) / A (x,t))
  unfold linearSideSlope
  field_simp [hn t, hAn (x,t) hx]
  ring

theorem hasDerivAt_linearSideSolution (ha : Continuous a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContinuousOn A (closedSide a b)) (hW : ContinuousOn W (closedSide a b))
    (hh : ContinuousOn h (closedSide a b)) (hAn : ∀ p ∈ closedSide a b, A p ≠ 0)
    {x t : ℝ} (hx : x ∈ uIoo b (a t)) :
    HasDerivAt (fun z => linearSideSolution a b A W h d (z,t)) (linearSideSlope a b A W h d (x,t)) x :=
  (hasDerivWithinAt_linearSideSolution ha hn hA hW hh hAn (uIoo_subset_uIcc_self hx)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) uIoo_subset_uIcc_self)

theorem linearSideSolution_unique (ha : Continuous a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContinuousOn A (closedSide a b)) (hW : ContinuousOn W (closedSide a b))
    (hh : ContinuousOn h (closedSide a b)) (hAn : ∀ p ∈ closedSide a b, A p ≠ 0)
    {t : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (uIcc b (a t))) (h0 : v b = d t)
    (hder : ∀ x ∈ uIoo b (a t), HasDerivAt v ((h (x,t) - W (x,t) * v x) / A (x,t)) x) :
    ∀ x ∈ uIcc b (a t), v x = linearSideSolution a b A W h d (x,t) := by
  obtain ⟨hP,hN⟩ := chart_coeffs 0 (contDiff_zero.2 ha) hn (contDiffOn_zero.2 hA)
    (contDiffOn_zero.2 hW) (contDiffOn_zero.2 hh) hAn
  let X := fun y => b + (a t - b) * y
  have hX y : HasDerivAt X (a t-b) y := by simpa [X] using
    (((hasDerivAt_id y).const_mul (a t-b)).const_add b)
  have hmap : MapsTo X (Icc 0 1) (uIcc b (a t)) := fun y hy =>
    (chartFwd_mem_closedSide hn (y,t)).2 ⟨hy,trivial⟩
  have hv0 : (v ∘ X) 0 = d t := by simpa [X] using h0
  have hv' : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (v ∘ X)
      (chartP a b A W (z,t) • (v ∘ X) z + chartN a b A h (z,t)) z := by
    intro z hz
    have hz' : X z ∈ uIoo b (a t) := (chartFwd_mem_openSide hn (z,t)).2 ⟨hz,trivial⟩
    convert (hder _ hz').comp z (hX z) using 1
    have hne := hAn (X z,t) (uIoo_subset_uIcc_self hz')
    simp only [chartP, chartN, chartFwd, Function.comp_apply, smul_eq_mul, ← show X z = b + (a t-b)*z from rfl]
    field_simp [hne]
    ring
  intro x hx
  let y := (chartInv a b (x,t)).1
  have H := factorSolution_unique hP.continuousOn hN.continuousOn (mem_univ t)
    (hv.comp (fun z hz => (hX z).continuousAt.continuousWithinAt) hmap) hv0 hv'
    y ((chartInv_mem_unitStrip hn (x,t)).2 hx).1
  have he : X y = x := congrArg Prod.fst (chartFwd_chartInv hn (x,t))
  exact (congrArg v he).symm.trans H

/-- With periodic data on the closed side, the solution and its relative slope are periodic. -/
theorem linearSide_periodic {T : ℝ} (ha : Function.Periodic a T) (hn : ∀ t, a t-b ≠ 0)
    (hA : SidePeriodic a b A T) (hW : SidePeriodic a b W T) (hh : SidePeriodic a b h T)
    (hd : Function.Periodic d T) :
    SidePeriodic a b (linearSideSolution a b A W h d) T ∧
      SidePeriodic a b (linearSideSlope a b A W h d) T := by
  have hA' := (sidePeriodic_iff ha hn).1 hA
  have hW' := (sidePeriodic_iff ha hn).1 hW
  have hh' := (sidePeriodic_iff ha hn).1 hh
  let P := chartP a b A W
  let N := chartN a b A h
  have hP (z : ℝ) (hz : z ∈ Icc 0 1) (t : ℝ) : P (z,t+T) = P (z,t) := by
    simp only [P, chartP, ha t, hA' z hz t, hW' z hz t]
  have hN (z : ℝ) (hz : z ∈ Icc 0 1) (t : ℝ) : N (z,t+T) = N (z,t) := by
    simp only [N, chartN, ha t, hA' z hz t, hh' z hz t]
  have hseg (z : ℝ) (hz : z ∈ Icc 0 1) : uIcc 0 z ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2
  have hJ (z : ℝ) (hz : z ∈ Icc 0 1) (t : ℝ) : upperIntegral P (z,t+T) = upperIntegral P (z,t) :=
    intervalIntegral.integral_congr (fun x hx => hP x (hseg z hz hx) t)
  have hu : SidePeriodic a b (linearSideSolution a b A W h d) T := (sidePeriodic_iff ha hn).2 (by
    intro y hy t
    simp only [linearSideSolution, chartInv_chartFwd hn]
    change factorSolution P N d (y,t+T) = factorSolution P N d (y,t)
    have he : upperIntegral (factorIntegrand P N) (y,t+T) = upperIntegral (factorIntegrand P N) (y,t) :=
      intervalIntegral.integral_congr (fun z hz => by
        simp only [factorIntegrand, hJ z (hseg y hy hz) t, hN z (hseg y hy hz) t])
    simp only [factorSolution, hJ y hy t, hd t, he])
  exact ⟨hu, fun x t hx => by simp only [linearSideSlope, hh x t hx, hA x t hx, hW x t hx, hu x t hx]⟩

theorem linearSide_uniform_bound (r : ℕ) {T : ℝ} (hT : 0 < T)
    (ha : ContDiff ℝ r a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContDiffOn ℝ r A (closedSide a b)) (hW : ContDiffOn ℝ r W (closedSide a b))
    (hh : ContDiffOn ℝ r h (closedSide a b)) (hd : ContDiff ℝ r d)
    (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) (hpa : Function.Periodic a T)
    (hpA : SidePeriodic a b A T) (hpW : SidePeriodic a b W T) (hph : SidePeriodic a b h T)
    (hpd : Function.Periodic d T) :
    ∃ C : ℝ, ∀ p ∈ closedSide a b, |linearSideSolution a b A W h d p| ≤ C ∧
      |linearSideSlope a b A W h d p| ≤ C := by
  obtain ⟨hpu,hpx⟩ := linearSide_periodic hpa hn hpA hpW hph hpd
  obtain ⟨C,hC⟩ := sidePeriodic_uniform_bound hT ha.continuous hpa hn
    (contDiffOn_linearSideSolution r ha hn hA hW hh hd hAn).continuousOn hpu
  obtain ⟨D,hD⟩ := sidePeriodic_uniform_bound hT ha.continuous hpa hn
    (contDiffOn_linearSideSlope r ha hn hA hW hh hd hAn).continuousOn hpx
  exact ⟨max C D, fun p hp => ⟨(hC p hp).trans (le_max_left _ _), (hD p hp).trans (le_max_right _ _)⟩⟩

end Moving
end SingularPerturbation.Parametric
