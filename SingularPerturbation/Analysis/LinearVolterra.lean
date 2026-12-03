/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.LinearODE

/-! Linear Volterra resolvent on a closed finite slab. -/

open Set Filter MeasureTheory SingularPerturbation.Parametric
open scoped Topology Interval

namespace SingularPerturbation.Volterra

section Linear
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable def volterraOp (K : ℝ × E → ℝ) (h : ℝ × E → G) (p : ℝ × E) : G :=
  upperIntegral (fun q => K q • h q) p

noncomputable def linearVolterraSol (K : ℝ × E → ℝ) (g : ℝ × E → G) (p : ℝ × E) : G :=
  g p + factorSolution K (fun q => K q • g q) (fun _ => 0) p

noncomputable def volterraIter (K : ℝ × E → ℝ) (i : ℕ) (g : ℝ × E → G) : ℝ × E → G :=
  (volterraOp K)^[i] g

variable {R : ℝ} {U : Set E} {K : ℝ × E → ℝ} {g : ℝ × E → G}
  {t : E} {y : ℝ}

omit [NormedSpace ℝ E] in
/-- The factor solution for the correction integrates its own linear differential equation. -/
theorem factorSolution_integral {N : ℝ × E → G} {d : E → G}
    (hK : ContinuousOn K (Icc 0 R ×ˢ U)) (hN : ContinuousOn N (Icc 0 R ×ˢ U))
    (ht : t ∈ U) (hy : y ∈ Icc 0 R) :
    factorSolution K N d (y,t) = d t +
      ∫ z in (0:ℝ)..y, K (z,t) • factorSolution K N d (z,t) + N (z,t) := by
  have hw z (hz : z ∈ Icc 0 R) := hasDerivWithinAt_factorSolution (d := d) hK hN ht hz
  have hc : ContinuousOn (fun z => factorSolution K N d (z,t)) (Icc 0 R) :=
    fun z hz => (hw z hz).continuousWithinAt
  have hslice {H} [TopologicalSpace H] {u : ℝ × E → H} (hu : ContinuousOn u (Icc 0 R ×ˢ U)) :
      ContinuousOn (fun z => u (z,t)) (Icc 0 R) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hI : Icc (0:ℝ) y ⊆ Icc 0 R := Icc_subset_Icc_right hy.2
  have hseg : uIcc (0:ℝ) y ⊆ Icc 0 R := by rwa [uIcc_of_le hy.1]
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hc.mono hI)
    (fun z hz => (hw z (hI (Ioo_subset_Icc_self hz))).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hz) (Ioo_subset_Icc_self.trans hI)))
    ((((hslice hK).smul hc).add (hslice hN)).mono hseg).intervalIntegrable
  rw [factorSolution_zero] at hj
  rw [hj]
  abel

omit [NormedSpace ℝ E] in
theorem linearVolterraSol_equation (hK : ContinuousOn K (Icc 0 R ×ˢ U))
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) (ht : t ∈ U) (hy : y ∈ Icc 0 R) :
    linearVolterraSol K g (y,t) = g (y,t) + volterraOp K (linearVolterraSol K g) (y,t) := by
  unfold linearVolterraSol
  have h := factorSolution_integral (N := fun q => K q • g q) (d := fun _ => 0) hK (hK.smul hg) ht hy
  conv_lhs => rw [h, zero_add]
  congr 1
  unfold volterraOp upperIntegral
  apply intervalIntegral.integral_congr
  intro z hz
  dsimp only
  rw [smul_add, add_comm]

omit [NormedSpace ℝ E] in
theorem linearVolterraSol_unique {v : ℝ → G} (hK : ContinuousOn K (Icc 0 R ×ˢ U))
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) (ht : t ∈ U) (hv : ContinuousOn v (Icc 0 R))
    (heq : ∀ z ∈ Icc 0 R, v z = g (z,t) + ∫ x in (0:ℝ)..z, K (x,t) • v x)
    (hy : y ∈ Icc 0 R) : v y = linearVolterraSol K g (y,t) := by
  let N := fun q => K q • g q
  let a := fun z => v z - g (z,t)
  have hgc := hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hac : ContinuousOn a (Icc 0 R) := hv.sub hgc
  have hae z (hz : z ∈ Icc 0 R) : a z = upperIntegral (fun q : ℝ × E => K q • v q.1) (z,t) := by
    dsimp [a, upperIntegral]
    rw [heq z hz]
    abel
  have ha0 : a 0 = (0 : G) := by
    rw [hae 0 ⟨le_rfl, hy.1.trans hy.2⟩]; simp [upperIntegral]
  have hi : ContinuousOn (fun q : ℝ × E => K q • v q.1) (Icc 0 R ×ˢ U) :=
    hK.smul (hv.comp continuous_fst.continuousOn (fun _ h => h.1))
  have had : ∀ z ∈ Ioo 0 R, HasDerivAt a (K (z,t) • a z + N (z,t)) z := by
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    have hd := (hasDerivWithinAt_upperIntegral hi ht hz').congr (fun x hx => hae x hx) (hae z hz')
    have he : K (z,t) • a z + N (z,t) = K (z,t) • v z := by simp [a, N, smul_sub]
    rw [he]
    exact hd.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hz) Ioo_subset_Icc_self)
  have h := factorSolution_unique (N := fun q => K q • g q) (d := fun _ => 0) hK (hK.smul hg) ht hac ha0 had y hy
  dsimp [a] at h
  unfold linearVolterraSol
  rw [← h]
  abel

theorem contDiffOn_linearVolterraSol [FiniteDimensional ℝ E] (r : ℕ) (hR : 0 < R)
    (hU : IsOpen U) (hK : ContDiffOn ℝ r K (Icc 0 R ×ˢ U))
    (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (linearVolterraSol K g) (Icc 0 R ×ˢ U) :=
  hg.add (contDiffOn_factorSolution r hR hU hK (hK.smul hg) contDiffOn_const)

omit [NormedSpace ℝ E] [CompleteSpace G] in
private theorem continuousOn_volterraIter (hK : ContinuousOn K (Icc 0 R ×ˢ U))
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) (i : ℕ) :
    ContinuousOn (volterraIter K i g) (Icc 0 R ×ˢ U) := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    rw [volterraIter, Function.iterate_succ_apply']
    exact continuousOn_upperIntegral (hK.smul ih)

omit [NormedSpace ℝ E] [CompleteSpace G] in
theorem norm_volterraIter_le {M A : ℝ} (hK : ContinuousOn K (Icc 0 R ×ˢ U))
    (hg : ContinuousOn g (Icc 0 R ×ˢ U)) (ht : t ∈ U) (hy : y ∈ Icc 0 R)
    (hM : ∀ z ∈ Icc 0 R, ‖K (z,t)‖ ≤ M) (hA : ∀ z ∈ Icc 0 R, ‖g (z,t)‖ ≤ A) (i : ℕ) :
    ‖volterraIter K i g (y,t)‖ ≤ A * (M*y)^i / (i.factorial : ℝ) := by
  have hM0 := (norm_nonneg _).trans (hM y hy)
  induction i generalizing y with
  | zero => simpa [volterraIter] using hA y hy
  | succ i ih =>
    have hseg : uIcc (0:ℝ) y ⊆ Icc 0 R := by
      rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
    have hc := (hK.smul (continuousOn_volterraIter hK hg i)).norm.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
    let C : ℝ := M * (A * M^i / (i.factorial : ℝ))
    have hc' : Continuous (fun z : ℝ => C * z ^ i) := continuous_const.mul (continuous_id.pow i)
    rw [volterraIter, Function.iterate_succ_apply', volterraOp, upperIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans (?_ : _ ≤ _)
    calc
      _ ≤ ∫ z in (0:ℝ)..y, C * z^i := intervalIntegral.integral_mono_on hy.1
          (hc.mono hseg).intervalIntegrable (hc'.intervalIntegrable _ _) (fun z hz => by
            have hz' := hseg (by rwa [uIcc_of_le hy.1])
            change ‖K (z,t) • volterraIter K i g (z,t)‖ ≤ _
            rw [norm_smul]
            calc
              _ ≤ M * (A * (M*z)^i / (i.factorial : ℝ)) :=
                mul_le_mul (hM z hz') (ih hz') (norm_nonneg _) hM0
              _ = C * z ^ i := by rw [mul_pow]; dsimp [C]; ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ M, pow_succ y]
        dsimp [C]
        rw [← div_div]
        ring

end Linear

/-- Integral Grönwall inequality on the full finite interval. -/
theorem gronwall_integral {φ : ℝ → ℝ} {R A M : ℝ} (hφ : ContinuousOn φ (Icc 0 R))
    (hM : 0 ≤ M) (h : ∀ x ∈ Icc 0 R, φ x ≤ A + M * ∫ z in (0:ℝ)..x, φ z)
    {y : ℝ} (hy : y ∈ Icc 0 R) : φ y ≤ A * Real.exp (M*y) := by
  let J := fun x => upperIntegral (fun q : ℝ × ℝ => φ q.1) (x,0)
  have hJ x (hx : x ∈ Icc 0 R) : HasDerivWithinAt J (φ x) (Icc 0 R) x :=
    hasDerivWithinAt_upperIntegral (U := univ)
      (hφ.comp continuous_fst.continuousOn (fun _ hp => hp.1)) (mem_univ (0 : ℝ)) hx
  let f := fun x => Real.exp (-(M*x)) * (A + M * J x)
  have hf x (hx : x ∈ Icc 0 R) : HasDerivWithinAt f
      (Real.exp (-(M*x)) * M * (φ x - (A + M*J x))) (Icc 0 R) x := by
    have ha : HasDerivWithinAt (fun z : ℝ => Real.exp (-(M*z)))
        (Real.exp (-(M*x)) * (-M)) (Icc 0 R) x := by
      simpa only [id_eq, Pi.neg_apply, mul_one] using
        ((hasDerivAt_id x).const_mul M).neg.exp.hasDerivWithinAt (s := Icc 0 R)
    have hb : HasDerivWithinAt (fun z => A + M * J z) (M * φ x) (Icc 0 R) x :=
      ((hJ x hx).const_mul M).const_add A
    convert ha.mul hb using 1
    ring
  have hd x (hx : x ∈ interior (Icc 0 R)) :=
    (hf x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  have hm : AntitoneOn f (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R) (fun x hx => (hf x hx).continuousWithinAt)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x hx).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h x (interior_subset hx)))
  have hh := hm ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  have he : f 0 = A := by simp [f, J, upperIntegral]
  rw [he] at hh
  have hp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (M*y)).le
  change Real.exp (M*y) * (Real.exp (-(M*y)) * (A + M * J y)) ≤ _ at hp
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm (Real.exp (M*y))] at hp
  exact (h y hy).trans hp

/-- Sharp exponential majorant: combine the two factors inside the integral before estimating. -/
theorem norm_linearVolterraSol_le {E G : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {R M A : ℝ} {U : Set E} {K : ℝ × E → ℝ} {g : ℝ × E → G} {t : E} {y : ℝ}
    (hK : ContinuousOn K (Icc 0 R ×ˢ U)) (hg : ContinuousOn g (Icc 0 R ×ˢ U))
    (ht : t ∈ U) (hy : y ∈ Icc 0 R) (hM : ∀ z ∈ Icc 0 R, ‖K (z,t)‖ ≤ M)
    (hA : ∀ z ∈ Icc 0 R, ‖g (z,t)‖ ≤ A) :
    ‖linearVolterraSol K g (y,t)‖ ≤ A * Real.exp (M*y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA y hy)
  have hks : ContinuousOn (fun z => K (z,t)) (Icc 0 R) := hK.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hgs : ContinuousOn (fun z => g (z,t)) (Icc 0 R) := hg.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  let J := fun z => upperIntegral K (z,t)
  have hJ : ContinuousOn J (Icc 0 R) := (continuousOn_upperIntegral hK).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hJle z (hz : z ∈ Icc 0 y) : J y - J z ≤ M * (y-z) := by
    have hs₁ : uIcc (0:ℝ) z ⊆ Icc 0 R := by
      rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right (hz.2.trans hy.2)
    have hs₂ : uIcc z y ⊆ Icc 0 R := by
      rw [uIcc_of_le hz.2]; exact fun x hx => ⟨hz.1.trans hx.1,hx.2.trans hy.2⟩
    have hi₁ := (hks.mono hs₁).intervalIntegrable (μ := volume)
    have hi₂ := (hks.mono hs₂).intervalIntegrable (μ := volume)
    have he : J y - J z = ∫ x in z..y, K (x,t) := by
      dsimp [J,upperIntegral]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
      ring
    have hm := intervalIntegral.integral_mono_on hz.2 hi₂ (intervalIntegrable_const (c := M))
      (fun x hx => (le_abs_self _).trans (hM x (hs₂ (by rwa [uIcc_of_le hz.2]))))
    rw [he]
    simpa [intervalIntegral.integral_const, mul_comm] using hm
  let k := fun z => Real.exp (J y - J z) • (K (z,t) • g (z,t))
  have hk : ContinuousOn k (Icc 0 R) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hJ)).smul (hks.smul hgs)
  have hs : uIcc (0:ℝ) y ⊆ Icc 0 R := by
    rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
  have hsol : linearVolterraSol K g (y,t) = g (y,t) + ∫ z in (0:ℝ)..y, k z := by
    unfold linearVolterraSol factorSolution
    rw [zero_add]
    change g (y,t) + Real.exp (J y) • (∫ z in (0:ℝ)..y, factorIntegrand K (fun q => K q • g q) (z,t)) = _
    rw [← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro z _
    simp only [factorIntegrand, k, J, smul_smul, sub_eq_add_neg, ← mul_assoc, ← Real.exp_add]
  let b := fun z => M * A * Real.exp (M*(y-z))
  have hb : Continuous b := by fun_prop
  have hbound : ‖∫ z in (0:ℝ)..y, k z‖ ≤ ∫ z in (0:ℝ)..y, b z := by
    refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans
      (intervalIntegral.integral_mono_on hy.1 (hk.norm.mono hs).intervalIntegrable (hb.intervalIntegrable _ _) ?_)
    intro z hz
    have hz' : z ∈ Icc 0 R := ⟨hz.1,hz.2.trans hy.2⟩
    dsimp [k,b]
    simp only [norm_smul, Real.norm_eq_abs (Real.exp (J y-J z)), abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (M*(y-z)) * (M*A) :=
        mul_le_mul (Real.exp_le_exp.mpr (hJle z hz))
          (mul_le_mul (hM z hz') (hA z hz') (norm_nonneg _) hM0) (by positivity) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  let B := fun z : ℝ => -(A * Real.exp (M*(y-z)))
  have hB z : HasDerivAt B (b z) z := by
    have h₁ : HasDerivAt (fun x : ℝ => M*(y-x)) (-M) z := by
      simpa using (((hasDerivAt_id z).const_sub y).const_mul M)
    convert (h₁.exp.const_mul A).neg using 1
    change M*A*Real.exp (M*(y-z)) = -(A * (Real.exp (M*(y-z)) * (-M)))
    ring
  have hbi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (fun z _ => (hB z).continuousAt.continuousWithinAt) (fun z _ => hB z) (hb.intervalIntegrable _ _)
  have hfin : A + (∫ z in (0:ℝ)..y, b z) = A * Real.exp (M*y) := by
    rw [hbi]
    simp [B]
  rw [hsol, ← hfin]
  exact (norm_add_le _ _).trans (add_le_add (hA y hy) hbound)

end SingularPerturbation.Volterra
