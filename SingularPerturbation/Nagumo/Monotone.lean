/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Nagumo.Linear

/-! 连续反序源项与常数上下障碍的单调迭代。 -/

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral

namespace DiplomP2mono

theorem linear_bvp_antitone_on
    (c q1 q2 u1 u2 : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ∀ x, 0 ≤ c x)
    (hu1 : ∀ x, HasDerivAt u1 (deriv u1 x) x)
    (hu1' : ∀ x, HasDerivAt (deriv u1) (deriv (deriv u1) x) x)
    (hu2 : ∀ x, HasDerivAt u2 (deriv u2 x) x)
    (hu2' : ∀ x, HasDerivAt (deriv u2) (deriv (deriv u2) x) x)
    (heq1 : ∀ x ∈ Set.Ioo a b, deriv (deriv u1) x - c x * u1 x = q1 x)
    (heq2 : ∀ x ∈ Set.Ioo a b, deriv (deriv u2) x - c x * u2 x = q2 x)
    (hq : ∀ x ∈ Set.Icc a b, q1 x ≤ q2 x)
    (hbd : u1 a = u2 a ∧ u1 b = u2 b) :
    ∀ x ∈ Set.Icc a b, u2 x ≤ u1 x := by
  let v : ℝ → ℝ := fun x => u1 x - u2 x
  let v' : ℝ → ℝ := fun x => deriv u1 x - deriv u2 x
  let v'' : ℝ → ℝ := fun x => deriv (deriv u1) x - deriv (deriv u2) x
  have hv : ∀ x, HasDerivAt v (v' x) x := by
    intro x
    have h := (hu1 x).sub (hu2 x)
    convert h using 1
  have hv' : ∀ x, HasDerivAt v' (v'' x) x := by
    intro x
    have h := (hu1' x).sub (hu2' x)
    convert h using 1
  have hineq : ∀ x ∈ Set.Ioo a b, v'' x - c x * v x ≤ 0 := by
    intro x hx
    have h1 := heq1 x hx
    have h2 := heq2 x hx
    have hq' := hq x ⟨hx.1.le, hx.2.le⟩
    simp only [v, v'']
    linarith
  have hva : 0 ≤ v a := by
    simp only [v]
    linarith [hbd.1]
  have hvb : 0 ≤ v b := by
    simp only [v]
    linarith [hbd.2]
  have hvnonneg := DiplomP2t.maximum_principle_nonneg (w := v) (w' := v') (w'' := v'')
    (c := c) hab hc hv hv' hineq hva hvb
  intro x hx
  have h := hvnonneg x hx
  simp only [v] at h
  linarith

theorem bvpSol_antitone_source (q1 q2 : ℝ → ℝ) (hq1 : Continuous q1) (hq2 : Continuous q2)
    (u0 u1 : ℝ) (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, q1 x ≤ q2 x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2q.bvpSol q2 u0 u1 x ≤ DiplomP2q.bvpSol q1 u0 u1 x := by
  apply linear_bvp_antitone_on (c := fun _ => 0) q1 q2
    (DiplomP2q.bvpSol q1 u0 u1) (DiplomP2q.bvpSol q2 u0 u1) (a := 0) (b := 1)
  · norm_num
  · intro x; norm_num
  · intro x
    exact (DiplomP2q.bvpSol_deriv q1 hq1 u0 u1 x).differentiableAt.hasDerivAt
  · intro x
    have h2 := DiplomP2q.bvpSol_second q1 hq1 u0 u1 x
    have hd : deriv (deriv (DiplomP2q.bvpSol q1 u0 u1)) x = q1 x := h2.deriv
    rw [hd]
    exact h2
  · intro x
    exact (DiplomP2q.bvpSol_deriv q2 hq2 u0 u1 x).differentiableAt.hasDerivAt
  · intro x
    have h2 := DiplomP2q.bvpSol_second q2 hq2 u0 u1 x
    have hd : deriv (deriv (DiplomP2q.bvpSol q2 u0 u1)) x = q2 x := h2.deriv
    rw [hd]
    exact h2
  · intro x hx
    have h2 := DiplomP2q.bvpSol_second q1 hq1 u0 u1 x
    simp [h2.deriv]
  · intro x hx
    have h2 := DiplomP2q.bvpSol_second q2 hq2 u0 u1 x
    simp [h2.deriv]
  · exact hq
  · constructor
    · rw [DiplomP2q.bvpSol_zero, DiplomP2q.bvpSol_zero]
    · rw [DiplomP2q.bvpSol_one q1 hq1, DiplomP2q.bvpSol_one q2 hq2]

theorem Tbvp_monotone_on (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 : ℝ) (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ x ∈ Set.Icc (0:ℝ) 1, u x ≤ v x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 u x ≤ DiplomP2iter.Tbvp q u0 u1 v x := by
  intro x hx
  have hsrc : ∀ y ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.src q v y ≤ DiplomP2iter.src q u y := by
    intro y hy
    exact hanti (huv y hy)
  have hcont1 : Continuous (DiplomP2iter.src q v) := hq.comp hv
  have hcont2 : Continuous (DiplomP2iter.src q u) := hq.comp hu
  exact bvpSol_antitone_source _ _ hcont1 hcont2 u0 u1 hsrc x hx

noncomputable def monoIter (q : ℝ → ℝ) (u0 u1 : ℝ) (α : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => α
  | (k + 1) => DiplomP2iter.Tbvp q u0 u1 (monoIter q u0 u1 α k)

theorem monoIter_continuous (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ)
    (α : ℝ → ℝ) (hα : Continuous α) :
    ∀ k, Continuous (monoIter q u0 u1 α k) := by
  intro k
  induction k with
  | zero => exact hα
  | succ k ih => exact DiplomP2iter.Tbvp_continuous q hq u0 u1 _ ih

theorem monoIter_mono (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 : ℝ) (α : ℝ → ℝ) (hα : Continuous α)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x) :
    ∀ k, ∀ x ∈ Set.Icc (0:ℝ) 1,
      monoIter q u0 u1 α k x ≤ monoIter q u0 u1 α (k + 1) x := by
  intro k
  induction k with
  | zero => exact hsub
  | succ k ih =>
    intro x hx
    exact Tbvp_monotone_on q hq hanti u0 u1 _ _
      (monoIter_continuous q hq u0 u1 α hα k)
      (monoIter_continuous q hq u0 u1 α hα (k + 1)) ih x hx

theorem monoIter_le (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 : ℝ) (α : ℝ → ℝ) (hα : Continuous α) (β : ℝ → ℝ) (hβ : Continuous β)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    ∀ k, ∀ x ∈ Set.Icc (0:ℝ) 1, monoIter q u0 u1 α k x ≤ β x := by
  intro k
  induction k with
  | zero => exact hαβ
  | succ k ih =>
    intro x hx
    have h1 := Tbvp_monotone_on q hq hanti u0 u1 _ _
      (monoIter_continuous q hq u0 u1 α hα k) hβ ih x hx
    exact le_trans h1 (hsup x hx)

theorem monoIter_tendsto (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 : ℝ) (α : ℝ → ℝ) (hα : Continuous α) (β : ℝ → ℝ) (hβ : Continuous β)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun k => monoIter q u0 u1 α k x) atTop
        (𝓝 (⨆ k, monoIter q u0 u1 α k x)) := by
  intro x hx
  have hmono := monoIter_mono q hq hanti u0 u1 α hα hsub
  have hle := monoIter_le q hq hanti u0 u1 α hα β hβ hsup hαβ
  have hstep : ∀ k, monoIter q u0 u1 α k x ≤ monoIter q u0 u1 α (k + 1) x :=
    fun k => hmono k x hx
  have hseq : Monotone (fun k => monoIter q u0 u1 α k x) := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range (fun k => monoIter q u0 u1 α k x)) :=
    ⟨β x, by rintro _ ⟨k, rfl⟩; exact hle k x hx⟩
  exact tendsto_atTop_ciSup hseq hbdd

theorem monoIter_limit_fixed (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      (⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k x)
        = DiplomP2q.bvpSol (DiplomP2iter.src q
            (fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y)) u0 u1 x := by
  intro x hx
  let v : ℕ → ℝ → ℝ := fun k => monoIter q u0 u1 (fun _ : ℝ => a) k
  let L : ℝ → ℝ := fun y => ⨆ k, v k y
  have hα : Continuous (fun _ : ℝ => a) := continuous_const
  have hβ : Continuous (fun _ : ℝ => b) := continuous_const
  have hαβ : ∀ y ∈ Set.Icc (0:ℝ) 1, (fun _ : ℝ => a) y ≤ (fun _ : ℝ => b) y :=
    fun y _ => hab
  have hmono := monoIter_mono q hq hanti u0 u1 (fun _ : ℝ => a) hα hsub
  have hle := monoIter_le q hq hanti u0 u1 (fun _ : ℝ => a) hα (fun _ : ℝ => b) hβ hsup hαβ
  have hconv := monoIter_tendsto q hq hanti u0 u1 (fun _ : ℝ => a) hα (fun _ : ℝ => b) hβ
    hsub hsup hαβ
  have hmem : ∀ k y, y ∈ Set.Icc (0:ℝ) 1 → v k y ∈ Set.Icc a b := by
    intro k y hy
    refine ⟨?_, ?_⟩
    · have hm : Monotone (fun k => v k y) := monotone_nat_of_le_succ (fun j => hmono j y hy)
      exact hm (Nat.zero_le k)
    · exact hle k y hy
  have hcontv : ∀ k, Continuous (fun s => DiplomP2iter.src q (v k) s) :=
    fun k => hq.comp (monoIter_continuous q hq u0 u1 (fun _ : ℝ => a) hα k)
  have hA : Tendsto (fun k => ∫ s in (0:ℝ)..x, DiplomP2iter.src q (v k) s) atTop
      (𝓝 (∫ s in (0:ℝ)..x, DiplomP2iter.src q L s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => M) (f := fun s => DiplomP2iter.src q L s)
      (a := 0) (b := x) (μ := volume)
    · filter_upwards with k
      exact ⟨_, (hcontv k).stronglyMeasurable, EventuallyEq.refl _ _⟩
    · filter_upwards with k
      filter_upwards with y hy
      rw [Set.uIoc_of_le hx.1] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, le_trans hy.2 hx.2⟩
      rw [Real.norm_eq_abs]
      exact hMb (v k y) (hmem k y hy01)
    · exact intervalIntegrable_const
    · filter_upwards with y hy
      rw [Set.uIoc_of_le hx.1] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, le_trans hy.2 hx.2⟩
      exact hq.continuousAt.tendsto.comp (hconv y hy01)
  have hB : Tendsto (fun k => ∫ s in (0:ℝ)..x, s * DiplomP2iter.src q (v k) s) atTop
      (𝓝 (∫ s in (0:ℝ)..x, s * DiplomP2iter.src q L s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s => s * M) (f := fun s => s * DiplomP2iter.src q L s)
      (a := 0) (b := x) (μ := volume)
    · filter_upwards with k
      exact ⟨_, (continuous_id.mul (hcontv k)).stronglyMeasurable, EventuallyEq.refl _ _⟩
    · filter_upwards with k
      filter_upwards with y hy
      rw [Set.uIoc_of_le hx.1] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, le_trans hy.2 hx.2⟩
      rw [norm_mul, Real.norm_of_nonneg (le_of_lt hy.1)]
      exact mul_le_mul_of_nonneg_left
        (by rw [Real.norm_eq_abs]; exact hMb (v k y) (hmem k y hy01)) (le_of_lt hy.1)
    · exact (continuous_id.mul continuous_const).intervalIntegrable (μ := volume) 0 x
    · filter_upwards with y hy
      rw [Set.uIoc_of_le hx.1] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, le_trans hy.2 hx.2⟩
      exact Filter.Tendsto.const_mul y (hq.continuousAt.tendsto.comp (hconv y hy01))
  have hC : Tendsto (fun k => ∫ s in (0:ℝ)..1, (1 - s) * DiplomP2iter.src q (v k) s) atTop
      (𝓝 (∫ s in (0:ℝ)..1, (1 - s) * DiplomP2iter.src q L s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s => (1 - s) * M) (f := fun s => (1 - s) * DiplomP2iter.src q L s)
      (a := 0) (b := 1) (μ := volume)
    · filter_upwards with k
      exact ⟨_, ((continuous_const.sub continuous_id).mul (hcontv k)).stronglyMeasurable,
        EventuallyEq.refl _ _⟩
    · filter_upwards with k
      filter_upwards with y hy
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
      have hy1 : (0:ℝ) ≤ 1 - y := by linarith [hy.2]
      rw [norm_mul, Real.norm_of_nonneg hy1]
      exact mul_le_mul_of_nonneg_left
        (by rw [Real.norm_eq_abs]; exact hMb (v k y) (hmem k y hy01)) hy1
    · exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (μ := volume) 0 1
    · filter_upwards with y hy
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
      exact Filter.Tendsto.const_mul (1 - y) (hq.continuousAt.tendsto.comp (hconv y hy01))
  have hbv : Tendsto (fun k => DiplomP2q.bvpSol (DiplomP2iter.src q (v k)) u0 u1 x) atTop
      (𝓝 (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 x)) := by
    simp only [DiplomP2q.bvpSol]
    have hconst : Tendsto (fun _ : ℕ => u0 + (u1 - u0) * x) atTop
        (𝓝 (u0 + (u1 - u0) * x)) := tendsto_const_nhds
    exact ((hconst.add (Filter.Tendsto.const_mul x hA)).sub hB).sub
      (Filter.Tendsto.const_mul x hC)
  have hsucc : Tendsto (fun k => v (k + 1) x) atTop (𝓝 (L x)) :=
    (hconv x hx).comp (tendsto_add_atTop_nat 1)
  have hbv' : Tendsto (fun k => v (k + 1) x) atTop
      (𝓝 (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 x)) := by
    have hseq : (fun k => v (k + 1) x)
        = fun k => DiplomP2q.bvpSol (DiplomP2iter.src q (v k)) u0 u1 x := by
      funext k
      rfl
    rw [hseq]
    exact hbv
  exact tendsto_nhds_unique hsucc hbv'

theorem monoIter_limit_continuousOn (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x) :
    ContinuousOn (fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y)
      (Set.Icc (0:ℝ) 1) := by
  let v : ℕ → ℝ → ℝ := fun k => monoIter q u0 u1 (fun _ : ℝ => a) k
  let L : ℝ → ℝ := fun y => ⨆ k, v k y
  have hα : Continuous (fun _ : ℝ => a) := continuous_const
  have hβ : Continuous (fun _ : ℝ => b) := continuous_const
  have hαβ : ∀ y ∈ Set.Icc (0:ℝ) 1, (fun _ : ℝ => a) y ≤ (fun _ : ℝ => b) y :=
    fun y _ => hab
  have hle := monoIter_le q hq hanti u0 u1 (fun _ : ℝ => a) hα (fun _ : ℝ => b) hβ hsup hαβ
  have hLmeas : Measurable L :=
    Measurable.iSup fun k =>
      (monoIter_continuous q hq u0 u1 (fun _ : ℝ => a) hα k).measurable
  have hLmem : ∀ y ∈ Set.Icc (0:ℝ) 1, L y ∈ Set.Icc a b := by
    intro y hy
    have hbdd : BddAbove (Set.range fun k => v k y) :=
      ⟨b, by rintro _ ⟨k, rfl⟩; exact hle k y hy⟩
    refine ⟨?_, ?_⟩
    · exact le_ciSup hbdd 0
    · exact ciSup_le fun k => hle k y hy
  have hsrcmeas : Measurable (DiplomP2iter.src q L) := hq.measurable.comp hLmeas
  have hsrcae : AEStronglyMeasurable (DiplomP2iter.src q L)
      (volume.restrict (Set.uIcc (0:ℝ) 1)) :=
    ⟨_, hsrcmeas.stronglyMeasurable, EventuallyEq.refl _ _⟩
  have hsrcbound : ∀ᵐ y ∂volume.restrict (Set.uIcc (0:ℝ) 1),
      ‖DiplomP2iter.src q L y‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with y hy
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
    rw [Real.norm_eq_abs]
    exact hMb (L y) (hLmem y hy)
  have hInt1 : IntegrableOn (DiplomP2iter.src q L) (Set.uIcc (0:ℝ) 1) volume := by
    refine IntegrableOn.of_bound ?_ hsrcae M hsrcbound
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact measure_Icc_lt_top
  have h2meas : Measurable (fun s => s * DiplomP2iter.src q L s) :=
    measurable_id.mul hsrcmeas
  have h2ae : AEStronglyMeasurable (fun s => s * DiplomP2iter.src q L s)
      (volume.restrict (Set.uIcc (0:ℝ) 1)) :=
    ⟨_, h2meas.stronglyMeasurable, EventuallyEq.refl _ _⟩
  have h2bound : ∀ᵐ y ∂volume.restrict (Set.uIcc (0:ℝ) 1),
      ‖y * DiplomP2iter.src q L y‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with y hy
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
    have hy1 : ‖y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2
    have hy2 : ‖DiplomP2iter.src q L y‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact hMb (L y) (hLmem y hy)
    calc ‖y * DiplomP2iter.src q L y‖ = ‖y‖ * ‖DiplomP2iter.src q L y‖ := norm_mul _ _
      _ ≤ 1 * M := mul_le_mul hy1 hy2 (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hInt2 : IntegrableOn (fun s => s * DiplomP2iter.src q L s)
      (Set.uIcc (0:ℝ) 1) volume := by
    refine IntegrableOn.of_bound ?_ h2ae M h2bound
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact measure_Icc_lt_top
  have hcont1 : ContinuousOn (fun x => ∫ s in (0:ℝ)..x, DiplomP2iter.src q L s)
      (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval hInt1
  have hcont2 : ContinuousOn (fun x => ∫ s in (0:ℝ)..x, s * DiplomP2iter.src q L s)
      (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval hInt2
  have hid : ContinuousOn (fun y : ℝ => y) (Set.uIcc (0:ℝ) 1) := continuousOn_id
  have hbv : ContinuousOn (fun y => DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 y)
      (Set.uIcc (0:ℝ) 1) := by
    have hlin : ContinuousOn (fun y : ℝ => u0 + (u1 - u0) * y) (Set.uIcc (0:ℝ) 1) :=
      continuousOn_const.add (continuousOn_const.mul hid)
    have hterm : ContinuousOn (fun y : ℝ => y * (∫ s in (0:ℝ)..y, DiplomP2iter.src q L s))
        (Set.uIcc (0:ℝ) 1) := hid.mul hcont1
    have htermC : ContinuousOn
        (fun y : ℝ => y * (∫ s in (0:ℝ)..1, (1 - s) * DiplomP2iter.src q L s))
        (Set.uIcc (0:ℝ) 1) := hid.mul continuousOn_const
    have hfun : (fun y => DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 y)
        = fun y => (u0 + (u1 - u0) * y + y * (∫ s in (0:ℝ)..y, DiplomP2iter.src q L s))
            - (∫ s in (0:ℝ)..y, s * DiplomP2iter.src q L s)
            - y * (∫ s in (0:ℝ)..1, (1 - s) * DiplomP2iter.src q L s) := rfl
    rw [hfun]
    exact ((hlin.add hterm).sub hcont2).sub htermC
  have hbvIcc : ContinuousOn (fun y => DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 y)
      (Set.Icc (0:ℝ) 1) := by
    rw [← Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hbv
  refine hbvIcc.congr ?_
  intro y hy
  exact monoIter_limit_fixed q hq hanti u0 u1 a b M hab hMb hsub hsup y hy

theorem monoIter_limit_zero (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x) :
    (⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k 0) = u0 := by
  have hfix := monoIter_limit_fixed q hq hanti u0 u1 a b M hab hMb hsub hsup 0
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  rw [hfix]
  exact DiplomP2q.bvpSol_zero _ _ _

theorem monoIter_limit_one (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x) :
    (⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k 1) = u1 := by
  let L : ℝ → ℝ := fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y
  have hLcont := monoIter_limit_continuousOn q hq hanti u0 u1 a b M hab hMb hsub hsup
  have hfix := monoIter_limit_fixed q hq hanti u0 u1 a b M hab hMb hsub hsup 1
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  rw [hfix]
  exact DiplomP2sec.bvpSol_one_on (DiplomP2iter.src q L)
    (hq.comp_continuousOn hLcont) u0 u1

theorem monoIter_limit_second (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x)
    (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y))
      (q (⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k x)) x := by
  let L : ℝ → ℝ := fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y
  have hLcont := monoIter_limit_continuousOn q hq hanti u0 u1 a b M hab hMb hsub hsup
  have hsrc : ContinuousOn (DiplomP2iter.src q L) (Set.Icc (0:ℝ) 1) :=
    hq.comp_continuousOn hLcont
  have heq : L =ᶠ[𝓝 x]
      (fun y => DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact monoIter_limit_fixed q hq hanti u0 u1 a b M hab hMb hsub hsup y hy
  have h2 : HasDerivAt (deriv (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1))
      (DiplomP2iter.src q L x) x :=
    DiplomP2sec.bvpSol_second_on _ hsrc u0 u1 x hx
  have hderiv : deriv L =ᶠ[𝓝 x]
      deriv (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1) := heq.deriv
  exact h2.congr_of_eventuallyEq hderiv

theorem bvpSol_const (k u0 u1 x : ℝ) :
    DiplomP2q.bvpSol (fun _ => k) u0 u1 x
      = u0 + (u1 - u0) * x + k * (x * x - x) / 2 := by
  unfold DiplomP2q.bvpSol
  have h1 : (∫ s in (0:ℝ)..x, k) = k * x := by
    rw [intervalIntegral.integral_const]
    ring
  have h2 : (∫ s in (0:ℝ)..x, s * k) = k * x ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have h3 : (∫ s in (0:ℝ)..1, (1 - s) * k) = k / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have h : (∫ s in (0:ℝ)..1, (1 - s)) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun s : ℝ => s)
        intervalIntegrable_const (continuous_id.intervalIntegrable (μ := volume) 0 1)]
      simp only [intervalIntegral.integral_const, integral_id]
      norm_num
    rw [h]
    ring
  rw [h1, h2, h3]
  ring

theorem nagumo_monotone_end_to_end (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (hab : a ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => a) x ≤ DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => a) x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 (fun _ : ℝ => b) x ≤ (fun _ : ℝ => b) x) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (q (u x)) x) := by
  refine ⟨fun y => ⨆ k, monoIter q u0 u1 (fun _ : ℝ => a) k y,
    monoIter_limit_zero q hq hanti u0 u1 a b M hab hMb hsub hsup,
    monoIter_limit_one q hq hanti u0 u1 a b M hab hMb hsub hsup,
    monoIter_limit_continuousOn q hq hanti u0 u1 a b M hab hMb hsub hsup, ?_⟩
  intro x hx
  exact monoIter_limit_second q hq hanti u0 u1 a b M hab hMb hsub hsup x hx

end DiplomP2mono
