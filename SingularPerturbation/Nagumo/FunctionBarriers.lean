/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Nagumo.Monotone

/-! 函数上下障碍满足解算子不等式时的存在性。 -/

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral

namespace DiplomP2monoFun

open DiplomP2mono

theorem monoIter_limit_fixed_fun (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (_hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      (⨆ k, DiplomP2mono.monoIter q u0 u1 α k x)
        = DiplomP2q.bvpSol (DiplomP2iter.src q
            (fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y)) u0 u1 x := by
  intro x hx
  let v : ℕ → ℝ → ℝ := fun k => DiplomP2mono.monoIter q u0 u1 α k
  let L : ℝ → ℝ := fun y => ⨆ k, v k y
  have hmono := DiplomP2mono.monoIter_mono q hq hanti u0 u1 α hα hsub
  have hle := DiplomP2mono.monoIter_le q hq hanti u0 u1 α hα β hβ hsup hαβ
  have hconv := DiplomP2mono.monoIter_tendsto q hq hanti u0 u1 α hα β hβ hsub hsup hαβ
  have hmem : ∀ k y, y ∈ Set.Icc (0:ℝ) 1 → v k y ∈ Set.Icc a b := by
    intro k y hy
    refine ⟨?_, ?_⟩
    · have hm : Monotone (fun k => v k y) := monotone_nat_of_le_succ (fun j => hmono j y hy)
      exact le_trans (hαa y hy) (hm (Nat.zero_le k))
    · exact le_trans (hle k y hy) (hβb y hy)
  have hcontv : ∀ k, Continuous (fun s => DiplomP2iter.src q (v k) s) :=
    fun k => hq.comp (DiplomP2mono.monoIter_continuous q hq u0 u1 α hα k)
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

theorem monoIter_limit_continuousOn_fun (q : ℝ → ℝ) (hq : Continuous q)
    (hanti : Antitone q) (u0 u1 a b M : ℝ) (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    ContinuousOn (fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y)
      (Set.Icc (0:ℝ) 1) := by
  let v : ℕ → ℝ → ℝ := fun k => DiplomP2mono.monoIter q u0 u1 α k
  let L : ℝ → ℝ := fun y => ⨆ k, v k y
  have hmono := DiplomP2mono.monoIter_mono q hq hanti u0 u1 α hα hsub
  have hle := DiplomP2mono.monoIter_le q hq hanti u0 u1 α hα β hβ hsup hαβ
  have hLmeas : Measurable L :=
    Measurable.iSup fun k =>
      (DiplomP2mono.monoIter_continuous q hq u0 u1 α hα k).measurable
  have hLmem : ∀ y ∈ Set.Icc (0:ℝ) 1, L y ∈ Set.Icc a b := by
    intro y hy
    have hbdd : BddAbove (Set.range fun k => v k y) :=
      ⟨b, by rintro _ ⟨k, rfl⟩; exact le_trans (hle k y hy) (hβb y hy)⟩
    refine ⟨?_, ?_⟩
    · exact le_trans (hαa y hy) (le_ciSup hbdd 0)
    · exact ciSup_le fun k => le_trans (hle k y hy) (hβb y hy)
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
  exact monoIter_limit_fixed_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
    hsub hsup hαβ y hy

theorem monoIter_limit_zero_fun (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    (⨆ k, DiplomP2mono.monoIter q u0 u1 α k 0) = u0 := by
  have hfix := monoIter_limit_fixed_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb
    hMb hsub hsup hαβ 0 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  rw [hfix]
  exact DiplomP2q.bvpSol_zero _ _ _

theorem monoIter_limit_one_fun (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    (⨆ k, DiplomP2mono.monoIter q u0 u1 α k 1) = u1 := by
  let L : ℝ → ℝ := fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y
  have hLcont := monoIter_limit_continuousOn_fun q hq hanti u0 u1 a b M α β hα hβ
    hab hαa hβb hMb hsub hsup hαβ
  have hfix := monoIter_limit_fixed_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb
    hMb hsub hsup hαβ 1 (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  rw [hfix]
  exact DiplomP2sec.bvpSol_one_on (DiplomP2iter.src q L)
    (hq.comp_continuousOn hLcont) u0 u1

theorem monoIter_limit_second_fun (q : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M : ℝ) (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x)
    (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y))
      (q (⨆ k, DiplomP2mono.monoIter q u0 u1 α k x)) x := by
  let L : ℝ → ℝ := fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y
  have hLcont := monoIter_limit_continuousOn_fun q hq hanti u0 u1 a b M α β hα hβ
    hab hαa hβb hMb hsub hsup hαβ
  have hsrc : ContinuousOn (DiplomP2iter.src q L) (Set.Icc (0:ℝ) 1) :=
    hq.comp_continuousOn hLcont
  have heq : L =ᶠ[𝓝 x]
      (fun y => DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1 y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact monoIter_limit_fixed_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
      hsub hsup hαβ y hy
  have h2 : HasDerivAt (deriv (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1))
      (DiplomP2iter.src q L x) x :=
    DiplomP2sec.bvpSol_second_on _ hsrc u0 u1 x hx
  have hderiv : deriv L =ᶠ[𝓝 x]
      deriv (DiplomP2q.bvpSol (DiplomP2iter.src q L) u0 u1) := heq.deriv
  exact h2.congr_of_eventuallyEq hderiv

theorem nagumo_monotone_end_to_end_fun (q : ℝ → ℝ) (hq : Continuous q)
    (hanti : Antitone q) (u0 u1 a b M : ℝ) (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x)
    (hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (q (u x)) x) := by
  refine ⟨fun y => ⨆ k, DiplomP2mono.monoIter q u0 u1 α k y,
    monoIter_limit_zero_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
      hsub hsup hαβ,
    monoIter_limit_one_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
      hsub hsup hαβ,
    monoIter_limit_continuousOn_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
      hsub hsup hαβ, ?_⟩
  intro x hx
  exact monoIter_limit_second_fun q hq hanti u0 u1 a b M α β hα hβ hab hαa hβb hMb
    hsub hsup hαβ x hx

end DiplomP2monoFun
