/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ClosedSideTaylor

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Interval

namespace SingularPerturbation.Taylor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem segment_iteratedDerivWithin {K : Set V} {F : V → ℝ} {a b : V} {n j : ℕ}
    (hu : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ n F K) (hj : j ≤ n)
    (hm : MapsTo (AffineMap.lineMap (k := ℝ) a b) (Icc (0 : ℝ) 1) K)
    {lam₀ : ℝ} (hlam : lam₀ ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin j (fun lam => F (AffineMap.lineMap a b lam)) (Icc (0 : ℝ) 1) lam₀ =
      iteratedFDerivWithin ℝ j F K (AffineMap.lineMap a b lam₀) (fun _ => b - a) := by
  let L : ℝ →ᴬ[ℝ] V := ContinuousAffineMap.lineMap a b
  have hL : (L : ℝ → V) = AffineMap.lineMap (k := ℝ) a b := rfl
  have hv : L.contLinear 1 = b - a := by
    change (AffineMap.lineMap (k := ℝ) a b).linear 1 = b - a
    simp [AffineMap.lineMap_linear]
  have h := ((hF.ftaylorSeriesWithin hu).comp_continuousAffineMap L).mono (by
    change MapsTo L (Icc (0 : ℝ) 1) K
    rwa [hL])
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj)
    (uniqueDiffOn_Icc zero_lt_one) hlam
  simp only [Function.comp_def, hL] at he
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hv]
  rfl

/-- Lagrange's Taylor bound along the actual segment; only its endpoints need lie in the convex set. -/
theorem taylor_bound_on_segment {K : Set V} {F : V → ℝ} {a b : V} {n : ℕ} {M : ℝ}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hF : ContDiffOn ℝ (n + 1) F K)
    (hM : ∀ z ∈ K, ‖iteratedFDerivWithin ℝ (n + 1) F K z‖ ≤ M) :
    |F b - ∑ j ∈ Finset.range (n + 1),
      iteratedFDerivWithin ℝ j F K a (fun _ => b - a) / (j.factorial : ℝ)| ≤
        M * ‖b - a‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let I := Icc (0 : ℝ) 1
  let L := AffineMap.lineMap (k := ℝ) a b
  let g : ℝ → ℝ := fun lam => F (L lam)
  have hm : MapsTo L I K := fun _ hlam => hK.lineMap_mem ha hb hlam
  have hg : ContDiffOn ℝ (n + 1) g I := by
    apply hF.comp _ hm
    change ContDiffOn ℝ (n + 1) (fun lam : ℝ => lam • (b - a) + a) I
    fun_prop
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have getJet {j : ℕ} (hj : j ≤ n + 1) {lam₀ : ℝ} (hlam : lam₀ ∈ I) :
      iteratedDerivWithin j g I lam₀ = iteratedFDerivWithin ℝ j F K (L lam₀) (fun _ => b - a) :=
    segment_iteratedDerivWithin hu (by exact_mod_cast hF) hj hm hlam
  have hn : ∀ lam ∈ uIoo (0 : ℝ) 1, |iteratedDeriv (n + 1) g lam| ≤ M * ‖b - a‖ ^ (n + 1) := by
    intro lam hl
    rw [uIoo_of_lt zero_lt_one] at hl
    have hlI : lam ∈ I := Ioo_subset_Icc_self hl
    have hlN : I ∈ 𝓝 lam := mem_of_superset (isOpen_Ioo.mem_nhds hl) Ioo_subset_Icc_self
    have hga := hg.contDiffAt hlN
    rw [← iteratedDerivWithin_eq_iteratedDeriv huI hga hlI, getJet le_rfl hlI]
    calc
      _ = ‖iteratedFDerivWithin ℝ (n + 1) F K (L lam) (fun _ => b - a)‖ := rfl
      _ ≤ ‖iteratedFDerivWithin ℝ (n + 1) F K (L lam)‖ * ∏ _i : Fin (n + 1), ‖b - a‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ M * ‖b - a‖ ^ (n + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (hM _ (hm hlI)) (by positivity)
  have H := Rev128SecondOrderBarrier.taylor_lagrange_abs_bound (p := 0) (q := 1) (n := n)
    (by simpa only [uIcc_of_le zero_le_one] using hg) hn
  have hT : taylorWithinEval g n (uIcc (0 : ℝ) 1) 0 1 =
      ∑ j ∈ Finset.range (n + 1),
        iteratedFDerivWithin ℝ j F K a (fun _ => b - a) / (j.factorial : ℝ) := by
    rw [uIcc_of_le zero_le_one, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n + 1 := (Finset.mem_range.mp hj).le
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [getJet hj' h0]
    simp [L, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hT] at H
  simpa [g, L] using H
end SingularPerturbation.Taylor
