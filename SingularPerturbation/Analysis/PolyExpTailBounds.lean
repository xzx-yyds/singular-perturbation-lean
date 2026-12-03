/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/


import SingularPerturbation.MathlibBridge

/-! # Polynomial–exponential integrability and tail bounds -/

open Real Set Filter MeasureTheory
open scoped Topology

namespace SingularPerturbation.Analysis

open Asymptotics in
/-- A natural power of `1 + t` times a decaying exponential is integrable on any right half-line. -/
theorem integrableOn_one_add_pow_mul_exp_neg_mul_Ioi {κ : ℝ} (hκ : 0 < κ) (q : ℕ) (a : ℝ) :
    IntegrableOn (fun t ↦ (1 + t) ^ q * exp (-κ * t)) (Ioi a) := by
  apply integrable_of_isBigO_exp_neg (b := κ / 2) (half_pos hκ) (by fun_prop)
  have h := (isLittleO_pow_exp_pos_mul_atTop q (half_pos hκ)).comp_tendsto
    (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)
  have hpow : (fun t : ℝ ↦ (1 + t) ^ q) =O[atTop] (fun t ↦ exp (κ / 2 * t)) :=
    (h.isBigO.congr_right (fun t ↦ by
      change exp (κ / 2 * (1 + t)) = _
      rw [mul_add, exp_add, mul_one])).of_const_mul_right
  refine (hpow.mul (isBigO_refl _ _)).congr_right ?_
  intro t
  change exp (κ / 2 * t) * exp (-κ * t) = exp (-(κ / 2) * t)
  rw [← exp_add]
  congr 1
  ring

/-- The integral of `(1 + t) ^ q * exp (-κ * t)` over `(x, ∞)` for `x ≥ 0` is bounded by
its integral over `(0, ∞)` times its value at `x`, with no loss in the exponential rate. -/
theorem integral_one_add_pow_mul_exp_neg_mul_Ioi_le {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x)
    (q : ℕ) :
    (∫ t in Ioi x, (1 + t) ^ q * exp (-κ * t)) ≤
      (1 + x) ^ q * exp (-κ * x) * ∫ t in Ioi 0, (1 + t) ^ q * exp (-κ * t) := by
  let f (t : ℝ) := (1 + t) ^ q * exp (-κ * t)
  have hmap : MeasurePreserving (fun s : ℝ ↦ s + x) (volume.restrict (Ioi 0))
      (volume.restrict (Ioi x)) := by
    simpa only [preimage_add_const_Ioi, sub_self] using
      (measurePreserving_add_right volume x).restrict_preimage (measurableSet_Ioi (a := x))
  change (∫ t in Ioi x, f t) ≤ f x * ∫ t in Ioi 0, f t
  rw [← hmap.integral_comp (MeasurableEquiv.addRight x).measurableEmbedding f,
    ← MeasureTheory.integral_const_mul]
  have hf := integrableOn_one_add_pow_mul_exp_neg_mul_Ioi hκ q
  refine setIntegral_mono_on (hmap.integrable_comp_of_integrable (hf x))
    ((hf 0).const_mul _) measurableSet_Ioi ?_
  intro s hs
  have hs₀ := (mem_Ioi.mp hs).le
  have hpow : (1 + (s + x)) ^ q ≤ ((1 + x) * (1 + s)) ^ q := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [mul_nonneg hx hs₀]
  change f (s + x) ≤ f x * f s
  dsimp only [f]
  rw [mul_add, exp_add]
  calc
    _ ≤ ((1 + x) * (1 + s)) ^ q * _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [mul_pow]; ring

end SingularPerturbation.Analysis
