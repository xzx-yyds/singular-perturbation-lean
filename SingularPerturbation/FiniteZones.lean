/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Physical
open Set Filter Topology
open scoped Topology
namespace SingPertToolbox
theorem exp_neg_div_le_pow (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(c / ε)) ≤ ε ^ N := by
  have hlim : Tendsto (fun x : ℝ => x ^ (N : ℝ) * Real.exp ((-c) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N c hc
  have hinv : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hcomp : Tendsto (fun ε : ℝ => (1 / ε) ^ (N : ℝ) * Real.exp ((-c) * (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlim.comp hinv
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / ε) ^ (N : ℝ) * Real.exp ((-c) * (1 / ε)) ≤ 1 :=
    hcomp.eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hpos
  have hεpos : 0 < ε := hpos
  have hε' : (1 / ε) ^ N * Real.exp (-(c / ε)) ≤ 1 := by
    simpa [Real.rpow_natCast, neg_mul, one_div, mul_inv, div_eq_mul_inv] using hε
  have hrewrite : Real.exp (-(c / ε))
      = ε ^ N * ((1 / ε) ^ N * Real.exp (-(c / ε))) := by
    rw [div_eq_mul_inv]
    simp only [one_div]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hεpos), one_pow, one_mul]
  calc Real.exp (-(c / ε))
      = ε ^ N * ((1 / ε) ^ N * Real.exp (-(c / ε))) := hrewrite
    _ ≤ ε ^ N * 1 := by
        exact mul_le_mul_of_nonneg_left hε' (le_of_lt (pow_pos hεpos N))
    _ = ε ^ N := by ring
end SingPertToolbox
namespace DiplomP2l

open Filter Topology
open scoped Topology

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure VecTikhonovData (n : ℕ) where

  C : ℝ
  C_pos : 0 < C

  κ : ℝ
  κ_pos : 0 < κ

  H : ℝ
  H_pos : 0 < H

  layer : Vec n → ℝ → Vec n

  layer_bound : ∀ (z0 : Vec n) (τ : ℝ), 0 ≤ τ →
    ‖layer z0 τ‖ ≤ C * Real.exp (-κ * τ) * ‖z0‖

variable {n : ℕ}

theorem layer_bound (D : VecTikhonovData n) (z0 : Vec n) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖D.layer z0 τ‖ ≤ D.C * Real.exp (-D.κ * τ) * ‖z0‖ :=
  D.layer_bound z0 τ hτ

theorem layer_decay (D : VecTikhonovData n) (z0 : Vec n) :
    Tendsto (fun τ : ℝ => D.layer z0 τ) atTop (𝓝 0) := by
  have hκ : Tendsto (fun τ : ℝ => D.κ * τ) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos D.κ_pos).mpr tendsto_id
  have hexp : Tendsto (fun τ : ℝ => Real.exp (-D.κ * τ)) atTop (𝓝 0) := by
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hκ
    simpa [Function.comp_def, neg_mul, mul_comm] using hcomp
  have hbound_tendsto : Tendsto (fun τ : ℝ => D.C * ‖z0‖ * Real.exp (-D.κ * τ)) atTop (𝓝 0) := by
    have hmul := hexp.const_mul (D.C * ‖z0‖)
    simpa using hmul
  have hnorm : Tendsto (fun τ : ℝ => ‖D.layer z0 τ‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    have hev : ∀ᶠ τ in atTop, D.C * ‖z0‖ * Real.exp (-D.κ * τ) < ε' :=
      hbound_tendsto.eventually (eventually_lt_nhds hε')
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    refine ⟨max T 0, fun τ hτ => ?_⟩
    have hτT : T ≤ τ := le_trans (le_max_left T 0) hτ
    have hτ0 : 0 ≤ τ := le_trans (le_max_right T 0) hτ
    have hb := D.layer_bound z0 τ hτ0
    have h1 : D.C * Real.exp (-D.κ * τ) * ‖z0‖ = D.C * ‖z0‖ * Real.exp (-D.κ * τ) := by ring
    have hle : ‖D.layer z0 τ‖ < ε' := by
      calc ‖D.layer z0 τ‖ ≤ D.C * Real.exp (-D.κ * τ) * ‖z0‖ := hb
        _ = D.C * ‖z0‖ * Real.exp (-D.κ * τ) := h1
        _ < ε' := hT τ hτT
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

theorem layer_rescaled_pow (D : VecTikhonovData n) (z0 : Vec n) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖D.layer z0 (δ / ε)‖ ≤ D.C * ‖z0‖ * ε ^ N := by
  have hc : 0 < D.κ * δ := mul_pos D.κ_pos hδ
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(D.κ * δ / ε)) ≤ ε ^ N :=
    SingPertToolbox.exp_neg_div_le_pow (D.κ * δ) hc N
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hmem
  have hεpos : 0 < ε := hmem
  have hτ : 0 ≤ δ / ε := le_of_lt (div_pos hδ hεpos)
  have hb := D.layer_bound z0 (δ / ε) hτ
  have hexp_eq : Real.exp (-D.κ * (δ / ε)) = Real.exp (-(D.κ * δ / ε)) := by
    rw [show -D.κ * (δ / ε) = -(D.κ * δ / ε) by ring]
  calc ‖D.layer z0 (δ / ε)‖ ≤ D.C * Real.exp (-D.κ * (δ / ε)) * ‖z0‖ := hb
    _ = D.C * Real.exp (-(D.κ * δ / ε)) * ‖z0‖ := by rw [hexp_eq]
    _ ≤ D.C * (ε ^ N) * ‖z0‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hε (le_of_lt D.C_pos)
    _ = D.C * ‖z0‖ * ε ^ N := by ring

theorem vector_tikhonov_convergence (D : VecTikhonovData n) (z0 : Vec n) (C₂ : ℝ)
    (hC2 : 0 < C₂) (y ybar : ℝ → ℝ → Vec n)
    (hb : ∀ ε, 0 < ε → ∀ t ∈ Set.Ioo (0 : ℝ) D.H,
      ‖y ε t - ybar ε t‖ ≤ C₂ * (ε + ‖D.layer z0 (t / ε)‖))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Ioo δ D.H,
      ‖y ε t - ybar ε t‖ ≤ C₂ * (1 + D.C * ‖z0‖) * ε := by
  have hc : 0 < D.κ * δ := mul_pos D.κ_pos hδ
  have heve : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(D.κ * δ / ε)) ≤ ε := by
    have h1 := SingPertToolbox.exp_neg_div_le_pow (D.κ * δ) hc 1
    simpa using h1
  filter_upwards [heve, self_mem_nhdsWithin] with ε hsmall hmem
  intro t ht
  have hεpos : 0 < ε := hmem
  have ht0 : 0 < t := lt_trans hδ ht.1
  have htH : t < D.H := ht.2
  have htδ : δ ≤ t := le_of_lt ht.1
  have hexpmono : Real.exp (-D.κ * (t / ε)) ≤ Real.exp (-(D.κ * δ / ε)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : δ / ε ≤ t / ε := div_le_div_of_nonneg_right htδ (le_of_lt hεpos)
    have : -D.κ * (t / ε) = -(D.κ * (t / ε)) := by ring
    rw [this, show -(D.κ * δ / ε) = -(D.κ * (δ / ε)) by ring]
    nlinarith [D.κ_pos, hdiv]
  have hlayer : ‖D.layer z0 (t / ε)‖ ≤ D.C * ‖z0‖ * ε := by
    have hτ0 : 0 ≤ t / ε := le_of_lt (div_pos ht0 hεpos)
    have hb2 := D.layer_bound z0 (t / ε) hτ0
    calc ‖D.layer z0 (t / ε)‖ ≤ D.C * Real.exp (-D.κ * (t / ε)) * ‖z0‖ := hb2
      _ ≤ D.C * Real.exp (-(D.κ * δ / ε)) * ‖z0‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hexpmono (le_of_lt D.C_pos)
      _ ≤ D.C * ε * ‖z0‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hsmall (le_of_lt D.C_pos)
      _ = D.C * ‖z0‖ * ε := by ring
  calc ‖y ε t - ybar ε t‖ ≤ C₂ * (ε + ‖D.layer z0 (t / ε)‖) := hb ε hεpos t ⟨ht0, htH⟩
    _ ≤ C₂ * (ε + D.C * ‖z0‖ * ε) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC2)
        linarith [hlayer]
    _ = C₂ * (1 + D.C * ‖z0‖) * ε := by ring

end DiplomP2l
namespace DiplomP2i
noncomputable def pdSolution (ε lam f0 y0 : ℝ) (t : ℝ) : ℝ :=
  f0 / lam + (y0 - f0 / lam) * Real.exp (-(lam * t) / ε)

end DiplomP2i
namespace DiplomP2p
theorem exp_neg_div_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => Real.exp (-(c / ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(c / ε)) ≤ ε := by
    have h := SingPertToolbox.exp_neg_div_le_pow c hc 1
    simpa using h
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact hid.eventually (eventually_lt_nhds hη)
  filter_upwards [hev1, hev2] with ε h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
  exact lt_of_le_of_lt h1 h2
end DiplomP2p
namespace DiplomP2r
theorem weightedFlux_decomposition (a1 a2 dm dp : ℝ) :
    a1 * dm - a2 * dp
      = (a1 + a2) / 2 * (dm - dp) + (a1 - a2) / 2 * (dm + dp) := by
  ring

theorem weightedFlux_zero_iff (a dm dp : ℝ) (ha : a ≠ 0) :
    a * dm - a * dp = 0 ↔ dm = dp := by
  constructor
  · intro h
    have h' : a * (dm - dp) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha)
  · intro h
    rw [h]
    ring

end DiplomP2r
namespace DiplomP2s

open Filter Topology
open scoped Topology

noncomputable def pdComposite (m : ℕ) (ε : ℝ) (lam f u : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, DiplomP2i.pdSolution ε (lam i) (f i) (u i) t

theorem pdComposite_limit (m : ℕ) (lam f u : Fin m → ℝ) (t : ℝ)
    (hlam : ∀ i, 0 < lam i) (ht : 0 < t) :
    Tendsto (fun ε => pdComposite m ε lam f u t) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Fin m, f i / lam i)) := by
  have hzone : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Tendsto (fun ε : ℝ => DiplomP2i.pdSolution ε (lam i) (f i) (u i) t)
        (𝓝[>] (0 : ℝ)) (𝓝 (f i / lam i)) := by
    intro i _
    have hev0 := DiplomP2p.exp_neg_div_tendsto_zero (lam i * t) (mul_pos (hlam i) ht)
    have hev : Tendsto (fun ε : ℝ => Real.exp (-(lam i * t) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [neg_div] using hev0
    have hdev : Tendsto (fun ε : ℝ => (u i - f i / lam i) * Real.exp (-(lam i * t) / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 ((u i - f i / lam i) * 0)) := hev.const_mul (u i - f i / lam i)
    have hfun : (fun ε : ℝ => DiplomP2i.pdSolution ε (lam i) (f i) (u i) t)
        = fun ε : ℝ => f i / lam i + (u i - f i / lam i) * Real.exp (-(lam i * t) / ε) := by
      funext ε
      unfold DiplomP2i.pdSolution
      ring
    rw [hfun]
    simpa using (tendsto_const_nhds.add hdev)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m)) hzone
  have hfun : (fun ε => pdComposite m ε lam f u t)
      = fun ε => ∑ i : Fin m, DiplomP2i.pdSolution ε (lam i) (f i) (u i) t := rfl
  rw [hfun]
  simpa using hsum

end DiplomP2s
