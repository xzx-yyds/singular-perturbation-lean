/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Archive.Matching

set_option autoImplicit false
namespace SingularPerturbation.HalfLine
open Set Filter DiplomPhysical.Pullback.HalfLineResponse
open scoped Topology

/-- Two actual spatial jets on the native closed half-lines and the prescribed boundary value.
This does not require or imply any derivatives in the phase or additional parameters. -/
def HasHalfLineJets (K : Set ℝ) (b bx H : ℝ → ℝ) (d : ℝ) (Y V : ℝ → ℝ) : Prop :=
  Y 0 = d ∧ ∀ x ∈ K, HasDerivWithinAt Y (V x) K x ∧
    HasDerivWithinAt V (bx x * Y x + b x * V x + H x) K x

/-- No prescribed exponential rate for the competing right response: both jets merely tend to zero. -/
theorem outward_response_unique_at {b bx H : ℝ → ℝ → ℝ} {d y v : ℝ → ℝ} {A B κ t : ℝ}
    (ch : ContinuousOn (fun z => H z t) (Ici 0)) (hκ : 0 < κ)
    (src : ∀ z ≥ 0, |H z t| ≤ B * Real.exp (-κ * z)) (cap : ∀ z ≥ 0, |b z t| ≤ A)
    (db : ∀ z ≥ 0, HasDerivWithinAt (fun x => b x t) (bx z t) (Ici 0) z)
    (h : HasHalfLineJets (Ici 0) (fun x => b x t) (fun x => bx x t) (fun x => H x t) (d t) y v)
    (hy : Tendsto y atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    ∀ x ≥ 0, y x = outwardY b H d x t ∧ v x = outwardV b H d x t := by
  intro x hx
  obtain ⟨hY, hV⟩ := decaying_response_unique ch hκ src cap db (fun z hz => (h.2 z hz).1)
    (fun z hz => (h.2 z hz).2) h.1 hy hv x hx
  exact ⟨hY, by simpa only [outwardV, outwardY, hY] using hV⟩

/-- Reflect both jets, including the sign of the first derivative, to use right uniqueness. -/
theorem left_response_unique_at {a ax H : ℝ → ℝ → ℝ} {d y v : ℝ → ℝ} {A B κ t : ℝ}
    (ch : ContinuousOn (fun z => H z t) (Iic 0)) (hκ : 0 < κ)
    (src : ∀ ξ ≤ 0, |H ξ t| ≤ B * Real.exp (-κ * |ξ|)) (cap : ∀ ξ ≤ 0, |a ξ t| ≤ A)
    (da : ∀ ξ ≤ 0, HasDerivWithinAt (fun z => a z t) (ax ξ t) (Iic 0) ξ)
    (h : HasHalfLineJets (Iic 0) (fun z => a z t) (fun z => ax z t) (fun z => H z t) (d t) y v)
    (hy : Tendsto y atBot (𝓝 0)) (hv : Tendsto v atBot (𝓝 0)) :
    ∀ ξ ≤ 0, y ξ = leftY a H d ξ t ∧ v ξ = leftV a H d ξ t := by
  let b := fun x t => -a (-x) t
  let bx := fun x t => ax (-x) t
  let G := fun x t => H (-x) t
  let Y := fun x => y (-x)
  let V := fun x => -v (-x)
  have hm : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := by
    intro z hz
    exact show -z ≤ 0 from neg_nonpos.mpr (show 0 ≤ z from hz)
  have hG : ContinuousOn (fun z => G z t) (Ici 0) := ch.comp continuous_neg.continuousOn hm
  have db : ∀ z ≥ 0, HasDerivWithinAt (fun x => b x t) (bx z t) (Ici 0) z := by
    intro z hz
    simpa [b, bx, Function.comp_def, Pi.neg_def] using
      ((da (-z) (hm hz)).comp z (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
  have hJ : HasHalfLineJets (Ici 0) (fun x => b x t) (fun x => bx x t) (fun x => G x t) (d t) Y V := by
    refine ⟨by simpa only [Y, neg_zero] using h.1, ?_⟩
    intro z hz
    obtain ⟨dY, dV⟩ := h.2 (-z) (hm hz)
    refine ⟨?_, ?_⟩
    · simpa [Y, V, Function.comp_def] using dY.comp z (hasDerivAt_id z).neg.hasDerivWithinAt hm
    · simpa [b, bx, G, Y, V, Function.comp_def, Pi.neg_def] using
        (dV.comp z (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
  have hY : Tendsto Y atTop (𝓝 0) := hy.comp tendsto_neg_atTop_atBot
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [V, Function.comp_def, neg_zero] using (hv.comp tendsto_neg_atTop_atBot).neg
  have hu := outward_response_unique_at hG hκ
    (fun z hz => by simpa only [G, abs_neg, abs_of_nonneg hz] using src (-z) (hm hz))
    (fun z hz => by simpa only [b, abs_neg] using cap (-z) (hm hz)) db hJ hY hV
  intro ξ hξ
  obtain ⟨h1, h2⟩ := hu (-ξ) (neg_nonneg.mpr hξ)
  exact ⟨by simpa only [Y, neg_neg, leftY, b, G] using h1,
    by simpa only [V, neg_neg, leftV, b, G] using congrArg Neg.neg h2⟩

end SingularPerturbation.HalfLine
