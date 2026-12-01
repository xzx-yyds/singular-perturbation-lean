import SingularPerturbation.FirstOrder.R4Freeze

open Set Filter
open scoped Topology
open DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.ProtoR10
theorem exists_neg_gap {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : Continuous f)
    (hp : Function.Periodic f T) (hneg : ∀ t, f t < 0) :
    ∃ δ > 0, ∀ t, f t ≤ -δ := by
  have hne : ∀ t, f t ≠ 0 := fun t => (hneg t).ne
  have hg : Continuous (fun t => -1 / f t) := continuous_const.div hc hne
  have hgp : Function.Periodic (fun t => -1 / f t) T := fun t => by
    simp only [hp t]
  obtain ⟨B, hB, hb⟩ := bounded_phase hT hg hgp
  have hBpos : 0 < B := by
    have hg0 : 0 < |(-1 / f 0)| := abs_pos.mpr (div_ne_zero (by norm_num) (hne 0))
    exact lt_of_lt_of_le hg0 (hb 0)
  refine ⟨1 / (B + 1), by positivity, fun t => ?_⟩
  have hbt : 1 / |f t| ≤ B := by
    have h := hb t
    rwa [abs_div, abs_neg, abs_one] at h
  have hle : 1 ≤ B * |f t| :=
    (div_le_iff₀ (abs_pos.mpr (hne t))).mp hbt
  have hge : 1 / (B + 1) ≤ |f t| := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < B + 1)]
    nlinarith [hle, hBpos, abs_nonneg (f t)]
  rw [abs_of_neg (hneg t)] at hge
  linarith
end DiplomPhysical.Pullback.ProtoR10
