import SingularPerturbation.FiniteZones

namespace SingPertPilot
open Filter
open scoped Topology
theorem exp_envelope_away (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, d ≤ |x| →
      Real.exp (-(c * |x| / ε)) ≤ ε ^ N := by
  filter_upwards [SingPertToolbox.exp_neg_div_le_pow (c*d) (mul_pos hc hd) N,
    self_mem_nhdsWithin] with ε he hp
  intro x hx
  exact le_trans (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) (le_of_lt (show 0 < ε from hp))))) he
end SingPertPilot
