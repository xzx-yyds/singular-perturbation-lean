import SingularPerturbation.Estimates.ExponentialTails

open Filter
open scoped Topology

/-- Outside a strip of radius `1/5` around a moving center, the *same* eventual
cutoff works for all times and positions. The center need not be continuous. -/
theorem translated_tail (center : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t x : ℝ, 1/5 ≤ |x - center t| →
      (1 / ε) ^ 2 * Real.exp (-(3 * |x - center t| / ε)) ≤ ε ^ 4 := by
  filter_upwards [SingPertCore.inv_pow_exp_away_le_pow 3 (1/5) (by norm_num) (by norm_num) 2 4]
    with ε hε
  exact fun t x hx => hε (x - center t) hx
