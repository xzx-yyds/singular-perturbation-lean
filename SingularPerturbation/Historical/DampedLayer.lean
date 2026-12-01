import SingularPerturbation.Historical.Away

namespace SingPertPilot.RDA
open Filter
open scoped Topology
noncomputable def mode (ε b μ L x t : ℝ) :=
  Real.exp ((b / ε) * (x - L)) * Real.exp ((-μ) * t)
theorem mode_dx (ε b μ L x t : ℝ) :
    deriv (fun z => mode ε b μ L z t) x = (b / ε) * mode ε b μ L x t := by
  have h := ((((hasDerivAt_id x).sub_const L).const_mul (b/ε)).exp.mul_const (Real.exp ((-μ)*t))).deriv
  simpa [mode, mul_assoc, mul_comm, mul_left_comm] using h
theorem mode_dt (ε b μ L x t : ℝ) :
    deriv (fun s => mode ε b μ L x s) t = (-μ) * mode ε b μ L x t := by
  have h := ((((hasDerivAt_id t).const_mul (-μ)).exp).const_mul (Real.exp ((b/ε)*(x-L)))).deriv
  simpa [mode, mul_assoc, mul_comm, mul_left_comm] using h
theorem mode_pde (ε b μ L x t : ℝ) (he : 0 < ε) :
    deriv (fun s => mode ε b μ L x s) t =
    ε * deriv (fun y => deriv (fun z => mode ε b μ L z t) y) x -
    b * deriv (fun z => mode ε b μ L z t) x - μ * mode ε b μ L x t := by
  simp only [mode_dx, mode_dt]
  have hy : DifferentiableAt ℝ (fun y => mode ε b μ L y t) x := by unfold mode; fun_prop
  rw [deriv_const_mul _ hy, mode_dx]
  field_simp [ne_of_gt he]
  ring
theorem right_trace (ε b μ L t : ℝ) : mode ε b μ L L t = Real.exp ((-μ)*t) := by simp [mode]
theorem away_bound (b μ L d : ℝ) (hb : 0 < b) (hμ : 0 ≤ μ) (hd : 0 < d) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x t : ℝ, x ≤ L - d → 0 ≤ t → |mode ε b μ L x t| ≤ ε ^ N := by
  filter_upwards [SingPertPilot.exp_envelope_away b d hb hd N] with ε h
  intro x t hx ht
  have hx' : 0 ≤ L-x := by linarith
  have he := h (L-x) (by rw [abs_of_nonneg hx']; linarith)
  rw [abs_of_nonneg hx'] at he
  have hh : b / ε * (x-L) = -(b * (L-x) / ε) := by ring
  unfold mode
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), hh]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) ht))).trans he
end SingPertPilot.RDA
