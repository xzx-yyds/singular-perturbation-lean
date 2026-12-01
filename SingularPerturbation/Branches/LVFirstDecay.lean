import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomLVDecay
noncomputable def Pi0 (u00 lam rho : ℝ) : ℝ :=
  -u00 * Real.exp (-(lam * rho))
noncomputable def Pi1 (k1 u00 lam rho : ℝ) : ℝ :=
  (k1 * u00 / (4 * lam)) * (rho ^ 2 + rho / lam) * Real.exp (-(lam * rho))
theorem Pi0_tendsto_zero (u00 lam : ℝ) (hlam : 0 < lam) :
    Tendsto (Pi0 u00 lam) atTop (𝓝 0) := by
  have hmul : Tendsto (fun rho : ℝ => lam * rho) atTop atTop :=
    tendsto_id.const_mul_atTop hlam
  have hexp : Tendsto (fun rho : ℝ => Real.exp (-(lam * rho))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have h := hexp.const_mul (-u00)
  convert h using 1
  · ext rho
    simp [Pi0]
  · simp
theorem Pi1_tendsto_zero (k1 u00 lam : ℝ) (hlam : 0 < lam) :
    Tendsto (Pi1 k1 u00 lam) atTop (𝓝 0) := by
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) lam hlam
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) lam hlam
  have h := h2.add (h1.const_mul (1 / lam))
  have hC := h.const_mul (k1 * u00 / (4 * lam))
  convert hC using 1
  · ext rho
    simp [Pi1, Real.rpow_one]
    ring
  · simp
end DiplomLVDecay
