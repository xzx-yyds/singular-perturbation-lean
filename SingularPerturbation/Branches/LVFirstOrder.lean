import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomLVFirst
noncomputable def Pi0 (u00 lam rho : ℝ) : ℝ :=
  -u00 * Real.exp (-(lam * rho))
noncomputable def Pi1 (k1 u00 lam rho : ℝ) : ℝ :=
  (k1 * u00 / (4 * lam)) * (rho ^ 2 + rho / lam) * Real.exp (-(lam * rho))
theorem Pi1_zero (k1 u00 lam : ℝ) : Pi1 k1 u00 lam 0 = 0 := by
  simp [Pi1]
theorem Pi1_hasDerivAt (k1 u00 lam rho : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (Pi1 k1 u00 lam)
      ((k1 * u00 / (4 * lam)) * (-(lam) * rho ^ 2 + rho + 1 / lam)
        * Real.exp (-(lam * rho))) rho := by
  have hf : HasDerivAt (fun r : ℝ => r ^ 2 + r / lam) (2 * rho + 1 / lam) rho := by
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * rho) rho := by
      simpa using hasDerivAt_pow 2 rho
    have h2 : HasDerivAt (fun r : ℝ => r / lam) (1 / lam) rho := by
      simpa using (hasDerivAt_id rho).div_const lam
    have h := h1.add h2
    convert h using 1
  have hlin : HasDerivAt (fun r : ℝ => -(lam * r)) (-(lam)) rho := by
    simpa [neg_mul] using (hasDerivAt_id rho).const_mul (-(lam))
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-(lam * r)))
      (Real.exp (-(lam * rho)) * (-(lam))) rho := hlin.exp
  have h := (hf.mul hexp).const_mul (k1 * u00 / (4 * lam))
  convert h using 1
  · ext r
    unfold Pi1
    simp [Pi.mul_apply]
    ring
  · simp
    field_simp [hlam]
    ring
theorem Pi1_hasDerivAt_deriv (k1 u00 lam rho : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (fun r => deriv (Pi1 k1 u00 lam) r)
      ((k1 * u00 / (4 * lam)) * (lam ^ 2 * rho ^ 2 - 3 * lam * rho)
        * Real.exp (-(lam * rho))) rho := by
  have hfun : (fun r : ℝ => deriv (Pi1 k1 u00 lam) r)
      = fun r => (k1 * u00 / (4 * lam))
          * (-(lam) * r ^ 2 + r + 1 / lam) * Real.exp (-(lam * r)) := by
    funext r
    exact (Pi1_hasDerivAt k1 u00 lam r hlam).deriv
  rw [hfun]
  have hf : HasDerivAt (fun r : ℝ => -(lam) * r ^ 2 + r + 1 / lam)
      (-(lam) * (2 * rho) + 1) rho := by
    have h1 : HasDerivAt (fun r : ℝ => -(lam) * r ^ 2) (-(lam) * (2 * rho)) rho := by
      have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * rho) rho := by
        simpa using hasDerivAt_pow 2 rho
      simpa using hp.const_mul (-(lam))
    have h2 : HasDerivAt (fun r : ℝ => r + 1 / lam) 1 rho := by
      simpa using (hasDerivAt_id rho).add_const (1 / lam)
    have h := h1.add h2
    convert h using 1
    ext r
    simp only [Pi.add_apply]
    ring
  have hlin : HasDerivAt (fun r : ℝ => -(lam * r)) (-(lam)) rho := by
    simpa [neg_mul] using (hasDerivAt_id rho).const_mul (-(lam))
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-(lam * r)))
      (Real.exp (-(lam * rho)) * (-(lam))) rho := hlin.exp
  have h := (hf.mul hexp).const_mul (k1 * u00 / (4 * lam))
  convert h using 1
  · ext r
    simp [Pi.mul_apply]
    ring
  · simp
    field_simp [hlam]
    ring
theorem Pi1_solves (k1 u00 lam rho : ℝ) (hlam : 0 < lam) :
    deriv (fun r => deriv (Pi1 k1 u00 lam) r) rho - lam ^ 2 * Pi1 k1 u00 lam rho
      = k1 * rho * Pi0 u00 lam rho := by
  rw [(Pi1_hasDerivAt_deriv k1 u00 lam rho (ne_of_gt hlam)).deriv]
  unfold Pi1 Pi0
  field_simp [ne_of_gt hlam]
  ring
theorem Pi1_abs_le (k1 u00 lam rho : ℝ) (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    |Pi1 k1 u00 lam rho|
      ≤ |k1 * u00 / (4 * lam)| * (rho ^ 2 + rho / lam)
          * Real.exp (-(lam * rho)) := by
  have hpoly : 0 ≤ rho ^ 2 + rho / lam := by positivity
  rw [Pi1, abs_mul, abs_mul, abs_of_nonneg hpoly, abs_of_pos (Real.exp_pos _)]
theorem Pi1_abs_le_Pi0 (k1 u00 lam rho : ℝ) (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    |Pi1 k1 u00 lam rho|
      ≤ |k1 * u00 / (4 * lam)| * (rho ^ 2 + rho / lam)
          * Real.exp (-(lam * rho)) :=
  Pi1_abs_le k1 u00 lam rho hlam hrho
end DiplomLVFirst
