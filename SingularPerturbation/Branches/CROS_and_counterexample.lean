import SingularPerturbation.MathlibBridge

open Real
namespace DiplomP1c
noncomputable def crosResidual (A S ym y0 yp h eps : ℝ) : ℝ :=
  (yp - 2 * y0 + ym) / h ^ 2 - (A * (yp - ym) / (2 * h) + S) / eps
noncomputable def crosLowerCoeff (A h eps : ℝ) : ℝ :=
  1 / h ^ 2 + A / (2 * h * eps)
noncomputable def crosUpperCoeff (A h eps : ℝ) : ℝ :=
  1 / h ^ 2 - A / (2 * h * eps)
lemma cros_residual_deriv_lower (A S ym y0 yp h eps : ℝ) :
    deriv (fun m : ℝ => crosResidual A S m y0 yp h eps) ym
      = crosLowerCoeff A h eps := by
  have h1 : deriv (fun m : ℝ => (yp - 2 * y0 + m) / h ^ 2) ym = 1 / h ^ 2 := by
    have hfun : (fun m : ℝ => (yp - 2 * y0 + m) / h ^ 2)
        = fun m => (m + (yp - 2 * y0)) / h ^ 2 := by
      funext m
      ring
    rw [hfun, deriv_div_const]
    simp
  have h2 : deriv (fun m : ℝ => (A * (yp - m) / (2 * h) + S) / eps) ym
      = -A / (2 * h * eps) := by
    rw [deriv_div_const, deriv_add_const, deriv_div_const, deriv_const_mul_field,
      deriv_const_sub]
    simp
    ring
  unfold crosResidual crosLowerCoeff
  change deriv ((fun m : ℝ => (yp - 2 * y0 + m) / h ^ 2) -
      (fun m : ℝ => (A * (yp - m) / (2 * h) + S) / eps)) ym
      = 1 / h ^ 2 + A / (2 * h * eps)
  have hsub := deriv_sub
    (f := fun m : ℝ => (yp - 2 * y0 + m) / h ^ 2)
    (g := fun m : ℝ => (A * (yp - m) / (2 * h) + S) / eps)
    (x := ym) (by fun_prop) (by fun_prop)
  rw [hsub, h1, h2]
  field_simp
  ring
lemma cros_residual_deriv_upper (A S ym y0 yp h eps : ℝ) :
    deriv (fun p : ℝ => crosResidual A S ym y0 p h eps) yp
      = crosUpperCoeff A h eps := by
  have h1 : deriv (fun p : ℝ => (p - 2 * y0 + ym) / h ^ 2) yp = 1 / h ^ 2 := by
    have hfun : (fun p : ℝ => (p - 2 * y0 + ym) / h ^ 2)
        = fun p => (p + (ym - 2 * y0)) / h ^ 2 := by
      funext p
      ring
    rw [hfun, deriv_div_const]
    simp
  have h2 : deriv (fun p : ℝ => (A * (p - ym) / (2 * h) + S) / eps) yp
      = A / (2 * h * eps) := by
    rw [deriv_div_const, deriv_add_const, deriv_div_const, deriv_const_mul_field,
      deriv_sub_const]
    simp
    ring
  unfold crosResidual crosUpperCoeff
  change deriv ((fun p : ℝ => (p - 2 * y0 + ym) / h ^ 2) -
      (fun p : ℝ => (A * (p - ym) / (2 * h) + S) / eps)) yp
      = 1 / h ^ 2 - A / (2 * h * eps)
  have hsub := deriv_sub
    (f := fun p : ℝ => (p - 2 * y0 + ym) / h ^ 2)
    (g := fun p : ℝ => (A * (p - ym) / (2 * h) + S) / eps)
    (x := yp) (by fun_prop) (by fun_prop)
  rw [hsub, h1, h2]
end DiplomP1c
