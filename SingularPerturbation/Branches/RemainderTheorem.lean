import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology
namespace DiplomP2h
theorem comparison_decay_eps {v : ℝ → ℝ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (hd : Differentiable ℝ v)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv v y ≤ -lam * v y + μ)
    {x : ℝ} (hx : 0 ≤ x) :
    v x ≤ v 0 * Real.exp (-(lam * x)) + μ / lam := by
  have hW : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y))
      ((deriv v y) * Real.exp (lam * y) + (v y - μ / lam) * (Real.exp (lam * y) * lam)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => v y - μ / lam) (deriv v y) y :=
      (hd y).hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (Real.exp (lam * y) * lam) y := by
      have h := (hasDerivAt_id y).const_mul lam
      simpa [mul_comm] using h.exp
    exact h1.mul h2
  have hWnonpos : ∀ y ∈ interior (Set.Ici (0 : ℝ)),
      deriv (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) y ≤ 0 := by
    intro y hy
    rw [interior_Ici] at hy
    have hbal := hineq y hy.le
    have hder := (hW y).deriv
    rw [hder]
    have hexp : 0 < Real.exp (lam * y) := Real.exp_pos _
    have h1 : deriv v y + lam * v y - μ ≤ 0 := by linarith [hbal]
    have h2 : Real.exp (lam * y) * (deriv v y + lam * v y - μ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp.le h1
    calc deriv v y * Real.exp (lam * y) + (v y - μ / lam) * (Real.exp (lam * y) * lam)
        = Real.exp (lam * y) * (deriv v y + lam * v y - μ) := by
          field_simp
          ring
      _ ≤ 0 := h2
  have hWall : Differentiable ℝ (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) :=
    fun y => (hW y).differentiableAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hWall.continuous.continuousOn
    hWall.differentiableOn hWnonpos
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hW0 : (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) 0 = v 0 - μ / lam := by simp
  rw [hW0] at hle
  simp only at hle
  have hexp : 0 < Real.exp (lam * x) := Real.exp_pos _
  have h1 : v x - μ / lam ≤ (v 0 - μ / lam) * Real.exp (-(lam * x)) := by
    have h := (le_div_iff₀ hexp).mpr hle
    have h' : (v 0 - μ / lam) / Real.exp (lam * x) = (v 0 - μ / lam) * Real.exp (-(lam * x)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
    rwa [h'] at h
  have hexp_le : Real.exp (-(lam * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hlam, hx]
  have hμlam : 0 ≤ μ / lam := div_nonneg hμ hlam.le
  have h2 : v x ≤ v 0 * Real.exp (-(lam * x)) + (μ / lam) * (1 - Real.exp (-(lam * x))) := by
    nlinarith [h1]
  have h4 : (μ / lam) * (1 - Real.exp (-(lam * x))) ≤ μ / lam :=
    mul_le_of_le_one_right hμlam (by
      have hp := Real.exp_pos (-(lam * x))
      linarith)
  linarith [h2, h4]
theorem abs_le_sqrt_of_ineq_eps {u : ℝ → ℝ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (hd : Differentiable ℝ u)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv (fun x : ℝ => u x ^ 2) y ≤ -lam * u y ^ 2 + μ)
    {x : ℝ} (hx : 0 ≤ x) :
    |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam) := by
  have hd2 : Differentiable ℝ (fun y : ℝ => u y ^ 2) := by
    intro y
    exact ((hd y).hasDerivAt.pow 2).differentiableAt
  have h := comparison_decay_eps (v := fun y : ℝ => u y ^ 2) hlam hμ hd2 hineq hx
  have hnn : 0 ≤ u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam := by
    have h1 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ Real.exp (-(lam * x)) := (Real.exp_pos _).le
    have h3 : 0 ≤ μ / lam := div_nonneg hμ hlam.le
    nlinarith [mul_nonneg h1 h2]
  have hsq : u x ^ 2 ≤ (Real.sqrt (u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam)) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    exact h
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
theorem young_eps (u C ε κ : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hC : 0 ≤ C) :
    2 * u * (C * ε ^ 2) / ε ≤ (κ / ε) * u ^ 2 + C ^ 2 * ε ^ 3 / κ := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  have hCε : 0 ≤ C * ε ^ 2 := mul_nonneg hC (sq_nonneg ε)
  have hu_le : u * (C * ε ^ 2) ≤ |u| * (C * ε ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self u) hCε
  have hkey : 2 * C * ε ^ 2 * |u| ≤ κ * u ^ 2 + C ^ 2 * ε ^ 4 / κ := by
    have hsq : 0 ≤ (κ * |u| - C * ε ^ 2) ^ 2 := sq_nonneg _
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have h5 : (2 * C * ε ^ 2 * |u|) * κ ≤ (κ * u ^ 2 + C ^ 2 * ε ^ 4 / κ) * κ := by
      field_simp [hκ0]
      nlinarith [hsq, hu2]
    exact le_of_mul_le_mul_right h5 hκ
  have hgoal : 2 * u * (C * ε ^ 2) ≤ κ * u ^ 2 + C ^ 2 * ε ^ 4 / κ := by
    have h1 : 2 * u * (C * ε ^ 2) ≤ 2 * (|u| * (C * ε ^ 2)) := by nlinarith [hu_le]
    have h2 : 2 * (|u| * (C * ε ^ 2)) = 2 * C * ε ^ 2 * |u| := by ring
    rw [h2] at h1
    exact le_trans h1 hkey
  rw [div_le_iff₀ hε]
  convert hgoal using 1
  field_simp [hε0]
theorem remainder_bound_linear
    (u a ρ : ℝ → ℝ) (ε κ C : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hu : Differentiable ℝ u)
    (hderiv : ∀ x : ℝ, HasDerivAt u ((a x * u x + ρ x) / ε) x)
    (ha : ∀ x : ℝ, 0 ≤ x → a x ≤ -κ)
    (hρ : ∀ x : ℝ, 0 ≤ x → |ρ x| ≤ C * ε ^ 2) :
    ∀ x : ℝ, 0 ≤ x →
      |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(κ / ε) * x) + (C * ε ^ 2 / κ) ^ 2) := by
  have hlam : 0 < κ / ε := div_pos hκ hε
  have hμ : 0 ≤ C ^ 2 * ε ^ 3 / κ := by positivity
  have hineq : ∀ y : ℝ, 0 ≤ y →
      deriv (fun x : ℝ => u x ^ 2) y ≤ -(κ / ε) * u y ^ 2 + C ^ 2 * ε ^ 3 / κ := by
    intro y hy
    have hd2 : HasDerivAt (fun x : ℝ => u x ^ 2) (2 * u y * ((a y * u y + ρ y) / ε)) y := by
      have h := (hderiv y).pow 2
      convert h using 1
      ring
    rw [hd2.deriv]
    have hlin : 2 * u y * (a y * u y) / ε ≤ -(2 * (κ / ε)) * u y ^ 2 := by
      have h1 : a y * (u y) ^ 2 ≤ -κ * (u y) ^ 2 :=
        mul_le_mul_of_nonneg_right (ha y hy) (sq_nonneg _)
      have h2 : 2 * u y * (a y * u y) / ε = 2 * (a y * (u y) ^ 2) / ε := by ring
      rw [h2]
      have h3 : 2 * (a y * (u y) ^ 2) / ε ≤ 2 * (-κ * (u y) ^ 2) / ε := by
        have h2e : 0 ≤ 2 / ε := by positivity
        have hm := mul_le_mul_of_nonneg_left h1 h2e
        convert hm using 1 <;> ring
      have h4 : 2 * (-κ * (u y) ^ 2) / ε = -(2 * (κ / ε)) * u y ^ 2 := by
        field_simp [hε.ne']
      rwa [h4] at h3
    have hyoung : 2 * u y * ρ y / ε ≤ (κ / ε) * u y ^ 2 + C ^ 2 * ε ^ 3 / κ := by
      have h1 : u y * ρ y ≤ |u y| * (C * ε ^ 2) := by
        calc u y * ρ y ≤ |u y * ρ y| := le_abs_self _
          _ = |u y| * |ρ y| := abs_mul _ _
          _ ≤ |u y| * (C * ε ^ 2) := mul_le_mul_of_nonneg_left (hρ y hy) (abs_nonneg _)
      have h2 : 2 * u y * ρ y / ε ≤ 2 * (|u y| * (C * ε ^ 2)) / ε := by
        have h2e : 0 ≤ 2 / ε := by positivity
        have hm := mul_le_mul_of_nonneg_left h1 h2e
        convert hm using 1 <;> ring
      have h3 : 2 * (|u y| * (C * ε ^ 2)) / ε ≤ (κ / ε) * u y ^ 2 + C ^ 2 * ε ^ 3 / κ := by
        have h := young_eps (|u y|) C ε κ hκ hε hC
        convert h using 1
        · ring
        · rw [sq_abs]
      linarith
    have hsplit : 2 * u y * ((a y * u y + ρ y) / ε)
        = 2 * u y * (a y * u y) / ε + 2 * u y * ρ y / ε := by ring
    rw [hsplit]
    linarith
  intro x hx
  have h := abs_le_sqrt_of_ineq_eps (u := u) hlam hμ hu hineq hx
  convert h using 1
  field_simp [hε.ne', hκ.ne']
end DiplomP2h
