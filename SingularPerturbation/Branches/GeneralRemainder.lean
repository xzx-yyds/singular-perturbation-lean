import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology
namespace DiplomP2i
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
theorem young_sq (u C e κ : ℝ) (hκ : 0 < κ) (_hC : 0 ≤ C) (_he : 0 ≤ e) :
    2 * C * e * |u| ≤ (κ / 2) * u ^ 2 + 2 * C ^ 2 * e ^ 2 / κ := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hsq : 0 ≤ (κ * |u| - 2 * C * e) ^ 2 := sq_nonneg _
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have h6 : 4 * C * κ * e * |u| ≤ κ ^ 2 * u ^ 2 + 4 * C ^ 2 * e ^ 2 := by
    nlinarith [hsq, hu2]
  have h7 : 2 * C * e * |u| ≤ (κ ^ 2 * u ^ 2 + 4 * C ^ 2 * e ^ 2) / (2 * κ) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * κ)]
    nlinarith [h6]
  have h8 : (κ ^ 2 * u ^ 2 + 4 * C ^ 2 * e ^ 2) / (2 * κ)
      = (κ / 2) * u ^ 2 + 2 * C ^ 2 * e ^ 2 / κ := by
    field_simp [hκ0]
    ring
  rwa [h8] at h7
theorem remainder_theorem_nonlinear
    (u R ρ : ℝ → ℝ) (a : ℝ → ℝ) (ε κ lam C : ℝ) (n : ℕ)
    (hε : 0 < ε) (hκ : 0 < κ) (hlam : 0 ≤ lam) (hlamκ : lam ≤ κ / 4) (hC : 0 ≤ C)
    (hu : Differentiable ℝ u)
    (herror : ∀ x : ℝ, HasDerivAt u ((a x * u x + R x - ρ x) / ε) x)
    (ha : ∀ x : ℝ, 0 ≤ x → a x ≤ -κ)
    (hR : ∀ x : ℝ, 0 ≤ x → |R x| ≤ lam * (u x) ^ 2)
    (hu1 : ∀ x : ℝ, 0 ≤ x → |u x| ≤ 1)
    (hρ : ∀ x : ℝ, 0 ≤ x → |ρ x| ≤ C * ε ^ (n + 1)) :
    ∀ x : ℝ, 0 ≤ x →
      |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(κ / ε) * x)
        + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2) := by
  have hlam_pos : 0 < κ / ε := div_pos hκ hε
  have he : 0 ≤ ε ^ (n + 1) := pow_nonneg hε.le _
  have he2 : 0 ≤ 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2 := by positivity
  have hμ : 0 ≤ 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε) := by positivity
  have hineq : ∀ y : ℝ, 0 ≤ y →
      deriv (fun x : ℝ => u x ^ 2) y
        ≤ -(κ / ε) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε) := by
    intro y hy
    have hd2 : HasDerivAt (fun x : ℝ => u x ^ 2) (2 * u y * ((a y * u y + R y - ρ y) / ε)) y := by
      have h := (herror y).pow 2
      convert h using 1
      ring
    rw [hd2.deriv]

    have hlin : 2 * u y * (a y * u y) / ε ≤ -(2 * (κ / ε)) * u y ^ 2 := by
      have h1 : a y * (u y) ^ 2 ≤ -κ * (u y) ^ 2 :=
        mul_le_mul_of_nonneg_right (ha y hy) (sq_nonneg _)
      have h2e : 0 ≤ 2 / ε := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 h2e
      have h4 : 2 * (-κ * (u y) ^ 2) / ε = -(2 * (κ / ε)) * u y ^ 2 := by
        field_simp [hε.ne']
      calc 2 * u y * (a y * u y) / ε = 2 * (a y * (u y) ^ 2) / ε := by ring
        _ ≤ 2 * (-κ * (u y) ^ 2) / ε := by
          convert hm using 1 <;> ring
        _ = -(2 * (κ / ε)) * u y ^ 2 := h4
    have hRterm : 2 * u y * R y / ε ≤ (2 * lam / ε) * u y ^ 2 := by
      have h1 : u y * R y ≤ lam * |u y| ^ 3 := by
        have h2 : u y * R y ≤ |u y| * |R y| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h3 : |u y| * |R y| ≤ |u y| * (lam * (u y) ^ 2) :=
          mul_le_mul_of_nonneg_left (hR y hy) (abs_nonneg _)
        have h4 : |u y| * (lam * (u y) ^ 2) = lam * |u y| ^ 3 := by
          rw [← sq_abs (u y)]
          ring
        linarith [h2, h3, h4]
      have h5 : |u y| ^ 3 ≤ |u y| ^ 2 := by
        have hu1y := hu1 y hy
        have h0 : 0 ≤ |u y| := abs_nonneg _
        nlinarith [hu1y, h0]
      have h6 : lam * |u y| ^ 3 ≤ lam * |u y| ^ 2 := by
        exact mul_le_mul_of_nonneg_left h5 hlam
      have h7 : u y * R y ≤ lam * |u y| ^ 2 := by linarith
      have h8 : |u y| ^ 2 = (u y) ^ 2 := sq_abs _
      rw [h8] at h7
      have h2e : 0 ≤ 2 / ε := by positivity
      have hm := mul_le_mul_of_nonneg_left h7 h2e
      calc 2 * u y * R y / ε = 2 * (u y * R y) / ε := by ring
        _ ≤ 2 * (lam * (u y) ^ 2) / ε := by
          convert hm using 1 <;> ring
        _ = (2 * lam / ε) * u y ^ 2 := by field_simp [hε.ne']
    have hρterm : -2 * u y * ρ y / ε ≤ (κ / (2 * ε)) * u y ^ 2
        + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε) := by
      have h1 : -u y * ρ y ≤ C * ε ^ (n + 1) * |u y| := by
        have h2 : -u y * ρ y ≤ |u y * ρ y| := by
          have heq : -u y * ρ y = -(u y * ρ y) := by ring
          rw [heq]
          exact neg_le_abs _
        have h3 : |u y * ρ y| ≤ |u y| * (C * ε ^ (n + 1)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hρ y hy) (abs_nonneg _)
        linarith
      have hyoung := young_sq (u y) C (ε ^ (n + 1)) κ hκ hC he
      have h2e : 0 < ε := hε
      have hmul : -2 * u y * ρ y ≤ 2 * (C * ε ^ (n + 1) * |u y|) := by linarith [h1]

      have hdiv : -2 * u y * ρ y / ε
          ≤ ((κ / 2) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ) / ε :=
        (div_le_div_iff_of_pos_right hε).mpr (by linarith [hmul, hyoung])
      have heq : ((κ / 2) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ) / ε
          = (κ / (2 * ε)) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε) := by
        field_simp [hε.ne']
      rwa [heq] at hdiv
    have hsplit : 2 * u y * ((a y * u y + R y - ρ y) / ε)
        = 2 * u y * (a y * u y) / ε + 2 * u y * R y / ε - 2 * u y * ρ y / ε := by ring
    rw [hsplit]
    have hsum : -(2 * (κ / ε)) * u y ^ 2 + (2 * lam / ε) * u y ^ 2 + (κ / (2 * ε)) * u y ^ 2
        ≤ -(κ / ε) * u y ^ 2 := by
      have h1 : 2 * lam / ε ≤ κ / (2 * ε) := by
        have h2 : 2 * lam ≤ κ / 2 := by nlinarith [hlamκ]
        have h3 : (2 * lam) / ε ≤ (κ / 2) / ε := (div_le_div_iff_of_pos_right hε).mpr h2
        have h4 : (κ / 2) / ε = κ / (2 * ε) := by field_simp [hε.ne']
        rwa [h4] at h3
      have h1u : (2 * lam / ε) * u y ^ 2 ≤ (κ / (2 * ε)) * u y ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hB : (κ / (2 * ε)) + (κ / (2 * ε)) = κ / ε := by
        field_simp [hε.ne']
        ring
      nlinarith [h1u, hB]
    have hcomb : 2 * u y * (a y * u y) / ε + 2 * u y * R y / ε - 2 * u y * ρ y / ε
        ≤ (-(2 * (κ / ε)) * u y ^ 2) + (2 * lam / ε) * u y ^ 2
          + ((κ / (2 * ε)) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε)) := by
      have h := add_le_add (add_le_add hlin hRterm) hρterm
      convert h using 1
      ring
    have hfinal : (-(2 * (κ / ε)) * u y ^ 2) + (2 * lam / ε) * u y ^ 2
          + ((κ / (2 * ε)) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε))
        ≤ -(κ / ε) * u y ^ 2 + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε) := by
      have h := add_le_add hsum (le_refl (2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / (κ * ε)))
      convert h using 1
      ring
    exact le_trans hcomb hfinal
  intro x hx
  have h := abs_le_sqrt_of_ineq_eps (u := u) hlam_pos hμ hu hineq hx
  convert h using 1
  field_simp [hε.ne', hκ.ne']
theorem remainder_theorem_of_residual
    (f : ℝ → ℝ → ℝ → ℝ) (y Y ρ a R : ℝ → ℝ) (ε κ lam C : ℝ) (n : ℕ)
    (hε : 0 < ε) (hκ : 0 < κ) (hlam : 0 ≤ lam) (hlamκ : lam ≤ κ / 4) (hC : 0 ≤ C)
    (hy : ∀ x : ℝ, HasDerivAt y (f (y x) x ε / ε) x)
    (hY : ∀ x : ℝ, HasDerivAt Y ((f (Y x) x ε + ρ x) / ε) x)
    (hR : ∀ x : ℝ, R x = f (y x) x ε - f (Y x) x ε - a x * (y x - Y x))
    (ha : ∀ x : ℝ, 0 ≤ x → a x ≤ -κ)
    (hRbound : ∀ x : ℝ, 0 ≤ x → |R x| ≤ lam * (y x - Y x) ^ 2)
    (hu1 : ∀ x : ℝ, 0 ≤ x → |y x - Y x| ≤ 1)
    (hρ : ∀ x : ℝ, 0 ≤ x → |ρ x| ≤ C * ε ^ (n + 1)) :
    ∀ x : ℝ, 0 ≤ x →
      |y x - Y x| ≤ Real.sqrt ((y 0 - Y 0) ^ 2 * Real.exp (-(κ / ε) * x)
        + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2) := by
  have hu : Differentiable ℝ (fun x : ℝ => y x - Y x) := by
    intro x
    exact ((hy x).sub (hY x)).differentiableAt
  have herror : ∀ x : ℝ, HasDerivAt (fun s : ℝ => y s - Y s)
      ((a x * (y x - Y x) + R x - ρ x) / ε) x := by
    intro x
    have h := (hy x).sub (hY x)
    convert h using 1
    rw [hR x]
    field_simp [hε.ne']
    ring
  exact remainder_theorem_nonlinear (u := fun x => y x - Y x) (R := R) (ρ := ρ)
    (a := a) (ε := ε) (κ := κ) (lam := lam) (C := C) (n := n)
    hε hκ hlam hlamκ hC hu herror ha hRbound hu1 hρ
theorem remainder_theorem_nonlinear_uniform
    (u R ρ : ℝ → ℝ) (a : ℝ → ℝ) (ε κ lam C : ℝ) (n : ℕ)
    (hε : 0 < ε) (hκ : 0 < κ) (hlam : 0 ≤ lam) (hlamκ : lam ≤ κ / 4) (hC : 0 ≤ C)
    (hu : Differentiable ℝ u)
    (herror : ∀ x : ℝ, HasDerivAt u ((a x * u x + R x - ρ x) / ε) x)
    (ha : ∀ x : ℝ, 0 ≤ x → a x ≤ -κ)
    (hR : ∀ x : ℝ, 0 ≤ x → |R x| ≤ lam * (u x) ^ 2)
    (hu1 : ∀ x : ℝ, 0 ≤ x → |u x| ≤ 1)
    (hρ : ∀ x : ℝ, 0 ≤ x → |ρ x| ≤ C * ε ^ (n + 1))
    (hu0 : |u 0| ≤ C * ε ^ (n + 1)) :
    ∀ x : ℝ, 0 ≤ x →
      |u x| ≤ Real.sqrt (1 + 2 / κ ^ 2) * C * ε ^ (n + 1) := by
  have he : 0 ≤ ε ^ (n + 1) := pow_nonneg hε.le _
  have hCe : 0 ≤ C * ε ^ (n + 1) := mul_nonneg hC he
  have hq : 0 ≤ 1 + 2 / κ ^ 2 := by positivity
  intro x hx
  have hmain := remainder_theorem_nonlinear (u := u) (R := R) (ρ := ρ) (a := a)
    (ε := ε) (κ := κ) (lam := lam) (C := C) (n := n)
    hε hκ hlam hlamκ hC hu herror ha hR hu1 hρ x hx
  have hexp_le : Real.exp (-(κ / ε) * x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ (κ / ε) * x := mul_nonneg (div_nonneg hκ.le hε.le) hx
    linarith
  have hu0sq : u 0 ^ 2 ≤ (C * ε ^ (n + 1)) ^ 2 := by
    have h1 : (|u 0|) ^ 2 ≤ (C * ε ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg (u 0)) hu0 2
    rwa [sq_abs] at h1
  have hterm1 : u 0 ^ 2 * Real.exp (-(κ / ε) * x) ≤ (C * ε ^ (n + 1)) ^ 2 := by
    have h1 : u 0 ^ 2 * Real.exp (-(κ / ε) * x) ≤ u 0 ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have h2 : u 0 ^ 2 ≤ (C * ε ^ (n + 1)) ^ 2 := hu0sq
    nlinarith [h1, h2]
  have hsum_le : u 0 ^ 2 * Real.exp (-(κ / ε) * x) + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2
      ≤ (C * ε ^ (n + 1)) ^ 2 * (1 + 2 / κ ^ 2) := by
    have h2 : 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2
        = (C * ε ^ (n + 1)) ^ 2 * (2 / κ ^ 2) := by
      field_simp [hκ.ne']
    rw [h2]
    nlinarith [hterm1, sq_nonneg (C * ε ^ (n + 1))]
  have hsqrt := Real.sqrt_le_sqrt hsum_le
  have hsqrt_eq : Real.sqrt ((C * ε ^ (n + 1)) ^ 2 * (1 + 2 / κ ^ 2))
      = C * ε ^ (n + 1) * Real.sqrt (1 + 2 / κ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hCe]
  rw [hsqrt_eq] at hsqrt
  calc |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(κ / ε) * x)
        + 2 * C ^ 2 * (ε ^ (n + 1)) ^ 2 / κ ^ 2) := hmain
    _ ≤ C * ε ^ (n + 1) * Real.sqrt (1 + 2 / κ ^ 2) := hsqrt
    _ = Real.sqrt (1 + 2 / κ ^ 2) * C * ε ^ (n + 1) := by ring
