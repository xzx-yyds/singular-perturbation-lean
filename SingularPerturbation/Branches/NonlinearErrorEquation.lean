import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology intervalIntegral
namespace DiplomP2e
variable {f : ℝ → ℝ → ℝ → ℝ}
theorem error_equation {ε : ℝ} {y φ : ℝ → ℝ}
    (hy : ∀ x : ℝ, HasDerivAt y (f (y x) x ε / ε) x)
    (hφ : Differentiable ℝ φ) (x : ℝ) :
    deriv (fun x : ℝ => y x - φ x) x = f (φ x + (y x - φ x)) x ε / ε - deriv φ x := by
  have h := (hy x).sub (hφ x).hasDerivAt
  have hd : deriv (fun x : ℝ => y x - φ x) x = f (y x) x ε / ε - deriv φ x := by
    rw [show (fun x : ℝ => y x - φ x) = y - φ from rfl]
    exact h.deriv
  rw [hd]
  ring_nf
theorem taylor_linear {φ : ℝ → ℝ} {x u ε : ℝ}
    (hfd : Differentiable ℝ (fun s : ℝ => f s x ε))
    (hfc : Continuous (fun y : ℝ => deriv (fun s : ℝ => f s x ε) y)) :
    f (φ x + u) x ε - f (φ x) x ε
      = u * ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f s x ε) (φ x + t * u) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (φ x + t * u) x ε)
      (deriv (fun s : ℝ => f s x ε) (φ x + t * u) * u) t := by
    intro t
    have hinner : HasDerivAt (fun t : ℝ => φ x + t * u) u t := by
      simpa using ((hasDerivAt_id t).mul_const u).const_add (φ x)
    exact ((hfd (φ x + t * u)).hasDerivAt).comp t hinner
  have hcont : Continuous (fun t : ℝ => deriv (fun s : ℝ => f s x ε) (φ x + t * u) * u) :=
    (hfc.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have h1 : (∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f s x ε) (φ x + t * u) * u)
      = (∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f s x ε) (φ x + t * u)) * u :=
    intervalIntegral.integral_mul_const u _
  have h2 : (∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f s x ε) (φ x + t * u) * u)
      = f (φ x + 1 * u) x ε - f (φ x + 0 * u) x ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
      (hcont.intervalIntegrable 0 1)
  rw [h1, one_mul, zero_mul, add_zero] at h2
  rw [← h2]
  ring
theorem small_eps {φ : ℝ → ℝ} {x ε : ℝ}
    (hf0 : f (φ x) x 0 = 0)
    (hfd : Differentiable ℝ (fun e : ℝ => f (φ x) x e))
    (hfc : Continuous (fun e : ℝ => deriv (fun e : ℝ => f (φ x) x e) e)) :
    f (φ x) x ε
      = ε * ∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t) := by
  by_cases hε : ε = 0
  · subst hε
    simp [hf0]
  have hg : ∀ e : ℝ, HasDerivAt (fun e : ℝ => f (φ x) x e)
      (deriv (fun e : ℝ => f (φ x) x e) e) e :=
    fun e => (hfd e).hasDerivAt
  have hint : (∫ e in (0 : ℝ)..ε, deriv (fun e : ℝ => f (φ x) x e) e)
      = f (φ x) x ε - f (φ x) x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun e _ => hg e) (hfc.intervalIntegrable 0 ε)
  rw [hf0, sub_zero] at hint
  have hsub : (∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t))
      = ε⁻¹ * ∫ e in (0 : ℝ)..ε, deriv (fun e : ℝ => f (φ x) x e) e := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := ε)
      (fun e : ℝ => deriv (fun e' : ℝ => f (φ x) x e') e) hε
    simpa using h
  rw [hsub, hint]
  field_simp [hε]
theorem comparison_decay {v : ℝ → ℝ} {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hd : Differentiable ℝ v)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv v y ≤ -κ * v y + C)
    {x : ℝ} (hx : 0 ≤ x) :
    v x ≤ v 0 * Real.exp (-(κ * x)) + C / κ := by
  have hW : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (v y - C / κ) * Real.exp (κ * y))
      ((deriv v y) * Real.exp (κ * y) + (v y - C / κ) * (Real.exp (κ * y) * κ)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => v y - C / κ) (deriv v y) y :=
      (hd y).hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (κ * y)) (Real.exp (κ * y) * κ) y := by
      have h := (hasDerivAt_id y).const_mul κ
      simpa [mul_comm] using h.exp
    exact h1.mul h2
  have hWnonpos : ∀ y ∈ interior (Set.Ici (0 : ℝ)),
      deriv (fun y : ℝ => (v y - C / κ) * Real.exp (κ * y)) y ≤ 0 := by
    intro y hy
    rw [interior_Ici] at hy
    have hbal := hineq y hy.le
    have hder := (hW y).deriv
    rw [hder]
    have hexp : 0 < Real.exp (κ * y) := Real.exp_pos _
    have h1 : deriv v y + κ * v y - C ≤ 0 := by linarith [hbal]
    have h2 : Real.exp (κ * y) * (deriv v y + κ * v y - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp.le h1
    calc deriv v y * Real.exp (κ * y) + (v y - C / κ) * (Real.exp (κ * y) * κ)
        = Real.exp (κ * y) * (deriv v y + κ * v y - C) := by
          field_simp
          ring
      _ ≤ 0 := h2
  have hWall : Differentiable ℝ (fun y : ℝ => (v y - C / κ) * Real.exp (κ * y)) :=
    fun y => (hW y).differentiableAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hWall.continuous.continuousOn
    hWall.differentiableOn hWnonpos
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hW0 : (fun y : ℝ => (v y - C / κ) * Real.exp (κ * y)) 0 = v 0 - C / κ := by simp
  rw [hW0] at hle
  simp only at hle
  have hexp : 0 < Real.exp (κ * x) := Real.exp_pos _
  have h1 : v x - C / κ ≤ (v 0 - C / κ) * Real.exp (-(κ * x)) := by
    have h := (le_div_iff₀ hexp).mpr hle
    have h' : (v 0 - C / κ) / Real.exp (κ * x) = (v 0 - C / κ) * Real.exp (-(κ * x)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
    rwa [h'] at h
  have hexp_le : Real.exp (-(κ * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hκ, hx]
  have hCk : 0 ≤ C / κ := div_nonneg hC hκ.le
  have h2 : v x ≤ v 0 * Real.exp (-(κ * x)) + (C / κ) * (1 - Real.exp (-(κ * x))) := by
    nlinarith [h1]
  have h4 : (C / κ) * (1 - Real.exp (-(κ * x))) ≤ C / κ :=
    mul_le_of_le_one_right hCk (by
      have hp := Real.exp_pos (-(κ * x))
      linarith)
  linarith [h2, h4]
theorem taylor_quadratic {φ : ℝ → ℝ} {x u L : ℝ} {ε : ℝ} (hL : 0 ≤ L)
    (hfd : Differentiable ℝ (fun s : ℝ => f s x ε))
    (hfc : Continuous (fun y : ℝ => deriv (fun s : ℝ => f s x ε) y))
    (hLip : ∀ y₁ y₂ : ℝ,
      |deriv (fun s : ℝ => f s x ε) y₁ - deriv (fun s : ℝ => f s x ε) y₂| ≤ L * |y₁ - y₂|) :
    |f (φ x + u) x ε - f (φ x) x ε - deriv (fun s : ℝ => f s x ε) (φ x) * u|
      ≤ L * u ^ 2 / 2 := by
  have h := taylor_linear (f := f) (φ := φ) (x := x) (u := u) (ε := ε) hfd hfc
  have hcont1 : Continuous (fun t : ℝ => deriv (fun s : ℝ => f s x ε) (φ x + t * u)) :=
    hfc.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hcont2 : Continuous (fun t : ℝ =>
      deriv (fun s : ℝ => f s x ε) (φ x + t * u) - deriv (fun s : ℝ => f s x ε) (φ x)) :=
    hcont1.sub continuous_const
  have hdiff : f (φ x + u) x ε - f (φ x) x ε - deriv (fun s : ℝ => f s x ε) (φ x) * u
      = u * ∫ t in (0 : ℝ)..1,
          (deriv (fun s : ℝ => f s x ε) (φ x + t * u)
            - deriv (fun s : ℝ => f s x ε) (φ x)) := by
    rw [h]
    have hsub : (∫ t in (0 : ℝ)..1,
          (deriv (fun s : ℝ => f s x ε) (φ x + t * u)
            - deriv (fun s : ℝ => f s x ε) (φ x)))
        = (∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f s x ε) (φ x + t * u))
          - deriv (fun s : ℝ => f s x ε) (φ x) := by
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
      simp
    rw [hsub]
    ring
  have hint_le : |∫ t in (0 : ℝ)..1,
      (deriv (fun s : ℝ => f s x ε) (φ x + t * u)
        - deriv (fun s : ℝ => f s x ε) (φ x))| ≤ L * |u| / 2 := by
    have h1 : |∫ t in (0 : ℝ)..1,
        (deriv (fun s : ℝ => f s x ε) (φ x + t * u)
          - deriv (fun s : ℝ => f s x ε) (φ x))|
        ≤ ∫ t in (0 : ℝ)..1,
          |deriv (fun s : ℝ => f s x ε) (φ x + t * u)
            - deriv (fun s : ℝ => f s x ε) (φ x)| := by
      have := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume)
        (f := fun t : ℝ => deriv (fun s : ℝ => f s x ε) (φ x + t * u)
          - deriv (fun s : ℝ => f s x ε) (φ x)) (by norm_num : (0 : ℝ) ≤ 1)
      simpa [Real.norm_eq_abs] using this
    have h2 : (∫ t in (0 : ℝ)..1,
          |deriv (fun s : ℝ => f s x ε) (φ x + t * u)
            - deriv (fun s : ℝ => f s x ε) (φ x)|)
        ≤ ∫ t in (0 : ℝ)..1, L * |u| * t := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont2.abs.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hb := hLip (φ x + t * u) (φ x)
      rw [show φ x + t * u - φ x = t * u by ring] at hb
      calc |deriv (fun s : ℝ => f s x ε) (φ x + t * u)
            - deriv (fun s : ℝ => f s x ε) (φ x)| ≤ L * |t * u| := hb
        _ = L * |u| * t := by
            rw [abs_mul, abs_of_nonneg ht0]
            ring
    have h3 : (∫ t in (0 : ℝ)..1, L * |u| * t) = L * |u| / 2 := by
      rw [intervalIntegral.integral_const_mul]
      have ht : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
      rw [ht]
      ring
    linarith [h1, h2, h3]
  rw [hdiff, abs_mul]
  have habs : |u| * |∫ t in (0 : ℝ)..1,
      (deriv (fun s : ℝ => f s x ε) (φ x + t * u)
        - deriv (fun s : ℝ => f s x ε) (φ x))| ≤ |u| * (L * |u| / 2) :=
    mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
  have heq : |u| * (L * |u| / 2) = L * u ^ 2 / 2 := by
    have h1 : |u| * |u| = u ^ 2 := by rw [← sq_abs, sq]
    nlinarith [h1]
  linarith [habs, heq]
theorem abs_le_sqrt_of_ineq {u : ℝ → ℝ} {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hd : Differentiable ℝ u)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv (fun x : ℝ => u x ^ 2) y ≤ -κ * u y ^ 2 + C)
    {x : ℝ} (hx : 0 ≤ x) :
    |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(κ * x)) + C / κ) := by
  have hd2 : Differentiable ℝ (fun y : ℝ => u y ^ 2) := by
    intro y
    exact ((hd y).hasDerivAt.pow 2).differentiableAt
  have h := comparison_decay (v := fun y : ℝ => u y ^ 2) hκ hC hd2 hineq hx
  have hnn : 0 ≤ u 0 ^ 2 * Real.exp (-(κ * x)) + C / κ := by
    have h1 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ Real.exp (-(κ * x)) := (Real.exp_pos _).le
    have h3 : 0 ≤ C / κ := div_nonneg hC hκ.le
    nlinarith [mul_nonneg h1 h2]
  have hsq : u x ^ 2 ≤ (Real.sqrt (u 0 ^ 2 * Real.exp (-(κ * x)) + C / κ)) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    exact h
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
theorem quadratic_absorption {a u R κ₀ L : ℝ}
    (ha : a ≤ -κ₀) (hL : L ≤ κ₀)
    (hR : |R| ≤ L / 2 * u ^ 2) (hu : |u| ≤ 1) :
    a * u ^ 2 + u * R ≤ -(κ₀ / 2) * u ^ 2 := by
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have h1 : u * R ≤ |u| * |R| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |u| * |R| ≤ 1 * (L / 2 * u ^ 2) :=
    mul_le_mul hu hR (abs_nonneg _) (by norm_num)
  have h4 : u * R ≤ L / 2 * u ^ 2 := by linarith [h1, h2]
  have h3 : a * u ^ 2 ≤ -κ₀ * u ^ 2 := by nlinarith [ha, hu2]
  have h5 : -κ₀ * u ^ 2 + L / 2 * u ^ 2 ≤ -(κ₀ / 2) * u ^ 2 := by nlinarith [hL, hu2]
  linarith [h3, h4, h5]
theorem young_absorption {u C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    |u| * C₀ ≤ κ₀ / 4 * u ^ 2 + C₀ ^ 2 / κ₀ := by
  have h1 : |u| ^ 2 = u ^ 2 := sq_abs u
  have hsq : 0 ≤ (κ₀ * |u| - 2 * C₀) ^ 2 := sq_nonneg _
  have hk0 : κ₀ ≠ 0 := hκ₀.ne'
  field_simp [hk0]
  nlinarith [hsq, h1]
theorem square_ineq_of_error {ε κ₀ C₀ L : ℝ} {u a R g : ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ₀ : 0 < κ₀) (hL : L ≤ κ₀)
    (hu : ∀ x : ℝ, |u x| ≤ 1)
    (hd : Differentiable ℝ u)
    (hODE : ∀ x : ℝ, ε * deriv u x = a x * u x + R x + ε * g x)
    (ha : ∀ x : ℝ, a x ≤ -κ₀)
    (hR : ∀ x : ℝ, |R x| ≤ L / 2 * (u x) ^ 2)
    (hg : ∀ x : ℝ, |g x| ≤ C₀)
    (x : ℝ) :
    deriv (fun y : ℝ => u y ^ 2) x ≤ -(κ₀ / (2 * ε)) * (u x) ^ 2 + 2 * C₀ ^ 2 / κ₀ := by
  have hw : deriv (fun y : ℝ => u y ^ 2) x = 2 * u x * deriv u x := by
    rw [show (fun y : ℝ => u y ^ 2) = u ^ 2 from rfl]
    simpa using ((hd x).hasDerivAt.pow 2).deriv
  rw [hw]
  have hux : deriv u x = (a x * u x + R x + ε * g x) / ε := by
    have h := hODE x
    field_simp [hε.ne'] at h ⊢
    exact h
  rw [hux]
  have hstep : 2 * u x * ((a x * u x + R x + ε * g x) / ε)
      = (2 / ε) * (a x * u x ^ 2 + u x * R x + ε * (u x * g x)) := by
    field_simp
  rw [hstep]

  have hquad : a x * u x ^ 2 + u x * R x ≤ -(κ₀ / 2) * u x ^ 2 :=
    quadratic_absorption (ha x) hL (hR x) (hu x)
  have hgU : u x * g x ≤ |u x| * C₀ := by
    have h1 : u x * g x ≤ |u x * g x| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |u x| * |g x| ≤ |u x| * C₀ :=
      mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
    linarith
  have hyoung : |u x| * C₀ ≤ κ₀ / 4 * u x ^ 2 + C₀ ^ 2 / κ₀ :=
    young_absorption hκ₀
  have h2 : u x * g x ≤ κ₀ / 4 * u x ^ 2 + C₀ ^ 2 / κ₀ := le_trans hgU hyoung
  have h3 : a x * u x ^ 2 + u x * R x + ε * (u x * g x)
      ≤ -(κ₀ / 2) * u x ^ 2 + ε * (κ₀ / 4 * u x ^ 2 + C₀ ^ 2 / κ₀) := by
    nlinarith [hquad, h2, hε.le]
  have h4 : (2 / ε) * (a x * u x ^ 2 + u x * R x + ε * (u x * g x))
      ≤ (2 / ε) * (-(κ₀ / 2) * u x ^ 2 + ε * (κ₀ / 4 * u x ^ 2 + C₀ ^ 2 / κ₀)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (2 / ε) * (-(κ₀ / 2) * u x ^ 2 + ε * (κ₀ / 4 * u x ^ 2 + C₀ ^ 2 / κ₀))
      = -(κ₀ / ε) * u x ^ 2 + (κ₀ / 2) * u x ^ 2 + 2 * C₀ ^ 2 / κ₀ := by
    field_simp
    ring
  rw [h5] at h4
  have hc : κ₀ / 2 ≤ κ₀ / (2 * ε) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
    nlinarith [hκ₀.le, hε1, hε.le]
  have h6 : (κ₀ / 2) * u x ^ 2 ≤ (κ₀ / (2 * ε)) * u x ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hid : -(κ₀ / ε) * u x ^ 2 + (κ₀ / (2 * ε)) * u x ^ 2
      = -(κ₀ / (2 * ε)) * u x ^ 2 := by
    field_simp
    ring
  linarith [h4, h6, hid]
theorem error_final_bound {ε κ₀ C₀ L : ℝ} {u a R g : ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ₀ : 0 < κ₀) (hL : L ≤ κ₀)
    (hu : ∀ x : ℝ, |u x| ≤ 1)
    (hd : Differentiable ℝ u)
    (hODE : ∀ x : ℝ, ε * deriv u x = a x * u x + R x + ε * g x)
    (ha : ∀ x : ℝ, a x ≤ -κ₀)
    (hR : ∀ x : ℝ, |R x| ≤ L / 2 * (u x) ^ 2)
    (hg : ∀ x : ℝ, |g x| ≤ C₀)
    {x : ℝ} (hx : 0 ≤ x) :
    |u x| ≤ Real.sqrt ((u 0) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x))
      + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) := by
  have hκ : 0 < κ₀ / (2 * ε) := by positivity
  have hC : 0 ≤ 2 * C₀ ^ 2 / κ₀ := by positivity
  have h := abs_le_sqrt_of_ineq (u := u) (κ := κ₀ / (2 * ε)) (C := 2 * C₀ ^ 2 / κ₀)
    hκ hC hd (fun y _ => square_ineq_of_error hε hε1 hκ₀ hL hu hd hODE ha hR hg y) hx
  have heq : (2 * C₀ ^ 2 / κ₀) / (κ₀ / (2 * ε)) = 4 * C₀ ^ 2 * ε / κ₀ ^ 2 := by
    field_simp
    ring
  rw [heq] at h
  exact h
theorem error_tendsto_uniformly {κ₀ C₀ b δ H : ℝ}
    (hκ₀ : 0 < κ₀) (hδ : 0 < δ)
    {U : ℝ → ℝ → ℝ}
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc δ H,
      |U ε x| ≤ Real.sqrt (b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2)) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℝ) => U ε x) (fun _ => (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (Set.Icc δ H) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he

  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(κ₀ / (2 * ε) * δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hpos : 0 < κ₀ * δ / 2 := by positivity
    have hmul : Tendsto (fun ε : ℝ => κ₀ * δ / 2 * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop hpos hinv
    have harg : Tendsto (fun ε : ℝ => -(κ₀ / (2 * ε) * δ)) (𝓝[>] (0 : ℝ)) atBot := by
      have h : Tendsto (fun ε : ℝ => -(κ₀ * δ / 2 * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
        tendsto_neg_atBot_iff.mpr hmul
      have hfun : (fun ε : ℝ => -(κ₀ / (2 * ε) * δ)) = fun ε => -(κ₀ * δ / 2 * ε⁻¹) := by
        funext ε
        ring
      rw [hfun]
      exact h
    exact Real.tendsto_exp_atBot.comp harg
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun ε : ℝ => 4 * C₀ ^ 2 * ε / κ₀ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => 4 * C₀ ^ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 (4 * C₀ ^ 2 * 0)) :=
      hid.const_mul (4 * C₀ ^ 2)
    have h2 := h.div_const (κ₀ ^ 2)
    simpa using h2
  have hterm : Tendsto (fun ε : ℝ => b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hexp.const_mul (b ^ 2)
    simpa using h
  have hsum : Tendsto (fun ε : ℝ => b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hterm.add hlin
    simpa using h
  have hBd : Tendsto (fun ε : ℝ => Real.sqrt (b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ))
      + 4 * C₀ ^ 2 * ε / κ₀ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := Real.continuous_sqrt.continuousAt.tendsto.comp hsum
    simpa [Function.comp_def] using this
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt (b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) < e :=
    hBd.eventually (Iio_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, hbound, hev] with ε hε hb hlt
  have hεpos : 0 < ε := hε
  intro x hx
  have hxδ : δ ≤ x := hx.1

  have hmono : Real.exp (-(κ₀ / (2 * ε) * x)) ≤ Real.exp (-(κ₀ / (2 * ε) * δ)) := by
    apply Real.exp_le_exp.mpr
    have hcoef : 0 ≤ κ₀ / (2 * ε) := div_nonneg hκ₀.le (by positivity)
    have h1 : κ₀ / (2 * ε) * δ ≤ κ₀ / (2 * ε) * x :=
      mul_le_mul_of_nonneg_left hxδ hcoef
    linarith
  have hinner : b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2
      ≤ b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2 := by
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith [mul_le_mul_of_nonneg_left hmono hb2]
  have hle : |U ε x| ≤ Real.sqrt (b ^ 2 * Real.exp (-(κ₀ / (2 * ε) * δ))
      + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) :=
    le_trans (hb x hx) (Real.sqrt_le_sqrt hinner)
  have hlt' : |U ε x| < e := lt_of_le_of_lt hle hlt
  have hdist : dist ((0 : ℝ)) (U ε x) = |U ε x| := by
    rw [Real.dist_eq, zero_sub, abs_neg]
  rw [hdist]
  exact hlt'
theorem error_equation_structured {ε : ℝ} (hε : ε ≠ 0) {φ u : ℝ → ℝ}
    (hφ : Differentiable ℝ φ)
    (hy : ∀ x : ℝ, HasDerivAt (fun x : ℝ => φ x + u x) (f (φ x + u x) x ε / ε) x)
    (x : ℝ) :
    ε * deriv u x
      = deriv (fun s : ℝ => f s x ε) (φ x) * u x
        + (f (φ x + u x) x ε - f (φ x) x ε - deriv (fun s : ℝ => f s x ε) (φ x) * u x)
        + (f (φ x) x ε - ε * deriv φ x) := by
  have hu : Differentiable ℝ u := fun y => by
    have h := ((hy y).differentiableAt).sub (hφ y)
    have hfun : ((fun x : ℝ => φ x + u x) - φ) = u := by
      funext z
      simp
    rwa [hfun] at h
  have hd : deriv u x = f (φ x + u x) x ε / ε - deriv φ x := by
    have h1 : deriv (fun x : ℝ => φ x + u x) x = deriv φ x + deriv u x :=
      deriv_add (hφ x) (hu x)
    have h2 : deriv (fun x : ℝ => φ x + u x) x = f (φ x + u x) x ε / ε :=
      (hy x).deriv
    linarith
  rw [hd]
  field_simp
  ring
theorem eps_term_bound {φ : ℝ → ℝ} {x ε M₁ M₂ : ℝ}
    (hf0 : f (φ x) x 0 = 0)
    (hfd : Differentiable ℝ (fun e : ℝ => f (φ x) x e))
    (hfc : Continuous (fun e : ℝ => deriv (fun e : ℝ => f (φ x) x e) e))
    (hε : 0 ≤ ε)
    (hM₁ : ∀ s : ℝ, |deriv (fun e : ℝ => f (φ x) x e) s| ≤ M₁)
    (hM₂ : |deriv φ x| ≤ M₂) :
    |f (φ x) x ε - ε * deriv φ x| ≤ (M₁ + M₂) * ε := by
  have h := small_eps (f := f) (ε := ε) hf0 hfd hfc
  rw [h]
  have hcont : Continuous (fun t : ℝ => deriv (fun e : ℝ => f (φ x) x e) (ε * t)) :=
    hfc.comp (continuous_const.mul continuous_id)
  have h1 : |∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t)| ≤ M₁ := by
    have hle : |∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t)|
        ≤ ∫ t in (0 : ℝ)..1, |deriv (fun e : ℝ => f (φ x) x e) (ε * t)| := by
      have hh := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume)
        (f := fun t : ℝ => deriv (fun e : ℝ => f (φ x) x e) (ε * t))
        (by norm_num : (0 : ℝ) ≤ 1)
      simpa [Real.norm_eq_abs] using hh
    have hle2 : (∫ t in (0 : ℝ)..1, |deriv (fun e : ℝ => f (φ x) x e) (ε * t)|)
        ≤ ∫ _t in (0 : ℝ)..1, M₁ := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont.abs.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      intro t _
      exact hM₁ (ε * t)
    have hval : (∫ _t in (0 : ℝ)..1, M₁) = M₁ := by simp
    linarith [hle, hle2, hval]
  have h2 : ε * (∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t))
      - ε * deriv φ x
      = ε * ((∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t))
        - deriv φ x) := by ring
  rw [h2, abs_mul, abs_of_nonneg hε]
  have h3 : |(∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t)) - deriv φ x|
      ≤ M₁ + M₂ := by
    calc |(∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t)) - deriv φ x|
        ≤ |∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t)| + |deriv φ x| := by
          simpa [sub_eq_add_neg] using
            abs_add_le (∫ t in (0 : ℝ)..1, deriv (fun e : ℝ => f (φ x) x e) (ε * t))
              (-(deriv φ x))
      _ ≤ M₁ + M₂ := by linarith [h1, hM₂]
  nlinarith [h3, hε]
theorem abs_lt_one_of_ineq {u : ℝ → ℝ} {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hd : Differentiable ℝ u)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv (fun x : ℝ => u x ^ 2) y ≤ -κ * u y ^ 2 + C)
    (h0 : |u 0| ≤ 1 / 2) (hCκ : C / κ ≤ 1 / 4) :
    ∀ x : ℝ, 0 ≤ x → |u x| < 1 := by
  intro x hx
  have h := abs_le_sqrt_of_ineq hκ hC hd hineq hx
  have h1 : u 0 ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs (u 0)]
    nlinarith [abs_nonneg (u 0), h0]
  have he : Real.exp (-(κ * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hκ, hx]
  have hep : 0 ≤ Real.exp (-(κ * x)) := (Real.exp_pos _).le
  have h2 : u 0 ^ 2 * Real.exp (-(κ * x)) + C / κ ≤ 1 / 4 + 1 / 4 := by
    nlinarith [h1, he, hep, hCκ]
  have h3 : Real.sqrt (u 0 ^ 2 * Real.exp (-(κ * x)) + C / κ) ≤ Real.sqrt (1 / 2) := by
    apply Real.sqrt_le_sqrt
    linarith [h2]
  have h4 : Real.sqrt (1 / 2 : ℝ) < 1 := by
    have h1' : (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
    rw [h1']
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [h, h3, h4]
theorem exists_kappa_eps_uniform {g : ℝ × ℝ → ℝ} {H : ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1))
    (hneg : ∀ x ∈ Set.Icc (0 : ℝ) H, g (x, 0) < 0) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x ∈ Set.Icc (0 : ℝ) H, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀, g (x, ε) ≤ -κ₀ := by
  by_cases hH : 0 ≤ H
  · have hK : IsCompact (Set.Icc (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1) :=
      hK.uniformContinuousOn_of_continuous hg
    have hGcont : ContinuousOn (fun x : ℝ => g (x, 0)) (Set.Icc (0 : ℝ) H) :=
      hg.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, by norm_num⟩)
    obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := H)).exists_isMaxOn
      ⟨0, le_refl 0, hH⟩ hGcont
    have hM : g (x₀, 0) < 0 := hneg x₀ hx₀
    have hMpos : 0 < -(g (x₀, 0)) / 2 := by linarith
    obtain ⟨η, hη, hη'⟩ := (Metric.uniformContinuousOn_iff.mp huc) (-(g (x₀, 0)) / 2) hMpos
    refine ⟨-(g (x₀, 0)) / 2, hMpos, min (η / 2) 1, lt_min (by linarith) one_pos, ?_⟩
    intro x hx ε hε
    have hεη : ε ≤ η / 2 := le_trans hε.2 (min_le_left _ _)
    have hε1 : ε ≤ 1 := le_trans hε.2 (min_le_right _ _)
    have hp : (x, ε) ∈ Set.Icc (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, hε.1, hε1⟩
    have hq : (x, 0) ∈ Set.Icc (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, by norm_num⟩
    have hdist : dist (x, ε) (x, 0) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero]
      rw [sub_zero, abs_of_nonneg hε.1]
      exact max_lt hη (by linarith)
    have hclose := hη' (x, ε) hp (x, 0) hq hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hmax' : g (x, 0) ≤ g (x₀, 0) := hmax hx
    linarith [hclose.2, hmax']
  · push Not at hH
    exact ⟨1, one_pos, 1, one_pos, fun x hx => absurd hx.1 (by linarith [hx.2, hH])⟩
theorem coefficient_uniformly_negative {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {H : ℝ}
    (hgcont : Continuous (fun p : ℝ × ℝ => deriv (fun y : ℝ => f y p.1 p.2) (φ p.1)))
    (hneg : ∀ x ∈ Set.Icc (0 : ℝ) H, deriv (fun y : ℝ => f y x 0) (φ x) < 0) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x ∈ Set.Icc (0 : ℝ) H, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
        deriv (fun y : ℝ => f y x ε) (φ x) ≤ -κ₀ := by
  exact exists_kappa_eps_uniform
    (g := fun p : ℝ × ℝ => deriv (fun y : ℝ => f y p.1 p.2) (φ p.1))
    hgcont.continuousOn (fun x hx => hneg x hx)
theorem tikhonov_end_to_end {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {κ₀ ε₀ : ℝ}
    (hκ₀ : 0 < κ₀)
    (hcoef : ∀ x : ℝ, ∀ e ∈ Set.Icc (0 : ℝ) ε₀,
      deriv (fun y : ℝ => f y x e) (φ x) ≤ -κ₀) :
    ∀ (u R G : ℝ → ℝ) (L C₀ ε : ℝ),
      0 < ε → ε ≤ ε₀ → ε ≤ 1 → L ≤ κ₀ → |u 0| ≤ 1 / 2 →
      C₀ ^ 2 / κ₀ ^ 2 ≤ 1 / 16 → Differentiable ℝ u →
      (∀ x : ℝ, ε * deriv u x
        = deriv (fun y : ℝ => f y x ε) (φ x) * u x + R x + ε * G x) →
      (∀ x : ℝ, |R x| ≤ L / 2 * (u x) ^ 2) → (∀ x : ℝ, |G x| ≤ C₀) →
      (∀ x : ℝ, |u x| ≤ 1) →
      ∀ x : ℝ, 0 ≤ x →
        |u x| ≤ Real.sqrt ((u 0) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) := by
  intro u R G L C₀ ε hε hεε₀ hε1 hLk hhalf hCκ hd hODE hR hG hu x hx
  exact error_final_bound hε hε1 hκ₀ hLk hu hd hODE
    (fun y => hcoef y ε ⟨hε.le, hεε₀⟩) hR hG hx
theorem tikhonov_end_to_end_uniform {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {κ₀ ε₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀)
    (hcoef : ∀ x : ℝ, ∀ e ∈ Set.Icc (0 : ℝ) ε₀,
      deriv (fun y : ℝ => f y x e) (φ x) ≤ -κ₀)
    {U : ℝ → ℝ → ℝ} {R G : ℝ → ℝ → ℝ} {L C₀ : ℝ}
    (hε₁ : ε₀ ≤ 1) (hLk : L ≤ κ₀)
    (hODE : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, ε * deriv (U ε) x
      = deriv (fun y : ℝ => f y x ε) (φ x) * U ε x + R ε x + ε * G ε x)
    (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |R ε x| ≤ L / 2 * (U ε x) ^ 2)
    (hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |G ε x| ≤ C₀)
    (hhu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |U ε x| ≤ 1)
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Differentiable ℝ (U ε))
    (h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |U ε 0| ≤ 1 / 2)
    (hCκ : C₀ ^ 2 / κ₀ ^ 2 ≤ 1 / 16)
    {δ H : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℝ) => U ε x) (fun _ => (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (Set.Icc δ H) := by
  have hevε₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iic_mem_nhds hε₀)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc δ H,
      |U ε x| ≤ Real.sqrt ((1 / 2) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x))
        + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hevε₀, hODE, hR, hG, hhu, hd, h0]
      with ε hε hεε₀ hODE' hR' hG' hhu' hd' h0'
    intro x hx
    have hεpos : 0 < ε := hε
    have h1 : |U ε x| ≤ Real.sqrt ((U ε 0) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x))
        + 4 * C₀ ^ 2 * ε / κ₀ ^ 2) :=
      tikhonov_end_to_end (f := f) (φ := φ) hκ₀ hcoef (U ε) (R ε) (G ε) L C₀ ε
        hεpos hεε₀ (le_trans hεε₀ hε₁) hLk h0' hCκ hd' hODE' hR' hG' hhu' x
        (le_trans hδ.le hx.1)
    have hb : (U ε 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs (U ε 0)]
      nlinarith [abs_nonneg (U ε 0), h0']
    have hmono : (U ε 0) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2
        ≤ (1 / 2 : ℝ) ^ 2 * Real.exp (-(κ₀ / (2 * ε) * x)) + 4 * C₀ ^ 2 * ε / κ₀ ^ 2 := by
      have hep : 0 ≤ Real.exp (-(κ₀ / (2 * ε) * x)) := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right hb hep]
    exact le_trans h1 (Real.sqrt_le_sqrt hmono)
  exact error_tendsto_uniformly hκ₀ hδ hbound
theorem continuous_coefficient_of_continuous_partial {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hd : Continuous (fun q : ℝ × ℝ × ℝ => deriv (fun y : ℝ => f y q.2.1 q.2.2) q.1))
    (hφ : Continuous φ) :
    Continuous (fun p : ℝ × ℝ => deriv (fun y : ℝ => f y p.1 p.2) (φ p.1)) := by
  have hcomp : Continuous (fun p : ℝ × ℝ => (φ p.1, (p.1, p.2))) :=
    (hφ.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd)
  have hcomp' : (fun p : ℝ × ℝ => (φ p.1, (p.1, p.2))) = fun p => (φ p.1, p.1, p.2) := rfl
  rw [hcomp'] at hcomp
  exact hd.comp hcomp
end DiplomP2e
