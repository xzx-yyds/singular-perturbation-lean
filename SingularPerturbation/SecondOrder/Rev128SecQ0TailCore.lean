import SingularPerturbation.SecondOrder.Rev128SecHalfLineParamC2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
namespace Rev128SecondOrderBarrier
theorem abs_ratio_le_of_ode {v ψ R A : ℝ → ℝ} {M₀ M₁ : ℝ} {k : ℕ}
    (hdv : ∀ s ≤ 0, HasDerivAt v (A s * v s + R s) s)
    (hdψ : ∀ s ≤ 0, HasDerivAt ψ (A s * ψ s) s)
    (hRc : ContinuousOn R (Iic 0))
    (hψ0 : ψ 0 ≠ 0) (hψne : ∀ s ≤ 0, ψ s ≠ 0)
    (hM₀ : |v 0| ≤ M₀ * |ψ 0|)
    (hM₁ : 0 ≤ M₁)
    (hR : ∀ s ≤ 0, |R s| ≤ M₁ * (1 + |s|) ^ k * |ψ s|) :
    ∀ ξ ≤ 0, |v ξ| ≤ (M₀ + M₁ * (1 + |ξ|) ^ (k + 1)) * |ψ ξ| := by

  have hZ : ∀ s ≤ 0, HasDerivAt (fun t => v t / ψ t) (R s / ψ s) s := by
    intro s hs
    have h := (hdv s hs).div (hdψ s hs) (hψne s hs)
    refine h.congr_deriv ?_
    have hψ := hψne s hs
    field_simp
    ring
  intro ξ hξ

  have key : ∀ s ∈ uIcc ξ 0, s ≤ 0 := by
    intro s hs
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · linarith

  have hderiv : ∀ s ∈ uIcc ξ 0, HasDerivAt (fun t => v t / ψ t) (R s / ψ s) s :=
    fun s hs => hZ s (key s hs)
  have hcontψ : ContinuousOn ψ (uIcc ξ 0) :=
    fun s hs => ((hdψ s (key s hs)).continuousAt).continuousWithinAt
  have hcontR : ContinuousOn R (uIcc ξ 0) := hRc.mono (fun s hs => key s hs)
  have hZcont : ContinuousOn (fun s => R s / ψ s) (uIcc ξ 0) :=
    hcontR.div hcontψ (fun s hs => hψne s (key s hs))
  have hInt : IntervalIntegrable (fun s => R s / ψ s) volume ξ 0 := hZcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt

  have hbound : ∀ s ∈ Ι ξ 0, ‖R s / ψ s‖ ≤ M₁ * (1 + |ξ|) ^ k := by
    intro s hs
    rw [uIoc_of_le hξ] at hs
    have hs0 : s ≤ 0 := hs.2
    have hsabs : |s| ≤ |ξ| := by
      rw [abs_of_nonpos hs0, abs_of_nonpos hξ]
      linarith [hs.1]
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
    have hψpos : 0 < |ψ s| := abs_pos.mpr (hψne s hs0)
    have h1 : |R s| / |ψ s| ≤ M₁ * (1 + |s|) ^ k := by
      rw [div_le_iff₀ hψpos]
      calc |R s| ≤ M₁ * (1 + |s|) ^ k * |ψ s| := hR s hs0
        _ = M₁ * (1 + |s|) ^ k * |ψ s| := rfl
    have h2 : (1 + |s|) ^ k ≤ (1 + |ξ|) ^ k := by
      exact pow_le_pow_left₀ (by linarith [abs_nonneg s]) (by linarith) k
    calc |R s| / |ψ s| ≤ M₁ * (1 + |s|) ^ k := h1
      _ ≤ M₁ * (1 + |ξ|) ^ k := by
          apply mul_le_mul_of_nonneg_left h2 hM₁
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound

  have hsplit : v ξ / ψ ξ = v 0 / ψ 0 - ∫ s in ξ..0, R s / ψ s := by
    have := hFTC
    field_simp at this ⊢
    linarith [this]
  have hZbound : |v ξ / ψ ξ| ≤ M₀ + |ξ| * (M₁ * (1 + |ξ|) ^ k) := by
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have h1 : |v 0 / ψ 0| ≤ M₀ := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hψ0)]
      simpa only [mul_comm] using hM₀
    have h2 : |∫ s in ξ..0, R s / ψ s| ≤ M₁ * (1 + |ξ|) ^ k * |ξ| := by
      refine hnorm.trans_eq ?_
      have h0 : |0 - ξ| = |ξ| := by rw [zero_sub, abs_neg]
      rw [h0, abs_of_nonpos hξ]
    linarith

  have hψnn : 0 ≤ |ψ ξ| := abs_nonneg _
  calc |v ξ| = |v ξ / ψ ξ| * |ψ ξ| := by
        rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (hψne ξ hξ))]
    _ ≤ (M₀ + |ξ| * (M₁ * (1 + |ξ|) ^ k)) * |ψ ξ| := by
        apply mul_le_mul_of_nonneg_right hZbound hψnn
    _ ≤ (M₀ + M₁ * (1 + |ξ|) ^ (k + 1)) * |ψ ξ| := by
        apply mul_le_mul_of_nonneg_right _ hψnn
        have hξ1 : |ξ| ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
        have hpow : |ξ| * (1 + |ξ|) ^ k ≤ (1 + |ξ|) ^ (k + 1) := by
          rw [pow_succ]
          calc |ξ| * (1 + |ξ|) ^ k ≤ (1 + |ξ|) * (1 + |ξ|) ^ k := by
                apply mul_le_mul_of_nonneg_right hξ1 (by positivity)
            _ = (1 + |ξ|) ^ k * (1 + |ξ|) := by ring
        nlinarith [hpow, hM₁]
theorem pow_mul_exp_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ k * Real.exp (-κ * t) ≤ C * Real.exp (-(κ / 2) * t) := by
  have hκne : κ ≠ 0 := ne_of_gt hκ
  refine ⟨2 ^ k * (1 + (Nat.factorial k : ℝ) * (2 / κ) ^ k), by positivity, fun t ht => ?_⟩

  have hstep : t ^ k ≤ (Nat.factorial k : ℝ) * (2 / κ) ^ k * Real.exp (κ / 2 * t) := by
    have hx : 0 ≤ κ / 2 * t := by positivity
    have h1 : (κ / 2 * t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (κ / 2 * t) :=
      Real.pow_div_factorial_le_exp (x := κ / 2 * t) hx k
    have hk : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hmul : (κ / 2 * t) ^ k = (κ / 2) ^ k * t ^ k := mul_pow _ _ _
    have hsplit : (κ / 2 : ℝ) ^ k = κ ^ k / 2 ^ k := by
      rw [div_pow]
    rw [hmul, div_le_iff₀ hk] at h1

    have h2 : (κ / 2 : ℝ) ^ k * t ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (κ / 2 * t) := by
      linarith [h1]
    have h3 : (0 : ℝ) < (κ / 2) ^ k := by positivity
    have h4 : t ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (κ / 2 * t) / (κ / 2) ^ k := by
      rw [le_div_iff₀ h3]; linarith [h2]
    refine h4.trans_eq ?_
    have hInv : (2 : ℝ) / κ = (κ / 2)⁻¹ := by field_simp
    rw [hInv, inv_pow]
    field_simp

  have hone : (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
    have hmax : 1 + t ≤ 2 * max 1 t := by
      rcases le_total t 1 with h | h
      · have : max 1 t = 1 := max_eq_left h
        rw [this]; linarith
      · have : max 1 t = t := max_eq_right h
        rw [this]; linarith
    have h1 : (1 + t) ^ k ≤ (2 * max 1 t) ^ k := pow_le_pow_left₀ (by linarith) hmax k
    have h2 : (2 * max 1 t) ^ k = 2 ^ k * (max 1 t) ^ k := mul_pow 2 (max 1 t) k
    have h3 : (max 1 t) ^ k ≤ 1 + t ^ k := by
      rcases le_total t 1 with h | h
      · have : max 1 t = 1 := max_eq_left h
        rw [this]
        simp only [one_pow]
        nlinarith [pow_nonneg ht k]
      · have : max 1 t = t := max_eq_right h
        rw [this]
        nlinarith [pow_nonneg ht k]
    calc (1 + t) ^ k ≤ 2 ^ k * (max 1 t) ^ k := h2 ▸ h1
      _ ≤ 2 ^ k * (1 + t ^ k) := mul_le_mul_of_nonneg_left h3 (by positivity)

  have hexp : -κ * t = -(κ / 2) * t + -(κ / 2) * t := by ring
  have hkey : Real.exp (κ / 2 * t) * Real.exp (-(κ / 2) * t) = 1 := by
    rw [← Real.exp_add]
    have hz : κ / 2 * t + -(κ / 2) * t = 0 := by ring
    rw [hz, Real.exp_zero]
  set C₁ : ℝ := (Nat.factorial k : ℝ) * (2 / κ) ^ k with hC₁def
  have hC₁nn : 0 ≤ C₁ := by
    rw [hC₁def]; positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (κ / 2 * t) := Real.one_le_exp (by positivity)
  have hA : (1 + t) ^ k ≤ 2 ^ k * (1 + C₁) * Real.exp (κ / 2 * t) := by
    have h4 : t ^ k ≤ C₁ * Real.exp (κ / 2 * t) := hstep
    have h5 : 1 + t ^ k ≤ (1 + C₁) * Real.exp (κ / 2 * t) := by
      have e1 : (1 + C₁) * Real.exp (κ / 2 * t)
          = Real.exp (κ / 2 * t) + C₁ * Real.exp (κ / 2 * t) := by ring
      nlinarith [h4, hexp1, hC₁nn, Real.exp_pos (κ / 2 * t)]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith [hone, h5, h2k]
  rw [hexp, Real.exp_add]
  have hX : (0 : ℝ) < Real.exp (-(κ / 2) * t) := Real.exp_pos _
  calc (1 + t) ^ k * (Real.exp (-(κ / 2) * t) * Real.exp (-(κ / 2) * t))
      ≤ (2 ^ k * (1 + C₁) * Real.exp (κ / 2 * t))
          * (Real.exp (-(κ / 2) * t) * Real.exp (-(κ / 2) * t)) := by
        apply mul_le_mul_of_nonneg_right hA (by positivity)
    _ = 2 ^ k * (1 + C₁) * (Real.exp (κ / 2 * t) * Real.exp (-(κ / 2) * t))
          * Real.exp (-(κ / 2) * t) := by ring
    _ = 2 ^ k * (1 + C₁) * Real.exp (-(κ / 2) * t) := by rw [hkey]; ring
theorem pow_mul_exp_abs_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      (1 + |ξ|) ^ k * Real.exp (-κ * |ξ|) ≤ C * Real.exp (-(κ / 2) * |ξ|) := by
  obtain ⟨C, hC, h⟩ := pow_mul_exp_le hκ k
  exact ⟨C, hC, fun ξ => h |ξ| (abs_nonneg ξ)⟩
end Rev128SecondOrderBarrier
