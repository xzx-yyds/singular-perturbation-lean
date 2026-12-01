import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1A

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem abs_ratio_le_of_ode_within {v ψ R A : ℝ → ℝ} {M₀ M₁ : ℝ} {k : ℕ}
    (hdv : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt v (A s * v s + R s) (Iic 0) s)
    (hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt ψ (A s * ψ s) (Iic 0) s)
    (hRc : ContinuousOn R (Iic 0))
    (hψ0 : ψ 0 ≠ 0) (hψne : ∀ s ∈ Iic (0 : ℝ), ψ s ≠ 0)
    (hM₀ : |v 0| ≤ M₀ * |ψ 0|)
    (hM₁ : 0 ≤ M₁)
    (hR : ∀ s ∈ Iic (0 : ℝ), |R s| ≤ M₁ * (1 + |s|) ^ k * |ψ s|) :
    ∀ ξ ∈ Iic (0 : ℝ), |v ξ| ≤ (M₀ + M₁ * (1 + |ξ|) ^ (k + 1)) * |ψ ξ| := by
  have hZ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt (fun t => v t / ψ t) (R s / ψ s) (Iic 0) s := by
    intro s hs
    have h := (hdv s hs).div (hdψ s hs) (hψne s hs)
    refine h.congr_deriv ?_
    have hψ := hψne s hs
    field_simp
    ring
  have hZat : ∀ s < (0 : ℝ), HasDerivAt (fun t => v t / ψ t) (R s / ψ s) s := by
    intro s hs
    exact (hZ s (mem_Iic.mpr hs.le)).hasDerivAt (Iic_mem_nhds hs)
  have hcont0 : ContinuousWithinAt (fun t => v t / ψ t) (Iic 0) 0 :=
    (hZ 0 (mem_Iic.mpr le_rfl)).continuousWithinAt
  intro ξ hξ
  rcases lt_or_eq_of_le (mem_Iic.mp hξ) with hlt | heq
  ·
    have hint : IntervalIntegrable (fun s => R s / ψ s) volume ξ 0 := by
      have hcontψ : ContinuousOn ψ (Iic 0) := fun s hs => (hdψ s hs).continuousWithinAt
      have hcontRψ : ContinuousOn (fun s => R s / ψ s) (Iic 0) :=
        hRc.div hcontψ hψne
      have hsub : uIcc ξ 0 ⊆ Iic (0 : ℝ) := by
        intro s hs
        rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_Iic.mpr h2
        · linarith
      exact (hcontRψ.mono hsub).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := ξ) (b := 0) hlt
      (fun x hx => hZat x hx.2) hint
      ((hZat ξ hlt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont0.tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) (fun x hx => mem_Iic.mpr hx.le)))

    have hbound : ∀ s ∈ Ι ξ 0, ‖R s / ψ s‖ ≤ M₁ * (1 + |ξ|) ^ k := by
      intro s hs
      rw [uIoc_of_le hlt.le] at hs
      have hs0 : s ≤ 0 := hs.2
      have hsabs : |s| ≤ |ξ| := by
        rw [abs_of_nonpos hs0, abs_of_nonpos hlt.le]
        linarith [hs.1]
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
      have hψpos : 0 < |ψ s| := abs_pos.mpr (hψne s (mem_Iic.mpr hs0))
      have h1 : |R s| / |ψ s| ≤ M₁ * (1 + |s|) ^ k := by
        rw [div_le_iff₀ hψpos]
        exact hR s (mem_Iic.mpr hs0)
      have h2 : (1 + |s|) ^ k ≤ (1 + |ξ|) ^ k :=
        pow_le_pow_left₀ (by linarith [abs_nonneg s]) (by linarith) k
      calc |R s| / |ψ s| ≤ M₁ * (1 + |s|) ^ k := h1
        _ ≤ M₁ * (1 + |ξ|) ^ k := mul_le_mul_of_nonneg_left h2 hM₁
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => R s / ψ s) (C := M₁ * (1 + |ξ|) ^ k) (a := ξ) (b := 0) hbound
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
        refine le_trans (le_of_eq ?_) (le_trans hnorm (le_of_eq ?_))
        · rw [Real.norm_eq_abs]
        · have h0 : |0 - ξ| = |ξ| := by rw [zero_sub, abs_neg]
          rw [h0, abs_of_nonpos hlt.le]
      linarith
    have hψnn : 0 ≤ |ψ ξ| := abs_nonneg _
    calc |v ξ| = |v ξ / ψ ξ| * |ψ ξ| := by
          rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (hψne ξ hξ))]
      _ ≤ (M₀ + |ξ| * (M₁ * (1 + |ξ|) ^ k)) * |ψ ξ| :=
          mul_le_mul_of_nonneg_right hZbound hψnn
      _ ≤ (M₀ + M₁ * (1 + |ξ|) ^ (k + 1)) * |ψ ξ| := by
          refine mul_le_mul_of_nonneg_right ?_ hψnn
          have hξ1 : |ξ| ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
          have hpow : |ξ| * (1 + |ξ|) ^ k ≤ (1 + |ξ|) ^ (k + 1) := by
            rw [pow_succ]
            calc |ξ| * (1 + |ξ|) ^ k ≤ (1 + |ξ|) * (1 + |ξ|) ^ k :=
                  mul_le_mul_of_nonneg_right hξ1 (by positivity)
              _ = (1 + |ξ|) ^ k * (1 + |ξ|) := by ring
          nlinarith [hpow, hM₁]
  ·
    subst heq
    have hψnn : 0 ≤ |ψ 0| := abs_nonneg _
    have hstep : M₀ * |ψ 0| ≤ (M₀ + M₁ * (1 + |(0 : ℝ)|) ^ (k + 1)) * |ψ 0| := by
      have hnn : 0 ≤ M₁ * (1 + |(0 : ℝ)|) ^ (k + 1) := by positivity
      nlinarith [hψnn, hnn]
    exact hM₀.trans hstep
end Rev128SecondOrderBarrier
