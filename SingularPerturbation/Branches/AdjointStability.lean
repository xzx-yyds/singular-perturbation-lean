import SingularPerturbation.MathlibBridge

open Real
open scoped Topology
namespace DiplomP2c
theorem hasDerivAt_pow_two {u : ℝ → ℝ} {f : ℝ → ℝ} {s : ℝ} (h : HasDerivAt u (f s) s) :
    HasDerivAt (fun x : ℝ => u x ^ 2) (2 * u s * f s) s := by
  have hp := h.pow 2
  rw [show u ^ 2 = fun x : ℝ => u x ^ 2 from rfl] at hp
  convert hp using 1
  ring
theorem linearization_bound {f : ℝ → ℝ} {φ0 δ κ : ℝ}
    (hf0 : f φ0 = 0) (hdiff : Differentiable ℝ f)
    (hlinear : ∀ t : ℝ, |t - φ0| < δ → deriv f t ≤ -κ)
    {y : ℝ} (hy : |y - φ0| < δ) :
    f y * (y - φ0) ≤ -κ * (y - φ0) ^ 2 := by
  by_cases h : y = φ0
  · subst h
    simp [hf0]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    ·
      obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope f hlt
        (hdiff.continuous.continuousOn) (hdiff.differentiableOn)
      have hy' : φ0 - y < δ := by linarith [(abs_lt.mp hy).1]
      have hcd : |c - φ0| < δ := by
        rw [abs_of_neg (by linarith [hc.2])]
        linarith [hc.1, hy']
      have hcκ : deriv f c ≤ -κ := hlinear c hcd
      have hne : φ0 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hfeq : f y = deriv f c * (y - φ0) := by
        rw [hcs, hf0]
        field_simp [hne]
        ring
      rw [hfeq]
      nlinarith [hcκ, sq_nonneg (y - φ0)]
    ·
      obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope f hgt
        (hdiff.continuous.continuousOn) (hdiff.differentiableOn)
      have hcd : |c - φ0| < δ := by
        rw [abs_of_pos (by linarith [hc.1])]
        linarith [hc.2, (abs_lt.mp hy).2]
      have hcκ : deriv f c ≤ -κ := hlinear c hcd
      have hne : y - φ0 ≠ 0 := sub_ne_zero.mpr h
      have hfeq : f y = deriv f c * (y - φ0) := by
        rw [hcs, hf0]
        field_simp [hne]
        ring
      rw [hfeq]
      nlinarith [hcκ, sq_nonneg (y - φ0)]
theorem adjoint_exponential_decay {f z : ℝ → ℝ} {φ0 δ κ : ℝ}
    (hf0 : f φ0 = 0) (hdiff : Differentiable ℝ f)
    (hlinear : ∀ t : ℝ, |t - φ0| < δ → deriv f t ≤ -κ)
    (hz : ∀ ξ : ℝ, HasDerivAt z (f (z ξ)) ξ)
    (hstay : ∀ ξ : ℝ, 0 ≤ ξ → |z ξ - φ0| < δ) :
    ∀ ξ : ℝ, 0 ≤ ξ → |z ξ - φ0| ≤ |z 0 - φ0| * Real.exp (-(κ * ξ)) := by

  have hV : ∀ ξ : ℝ, HasDerivAt (fun u : ℝ => (z u - φ0) ^ 2)
      (2 * (z ξ - φ0) * f (z ξ)) ξ := by
    intro ξ
    exact hasDerivAt_pow_two (u := fun u : ℝ => z u - φ0)
      (f := fun u : ℝ => f (z u)) (s := ξ) ((hz ξ).sub_const φ0)

  have hVbound : ∀ ξ : ℝ, 0 ≤ ξ →
      2 * (z ξ - φ0) * f (z ξ) ≤ -2 * κ * (z ξ - φ0) ^ 2 := by
    intro ξ hξ
    have hb := linearization_bound hf0 hdiff hlinear (hstay ξ hξ)
    nlinarith [hb]

  have hW : ∀ ξ : ℝ, HasDerivAt (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u))
      ((2 * (z ξ - φ0) * f (z ξ)) * Real.exp (2 * κ * ξ)
        + (z ξ - φ0) ^ 2 * (Real.exp (2 * κ * ξ) * (2 * κ))) ξ := by
    intro ξ
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (2 * κ * u))
        (Real.exp (2 * κ * ξ) * (2 * κ)) ξ := by
      have hlin : HasDerivAt (fun u : ℝ => 2 * κ * u) (2 * κ) ξ := by
        simpa [mul_comm] using (hasDerivAt_id ξ).const_mul (2 * κ)
      exact hlin.exp
    have hmul := (hV ξ).mul hexp
    rw [show (fun u : ℝ => (z u - φ0) ^ 2) * (fun u : ℝ => Real.exp (2 * κ * u))
        = fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u) from rfl] at hmul
    exact hmul
  have hWnonpos : ∀ ξ ∈ interior (Set.Ici (0 : ℝ)),
      deriv (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u)) ξ ≤ 0 := by
    intro ξ hξ
    rw [interior_Ici] at hξ
    have hb := hVbound ξ hξ.le
    have hderiv := (hW ξ).deriv
    rw [hderiv]
    have hexp : 0 < Real.exp (2 * κ * ξ) := Real.exp_pos _
    nlinarith [hb, hexp]
  have hWall : Differentiable ℝ (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u)) :=
    fun ξ => (hW ξ).differentiableAt
  have hWcont : ContinuousOn (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u))
      (Set.Ici (0 : ℝ)) := hWall.continuous.continuousOn
  have hWdiff : DifferentiableOn ℝ (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u))
      (interior (Set.Ici (0 : ℝ))) := hWall.differentiableOn
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hWcont hWdiff hWnonpos
  intro ξ hξ
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ) hξ

  have hW0 : (fun u : ℝ => (z u - φ0) ^ 2 * Real.exp (2 * κ * u)) 0
      = (z 0 - φ0) ^ 2 := by
    simp
  rw [hW0] at hle
  simp only at hle
  have hexp : 0 < Real.exp (2 * κ * ξ) := Real.exp_pos _
  have hVle : (z ξ - φ0) ^ 2 ≤ (z 0 - φ0) ^ 2 * Real.exp (-(2 * κ * ξ)) := by
    have hdiv : (z ξ - φ0) ^ 2 ≤ (z 0 - φ0) ^ 2 / Real.exp (2 * κ * ξ) :=
      (le_div_iff₀ hexp).mpr hle
    rwa [div_eq_mul_inv, ← Real.exp_neg] at hdiv

  have hexp_sq : Real.exp (-(2 * κ * ξ)) = (Real.exp (-(κ * ξ))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hrhs : (z 0 - φ0) ^ 2 * Real.exp (-(2 * κ * ξ))
      = (|z 0 - φ0| * Real.exp (-(κ * ξ))) ^ 2 := by
    rw [hexp_sq, mul_pow, sq_abs]
  have hsq : (z ξ - φ0) ^ 2 ≤ (|z 0 - φ0| * Real.exp (-(κ * ξ))) ^ 2 := by
    rw [← hrhs]
    exact hVle
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
theorem exists_delta_kappa_of_deriv_neg {f : ℝ → ℝ} {φ0 : ℝ}
    (hderiv : deriv f φ0 < 0) (hcont : ContinuousAt (deriv f) φ0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t - φ0| < δ → deriv f t ≤ -κ := by
  have hhalf : deriv f φ0 < deriv f φ0 / 2 := by linarith
  have hnhds : Set.Iio (deriv f φ0 / 2) ∈ 𝓝 (deriv f φ0) := Iio_mem_nhds hhalf
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont hnhds)
  refine ⟨δ, hδpos, -(deriv f φ0 / 2), by linarith, ?_⟩
  intro t ht
  have htd : dist t φ0 < δ := by rwa [Real.dist_eq]
  have hmem : deriv f t < deriv f φ0 / 2 := hδ htd
  linarith
theorem adjoint_exponential_decay_of_deriv_neg {f : ℝ → ℝ} {φ0 : ℝ}
    (hf0 : f φ0 = 0) (hdiff : Differentiable ℝ f)
    (hderiv : deriv f φ0 < 0) (hcont : ContinuousAt (deriv f) φ0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ (z : ℝ → ℝ),
      (∀ ξ : ℝ, HasDerivAt z (f (z ξ)) ξ) →
      (∀ ξ : ℝ, 0 ≤ ξ → |z ξ - φ0| < δ) →
      ∀ ξ : ℝ, 0 ≤ ξ → |z ξ - φ0| ≤ |z 0 - φ0| * Real.exp (-(κ * ξ)) := by
  obtain ⟨δ, hδpos, κ, hκpos, hlin⟩ := exists_delta_kappa_of_deriv_neg hderiv hcont
  refine ⟨δ, hδpos, κ, hκpos, ?_⟩
  intro z hz hstay
  exact adjoint_exponential_decay hf0 hdiff hlin hz hstay
end DiplomP2c
