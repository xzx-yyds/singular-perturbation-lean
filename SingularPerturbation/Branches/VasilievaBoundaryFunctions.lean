import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology
namespace DiplomP2g
noncomputable def ybar1 (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv φ x - deriv (fun e : ℝ => f (φ x) x e) 0) /
    deriv (fun y : ℝ => f y x 0) (φ x)
theorem ybar1_spec (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (hfy : deriv (fun y : ℝ => f y x 0) (φ x) ≠ 0) :
    deriv (fun y : ℝ => f y x 0) (φ x) * ybar1 f φ x
      + deriv (fun e : ℝ => f (φ x) x e) 0 = deriv φ x := by
  unfold ybar1
  field_simp [hfy]
  ring
theorem boundary_zero_order_iff (f : ℝ → ℝ → ℝ → ℝ) (φ Q : ℝ → ℝ) (y0 : ℝ) :
    ((∀ ξ, HasDerivAt (fun s => φ 0 + Q s) (f (φ 0 + Q ξ) 0 0) ξ) ∧ φ 0 + Q 0 = y0)
      ↔ ((∀ ξ, HasDerivAt Q (f (φ 0 + Q ξ) 0 0) ξ) ∧ Q 0 = y0 - φ 0) := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun ξ => ?_, by linarith⟩
    have h' : HasDerivAt (fun s => φ 0 + Q s) (f (φ 0 + Q ξ) 0 0) ξ := h ξ
    have h2 := h'.sub_const (φ 0)
    convert h2 using 1
    · ext s
      ring
  · rintro ⟨h, h0⟩
    exact ⟨fun ξ => (h ξ).const_add (φ 0), by linarith⟩
theorem composite_initial_first_order (yb0 yb1 P0 P1 y0 ε : ℝ)
    (h0 : yb0 + P0 = y0) (h1 : yb1 + P1 = 0) :
    yb0 + ε * yb1 + P0 + ε * P1 = y0 := by
  have : yb0 + ε * yb1 + P0 + ε * P1 = (yb0 + P0) + ε * (yb1 + P1) := by ring
  rw [this, h0, h1, mul_zero, add_zero]
theorem boundary_layer_decay (Q a : ℝ → ℝ) (κ : ℝ) (_hκ : 0 < κ)
    (hderiv : ∀ ξ, 0 ≤ ξ → HasDerivAt Q (a ξ * Q ξ) ξ)
    (ha : ∀ ξ, 0 ≤ ξ → a ξ ≤ -κ) :
    ∀ ξ, 0 ≤ ξ → |Q ξ| ≤ |Q 0| * Real.exp (-κ * ξ) := by
  have hsq : ∀ ξ, 0 ≤ ξ → HasDerivAt (fun s : ℝ => (Q s) ^ 2) (2 * (a ξ * Q ξ) * Q ξ) ξ := by
    intro ξ hξ
    have h := (hderiv ξ hξ).pow 2
    convert h using 1
    ring
  set w : ℝ → ℝ := fun s => Real.exp (2 * κ * s) * (Q s) ^ 2 with hwdef
  have hwderiv : ∀ ξ, 0 ≤ ξ →
      HasDerivAt w (Real.exp (2 * κ * ξ) * (2 * κ * (Q ξ) ^ 2 + 2 * (a ξ * Q ξ) * Q ξ)) ξ := by
    intro ξ hξ
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * κ * s)) (Real.exp (2 * κ * ξ) * (2 * κ)) ξ := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * κ * s) (2 * κ) ξ := by
        convert (hasDerivAt_id ξ).const_mul (2 * κ) using 1 <;> simp
      convert hlin.exp using 1
    have h := hexp.mul (hsq ξ hξ)
    have hval : Real.exp (2 * κ * ξ) * (2 * κ) * (Q ξ) ^ 2
          + Real.exp (2 * κ * ξ) * (2 * (a ξ * Q ξ) * Q ξ)
        = Real.exp (2 * κ * ξ) * (2 * κ * (Q ξ) ^ 2 + 2 * (a ξ * Q ξ) * Q ξ) := by
      ring
    rwa [hval] at h
  have hle : ∀ ξ, 0 < ξ → deriv w ξ ≤ 0 := by
    intro ξ hξ
    rw [(hwderiv ξ hξ.le).deriv]
    have hmul : a ξ * (Q ξ) ^ 2 ≤ -κ * (Q ξ) ^ 2 :=
      mul_le_mul_of_nonneg_right (ha ξ hξ.le) (sq_nonneg (Q ξ))
    have hsum : 2 * κ * (Q ξ) ^ 2 + 2 * (a ξ * Q ξ) * Q ξ ≤ 0 := by
      nlinarith [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum
  have hcont : ContinuousOn w (Set.Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact (hwderiv 0 le_rfl).continuousAt.continuousWithinAt
    · exact (hwderiv x hxpos.le).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ w (interior (Set.Ici 0)) := by
    intro x hx
    have hx' : 0 < x := by simpa using hx
    exact (hwderiv x hx'.le).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn w (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff
      (fun x hx => by
        have hx' : 0 < x := by simpa using hx
        exact hle x hx')
  intro ξ hξ
  have hwle : w ξ ≤ w 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ) hξ
  have hw0 : w 0 = (Q 0) ^ 2 := by
    simp [hwdef]
  have hmul : Real.exp (2 * κ * ξ) * (Q ξ) ^ 2 ≤ (Q 0) ^ 2 := by
    simpa [hwdef, hw0] using hwle
  have hexp_pos : 0 < Real.exp (2 * κ * ξ) := Real.exp_pos _
  have hsquare : (Q ξ) ^ 2 ≤ (Q 0) ^ 2 * Real.exp (-(2 * κ * ξ)) := by
    have h1 : (Q ξ) ^ 2 * Real.exp (2 * κ * ξ) ≤ (Q 0) ^ 2 := by
      calc (Q ξ) ^ 2 * Real.exp (2 * κ * ξ) = Real.exp (2 * κ * ξ) * (Q ξ) ^ 2 := by ring
        _ ≤ (Q 0) ^ 2 := hmul
    have h2 : (Q 0) ^ 2 * Real.exp (-(2 * κ * ξ)) = (Q 0) ^ 2 / Real.exp (2 * κ * ξ) := by
      rw [Real.exp_neg]
      ring
    rw [h2]
    exact (le_div_iff₀ hexp_pos).mpr h1
  have hexp_sq : (Real.exp (-κ * ξ)) ^ 2 = Real.exp (-(2 * κ * ξ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hgoal : (Q ξ) ^ 2 ≤ (|Q 0| * Real.exp (-κ * ξ)) ^ 2 := by
    rw [mul_pow, sq_abs, hexp_sq]
    exact hsquare
  have h := (sq_le_sq).mp hgoal
  rwa [abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] at h
end DiplomP2g
