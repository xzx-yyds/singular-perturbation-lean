import SingularPerturbation.MathlibBridge

open Real
namespace DiplomP2o
noncomputable def ybar2 (f : ℝ → ℝ → ℝ → ℝ) (φ y1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv y1 x
      - (1 / 2) * iteratedDeriv 2 (fun y => f y x 0) (φ x) * (y1 x) ^ 2
      - deriv (fun e => deriv (fun y => f y x e) (φ x)) 0 * y1 x
      - (1 / 2) * iteratedDeriv 2 (fun e => f (φ x) x e) 0)
    / deriv (fun y => f y x 0) (φ x)
theorem ybar2_spec (f : ℝ → ℝ → ℝ → ℝ) (φ y1 : ℝ → ℝ) (x : ℝ)
    (hfy : deriv (fun y => f y x 0) (φ x) ≠ 0) :
    deriv (fun y => f y x 0) (φ x) * ybar2 f φ y1 x
      + (1 / 2) * iteratedDeriv 2 (fun y => f y x 0) (φ x) * (y1 x) ^ 2
      + deriv (fun e => deriv (fun y => f y x e) (φ x)) 0 * y1 x
      + (1 / 2) * iteratedDeriv 2 (fun e => f (φ x) x e) 0
      = deriv y1 x := by
  unfold ybar2
  field_simp [hfy]
  ring
theorem regular_residual_order_two
    (f : ℝ → ℝ → ℝ → ℝ) (φ y1 y2 : ℝ → ℝ) (x : ℝ) (R : ℝ → ℝ)
    (hφ : DifferentiableAt ℝ φ x) (hy1 : DifferentiableAt ℝ y1 x)
    (hy2 : DifferentiableAt ℝ y2 x)
    (h0 : f (φ x) x 0 = 0)
    (h1 : deriv φ x = deriv (fun y => f y x 0) (φ x) * y1 x
      + deriv (fun e => f (φ x) x e) 0)
    (h2 : deriv y1 x = deriv (fun y => f y x 0) (φ x) * y2 x
      + (1 / 2) * iteratedDeriv 2 (fun y => f y x 0) (φ x) * (y1 x) ^ 2
      + deriv (fun e => deriv (fun y => f y x e) (φ x)) 0 * y1 x
      + (1 / 2) * iteratedDeriv 2 (fun e => f (φ x) x e) 0)
    (hT : ∀ ε : ℝ,
      f (φ x + ε * y1 x + ε ^ 2 * y2 x) x ε
        = f (φ x) x 0
          + ε * (deriv (fun y => f y x 0) (φ x) * y1 x
              + deriv (fun e => f (φ x) x e) 0)
          + ε ^ 2 * (deriv (fun y => f y x 0) (φ x) * y2 x
              + (1 / 2) * iteratedDeriv 2 (fun y => f y x 0) (φ x) * (y1 x) ^ 2
              + deriv (fun e => deriv (fun y => f y x e) (φ x)) 0 * y1 x
              + (1 / 2) * iteratedDeriv 2 (fun e => f (φ x) x e) 0)
          + R ε) :
    ∀ ε : ℝ,
      ε * deriv (fun z => φ z + ε * y1 z + ε ^ 2 * y2 z) x
        - f (φ x + ε * y1 x + ε ^ 2 * y2 x) x ε
        = ε ^ 3 * deriv y2 x - R ε := by
  intro ε
  have hd : HasDerivAt (fun z => φ z + ε * y1 z + ε ^ 2 * y2 z)
      (deriv φ x + ε * deriv y1 x + ε ^ 2 * deriv y2 x) x := by
    have h1' : HasDerivAt (fun z => φ z + ε * y1 z)
        (deriv φ x + ε * deriv y1 x) x :=
      hφ.hasDerivAt.add (hy1.hasDerivAt.const_mul ε)
    have h2' : HasDerivAt (fun z => ε ^ 2 * y2 z) (ε ^ 2 * deriv y2 x) x :=
      hy2.hasDerivAt.const_mul (ε ^ 2)
    have h := h1'.add h2'
    convert h using 1
  rw [hd.deriv, hT ε, h0, h1, h2]
  ring
theorem regular_order_solvable (a h : ℝ) (ha : a ≠ 0) :
    ∃! y : ℝ, a * y = h := by
  refine ⟨h / a, ?_, ?_⟩
  · field_simp [ha]
  · intro y hy
    have hy' : y * a = h := by rwa [mul_comm] at hy
    exact (eq_div_iff ha).mpr hy'
