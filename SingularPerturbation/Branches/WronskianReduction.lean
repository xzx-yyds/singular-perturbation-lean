import SingularPerturbation.MathlibBridge

open Real MeasureTheory
open scoped Topology intervalIntegral
namespace DiplomP2m
theorem charged_identity
    (Q Q' Q'' Phi Phi' Phi'' S a : ℝ → ℝ) (x : ℝ)
    (hQ : HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' (Q'' x) x)
    (hPhi : HasDerivAt Phi (Phi' x) x) (hPhi' : HasDerivAt Phi' (Phi'' x) x)
    (hhom : Phi'' x = a x * Phi x)
    (heq : Q'' x - a x * Q x = S x) :
    HasDerivAt (fun y => Q' y * Phi y - Q y * Phi' y) (Phi x * S x) x := by
  have h1 : HasDerivAt (fun y => Q' y * Phi y)
      (Q'' x * Phi x + Q' x * Phi' x) x := hQ'.mul hPhi
  have h2 : HasDerivAt (fun y => Q y * Phi' y)
      (Q' x * Phi' x + Q x * Phi'' x) x := hQ.mul hPhi'
  have h := h1.sub h2
  convert h using 1
  rw [hhom]
  have hmul : Phi x * (Q'' x - a x * Q x) = Phi x * S x := by rw [heq]
  ring_nf at hmul ⊢
  linarith
theorem reduced_derivative (Phi Phi' _Phi'' _z z' z'' : ℝ → ℝ) (x : ℝ)
    (hPhi : HasDerivAt Phi (Phi' x) x) (hz : HasDerivAt z' (z'' x) x) :
    HasDerivAt (fun y => z' y * (Phi y) ^ 2)
      (z'' x * (Phi x) ^ 2 + z' x * (2 * Phi x * Phi' x)) x := by
  have hsq : HasDerivAt (fun y => (Phi y) ^ 2) (2 * Phi x * Phi' x) x := by
    have h := hPhi.pow 2
    convert h using 1
    ring
  have h := hz.mul hsq
  convert h using 1
theorem reduced_equation
    (Q Q' Q'' Phi Phi' Phi'' z z' z'' S a : ℝ → ℝ) (x : ℝ)
    (hQeq : Q'' x - a x * Q x = S x)
    (hhom : Phi'' x = a x * Phi x)
    (hQz : Q x = Phi x * z x)
    (_hQ'z : Q' x = Phi' x * z x + Phi x * z' x)
    (hQ''z : Q'' x = Phi'' x * z x + 2 * Phi' x * z' x + Phi x * z'' x) :
    2 * Phi x * Phi' x * z' x + (Phi x) ^ 2 * z'' x = Phi x * S x := by
  have h1 : Q'' x - a x * Q x
      = (Phi'' x - a x * Phi x) * z x + (2 * Phi' x * z' x + Phi x * z'' x) := by
    rw [hQz, hQ''z]
    ring
  rw [hhom, sub_self, zero_mul, zero_add] at h1
  have h2 : 2 * Phi' x * z' x + Phi x * z'' x = S x := by linarith [h1, hQeq]
  linear_combination (Phi x) * h2
theorem second_order_from_reduced
    (Q _Q' Q'' Phi Phi' Phi'' z z' z'' S a : ℝ → ℝ) (x : ℝ)
    (hPhi_ne : Phi x ≠ 0)
    (hhom : Phi'' x = a x * Phi x)
    (hQz : Q x = Phi x * z x)
    (hQ''z : Q'' x = Phi'' x * z x + 2 * Phi' x * z' x + Phi x * z'' x)
    (hred : 2 * Phi x * Phi' x * z' x + (Phi x) ^ 2 * z'' x = Phi x * S x) :
    Q'' x - a x * Q x = S x := by
  have h : Q'' x - a x * Q x
      = (Phi'' x - a x * Phi x) * z x + (2 * Phi' x * z' x + Phi x * z'' x) := by
    rw [hQz, hQ''z]
    ring
  rw [hhom, sub_self, zero_mul, zero_add] at h
  have h2 : 2 * Phi' x * z' x + Phi x * z'' x = S x := by
    have := hred
    field_simp [hPhi_ne] at this ⊢
    linarith
  linarith [h, h2]
theorem integral_representation
    (Phi S : ℝ → ℝ) (a c : ℝ) (_hPhi_ne : ∀ y, Phi y ≠ 0)
    (hcont : Continuous (fun y => Phi y * S y))
    (hquot_cont : Continuous (fun y =>
      (∫ s in a..y, Phi s * S s) / (Phi y) ^ 2)) :
    (∀ x, HasDerivAt (fun y => ∫ s in a..y, Phi s * S s) (Phi x * S x) x) ∧
    (∀ x, HasDerivAt
      (fun y => c + ∫ η in a..y, (∫ s in a..η, Phi s * S s) / (Phi η) ^ 2)
      ((∫ s in a..x, Phi s * S s) / (Phi x) ^ 2) x) := by
  constructor
  · intro x
    have hint : IntervalIntegrable (fun y => Phi y * S y) volume a x :=
      hcont.intervalIntegrable a x
    have hmeas : StronglyMeasurableAtFilter (fun y => Phi y * S y) (𝓝 x) volume :=
      hcont.stronglyMeasurableAtFilter volume (𝓝 x)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
  · intro x
    have hint : IntervalIntegrable
        (fun y => (∫ s in a..y, Phi s * S s) / (Phi y) ^ 2) volume a x :=
      hquot_cont.intervalIntegrable a x
    have hmeas : StronglyMeasurableAtFilter
        (fun y => (∫ s in a..y, Phi s * S s) / (Phi y) ^ 2) (𝓝 x) volume :=
      hquot_cont.stronglyMeasurableAtFilter volume (𝓝 x)
    have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hquot_cont.continuousAt
    exact h.const_add c
end DiplomP2m
