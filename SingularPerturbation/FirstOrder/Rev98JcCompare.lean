import SingularPerturbation.FirstOrder.Rev97OuterHessian

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace DiplomPhysical.Pullback.Rev98JcCompare
noncomputable def Jc (c : ℝ → ℝ → ℝ → ℝ → ℝ) (p X q t : ℝ) : ℝ :=
  c (p + q) X t 0 - c p X t 0
theorem Jc_diff_identity (c : ℝ → ℝ → ℝ → ℝ → ℝ) (p e X a q t : ℝ) :
    Jc c p X q t - Jc c e a q t
      = (c (p + q) X t 0 - c (e + q) a t 0) - (c p X t 0 - c e a t 0) := by
  unfold Jc
  ring
theorem Jc_diff_bound (c : ℝ → ℝ → ℝ → ℝ → ℝ) (cu : ℝ → ℝ) (p e X a q t C : ℝ)
    (hq : q ≤ 0)
    (hF : ∀ s ∈ Icc q 0,
      HasDerivWithinAt (fun s => c (p + s) X t 0 - c (e + s) a t 0)
        (cu (p + s) - cu (e + s)) (Icc q 0) s)
    (hbound : ∀ s ∈ Icc q 0, |cu (p + s) - cu (e + s)| ≤ C) :
    |Jc c p X q t - Jc c e a q t| ≤ C * |q| := by
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hbound
    (convex_Icc q 0) (show (0 : ℝ) ∈ Icc q 0 by exact ⟨hq, le_rfl⟩)
    (show q ∈ Icc q 0 by exact ⟨le_rfl, hq⟩)
  have hval : (fun s => c (p + s) X t 0 - c (e + s) a t 0) q
      - (fun s => c (p + s) X t 0 - c (e + s) a t 0) 0
      = Jc c p X q t - Jc c e a q t := by
    unfold Jc
    simp only [add_zero]
    ring
  rw [hval] at hMVT
  simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonpos hq] using hMVT
def XSegmentStay (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (t X a ξ : ℝ) : Prop :=
  (∀ s ∈ Icc (Qp ξ t) 0, φp X t + s ∈ Icc P.stateLo P.stateHi) ∧
  (∀ s ∈ Icc (Qp ξ t) 0, φp a t + s ∈ Icc P.stateLo P.stateHi)
end DiplomPhysical.Pullback.Rev98JcCompare
