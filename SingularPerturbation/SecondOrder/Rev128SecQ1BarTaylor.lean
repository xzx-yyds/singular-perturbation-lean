import SingularPerturbation.SecondOrder.Rev128SecQ1BarScalars

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem abs_sub_slope_taylor_three_between {f f' f'' f''' : ℝ → ℝ} {a b c C : ℝ}
    (hcont : ContinuousOn f (Icc (min a b) (max a b)))
    (hcont' : ContinuousOn f' (Icc (min a b) (max a b)))
    (hcont'' : ContinuousOn f'' (Icc (min a b) (max a b)))
    (hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f' (f'' x) x)
    (hd'' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f'' (f''' x) x)
    (hC : ∀ x ∈ Ioo (min a b) (max a b), |f''' x - c| ≤ C) :
    |f b - f a - (b - a) * f' a - (b - a) ^ 2 / 2 * f'' a - (b - a) ^ 3 / 6 * c| ≤
      C * (max a b - min a b) ^ 3 := by
  let ψ : ℝ → ℝ := fun y => f' y - f' a - (y - a) * f'' a - (y - a) ^ 2 / 2 * c
  let φ : ℝ → ℝ := fun y => f y - f a - (y - a) * f' a - (y - a) ^ 2 / 2 * f'' a -
    (y - a) ^ 3 / 6 * c
  have hψ : ∀ y ∈ Ioo (min a b) (max a b), |ψ y| ≤ C * (max a b - min a b) ^ 2 := by
    intro y hy
    have hsub : Ioo (min a y) (max a y) ⊆ Ioo (min a b) (max a b) := by
      intro z hz
      exact ⟨lt_of_le_of_lt (le_min (min_le_left _ _) hy.1.le) hz.1,
        hz.2.trans_le (max_le (le_max_left _ _) hy.2.le)⟩
    have hc : ContinuousOn f' (Icc (min a y) (max a y)) := by
      apply hcont'.mono
      intro z hz
      exact ⟨(le_min (min_le_left _ _) hy.1.le).trans hz.1,
        hz.2.trans (max_le (le_max_left _ _) hy.2.le)⟩
    have hc'' : ContinuousOn f'' (Icc (min a y) (max a y)) := by
      apply hcont''.mono
      intro z hz
      exact ⟨(le_min (min_le_left _ _) hy.1.le).trans hz.1,
        hz.2.trans (max_le (le_max_left _ _) hy.2.le)⟩
    have H := abs_sub_slope_taylor_two_between (f := f') (f' := f'') (f'' := f''')
      (a := a) (b := y) (c := c) (C := C) hc hc''
      (fun z hz => hd' z (hsub hz)) (fun z hz => hd'' z (hsub hz)) (fun z hz => hC z (hsub hz))
    have hnon : 0 ≤ C := by
      by_cases he : min a b = max a b
      · exact False.elim ((ne_of_lt (hy.1.trans hy.2)) he)
      · have hlt : min a b < max a b := lt_of_le_of_ne min_le_max he
        have hm' : (min a b + max a b) / 2 ∈ Ioo (min a b) (max a b) := by
          constructor <;> linarith
        exact le_trans (abs_nonneg _) (hC _ hm')
    have hpow : (max a y - min a y) ^ 2 ≤ (max a b - min a b) ^ 2 := by
      have h1 : 0 ≤ max a y - min a y := sub_nonneg.mpr (min_le_max : min a y ≤ max a y)
      have h2 : max a y - min a y ≤ max a b - min a b :=
        sub_le_sub (max_le (le_max_left _ _) hy.2.le)
          (le_min (min_le_left _ _) hy.1.le)
      exact pow_le_pow_left₀ h1 h2 2
    exact H.trans (mul_le_mul_of_nonneg_left hpow hnon)
  have hφcont : ContinuousOn φ (Icc (min a b) (max a b)) := by
    simp only [φ]
    fun_prop
  have hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (ψ x) x := by
    intro x hx
    have hp : HasDerivAt (fun y : ℝ => f a + (y - a) * f' a + (y - a) ^ 2 / 2 * f'' a +
        (y - a) ^ 3 / 6 * c)
        (f' a + (x - a) * f'' a + (x - a) ^ 2 / 2 * c) x := by
      have h1 : HasDerivAt (fun y : ℝ => (y - a) * f' a) (f' a) x := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id x).sub_const a).mul_const (f' a)
      have h2 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / 2 * f'' a) ((x - a) * f'' a) x := by
        convert (((hasDerivAt_id x).sub_const a).pow 2 |>.div_const 2 |>.mul_const (f'' a)) using 1
        all_goals simp only [Pi.pow_apply, id_eq]
        all_goals ring
      have h3 : HasDerivAt (fun y : ℝ => (y - a) ^ 3 / 6 * c) ((x - a) ^ 2 / 2 * c) x := by
        convert (((hasDerivAt_id x).sub_const a).pow 3 |>.div_const 6 |>.mul_const c) using 1
        all_goals simp only [Pi.pow_apply, id_eq]
        all_goals ring
      convert (hasDerivAt_const x (f a)).add h1 |>.add h2 |>.add h3 using 1
      all_goals simp only [zero_add]
    have H := (hd x hx).sub hp
    convert H using 1
    · funext y
      simp only [φ, Pi.sub_apply]
      ring
    · simp only [ψ]
      ring
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [min_eq_left hab.le, max_eq_right hab.le] at hφcont hφd hψ
    have H := abs_sub_le_of_abs_deriv_le hab hφcont hφd hψ
    rw [min_eq_left hab.le, max_eq_right hab.le]
    simp [φ] at H
    convert H using 1
    all_goals ring
  · subst b; simp
  · have H := abs_sub_le_of_abs_deriv_le hab (b := a) (f := φ) (f' := ψ)
      (by simpa [min_eq_right hab.le, max_eq_left hab.le] using hφcont)
      (by simpa [min_eq_right hab.le, max_eq_left hab.le] using hφd)
      (by simpa [min_eq_right hab.le, max_eq_left hab.le] using hψ)
    rw [abs_sub_comm] at H
    rw [min_eq_right hab.le, max_eq_left hab.le] at *
    simp [φ] at H
    convert H using 1
    all_goals ring
end Rev128SecondOrderBarrier
