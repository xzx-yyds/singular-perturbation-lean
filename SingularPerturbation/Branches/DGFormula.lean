import SingularPerturbation.MathlibBridge

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral
namespace DiplomP2v
noncomputable def Wm (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ1 : ℝ → ℝ)
    (u : ℝ → ℝ) (x0 : ℝ) (ξ : ℝ) : ℝ :=
  (deriv (fun y => F y x0) (u ξ) - deriv (fun y => F y x0) (φ1 x0)) * deriv φ1 x0
    + (Fx (u ξ) x0 - Fx (φ1 x0) x0)
noncomputable def Wp (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ3 : ℝ → ℝ)
    (u : ℝ → ℝ) (x0 : ℝ) (ξ : ℝ) : ℝ :=
  (deriv (fun y => F y x0) (u ξ) - deriv (fun y => F y x0) (φ3 x0)) * deriv φ3 x0
    + (Fx (u ξ) x0 - Fx (φ3 x0) x0)
noncomputable def Iminus (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ1 : ℝ → ℝ)
    (u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  ∫ ξ in Set.Iic 0, Φ ξ * Wm F Fx φ1 u x0 ξ
noncomputable def Jminus (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ1 : ℝ → ℝ)
    (u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  ∫ ξ in Set.Iic 0, Φ ξ * ξ * Wm F Fx φ1 u x0 ξ
noncomputable def Iplus (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ3 : ℝ → ℝ)
    (u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  ∫ ξ in Set.Ioi 0, Φ ξ * Wp F Fx φ3 u x0 ξ
noncomputable def Jplus (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ3 : ℝ → ℝ)
    (u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  ∫ ξ in Set.Ioi 0, Φ ξ * ξ * Wp F Fx φ3 u x0 ξ
noncomputable def Dcoef (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ)
    (φ1 φ3 u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  (Iminus F Fx φ1 u Φ x0 - Iplus F Fx φ3 u Φ x0) / Φ 0
noncomputable def Gcoef (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ)
    (φ1 φ3 u Φ : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  (Jminus F Fx φ1 u Φ x0 - Jplus F Fx φ3 u Φ x0) / Φ 0
    - (deriv φ3 x0 - deriv φ1 x0)
theorem matching_iff_DG (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ)
    (φ1 φ3 u Φ : ℝ → ℝ) (x0 x1 : ℝ) (hΦ0 : Φ 0 ≠ 0) :
    (deriv φ1 x0
        + (x1 * Iminus F Fx φ1 u Φ x0 + Jminus F Fx φ1 u Φ x0) / Φ 0
      = deriv φ3 x0
        + (x1 * Iplus F Fx φ3 u Φ x0 + Jplus F Fx φ3 u Φ x0) / Φ 0)
      ↔ Dcoef F Fx φ1 φ3 u Φ x0 * x1 + Gcoef F Fx φ1 φ3 u Φ x0 = 0 := by
  unfold Dcoef Gcoef
  field_simp [hΦ0]
  constructor <;> intro h <;> linarith
theorem integrableOn_exp_Iic (κ : ℝ) (hκ : 0 < κ) :
    IntegrableOn (fun ξ : ℝ => Real.exp (κ * ξ)) (Set.Iic 0) := by
  have hmap : (volume : Measure ℝ).map (Homeomorph.neg ℝ).toMeasurableEquiv = volume := by
    simp [Measure.map_neg_eq_self]
  have hiff := integrableOn_map_equiv (μ := (volume : Measure ℝ))
    (e := (Homeomorph.neg ℝ).toMeasurableEquiv)
    (f := fun ξ : ℝ => Real.exp (-κ * ξ)) (s := Set.Ici (0 : ℝ))
  rw [hmap] at hiff
  have hfun : ((fun ξ : ℝ => Real.exp (-κ * ξ)) ∘ (Homeomorph.neg ℝ).toMeasurableEquiv)
      = fun ξ : ℝ => Real.exp (κ * ξ) := by
    funext ξ
    simp [Homeomorph.neg]
  rw [hfun] at hiff
  rw [show ((Homeomorph.neg ℝ).toMeasurableEquiv ⁻¹' Set.Ici (0:ℝ)) = Set.Iic 0 by
    ext ξ
    simp [Homeomorph.neg]] at hiff
  have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-κ * ξ)) (Set.Ici 0) :=
    integrableOn_Ici_iff_integrableOn_Ioi (by simp) |>.mpr (exp_neg_integrableOn_Ioi 0 hκ)
  exact hiff.mp h2
theorem integrableOn_of_exp_decay_Iic (F : ℝ → ℝ) (C κ : ℝ)
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hFc : ContinuousOn F (Set.Iic 0))
    (hF : ∀ ξ : ℝ, ξ ≤ 0 → |F ξ| ≤ C * Real.exp (κ * ξ)) :
    IntegrableOn F (Set.Iic 0) := by
  have hg : IntegrableOn (fun ξ : ℝ => C * Real.exp (κ * ξ)) (Set.Iic 0) :=
    (integrableOn_exp_Iic κ hκ).const_mul C
  refine Integrable.mono (f := F) (g := fun ξ : ℝ => C * Real.exp (κ * ξ)) hg ?_ ?_
  · exact hFc.aestronglyMeasurable measurableSet_Iic
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)]
    exact hF ξ hξ
theorem Iminus_integrable (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ1 u Φ : ℝ → ℝ)
    (x0 : ℝ) (C M κ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hΦc : ContinuousOn Φ (Set.Iic 0))
    (hWc : ContinuousOn (Wm F Fx φ1 u x0) (Set.Iic 0))
    (hΦ : ∀ ξ : ℝ, ξ ≤ 0 → |Φ ξ| ≤ C * Real.exp (κ * ξ))
    (hW : ∀ ξ : ℝ, ξ ≤ 0 → |Wm F Fx φ1 u x0 ξ| ≤ M) :
    IntegrableOn (fun ξ => Φ ξ * Wm F Fx φ1 u x0 ξ) (Set.Iic 0) := by
  apply integrableOn_of_exp_decay_Iic (F := fun ξ => Φ ξ * Wm F Fx φ1 u x0 ξ)
    (C := C * M) (κ := κ) (mul_nonneg hC hM) hκ
  · exact hΦc.mul hWc
  · intro ξ hξ
    rw [abs_mul]
    have h1 : |Φ ξ| ≤ C * Real.exp (κ * ξ) := hΦ ξ hξ
    have h2 : |Wm F Fx φ1 u x0 ξ| ≤ M := hW ξ hξ
    have h3 : 0 ≤ C * Real.exp (κ * ξ) := mul_nonneg hC (Real.exp_pos _).le
    calc |Φ ξ| * |Wm F Fx φ1 u x0 ξ| ≤ (C * Real.exp (κ * ξ)) * M :=
          mul_le_mul h1 h2 (abs_nonneg _) h3
      _ = C * M * Real.exp (κ * ξ) := by ring
theorem integrableOn_weighted_exp_Iic (lam : ℝ) (hlam : 0 < lam) :
    IntegrableOn (fun ξ : ℝ => -ξ * Real.exp (lam * ξ)) (Set.Iic 0) := by
  have hmap : (volume : Measure ℝ).map (Homeomorph.neg ℝ).toMeasurableEquiv = volume := by
    simp [Measure.map_neg_eq_self]
  have hiff := integrableOn_map_equiv (μ := (volume : Measure ℝ))
    (e := (Homeomorph.neg ℝ).toMeasurableEquiv)
    (f := fun y : ℝ => y * Real.exp (-lam * y)) (s := Set.Ioi (0 : ℝ))
  rw [hmap] at hiff
  have hfun : ((fun y : ℝ => y * Real.exp (-lam * y)) ∘ (Homeomorph.neg ℝ).toMeasurableEquiv)
      = fun ξ : ℝ => -ξ * Real.exp (lam * ξ) := by
    funext ξ
    simp [Homeomorph.neg]
  rw [hfun] at hiff
  rw [show ((Homeomorph.neg ℝ).toMeasurableEquiv ⁻¹' Set.Ioi (0:ℝ)) = Set.Iio 0 by
    ext ξ
    simp [Homeomorph.neg]] at hiff
  have h2 : IntegrableOn (fun y : ℝ => y * Real.exp (-lam * y)) (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1:ℝ)) (b := lam)
      (by norm_num) one_pos hlam
    convert this using 1
    ext x
    simp [Real.rpow_one]
  have h3 : IntegrableOn (fun ξ : ℝ => -ξ * Real.exp (lam * ξ)) (Set.Iio 0) := hiff.mp h2
  exact (integrableOn_Iic_iff_integrableOn_Iio (f := fun ξ : ℝ => -ξ * Real.exp (lam * ξ))
    (by simp)).mpr h3
theorem Jminus_integrable (F : ℝ → ℝ → ℝ) (Fx : ℝ → ℝ → ℝ) (φ1 u Φ : ℝ → ℝ)
    (x0 : ℝ) (C M κ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hΦc : ContinuousOn Φ (Set.Iic 0))
    (hWc : ContinuousOn (Wm F Fx φ1 u x0) (Set.Iic 0))
    (hΦ : ∀ ξ : ℝ, ξ ≤ 0 → |Φ ξ| ≤ C * Real.exp (κ * ξ))
    (hW : ∀ ξ : ℝ, ξ ≤ 0 → |Wm F Fx φ1 u x0 ξ| ≤ M) :
    IntegrableOn (fun ξ => Φ ξ * ξ * Wm F Fx φ1 u x0 ξ) (Set.Iic 0) := by
  have hg : IntegrableOn (fun ξ : ℝ => C * M * (-ξ) * Real.exp (κ * ξ)) (Set.Iic 0) := by
    have h := (integrableOn_weighted_exp_Iic κ hκ).const_mul (C * M)
    have hfun : (fun ξ : ℝ => (C * M) * (-ξ * Real.exp (κ * ξ)))
        = fun ξ => C * M * (-ξ) * Real.exp (κ * ξ) := by
      funext ξ
      ring
    rw [hfun] at h
    exact h
  refine Integrable.mono (f := fun ξ => Φ ξ * ξ * Wm F Fx φ1 u x0 ξ)
    (g := fun ξ : ℝ => C * M * (-ξ) * Real.exp (κ * ξ)) hg ?_ ?_
  · exact (hΦc.mul continuousOn_id).mul hWc |>.aestronglyMeasurable measurableSet_Iic
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
    have hξnonpos : ξ ≤ 0 := hξ
    have habs : |ξ| = -ξ := abs_of_nonpos hξnonpos
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |Φ ξ| ≤ C * Real.exp (κ * ξ) := hΦ ξ hξnonpos
    have h2 : |Wm F Fx φ1 u x0 ξ| ≤ M := hW ξ hξnonpos
    have h3 : 0 ≤ C * Real.exp (κ * ξ) := mul_nonneg hC (Real.exp_pos _).le
    have h4 : 0 ≤ -ξ := by linarith
    have h5 : 0 ≤ M := hM
    calc |Φ ξ * ξ * Wm F Fx φ1 u x0 ξ|
        = |Φ ξ| * |ξ| * |Wm F Fx φ1 u x0 ξ| := by
          rw [abs_mul, abs_mul]
      _ = |Φ ξ| * (-ξ) * |Wm F Fx φ1 u x0 ξ| := by rw [habs]
      _ ≤ (C * Real.exp (κ * ξ)) * (-ξ) * M := by
          have h6 : |Φ ξ| * (-ξ) ≤ (C * Real.exp (κ * ξ)) * (-ξ) :=
            mul_le_mul_of_nonneg_right h1 h4
          exact mul_le_mul h6 h2 (abs_nonneg _) (mul_nonneg h3 h4)
      _ = |C * M * (-ξ) * Real.exp (κ * ξ)| := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hM) h4) (Real.exp_pos _).le)]
          ring
noncomputable def cubicF (φ1 φ2 φ3 : ℝ → ℝ) (u x : ℝ) : ℝ :=
  (u - φ1 x) * (u - φ2 x) * (u - φ3 x)
noncomputable def cubicFx (φ1 φ2 φ3 φ1' φ2' φ3' : ℝ → ℝ) (u x : ℝ) : ℝ :=
  -(φ1' x) * (u - φ2 x) * (u - φ3 x)
    - (φ2' x) * (u - φ1 x) * (u - φ3 x)
    - (φ3' x) * (u - φ1 x) * (u - φ2 x)
theorem cubicF_deriv_u (φ1 φ2 φ3 : ℝ → ℝ) (u x : ℝ) :
    deriv (fun y => cubicF φ1 φ2 φ3 y x) u
      = (u - φ2 x) * (u - φ3 x) + (u - φ1 x) * (u - φ3 x)
        + (u - φ1 x) * (u - φ2 x) := by
  have h1 : HasDerivAt (fun y : ℝ => y - φ1 x) 1 u := (hasDerivAt_id u).sub_const (φ1 x)
  have h2 : HasDerivAt (fun y : ℝ => y - φ2 x) 1 u := (hasDerivAt_id u).sub_const (φ2 x)
  have h3 : HasDerivAt (fun y : ℝ => y - φ3 x) 1 u := (hasDerivAt_id u).sub_const (φ3 x)
  have h := ((h1.mul h2).mul h3)
  have h' : HasDerivAt (fun y : ℝ => (y - φ1 x) * (y - φ2 x) * (y - φ3 x))
      ((1 * (u - φ2 x) + (u - φ1 x) * 1) * (u - φ3 x)
        + ((fun y : ℝ => y - φ1 x) * fun y : ℝ => y - φ2 x) u * 1) u := by
    convert h using 1
  have hfun : (fun y => cubicF φ1 φ2 φ3 y x)
      = fun y => (y - φ1 x) * (y - φ2 x) * (y - φ3 x) := rfl
  rw [hfun, h'.deriv]
  simp only [Pi.mul_apply]
  ring
theorem cubicF_hasDeriv_x (φ1 φ2 φ3 φ1' φ2' φ3' : ℝ → ℝ) (u x : ℝ)
    (h1 : HasDerivAt φ1 (φ1' x) x) (h2 : HasDerivAt φ2 (φ2' x) x)
    (h3 : HasDerivAt φ3 (φ3' x) x) :
    HasDerivAt (fun y => cubicF φ1 φ2 φ3 u y)
      (cubicFx φ1 φ2 φ3 φ1' φ2' φ3' u x) x := by
  have hA : HasDerivAt (fun y => u - φ1 y) (-(φ1' x)) x := by
    have h := (hasDerivAt_const (x := x) (c := u)).sub h1
    convert h using 1
    ring
  have hB : HasDerivAt (fun y => u - φ2 y) (-(φ2' x)) x := by
    have h := (hasDerivAt_const (x := x) (c := u)).sub h2
    convert h using 1
    ring
  have hC : HasDerivAt (fun y => u - φ3 y) (-(φ3' x)) x := by
    have h := (hasDerivAt_const (x := x) (c := u)).sub h3
    convert h using 1
    ring
  have h := ((hA.mul hB).mul hC)
  have hfun : (fun y => cubicF φ1 φ2 φ3 u y)
      = fun y => (u - φ1 y) * (u - φ2 y) * (u - φ3 y) := rfl
  rw [hfun]
  convert h using 1
  simp [cubicFx]
  ring
noncomputable def Wcubic (φ φ1 φ2 φ3 φ1' φ2' φ3' u : ℝ → ℝ) (x0 ξ : ℝ) : ℝ :=
  ((u ξ - φ2 x0) * (u ξ - φ3 x0) + (u ξ - φ1 x0) * (u ξ - φ3 x0)
      + (u ξ - φ1 x0) * (u ξ - φ2 x0)
      - ((φ x0 - φ2 x0) * (φ x0 - φ3 x0)
        + (φ x0 - φ1 x0) * (φ x0 - φ3 x0)
        + (φ x0 - φ1 x0) * (φ x0 - φ2 x0))) * deriv φ x0
    + (cubicFx φ1 φ2 φ3 φ1' φ2' φ3' (u ξ) x0
        - cubicFx φ1 φ2 φ3 φ1' φ2' φ3' (φ x0) x0)
theorem Wm_cubic (φ φ1 φ2 φ3 φ1' φ2' φ3' u : ℝ → ℝ) (x0 ξ : ℝ) :
    Wm (cubicF φ1 φ2 φ3) (cubicFx φ1 φ2 φ3 φ1' φ2' φ3') φ u x0 ξ
      = Wcubic φ φ1 φ2 φ3 φ1' φ2' φ3' u x0 ξ := by
  unfold Wm Wcubic
  simp only [cubicF_deriv_u]
end DiplomP2v
