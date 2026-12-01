import SingularPerturbation.MathlibBridge

open Real MeasureTheory Filter
open scoped Topology
namespace DiplomP2p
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
  have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-κ * ξ)) (Set.Ici 0) := by
    exact integrableOn_Ici_iff_integrableOn_Ioi (by simp) |>.mpr
      (exp_neg_integrableOn_Ioi 0 hκ)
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
theorem integrableOn_phi_weighted (Phi W : ℝ → ℝ) (C M κ : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hPhic : ContinuousOn Phi (Set.Iic 0))
    (hWc : ContinuousOn W (Set.Iic 0))
    (hPhi : ∀ ξ : ℝ, ξ ≤ 0 → |Phi ξ| ≤ C * Real.exp (κ * ξ))
    (hW : ∀ ξ : ℝ, ξ ≤ 0 → |W ξ| ≤ M) :
    IntegrableOn (fun ξ => Phi ξ * W ξ) (Set.Iic 0) := by
  apply integrableOn_of_exp_decay_Iic (F := fun ξ => Phi ξ * W ξ) (C := C * M)
    (κ := κ) (mul_nonneg hC hM) hκ
  · exact hPhic.mul hWc
  · intro ξ hξ
    rw [abs_mul]
    have h1 : |Phi ξ| ≤ C * Real.exp (κ * ξ) := hPhi ξ hξ
    have h2 : |W ξ| ≤ M := hW ξ hξ
    have h3 : 0 ≤ C * Real.exp (κ * ξ) := mul_nonneg hC (Real.exp_pos _).le
    calc |Phi ξ| * |W ξ| ≤ (C * Real.exp (κ * ξ)) * M :=
          mul_le_mul h1 h2 (abs_nonneg _) h3
      _ = C * M * Real.exp (κ * ξ) := by ring
noncomputable def improperLeft (F : ℝ → ℝ) : ℝ := ∫ ξ in Set.Iic 0, F ξ
noncomputable def DGIntegral (Phi W : ℝ → ℝ) : ℝ :=
  improperLeft (fun ξ => Phi ξ * W ξ)
theorem DGIntegral_integrable (Phi W : ℝ → ℝ) (C M κ : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hPhic : ContinuousOn Phi (Set.Iic 0))
    (hWc : ContinuousOn W (Set.Iic 0))
    (hPhi : ∀ ξ : ℝ, ξ ≤ 0 → |Phi ξ| ≤ C * Real.exp (κ * ξ))
    (hW : ∀ ξ : ℝ, ξ ≤ 0 → |W ξ| ≤ M) :
    IntegrableOn (fun ξ => Phi ξ * W ξ) (Set.Iic 0) :=
  integrableOn_phi_weighted Phi W C M κ hC hM hκ hPhic hWc hPhi hW
theorem improperLeft_tendsto (F : ℝ → ℝ) (hF : IntegrableOn F (Set.Iic 0)) :
    Tendsto (fun a : ℝ => ∫ ξ in a..0, F ξ) atBot (𝓝 (improperLeft F)) := by
  simpa [improperLeft] using
    intervalIntegral_tendsto_integral_Iic (f := F) 0 hF (tendsto_id)
theorem logistic_deriv_decay (C A B lam ξ : ℝ) (hC : 0 ≤ C) (hA : 0 < A)
    (hB : 0 ≤ B) :
    |C * Real.exp (lam * ξ) / (A + B * Real.exp (lam * ξ)) ^ 2|
      ≤ (C / A ^ 2) * Real.exp (lam * ξ) := by
  have he : 0 < Real.exp (lam * ξ) := Real.exp_pos _
  have hden : A ≤ A + B * Real.exp (lam * ξ) := by
    have : 0 ≤ B * Real.exp (lam * ξ) := mul_nonneg hB he.le
    linarith
  have hdenpos : 0 < A + B * Real.exp (lam * ξ) := lt_of_lt_of_le hA hden
  have hden2 : A ^ 2 ≤ (A + B * Real.exp (lam * ξ)) ^ 2 :=
    pow_le_pow_left₀ hA.le hden 2
  have hnum : 0 ≤ C * Real.exp (lam * ξ) := mul_nonneg hC he.le
  rw [abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
  calc C * Real.exp (lam * ξ) / (A + B * Real.exp (lam * ξ)) ^ 2
      ≤ C * Real.exp (lam * ξ) / A ^ 2 :=
        div_le_div_of_nonneg_left hnum (pow_pos hA 2) hden2
    _ = (C / A ^ 2) * Real.exp (lam * ξ) := by ring
end DiplomP2p
