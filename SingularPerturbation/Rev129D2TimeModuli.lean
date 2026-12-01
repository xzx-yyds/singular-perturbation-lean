import SingularPerturbation.Rev129D2Moduli

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

theorem Ico_exp_le {lam δ h : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hh : 0 ≤ h) :
    ∫ r in Ico δ (δ + h), Real.exp (-lam * r) ≤ h := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-lam * r)) (Ico δ (δ + h)) :=
    (Ioi_exp_neg_mul_integrable hlam).mono_set (Ico_subset_Ici_self.trans (Ici_subset_Ioi.mpr hδ))
  have h1 : ∫ r in Ico δ (δ + h), Real.exp (-lam * r) ≤ ∫ _r in Ico δ (δ + h), (1 : ℝ) := by
    refine setIntegral_mono_on hint (integrableOn_const (hs := measure_Ico_lt_top.ne))
      measurableSet_Ico fun r hr => ?_
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (lt_of_lt_of_le hδ hr.1).le
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
  ring

theorem Ico_exp_div_sqrt_le {lam δ h : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hh : 0 ≤ h) :
    ∫ r in Ico δ (δ + h), Real.exp (-lam * r) / Real.sqrt (Real.pi * r) ≤
      h / Real.sqrt (Real.pi * δ) := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-lam * r) / Real.sqrt (Real.pi * r))
      (Ico δ (δ + h)) :=
    (Ioi_exp_div_sqrt_integrable hlam).mono_set
      (Ico_subset_Ici_self.trans (Ici_subset_Ioi.mpr hδ))
  have h1 : ∫ r in Ico δ (δ + h), Real.exp (-lam * r) / Real.sqrt (Real.pi * r) ≤
      ∫ _r in Ico δ (δ + h), (1 / Real.sqrt (Real.pi * δ)) := by
    refine setIntegral_mono_on hint (integrableOn_const (hs := measure_Ico_lt_top.ne))
      measurableSet_Ico fun r hr => ?_
    have hrpos : 0 < r := lt_of_lt_of_le hδ hr.1
    have hexp : Real.exp (-lam * r) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hrpos.le
    have hsq : Real.sqrt (Real.pi * δ) ≤ Real.sqrt (Real.pi * r) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr.1 Real.pi_pos.le)
    calc Real.exp (-lam * r) / Real.sqrt (Real.pi * r)
        ≤ 1 / Real.sqrt (Real.pi * r) :=
          div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt (Real.pi * δ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hδ)) hsq
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
  ring

private lemma GderivXPot_Ico_piece_le {m : ℕ} (hm : m ≤ 1) {lam δ h : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hh : 0 ≤ h) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t₂ : ℝ) :
    |∫ r in Ico δ (δ + h), Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)| ≤
      G0 * (h * (if m = 0 then 1 else 1 / Real.sqrt (Real.pi * δ))) := by
  have hint_prod := GderivX_prod_integrable hm hlam hg x t₂
  have hsub_set : Ico δ (δ + h) ⊆ Ioi (0 : ℝ) :=
    Ico_subset_Ici_self.trans (Ici_subset_Ioi.mpr hδ)
  have hint_slice : IntegrableOn (fun r : ℝ =>
      Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r))
      (Ico δ (δ + h)) := by
    have h1 : IntegrableOn (fun r : ℝ => ∫ y in Icc (-1 : ℝ) 1,
        Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r)) (Ioi 0) :=
      hint_prod.integral_prod_left
    refine (h1.mono_set hsub_set).congr_fun (fun r _ => ?_) measurableSet_Ico
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_; ring
  have hnorm1 : |∫ r in Ico δ (δ + h), Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)| ≤
      ∫ r in Ico δ (δ + h),
        ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ico δ (δ + h)))
      (fun r => Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r))
  have h_dom : IntegrableOn (fun r : ℝ =>
      if m = 0 then G0 * Real.exp (-lam * r)
      else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (Ico δ (δ + h)) := by
    by_cases hm0 : m = 0
    · subst hm0; exact ((Ioi_exp_neg_mul_integrable hlam).mono_set hsub_set).const_mul G0
    · simp only [hm0, ↓reduceIte]
      exact ((Ioi_exp_div_sqrt_integrable hlam).mono_set hsub_set).const_mul G0
  have h_ae : ∀ᵐ r ∂(volume.restrict (Ico δ (δ + h))),
      ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖ ≤
        if m = 0 then G0 * Real.exp (-lam * r)
        else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by
    have hprod_ae := (integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (fun (_ : ℝ) (hr : _ ∈ Ico δ (δ + h)) => (lt_of_lt_of_le hδ hr.1 : _ ∈ Ioi (0 : ℝ)))
      hprod_ae.1
    filter_upwards [ae_restrict_mem measurableSet_Ico, hsub] with r hr_mem hr_int
    have hr : 0 < r := lt_of_lt_of_le hδ hr_mem.1
    have hr_int' : IntegrableOn (fun y => GderivX m r x y * g y (t₂ - r)) (Icc (-1 : ℝ) 1) := by
      have hexp : Real.exp (-lam * r) ≠ 0 := (Real.exp_pos _).ne'
      have heq : (fun y => GderivX m r x y * g y (t₂ - r)) = fun y =>
          (Real.exp (-lam * r))⁻¹ * (Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r)) := by
        funext y; field_simp
      rw [heq]; exact hr_int.const_mul _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h_in : |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)| ≤
        G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := by
      calc |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)|
          ≤ ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y * g y (t₂ - r)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Icc (-1 : ℝ) 1)) (fun y => GderivX m r x y * g y (t₂ - r))
        _ ≤ ∫ y in Icc (-1 : ℝ) 1, G0 * |GderivX m r x y| := by
            refine setIntegral_mono_on hr_int'.norm ((GderivX_integrable_y m hr x).abs.const_mul G0)
              measurableSet_Icc fun y hy => ?_
            rw [abs_mul, mul_comm G0 _]
            exact mul_le_mul_of_nonneg_left (hg.bound (y, t₂ - r) ⟨hy, trivial⟩) (abs_nonneg _)
        _ = G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := integral_const_mul _ _
    have h_outer : Real.exp (-lam * r) * |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)| ≤
        Real.exp (-lam * r) * (G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y|) :=
      mul_le_mul_of_nonneg_left h_in (Real.exp_pos _).le
    refine h_outer.trans ?_
    have hG0e : 0 ≤ G0 * Real.exp (-lam * r) := mul_nonneg hg.nonneg (Real.exp_pos _).le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [↓reduceIte]
      have hG0 : ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y| ≤ 1 := by
        calc ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|
            = ∫ y in Icc (-1 : ℝ) 1, |G r x y| := by
              congr 1 with y; rw [G_eq_GderivX_zero hr]
          _ ≤ 1 := G_L1_le hr x
      calc Real.exp (-lam * r) * (G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y|)
          = (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 r x y| := by ring
        _ ≤ (G0 * Real.exp (-lam * r)) * 1 := mul_le_mul_of_nonneg_left hG0 hG0e
        _ = G0 * Real.exp (-lam * r) := mul_one _
    · simp only [Nat.one_ne_zero, ↓reduceIte]
      have hG1 := G_dx_L1_le hr x
      calc Real.exp (-lam * r) * (G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y|)
          = (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y| := by ring
        _ ≤ (G0 * Real.exp (-lam * r)) * (1 / Real.sqrt (Real.pi * r)) :=
            mul_le_mul_of_nonneg_left hG1 hG0e
        _ = G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by ring
  have h_le := integral_mono_ae hint_slice.norm h_dom h_ae
  refine hnorm1.trans (h_le.trans ?_)
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte, integral_const_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (Ico_exp_le hlam hδ hh) hg.nonneg
  · simp only [hm0, ↓reduceIte, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (Ico_exp_div_sqrt_le hlam hδ hh) hg.nonneg).trans_eq (by ring)

theorem GderivXPot_time_diff_le {m : ℕ} (hm : m ≤ 1) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {g : Field} {G0 : ℝ} (hg : MeasBounded g G0)
    (x : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    |GderivXPot m lam g x t₂ - GderivXPot m lam g x t₁| ≤
      G0 * (2 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
        (t₂ - t₁) * (if m = 0 then 1 else 1 / Real.sqrt (Real.pi * δ)) +
        (t₂ - t₁) * (if m = 0 then 1 else Real.sqrt lam) +
        (t₂ - t₁) * (if m = 0 then 1 / (lam * δ)
          else 5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ))) := by
  let h : ℝ := t₂ - t₁
  have hh : 0 ≤ h := sub_nonneg.mpr ht
  rw [GderivXPot_split_Ioo_Ici hm hlam hδ hg x t₁,
    GderivXPot_split_Ioo_Ici hm hlam hδ hg x t₂]
  let φ₂ : ℝ → ℝ := fun r => Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)
  have hi2_Ici := GderivXPot_Ici_integrable hm hlam hδ hg x t₂
  have hsplit_Ici : ∫ r in Ici δ, φ₂ r =
      (∫ r in Ico δ (δ + h), φ₂ r) + ∫ r in Ici (δ + h), φ₂ r := by
    have huni : Ici δ = Ico δ (δ + h) ∪ Ici (δ + h) := by
      ext r; simp only [mem_Ici, mem_union, mem_Ico]; constructor
      · intro hr; by_cases hlt : r < δ + h <;> [exact Or.inl ⟨hr, hlt⟩; exact Or.inr (not_lt.mp hlt)]
      · rintro (⟨hr, _⟩ | hr); exact hr; linarith
    have hdisj : Disjoint (Ico δ (δ + h)) (Ici (δ + h)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
    rw [huni]
    exact setIntegral_union hdisj measurableSet_Ici
      (hi2_Ici.mono_set Ico_subset_Ici_self)
      (hi2_Ici.mono_set (Ici_subset_Ici.mpr (by linarith)))
  have hshift_eq : ∫ r in Ici (δ + h), φ₂ r = ∫ r in Ici δ, φ₂ (r + h) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) h
    have hpre : (fun r => r + h) ⁻¹' Ici (δ + h) = Ici δ := by
      ext r; simp only [mem_preimage, mem_Ici]; constructor <;> intro hr <;> linarith
    have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight h).measurableEmbedding
      φ₂ (Ici (δ + h))
    rw [hpre] at hs
    exact hs.symm
  have h_shift_int : IntegrableOn (fun r => φ₂ (r + h)) (Ici δ) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) h
    have hpre : (fun r => r + h) ⁻¹' Ici (δ + h) = Ici δ := by
      ext r; simp only [mem_preimage, mem_Ici]; constructor <;> intro hr <;> linarith
    have hi2_sub : IntegrableOn φ₂ (Ici (δ + h)) :=
      hi2_Ici.mono_set (Ici_subset_Ici.mpr (by linarith))
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight h).measurableEmbedding).mpr
      hi2_sub
    rwa [hpre] at h1
  let tailB : ℝ := G0 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi))
  have ht1 : |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)| ≤ tailB :=
    GderivXPot_tail_piece_le hm hlam hδ hg x t₁
  have ht2 : |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)| ≤ tailB :=
    GderivXPot_tail_piece_le hm hlam hδ hg x t₂
  have hico : |∫ r in Ico δ (δ + h), φ₂ r| ≤
      G0 * (h * (if m = 0 then 1 else 1 / Real.sqrt (Real.pi * δ))) :=
    GderivXPot_Ico_piece_le hm hlam hδ hh hg x t₂
  have hi1_Ici := GderivXPot_Ici_integrable hm hlam hδ hg x t₁
  let C_ker : ℝ := if m = 0 then 1 / (lam * δ)
    else 5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ)
  let C_exp : ℝ := if m = 0 then 1 else Real.sqrt lam
  have hC_ker : 0 ≤ C_ker := by dsimp [C_ker]; split_ifs <;> positivity
  have hC_exp : 0 ≤ C_exp := by dsimp [C_exp]; split_ifs <;> positivity
  have hmid : |(∫ r in Ici δ, φ₂ (r + h)) -
      ∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)| ≤
      G0 * (h * C_exp + h * C_ker) := by
    rw [← integral_sub h_shift_int hi1_Ici]
    have hnorm : |∫ r in Ici δ, (φ₂ (r + h) - Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r))| ≤
        ∫ r in Ici δ, ‖φ₂ (r + h) - Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ici δ))
        (fun r => φ₂ (r + h) - Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r))
    let C_k : ℝ := if m = 0 then 1 / δ else 5 / (2 * Real.sqrt Real.pi * δ * Real.sqrt δ)
    have hC_k : 0 ≤ C_k := by dsimp [C_k]; split_ifs <;> positivity
    have h_dom : IntegrableOn (fun r : ℝ =>
        (lam * h * G0) * (if m = 0 then Real.exp (-lam * r)
          else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) +
        (G0 * h * C_k) * Real.exp (-lam * r)) (Ici δ) := by
      have h1 : IntegrableOn (fun r : ℝ => (lam * h * G0) *
          (if m = 0 then Real.exp (-lam * r)
            else Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (Ici δ) := by
        by_cases hm0 : m = 0
        · subst hm0; exact ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
        · simp only [hm0, ↓reduceIte]
          exact ((Ioi_exp_div_sqrt_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
      have h2 : IntegrableOn (fun r : ℝ => (G0 * h * C_k) * Real.exp (-lam * r)) (Ici δ) :=
        ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
      exact h1.add h2
    have h_ae : ∀ᵐ r ∂(volume.restrict (Ici δ)),
        ‖φ₂ (r + h) - Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)‖ ≤
          (lam * h * G0) * (if m = 0 then Real.exp (-lam * r)
            else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) +
          (G0 * h * C_k) * Real.exp (-lam * r) := by
      have hp1 := (integrable_prod_iff (GderivX_prod_integrable hm hlam hg x t₁).aestronglyMeasurable).mp
        (GderivX_prod_integrable hm hlam hg x t₁)
      have hsub1 := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ioi.mpr hδ) hp1.1
      have hsub_g := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ioi.mpr hδ)
        (aestronglyMeasurable_slice_sub hg t₁).prodMk_left
      filter_upwards [ae_restrict_mem measurableSet_Ici, hsub1, hsub_g] with r hr_mem hr1 hgr
      have hdr : δ ≤ r := hr_mem
      have hr : 0 < r := lt_of_lt_of_le hδ hdr
      have hr_h : 0 < r + h := by linarith
      have ht_eq : t₂ - (r + h) = t₁ - r := by dsimp [h]; ring
      have h_i1 : IntegrableOn (fun y => GderivX m r x y * g y (t₁ - r)) (Icc (-1 : ℝ) 1) := by
        have hexp : Real.exp (-lam * r) ≠ 0 := (Real.exp_pos _).ne'
        have : (fun y => GderivX m r x y * g y (t₁ - r)) = fun y =>
            (Real.exp (-lam * r))⁻¹ * (Real.exp (-lam * r) * GderivX m r x y * g y (t₁ - r)) := by
          funext y; field_simp
        rw [this]; exact hr1.const_mul _
      have h_i2 : IntegrableOn (fun y => GderivX m (r + h) x y * g y (t₁ - r)) (Icc (-1 : ℝ) 1) := by
        have hGm : AEStronglyMeasurable (fun y => GderivX m (r + h) x y)
            (volume.restrict (Icc (-1 : ℝ) 1)) := by
          have h1 : Continuous (fun y : ℝ => (r + h, x, y)) :=
            continuous_const.prodMk (continuous_const.prodMk continuous_id)
          have hc : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2) ∘
              fun y : ℝ => (r + h, x, y)) (Icc (-1 : ℝ) 1) :=
            (GderivX_continuousOn m).comp h1.continuousOn fun _ _ => ⟨hr_h, trivial⟩
          exact hc.aestronglyMeasurable measurableSet_Icc
        refine ((GderivX_integrable_y m hr_h x).abs.const_mul G0).mono' (hGm.mul hgr) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm G0 _]
        exact mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - r) ⟨hy, trivial⟩) (abs_nonneg _)
      have hφ2_eq : φ₂ (r + h) = Real.exp (-lam * (r + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (r + h) x y * g y (t₁ - r) := by
        simp only [φ₂, ht_eq]
      rw [hφ2_eq, Real.norm_eq_abs]
      let S1 := ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)
      let S2 := ∫ y in Icc (-1 : ℝ) 1, GderivX m (r + h) x y * g y (t₁ - r)
      have hsplit_d : Real.exp (-lam * (r + h)) * S2 - Real.exp (-lam * r) * S1 =
          (Real.exp (-lam * (r + h)) - Real.exp (-lam * r)) * S2 +
            Real.exp (-lam * r) * (S2 - S1) := by ring
      have h_ediff : |Real.exp (-lam * (r + h)) - Real.exp (-lam * r)| ≤
          (lam * h) * Real.exp (-lam * r) := by
        have hfac : Real.exp (-lam * (r + h)) - Real.exp (-lam * r) =
            -(Real.exp (-lam * r) * (1 - Real.exp (-lam * h))) := by
          rw [show -lam * (r + h) = (-lam * r) + (-lam * h) by ring, Real.exp_add]
          ring
        have h1m : 1 - Real.exp (-lam * h) ≤ lam * h := by
          have := Real.add_one_le_exp (-lam * h)
          linarith
        have h1m_nn : 0 ≤ 1 - Real.exp (-lam * h) := by
          have : Real.exp (-lam * h) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hh)
          linarith
        rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1m_nn]
        calc Real.exp (-lam * r) * (1 - Real.exp (-lam * h))
            ≤ Real.exp (-lam * r) * (lam * h) :=
              mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le
          _ = (lam * h) * Real.exp (-lam * r) := by ring
      have hS2_bd : |S2| ≤ G0 * (if m = 0 then (1 : ℝ) else 1 / Real.sqrt (Real.pi * r)) := by
        have h_in : |S2| ≤ G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y| := by
          calc |S2| ≤ ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y * g y (t₁ - r)| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (μ := volume.restrict (Icc (-1 : ℝ) 1))
                  (fun y => GderivX m (r + h) x y * g y (t₁ - r))
            _ ≤ ∫ y in Icc (-1 : ℝ) 1, G0 * |GderivX m (r + h) x y| := by
                refine setIntegral_mono_on h_i2.norm
                  ((GderivX_integrable_y m hr_h x).abs.const_mul G0)
                  measurableSet_Icc fun y hy => ?_
                rw [abs_mul, mul_comm G0 _]
                exact mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - r) ⟨hy, trivial⟩) (abs_nonneg _)
            _ = G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y| := integral_const_mul _ _
        refine h_in.trans (mul_le_mul_of_nonneg_left ?_ hg.nonneg)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp only [↓reduceIte]
          calc ∫ y in Icc (-1 : ℝ) 1, |GderivX 0 (r + h) x y|
              = ∫ y in Icc (-1 : ℝ) 1, |G (r + h) x y| := by
                congr 1 with y; rw [G_eq_GderivX_zero hr_h]
            _ ≤ 1 := G_L1_le hr_h x
        · simp only [Nat.one_ne_zero, ↓reduceIte]
          refine (G_dx_L1_le hr_h x).trans ?_
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hr))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le))
      have hSdiff_bd : |S2 - S1| ≤ G0 * (h * C_k) := by
        have h_eq_sub : S2 - S1 = ∫ y in Icc (-1 : ℝ) 1,
            (GderivX m (r + h) x y - GderivX m r x y) * g y (t₁ - r) := by
          dsimp only [S2, S1]
          rw [← integral_sub h_i2 h_i1]
          congr 1 with y; ring
        have h_in : |S2 - S1| ≤ G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y - GderivX m r x y| := by
          rw [h_eq_sub]
          calc |∫ y in Icc (-1 : ℝ) 1, (GderivX m (r + h) x y - GderivX m r x y) * g y (t₁ - r)|
              ≤ ∫ y in Icc (-1 : ℝ) 1, |(GderivX m (r + h) x y - GderivX m r x y) * g y (t₁ - r)| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (μ := volume.restrict (Icc (-1 : ℝ) 1))
                  (fun y => (GderivX m (r + h) x y - GderivX m r x y) * g y (t₁ - r))
            _ ≤ ∫ y in Icc (-1 : ℝ) 1, G0 * |GderivX m (r + h) x y - GderivX m r x y| := by
                have hint_s : IntegrableOn (fun y =>
                    (GderivX m (r + h) x y - GderivX m r x y) * g y (t₁ - r)) (Icc (-1 : ℝ) 1) :=
                  (h_i2.sub h_i1).congr_fun (fun y _ => by dsimp; ring) measurableSet_Icc
                refine setIntegral_mono_on hint_s.norm
                  (((GderivX_integrable_y m hr_h x).sub (GderivX_integrable_y m hr x)).abs.const_mul G0)
                  measurableSet_Icc fun y hy => ?_
                rw [abs_mul, mul_comm G0 _]
                exact mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - r) ⟨hy, trivial⟩) (abs_nonneg _)
            _ = G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y - GderivX m r x y| :=
                integral_const_mul _ _
        have hk_l1 := GderivX_time_diff_L1 hm hr hh x
        have hk_cmp : (if m = 0 then 1 / r else 5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r)) ≤ C_k := by
          dsimp [C_k]; split_ifs
          · exact one_div_le_one_div_of_le hδ hdr
          · refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hs : Real.sqrt δ ≤ Real.sqrt r := Real.sqrt_le_sqrt hdr
            have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
            nlinarith [mul_le_mul hdr hs (Real.sqrt_nonneg _) hr.le]
        refine h_in.trans (mul_le_mul_of_nonneg_left (hk_l1.trans (mul_le_mul_of_nonneg_left hk_cmp hh)) hg.nonneg)
      have hterm1 : |Real.exp (-lam * (r + h)) - Real.exp (-lam * r)| * |S2| ≤
          (lam * h * G0) * (if m = 0 then Real.exp (-lam * r)
            else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by
        have hmul := mul_le_mul h_ediff hS2_bd (abs_nonneg _) (by positivity)
        refine hmul.trans_eq ?_
        split_ifs <;> ring
      have hterm2 : Real.exp (-lam * r) * |S2 - S1| ≤ (G0 * h * C_k) * Real.exp (-lam * r) := by
        have hmul := mul_le_mul_of_nonneg_left hSdiff_bd (Real.exp_pos (-lam * r)).le
        refine hmul.trans_eq ?_
        ring
      calc |Real.exp (-lam * (r + h)) * S2 - Real.exp (-lam * r) * S1|
          = |(Real.exp (-lam * (r + h)) - Real.exp (-lam * r)) * S2 +
              Real.exp (-lam * r) * (S2 - S1)| := by rw [hsplit_d]
        _ ≤ |Real.exp (-lam * (r + h)) - Real.exp (-lam * r)| * |S2| +
              Real.exp (-lam * r) * |S2 - S1| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-lam * r))]
        _ ≤ _ := add_le_add hterm1 hterm2
    have hmono := integral_mono_ae (h_shift_int.sub hi1_Ici).norm h_dom h_ae
    refine hnorm.trans (hmono.trans ?_)
    have h_int1 : IntegrableOn (fun r : ℝ => (lam * h * G0) *
        (if m = 0 then Real.exp (-lam * r)
          else Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (Ici δ) := by
      by_cases hm0 : m = 0
      · subst hm0; exact ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
      · simp only [hm0, ↓reduceIte]
        exact ((Ioi_exp_div_sqrt_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
    have h_int2 : IntegrableOn (fun r : ℝ => (G0 * h * C_k) * Real.exp (-lam * r)) (Ici δ) :=
      ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
    rw [integral_add h_int1 h_int2]
    have hG0nn : 0 ≤ G0 := hg.nonneg
    have hbd1 : ∫ r in Ici δ, (lam * h * G0) *
        (if m = 0 then Real.exp (-lam * r)
          else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) ≤
        G0 * (h * C_exp) := by
      have hsub_le : ∫ r in Ici δ, (if m = 0 then Real.exp (-lam * r)
          else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) ≤
          if m = 0 then 1 / lam else 1 / Real.sqrt lam := by
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte]; exact Ici_exp_le hlam hδ
        · simp only [hm0, ↓reduceIte]
          have hset := setIntegral_mono_set (Ioi_exp_div_sqrt_integrable hlam)
            (Eventually.of_forall fun r => by positivity) (Ici_subset_Ioi.mpr hδ).eventuallyLE
          exact hset.trans_eq (Ioi_exp_div_sqrt_integral hlam)
      have hpull : ∫ r in Ici δ, (lam * h * G0) *
          (if m = 0 then Real.exp (-lam * r)
            else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) =
          (lam * h * G0) * ∫ r in Ici δ, (if m = 0 then Real.exp (-lam * r)
            else Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := integral_const_mul _ _
      rw [hpull]
      refine (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq ?_
      dsimp [C_exp]; split_ifs
      · field_simp
      · have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        field_simp
        rw [Real.sq_sqrt hlam.le]
        ring
    have hbd2 : ∫ r in Ici δ, (G0 * h * C_k) * Real.exp (-lam * r) ≤ G0 * (h * C_ker) := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (Ici_exp_le hlam hδ) (by positivity)).trans_eq ?_
      dsimp [C_k, C_ker]; split_ifs <;> ring
    linarith
  have h_eq_t2 : (∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) +
      ∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r) =
      (∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) +
      (∫ r in Ico δ (δ + h), φ₂ r) + ∫ r in Ici δ, φ₂ (r + h) := by
    change _ + ∫ r in Ici δ, φ₂ r = _
    rw [hsplit_Ici, hshift_eq]; ring
  let A1 := ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)
  let B1 := ∫ r in Ici δ, Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)
  let A2 := ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)
  let C2 := ∫ r in Ico δ (δ + h), φ₂ r
  let D2 := ∫ r in Ici δ, φ₂ (r + h)
  have htri : |(A2 + C2 + D2) - (A1 + B1)| ≤ |A2| + |A1| + |C2| + |D2 - B1| := by
    calc |(A2 + C2 + D2) - (A1 + B1)| = |(A2 - A1) + C2 + (D2 - B1)| := by congr 1; ring
      _ ≤ |(A2 - A1) + C2| + |D2 - B1| := abs_add_le _ _
      _ ≤ (|A2 - A1| + |C2|) + |D2 - B1| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|A2| + |A1|) + |C2|) + |D2 - B1| :=
          add_le_add (add_le_add (abs_sub A2 A1) le_rfl) le_rfl
  calc |(∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) +
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) -
      ((∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)) +
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₁ - r)))|
      = |(A2 + C2 + D2) - (A1 + B1)| := by rw [h_eq_t2]
    _ ≤ |A2| + |A1| + |C2| + |D2 - B1| := htri
    _ ≤ tailB + tailB + G0 * (h * (if m = 0 then 1 else 1 / Real.sqrt (Real.pi * δ))) +
          G0 * (h * C_exp + h * C_ker) := by
        exact add_le_add (add_le_add (add_le_add ht2 ht1) hico) hmid
    _ = _ := by dsimp [tailB, h, C_exp, C_ker]; split_ifs <;> ring

theorem GderivXPot_continuous {m : ℕ} (hm : m ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    Continuous (fun p : ℝ × ℝ => GderivXPot m lam g p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, t₀⟩ ε hε
  let Gp : ℝ := max G0 1
  have hGp : 0 < Gp := by positivity

  let δ : ℝ := min 1 ((ε / (32 * Gp)) ^ 2)
  have hδ : 0 < δ := by positivity
  have htail_bd : 2 * G0 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) ≤ ε / 4 := by
    have hsqrt_le : 2 * Real.sqrt (δ / Real.pi) ≤ 2 * (ε / (32 * Gp)) := by
      have h1 : δ / Real.pi ≤ (ε / (32 * Gp)) ^ 2 := by
        have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
        exact (div_le_self (by positivity) hpi).trans (min_le_right _ _)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      linarith
    have hδ_le : δ ≤ ε / (32 * Gp) := by
      have hsq : δ ≤ (ε / (32 * Gp)) ^ 2 := min_le_right _ _
      have hle1 : δ ≤ 1 := min_le_left _ _
      by_cases hc : ε / (32 * Gp) ≤ 1
      · calc δ ≤ (ε / (32 * Gp)) ^ 2 := hsq
          _ = (ε / (32 * Gp)) * (ε / (32 * Gp)) := sq _
          _ ≤ 1 * (ε / (32 * Gp)) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ε / (32 * Gp) := one_mul _
      · push Not at hc; exact hle1.trans hc.le
    have hG0_le : G0 ≤ Gp := le_max_left _ _
    by_cases hm0 : m = 0
    · subst hm0; simp only [↓reduceIte]
      calc 2 * G0 * δ ≤ 2 * Gp * (ε / (32 * Gp)) :=
            mul_le_mul (by linarith) hδ_le hδ.le (by positivity)
        _ = ε / 16 := by field_simp; ring
        _ ≤ ε / 4 := by linarith
    · simp only [hm0, ↓reduceIte]
      calc 2 * G0 * (2 * Real.sqrt (δ / Real.pi))
          ≤ 2 * Gp * (2 * (ε / (32 * Gp))) :=
            mul_le_mul (by linarith) hsqrt_le (by positivity) (by positivity)
        _ = ε / 8 := by field_simp; ring
        _ ≤ ε / 4 := by linarith
  let Cx : ℝ := Gp * (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ))
  let Ct : ℝ := Gp * ((if m = 0 then 1 else 1 / Real.sqrt (Real.pi * δ)) +
    (if m = 0 then 1 else Real.sqrt lam) +
    (if m = 0 then 1 / (lam * δ) else 5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ)))
  have hCx : 0 < Cx := by dsimp [Cx]; split_ifs <;> positivity
  have hCt : 0 < Ct := by dsimp [Ct]; split_ifs <;> positivity
  let η : ℝ := min (ε / (4 * Cx)) (ε / (4 * Ct))
  refine ⟨η, by positivity, fun p hp => ?_⟩
  have hdist_max : max (dist p.1 x₀) (dist p.2 t₀) < η := by
    have : dist p (x₀, t₀) = max (dist p.1 x₀) (dist p.2 t₀) := Prod.dist_eq
    linarith
  have hx_lt : |p.1 - x₀| < ε / (4 * Cx) := by
    rw [← Real.dist_eq]
    exact ((le_max_left _ _).trans_lt hdist_max).trans_le (min_le_left _ _)
  have ht_lt : |p.2 - t₀| < ε / (4 * Ct) := by
    rw [← Real.dist_eq]
    exact ((le_max_right _ _).trans_lt hdist_max).trans_le (min_le_right _ _)
  have hspace : |GderivXPot m lam g p.1 p.2 - GderivXPot m lam g x₀ p.2| < ε / 2 := by
    have hsp := GderivXPot_space_diff_le hm hlam hδ hg p.1 x₀ p.2
    have hmid : G0 * (|p.1 - x₀| *
        (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ))) < ε / 4 := by
      calc G0 * (|p.1 - x₀| *
            (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ)))
          ≤ |p.1 - x₀| * Cx := by
            have hle := le_max_left G0 1
            have hnn : 0 ≤ (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ)) := by
              split_ifs <;> positivity
            calc G0 * (|p.1 - x₀| * _) = |p.1 - x₀| * (G0 * _) := by ring
              _ ≤ |p.1 - x₀| * Cx :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hnn) (abs_nonneg _)
        _ < (ε / (4 * Cx)) * Cx := mul_lt_mul_of_pos_right hx_lt hCx
        _ = ε / 4 := by field_simp
    linarith
  have htime : |GderivXPot m lam g x₀ p.2 - GderivXPot m lam g x₀ t₀| < ε / 2 := by
    have htm : |GderivXPot m lam g x₀ p.2 - GderivXPot m lam g x₀ t₀| ≤
        G0 * (2 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
          |p.2 - t₀| * (Ct / Gp)) := by
      rcases le_total t₀ p.2 with hle | hle
      · have h1 := GderivXPot_time_diff_le hm hlam hδ hg x₀ hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        refine h1.trans_eq ?_
        dsimp [Ct]; field_simp; ring
      · have h1 := GderivXPot_time_diff_le hm hlam hδ hg x₀ hle
        rw [abs_sub_comm, abs_sub_comm p.2 t₀, abs_of_nonneg (sub_nonneg.mpr hle)]
        refine h1.trans_eq ?_
        dsimp [Ct]; field_simp; ring
    have hmid : G0 * (|p.2 - t₀| * (Ct / Gp)) < ε / 4 := by
      calc G0 * (|p.2 - t₀| * (Ct / Gp)) = |p.2 - t₀| * ((G0 / Gp) * Ct) := by ring
        _ ≤ |p.2 - t₀| * (1 * Ct) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hCt.le) (abs_nonneg _)
            exact div_le_one_of_le₀ (le_max_left _ _) hGp.le
        _ = |p.2 - t₀| * Ct := by ring
        _ < (ε / (4 * Ct)) * Ct := mul_lt_mul_of_pos_right ht_lt hCt
        _ = ε / 4 := by field_simp
    have hmul : G0 * (2 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
        |p.2 - t₀| * (Ct / Gp)) =
        2 * G0 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
          G0 * (|p.2 - t₀| * (Ct / Gp)) := by ring
    linarith
  rw [Real.dist_eq]
  calc |GderivXPot m lam g p.1 p.2 - GderivXPot m lam g x₀ t₀|
      ≤ |GderivXPot m lam g p.1 p.2 - GderivXPot m lam g x₀ p.2| +
          |GderivXPot m lam g x₀ p.2 - GderivXPot m lam g x₀ t₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hspace htime
    _ = ε := add_halves ε

theorem Rlam_continuous {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) :
    Continuous (fun p : ℝ × ℝ => Rlam lam g p.1 p.2) := by
  have h := GderivXPot_continuous (m := 0) (by norm_num) hlam hg
  refine h.congr fun p => ?_
  exact (Rlam_eq_GderivXPot_zero lam g p.1 p.2).symm

theorem Plam_continuous {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) :
    Continuous (fun p : ℝ × ℝ => Plam lam g p.1 p.2) :=
  GderivXPot_continuous (m := 1) (by norm_num) hlam hg

end Rev129PeriodicTransmission
