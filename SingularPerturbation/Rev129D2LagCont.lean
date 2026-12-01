import SingularPerturbation.Rev129D2LagFubini

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

private lemma GderivXPotIci_r_shift_L1 (m : ℕ) {ε lam s h : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hs : ε ≤ s) (hh : 0 ≤ h) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1,
      |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
        Real.exp (-lam * s) * GderivX m s x y| ≤
      h * Real.exp (-lam * s) *
        (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
          lam * Cconst m * ε ^ (-(m : ℝ) / 2)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs
  let F : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-lam * p.1) * (GderivX (m + 2) p.1 x p.2 - lam * GderivX m p.1 x p.2)
  have hF_cont : ContinuousOn F (Icc s (s + h) ×ˢ Icc (-1 : ℝ) 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1, x, p.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hm2 : ContinuousOn (fun p : ℝ × ℝ => GderivX (m + 2) p.1 x p.2)
        (Icc s (s + h) ×ˢ Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn (m + 2)).comp h1.continuousOn fun p hp =>
        ⟨lt_of_lt_of_le hs_pos hp.1.1, trivial⟩).congr fun _ _ => rfl
    have hm0 : ContinuousOn (fun p : ℝ × ℝ => GderivX m p.1 x p.2)
        (Icc s (s + h) ×ˢ Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn m).comp h1.continuousOn fun p hp =>
        ⟨lt_of_lt_of_le hs_pos hp.1.1, trivial⟩).congr fun _ _ => rfl
    have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-lam * p.1))
        (Icc s (s + h) ×ˢ Icc (-1 : ℝ) 1) :=
      ((continuous_const.mul continuous_fst).rexp).continuousOn
    exact hexp.mul (hm2.sub (continuousOn_const.mul hm0))
  have hF_int : Integrable (fun p => |F p|)
      ((volume.restrict (Icc s (s + h))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hF_cont.abs.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h_pt : ∀ y ∈ Icc (-1 : ℝ) 1,
      |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
        Real.exp (-lam * s) * GderivX m s x y| ≤
        ∫ u in Icc s (s + h), |F (u, y)| := fun y hy => by
    have hK_deriv : ∀ u ∈ Icc s (s + h),
        HasDerivAt (fun r => Real.exp (-lam * r) * GderivX m r x y) (F (u, y)) u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hs_pos hu.1
      have hd1 : HasDerivAt (fun r => Real.exp (-lam * r)) (-lam * Real.exp (-lam * u)) u :=
        (((hasDerivAt_id u).const_mul (-lam)).exp).congr_deriv (by dsimp; ring)
      have hd2 := GderivX_hasDerivAt_r m hu_pos x y
      convert hd1.mul hd2 using 1
      dsimp [F]; ring
    have hFu_cont : ContinuousOn (fun u => F (u, y)) (Icc s (s + h)) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, hy⟩
    have hs_le : s ≤ s + h := by linarith
    have hftc : ∫ u in s..s + h, F (u, y) =
        Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
          Real.exp (-lam * s) * GderivX m s x y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hK_deriv u (Set.uIcc_of_le hs_le ▸ hu))
        (hFu_cont.intervalIntegrable_of_Icc hs_le)
    rw [← hftc, intervalIntegral.integral_of_le hs_le, ← integral_Icc_eq_integral_Ioc]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Icc s (s + h))) (fun u => F (u, y))
  have hdiff_cont : ContinuousOn (fun y =>
      |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
        Real.exp (-lam * s) * GderivX m s x y|) (Icc (-1 : ℝ) 1) := by
    have hsh : 0 < s + h := by linarith
    have hc1 : ContinuousOn (fun y => Real.exp (-lam * (s + h)) * GderivX m (s + h) x y)
        (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (((GderivX_continuousOn m).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hsh, trivial⟩).congr fun _ _ => rfl)
    have hc2 : ContinuousOn (fun y => Real.exp (-lam * s) * GderivX m s x y)
        (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (((GderivX_continuousOn m).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hs_pos, trivial⟩).congr fun _ _ => rfl)
    exact (hc1.sub hc2).abs
  have hmono1 : ∫ y in Icc (-1 : ℝ) 1,
      |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
        Real.exp (-lam * s) * GderivX m s x y| ≤
      ∫ y in Icc (-1 : ℝ) 1, ∫ u in Icc s (s + h), |F (u, y)| :=
    setIntegral_mono_on (hdiff_cont.integrableOn_compact isCompact_Icc)
      hF_int.integral_prod_right measurableSet_Icc h_pt
  have hfub : ∫ y in Icc (-1 : ℝ) 1, ∫ u in Icc s (s + h), |F (u, y)| =
      ∫ u in Icc s (s + h), ∫ y in Icc (-1 : ℝ) 1, |F (u, y)| := by
    rw [← integral_prod (fun p => |F p|) hF_int, integral_prod_symm (fun p => |F p|) hF_int]
  have hinner_u : ∀ u ∈ Icc s (s + h),
      ∫ y in Icc (-1 : ℝ) 1, |F (u, y)| ≤
        Real.exp (-lam * s) *
          (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
            lam * Cconst m * ε ^ (-(m : ℝ) / 2)) := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hs_pos hu.1
    have hu_ge : ε ≤ u := hs.trans hu.1
    have hexp_le : Real.exp (-lam * u) ≤ Real.exp (-lam * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.1, hlam])
    have hrpow2 : u ^ (-((m + 2 : ℕ) : ℝ) / 2) ≤ ε ^ (-((m + 2 : ℕ) : ℝ) / 2) := by
      rw [show -((m + 2 : ℕ) : ℝ) / 2 = -(((m + 2 : ℕ) : ℝ) / 2) by ring,
        Real.rpow_neg hu_pos.le, Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le hu_ge (by positivity))
    have hrpow0 : u ^ (-(m : ℝ) / 2) ≤ ε ^ (-(m : ℝ) / 2) := by
      rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg hu_pos.le, Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le hu_ge (by positivity))
    have hpt_u : IntegrableOn (fun y => |F (u, y)|) (Icc (-1 : ℝ) 1) :=
      (hF_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨hu, hy⟩).integrableOn_compact isCompact_Icc
    have hdom_u : IntegrableOn (fun y => Real.exp (-lam * u) *
        (|GderivX (m + 2) u x y| + lam * |GderivX m u x y|)) (Icc (-1 : ℝ) 1) :=
      ((GderivX_integrable_y (m + 2) hu_pos x).abs.add
        ((GderivX_integrable_y m hu_pos x).abs.const_mul lam)).const_mul _
    have hle1 : ∫ y in Icc (-1 : ℝ) 1, |F (u, y)| ≤
        ∫ y in Icc (-1 : ℝ) 1, Real.exp (-lam * u) *
          (|GderivX (m + 2) u x y| + lam * |GderivX m u x y|) := by
      refine setIntegral_mono_on hpt_u hdom_u measurableSet_Icc fun y _ => ?_
      dsimp [F]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc |GderivX (m + 2) u x y - lam * GderivX m u x y|
          ≤ |GderivX (m + 2) u x y| + |lam * GderivX m u x y| := abs_sub _ _
        _ = |GderivX (m + 2) u x y| + lam * |GderivX m u x y| := by
            rw [abs_mul, abs_of_pos hlam]
    rw [integral_const_mul, integral_add (GderivX_integrable_y (m + 2) hu_pos x).abs
      ((GderivX_integrable_y m hu_pos x).abs.const_mul lam), integral_const_mul] at hle1
    have h1 : (∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y|) ≤
        Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) :=
      (GderivX_L1_le (m + 2) hu_pos x).trans
        (mul_le_mul_of_nonneg_left hrpow2 (Cconst_nonneg (m + 2)))
    have h2 : lam * (∫ y in Icc (-1 : ℝ) 1, |GderivX m u x y|) ≤
        lam * (Cconst m * ε ^ (-(m : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left
        ((GderivX_L1_le m hu_pos x).trans (mul_le_mul_of_nonneg_left hrpow0 (Cconst_nonneg m)))
        hlam.le
    have h_sum_le : (∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y|) +
        lam * (∫ y in Icc (-1 : ℝ) 1, |GderivX m u x y|) ≤
        Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) + lam * Cconst m * ε ^ (-(m : ℝ) / 2) := by
      calc (∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y|) +
            lam * (∫ y in Icc (-1 : ℝ) 1, |GderivX m u x y|)
          ≤ Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
              lam * (Cconst m * ε ^ (-(m : ℝ) / 2)) := add_le_add h1 h2
        _ = _ := by ring
    have hsum_nn : 0 ≤ Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
        lam * Cconst m * ε ^ (-(m : ℝ) / 2) :=
      add_nonneg (mul_nonneg (Cconst_nonneg _) (Real.rpow_nonneg hε.le _))
        (mul_nonneg (mul_nonneg hlam.le (Cconst_nonneg _)) (Real.rpow_nonneg hε.le _))
    calc ∫ y in Icc (-1 : ℝ) 1, |F (u, y)|
        ≤ Real.exp (-lam * u) *
            ((∫ a in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x a|) +
              lam * ∫ a in Icc (-1 : ℝ) 1, |GderivX m u x a|) := hle1
      _ ≤ Real.exp (-lam * u) *
            (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
              lam * Cconst m * ε ^ (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h_sum_le (Real.exp_pos _).le
      _ ≤ Real.exp (-lam * s) *
            (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
              lam * Cconst m * ε ^ (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hexp_le hsum_nn
  calc ∫ y in Icc (-1 : ℝ) 1,
        |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
          Real.exp (-lam * s) * GderivX m s x y|
      ≤ ∫ u in Icc s (s + h), ∫ y in Icc (-1 : ℝ) 1, |F (u, y)| := hmono1.trans_eq hfub
    _ ≤ ∫ _ in Icc s (s + h), Real.exp (-lam * s) *
          (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
            lam * Cconst m * ε ^ (-(m : ℝ) / 2)) :=
        setIntegral_mono_on hF_int.integral_prod_left
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hinner_u
    _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring

lemma GderivXPotIci_time_diff_le (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x : ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hsmall : t₂ - t₁ ≤ ε / 2) :
    |GderivXPotIci m ε lam g x t₂ - GderivXPotIci m ε lam g x t₁| ≤
      G0 * (Cconst m * ε ^ (-(m : ℝ) / 2) +
        (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
          lam * Cconst m * ε ^ (-(m : ℝ) / 2)) / lam) * (t₂ - t₁) := by
  let h : ℝ := t₂ - t₁
  have hh0 : 0 ≤ h := sub_nonneg.mpr ht
  have hεh_pos : 0 < ε - h := by dsimp [h]; linarith
  have hshift_eq : GderivXPotIci m ε lam g x t₂ =
      ∫ s in Ici (ε - h), Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s) := by
    have hmp := measurePreserving_add_right volume h
    have hpre : (fun s => s + h) ⁻¹' Ici ε = Ici (ε - h) := by
      ext s; simp only [mem_preimage, mem_Ici]; constructor <;> intro hm <;> linarith
    have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight h).measurableEmbedding
      (fun r => Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r))
      (Ici ε)
    rw [hpre] at hs
    rw [GderivXPotIci, ← hs]
    refine setIntegral_congr_fun measurableSet_Ici fun s _ => ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [show t₂ - (s + h) = t₁ - s by dsimp [h]; ring]
  have hint_t₂_shift : IntegrableOn (fun s : ℝ => Real.exp (-lam * (s + h)) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) (Ici (ε - h)) := by
    have hint2 := GderivX_prod_integrable_Ici m hε hlam hg x t₂
    have h_outer : IntegrableOn (fun r : ℝ => Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) (Ici ε) := by
      refine hint2.integral_prod_left.congr (Eventually.of_forall fun r => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_; ring
    have hmp := measurePreserving_add_right volume h
    have hpre : (fun s => s + h) ⁻¹' Ici ε = Ici (ε - h) := by
      ext s; simp only [mem_preimage, mem_Ici]; constructor <;> intro hm <;> linarith
    have hint_pre : IntegrableOn ((fun r : ℝ => Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)) ∘ fun s => s + h) (Ici (ε - h)) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight h).measurableEmbedding).mpr
        h_outer
    refine hint_pre.congr_fun (fun s _ => ?_) measurableSet_Ici
    simp only [Function.comp_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [show t₂ - (s + h) = t₁ - s by dsimp [h]; ring]
  have huni : Ici (ε - h) = Ico (ε - h) ε ∪ Ici ε := by
    ext s; simp only [mem_Ici, mem_union, mem_Ico]; constructor
    · intro hs; by_cases hlt : s < ε <;> [exact Or.inl ⟨hs, hlt⟩; exact Or.inr (not_lt.mp hlt)]
    · rintro (⟨hs, _⟩ | hs); exact hs; linarith
  have hdisj : Disjoint (Ico (ε - h) ε) (Ici ε) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
  rw [hshift_eq, huni, setIntegral_union hdisj measurableSet_Ici
    (hint_t₂_shift.mono_set Ico_subset_Ici_self)
    (hint_t₂_shift.mono_set (Ici_subset_Ici.mpr (by linarith)))]
  have hint_t₁ : IntegrableOn (fun s : ℝ => Real.exp (-lam * s) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s)) (Ici ε) := by
    refine (GderivX_prod_integrable_Ici m hε hlam hg x t₁).integral_prod_left.congr
      (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_; ring
  have hint_t₂_ici : IntegrableOn (fun s : ℝ => Real.exp (-lam * (s + h)) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) (Ici ε) :=
    hint_t₂_shift.mono_set (Ici_subset_Ici.mpr (by linarith))
  have hsplit : (∫ s in Ico (ε - h) ε, Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) +
      (∫ s in Ici ε, Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
      GderivXPotIci m ε lam g x t₁ =
      (∫ s in Ico (ε - h) ε, Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) +
      ∫ s in Ici ε, ((Real.exp (-lam * (s + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
        (Real.exp (-lam * s) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s))) := by
    dsimp [GderivXPotIci]
    have hsub_i := integral_sub hint_t₂_ici hint_t₁
    rw [hsub_i]
    ring
  rw [hsplit]
  have hA_le : |∫ s in Ico (ε - h) ε, Real.exp (-lam * (s + h)) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)| ≤
      G0 * (Cconst m * ε ^ (-(m : ℝ) / 2)) * h := by
    have hnormA : |∫ s in Ico (ε - h) ε, Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)| ≤
        ∫ s in Ico (ε - h) ε, ‖Real.exp (-lam * (s + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ico (ε - h) ε))
        (fun s => Real.exp (-lam * (s + h)) * ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s))
    have hmp := measurePreserving_add_right volume h
    have hpre_ico : (fun s => s + h) ⁻¹' Ico ε (ε + h) = Ico (ε - h) ε := by
      ext s; simp only [mem_preimage, mem_Ico]; constructor <;> intro hm <;> constructor <;> linarith
    have hs_norm : ∫ s in Ico (ε - h) ε, ‖Real.exp (-lam * (s + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)‖ =
        ∫ r in Ico ε (ε + h), ‖Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖ := by
      have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight h).measurableEmbedding
        (fun r => ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖)
        (Ico ε (ε + h))
      rw [hpre_ico] at hs
      rw [← hs]
      refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
      rw [show t₂ - (s + h) = t₁ - s by dsimp [h]; ring]
    have hae_le : ∀ᵐ r ∂(volume.restrict (Ico ε (ε + h))),
        ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r)‖ ≤
          G0 * Cconst m * ε ^ (-(m : ℝ) / 2) * Real.exp (-lam * r) :=
      ae_restrict_of_ae_restrict_of_subset
        (fun r (hr : r ∈ Ico ε (ε + h)) => (hr.1 : r ∈ Ici ε))
        (GderivX_Ici_norm_ae_le m (lam := lam) hε hg x t₂)
    have hint_r_ico : IntegrableOn (fun r => ‖Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖) (Ico ε (ε + h)) := by
      have h2 : IntegrableOn (fun r => ‖∫ y in Icc (-1 : ℝ) 1,
          Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r)‖) (Ici ε) :=
        (GderivX_prod_integrable_Ici m hε hlam hg x t₂).integral_prod_left.norm
      refine (h2.mono_set Ico_subset_Ici_self).congr_fun (fun r _ => ?_) measurableSet_Ico
      dsimp only
      rw [← integral_const_mul]
      refine congrArg norm (setIntegral_congr_fun measurableSet_Icc fun y _ => by ring)
    have hnorm_in : ∀ᵐ r ∂(volume.restrict (Ico ε (ε + h))),
        ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖ ≤
          G0 * (Cconst m * ε ^ (-(m : ℝ) / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico, hae_le] with r hr hr_le
      have hr0 : 0 ≤ r := le_trans hε.le hr.1
      have hexp1 : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h_in1 : ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r)‖ ≤
          ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r)‖ := by
        have h_eq : Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t₂ - r) =
            ∫ y in Icc (-1 : ℝ) 1, Real.exp (-lam * r) * GderivX m r x y * g y (t₂ - r) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
        rw [h_eq]
        exact norm_integral_le_integral_norm _
      refine h_in1.trans (hr_le.trans ?_)
      have hCm_nn : 0 ≤ G0 * Cconst m * ε ^ (-(m : ℝ) / 2) :=
        mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg m)) (Real.rpow_nonneg hε.le _)
      calc G0 * Cconst m * ε ^ (-(m : ℝ) / 2) * Real.exp (-lam * r)
          ≤ G0 * Cconst m * ε ^ (-(m : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp1 hCm_nn
        _ = G0 * (Cconst m * ε ^ (-(m : ℝ) / 2)) := by ring
    have h_const_int := integral_mono_ae hint_r_ico
      (integrableOn_const (hs := measure_Ico_lt_top.ne)) hnorm_in
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)] at h_const_int
    refine hnormA.trans (hs_norm ▸ h_const_int.trans_eq (by ring))
  have hB_le : |∫ s in Ici ε, ((Real.exp (-lam * (s + h)) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
      (Real.exp (-lam * s) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s)))| ≤
      G0 * ((Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
        lam * Cconst m * ε ^ (-(m : ℝ) / 2)) / lam) * h := by
    have hnormB : |∫ s in Ici ε, ((Real.exp (-lam * (s + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
        (Real.exp (-lam * s) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s)))| ≤
        ∫ s in Ici ε, ‖(Real.exp (-lam * (s + h)) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
          (Real.exp (-lam * s) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s))‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ici ε))
        (fun s => (Real.exp (-lam * (s + h)) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
          (Real.exp (-lam * s) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s)))
    let C_B : ℝ := G0 * h * (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
      lam * Cconst m * ε ^ (-(m : ℝ) / 2))
    have hdomB : IntegrableOn (fun s : ℝ => C_B * Real.exp (-lam * s)) (Ici ε) :=
      ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hε)).const_mul C_B
    have hae_B : ∀ᵐ s ∂(volume.restrict (Ici ε)),
        ‖(Real.exp (-lam * (s + h)) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
          (Real.exp (-lam * s) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s))‖ ≤
          C_B * Real.exp (-lam * s) := by
      have h_slice_t1 : ∀ᵐ s ∂(volume.restrict (Ici ε)),
          AEStronglyMeasurable (fun y => g y (t₁ - s)) (volume.restrict (Icc (-1 : ℝ) 1)) :=
        ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ioi.mpr hε)
          (aestronglyMeasurable_slice_sub hg t₁).prodMk_left
      filter_upwards [ae_restrict_mem measurableSet_Ici, h_slice_t1] with s hs_mem hgs
      have hs_pos : 0 < s := lt_of_lt_of_le hε hs_mem
      have hsh_pos : 0 < s + h := by linarith
      have hint_s1 : IntegrableOn (fun y => Real.exp (-lam * s) * GderivX m s x y * g y (t₁ - s))
          (Icc (-1 : ℝ) 1) := by
        have hGm : AEStronglyMeasurable (fun y => Real.exp (-lam * s) * GderivX m s x y)
            (volume.restrict (Icc (-1 : ℝ) 1)) :=
          (continuousOn_const.mul (((GderivX_continuousOn m).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
            fun _ _ => ⟨hs_pos, trivial⟩).congr fun _ _ => rfl)).aestronglyMeasurable
            measurableSet_Icc
        refine ((GderivX_integrable_y m hs_pos x).abs.const_mul (Real.exp (-lam * s) * G0)).mono'
          (hGm.mul hgs) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h0 : 0 ≤ Real.exp (-lam * s) * |GderivX m s x y| := by positivity
        calc Real.exp (-lam * s) * |GderivX m s x y| * |g y (t₁ - s)|
            ≤ Real.exp (-lam * s) * |GderivX m s x y| * G0 :=
              mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - s) ⟨hy, trivial⟩) h0
          _ = Real.exp (-lam * s) * G0 * |GderivX m s x y| := by ring
      have hint_s2 : IntegrableOn
          (fun y => Real.exp (-lam * (s + h)) * GderivX m (s + h) x y * g y (t₁ - s))
          (Icc (-1 : ℝ) 1) := by
        have hGm : AEStronglyMeasurable (fun y => Real.exp (-lam * (s + h)) * GderivX m (s + h) x y)
            (volume.restrict (Icc (-1 : ℝ) 1)) :=
          (continuousOn_const.mul (((GderivX_continuousOn m).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
            fun _ _ => ⟨hsh_pos, trivial⟩).congr fun _ _ => rfl)).aestronglyMeasurable
            measurableSet_Icc
        refine ((GderivX_integrable_y m hsh_pos x).abs.const_mul (Real.exp (-lam * (s + h)) * G0)).mono'
          (hGm.mul hgs) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h0 : 0 ≤ Real.exp (-lam * (s + h)) * |GderivX m (s + h) x y| := by positivity
        calc Real.exp (-lam * (s + h)) * |GderivX m (s + h) x y| * |g y (t₁ - s)|
            ≤ Real.exp (-lam * (s + h)) * |GderivX m (s + h) x y| * G0 :=
              mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - s) ⟨hy, trivial⟩) h0
          _ = Real.exp (-lam * (s + h)) * G0 * |GderivX m (s + h) x y| := by ring
      have heq_sub : (Real.exp (-lam * (s + h)) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
          (Real.exp (-lam * s) *
            ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s)) =
          ∫ y in Icc (-1 : ℝ) 1, (Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
            Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
          (hint_s2.congr_fun (fun _ _ => mul_assoc _ _ _) measurableSet_Icc)
          (hint_s1.congr_fun (fun _ _ => mul_assoc _ _ _) measurableSet_Icc)]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_; ring
      rw [heq_sub, Real.norm_eq_abs]
      have h_int_diff := hint_s2.sub hint_s1
      have h_norm_y : |∫ y in Icc (-1 : ℝ) 1, (Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
          Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s)| ≤
          ∫ y in Icc (-1 : ℝ) 1, G0 * |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
            Real.exp (-lam * s) * GderivX m s x y| := by
        have h1 : |∫ y in Icc (-1 : ℝ) 1, (Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
              Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s)| ≤
            ∫ y in Icc (-1 : ℝ) 1, ‖(Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
              Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s)‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Icc (-1 : ℝ) 1))
            (fun y => (Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
              Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s))
        have hint_lhs : IntegrableOn (fun y => ‖(Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
            Real.exp (-lam * s) * GderivX m s x y) * g y (t₁ - s)‖) (Icc (-1 : ℝ) 1) :=
          (h_int_diff.congr_fun (fun y _ => by dsimp; ring) measurableSet_Icc).norm
        have hint_rhs : IntegrableOn (fun y => G0 *
            |Real.exp (-lam * (s + h)) * GderivX m (s + h) x y -
              Real.exp (-lam * s) * GderivX m s x y|) (Icc (-1 : ℝ) 1) :=
          ((GderivX_integrable_y m hsh_pos x).const_mul _).sub
            ((GderivX_integrable_y m hs_pos x).const_mul _) |>.abs.const_mul G0
        refine h1.trans (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun y hy => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm G0]
        exact mul_le_mul_of_nonneg_left (hg.bound (y, t₁ - s) ⟨hy, trivial⟩) (abs_nonneg _)
      rw [integral_const_mul] at h_norm_y
      have hL1 := GderivXPotIci_r_shift_L1 m hε hlam hs_mem hh0 x
      exact h_norm_y.trans ((mul_le_mul_of_nonneg_left hL1 hg.nonneg).trans_eq (by dsimp [C_B]; ring))
    have hint_diff_norm : IntegrableOn (fun s => ‖(Real.exp (-lam * (s + h)) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m (s + h) x y * g y (t₁ - s)) -
        (Real.exp (-lam * s) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m s x y * g y (t₁ - s))‖) (Ici ε) :=
      (hint_t₂_ici.sub hint_t₁).norm
    have h_int_B := integral_mono_ae hint_diff_norm hdomB hae_B
    have h_exp_le : ∫ s in Ici ε, C_B * Real.exp (-lam * s) ≤ C_B / lam := by
      rw [integral_const_mul]
      have hsub := setIntegral_mono_set (Ioi_exp_neg_mul_integrable hlam)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hr => lt_of_lt_of_le hε hr)
      rw [Ioi_exp_neg_mul_integral hlam] at hsub
      have hCB_nn : 0 ≤ C_B := mul_nonneg (mul_nonneg hg.nonneg hh0)
        (add_nonneg (mul_nonneg (Cconst_nonneg _) (Real.rpow_nonneg hε.le _))
          (mul_nonneg (mul_nonneg hlam.le (Cconst_nonneg _)) (Real.rpow_nonneg hε.le _)))
      exact (mul_le_mul_of_nonneg_left hsub hCB_nn).trans_eq (by ring)
    exact hnormB.trans (h_int_B.trans (h_exp_le.trans_eq (by dsimp [C_B]; ring)))
  exact (abs_add_le _ _).trans ((add_le_add hA_le hB_le).trans_eq (by dsimp [h]; ring))

lemma GderivXPotIci_continuous (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    Continuous (Function.uncurry (GderivXPotIci m ε lam g)) := by
  let Lx : ℝ := G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2) / lam
  let Lt : ℝ := G0 * (Cconst m * ε ^ (-(m : ℝ) / 2) +
    (Cconst (m + 2) * ε ^ (-((m + 2 : ℕ) : ℝ) / 2) +
      lam * Cconst m * ε ^ (-(m : ℝ) / 2)) / lam)
  have hLx0 : 0 ≤ Lx := div_nonneg
    (mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg _)) (Real.rpow_nonneg hε.le _)) hlam.le
  have hLt0 : 0 ≤ Lt := mul_nonneg hg.nonneg (add_nonneg
    (mul_nonneg (Cconst_nonneg _) (Real.rpow_nonneg hε.le _))
    (div_nonneg (add_nonneg (mul_nonneg (Cconst_nonneg _) (Real.rpow_nonneg hε.le _))
      (mul_nonneg (mul_nonneg hlam.le (Cconst_nonneg _)) (Real.rpow_nonneg hε.le _))) hlam.le))
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro η hη
  let δ : ℝ := min (ε / 2) (η / (2 * (Lx + Lt + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hη (by linarith))
  refine ⟨δ, hδ, fun {q₀} hq₀ => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq₀
  rw [Real.dist_eq] at hq₀ ⊢
  have hx := GderivXPotIci_lipschitz_x m hε hlam hg q₀.1 p₀.1 q₀.2
  have ht_diff : |q₀.2 - p₀.2| ≤ ε / 2 := hq₀.2.le.trans (min_le_left _ _)
  have ht_bd : |GderivXPotIci m ε lam g p₀.1 q₀.2 - GderivXPotIci m ε lam g p₀.1 p₀.2| ≤
      Lt * |q₀.2 - p₀.2| := by
    rcases le_total p₀.2 q₀.2 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht_diff
      exact GderivXPotIci_time_diff_le m hε hlam hg p₀.1 hle ht_diff
    · rw [abs_sub_comm (GderivXPotIci m ε lam g p₀.1 q₀.2), abs_sub_comm q₀.2 p₀.2,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [abs_sub_comm q₀.2 p₀.2, abs_of_nonneg (sub_nonneg.mpr hle)] at ht_diff
      exact GderivXPotIci_time_diff_le m hε hlam hg p₀.1 hle ht_diff
  have htri : |GderivXPotIci m ε lam g q₀.1 q₀.2 - GderivXPotIci m ε lam g p₀.1 p₀.2| ≤
      |GderivXPotIci m ε lam g q₀.1 q₀.2 - GderivXPotIci m ε lam g p₀.1 q₀.2| +
      |GderivXPotIci m ε lam g p₀.1 q₀.2 - GderivXPotIci m ε lam g p₀.1 p₀.2| :=
    abs_sub_le _ _ _
  have hδ2 : δ ≤ η / (2 * (Lx + Lt + 1)) := min_le_right _ _
  calc |GderivXPotIci m ε lam g q₀.1 q₀.2 - GderivXPotIci m ε lam g p₀.1 p₀.2|
      ≤ Lx * |q₀.1 - p₀.1| + Lt * |q₀.2 - p₀.2| := htri.trans (add_le_add hx ht_bd)
    _ ≤ Lx * δ + Lt * δ := add_le_add (mul_le_mul_of_nonneg_left hq₀.1.le hLx0)
        (mul_le_mul_of_nonneg_left hq₀.2.le hLt0)
    _ = (Lx + Lt) * δ := by ring
    _ ≤ (Lx + Lt) * (η / (2 * (Lx + Lt + 1))) := mul_le_mul_of_nonneg_left hδ2 (by linarith)
    _ < η := by
        have hpos : 0 < Lx + Lt + 1 := by linarith
        nlinarith [div_mul_cancel₀ η (by linarith : 2 * (Lx + Lt + 1) ≠ 0)]

lemma parabolic_rpow_split {η r : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (z : ℝ) :
    (|z| + Real.sqrt r) ^ η ≤ 4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |z|) := by
  have hsq : Real.sqrt r = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
  have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hr_eta : (Real.sqrt r) ^ η = r ^ (η / 2) := by
    rw [hsq, ← Real.rpow_mul hr.le]; ring_nf
  have hsplit_z : |z| ^ η ≤ r ^ (η / 2) + r ^ ((η - 1) / 2) * |z| := by
    rcases le_or_gt |z| (Real.sqrt r) with hle | hgt
    · have h1 : |z| ^ η ≤ (Real.sqrt r) ^ η := Real.rpow_le_rpow (abs_nonneg _) hle hη.1.le
      rw [hr_eta] at h1
      linarith [mul_nonneg (Real.rpow_nonneg hr.le ((η - 1) / 2)) (abs_nonneg z)]
    · have hdiv : 1 ≤ |z| / Real.sqrt r := (one_le_div hsq_pos).mpr hgt.le
      have hpow1 : (|z| / Real.sqrt r) ^ η ≤ (|z| / Real.sqrt r) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdiv hη.2.le
      rw [Real.rpow_one, Real.div_rpow (abs_nonneg _) hsq_pos.le] at hpow1
      have hmul := mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hsq_pos.le η)
      have heq1 : (Real.sqrt r) ^ η * (|z| ^ η / (Real.sqrt r) ^ η) = |z| ^ η := by
        field_simp [(Real.rpow_pos_of_pos hsq_pos η).ne']
      have heq2 : (Real.sqrt r) ^ η * (|z| / Real.sqrt r) = r ^ ((η - 1) / 2) * |z| := by
        rw [hr_eta, hsq, show (η - 1) / 2 = η / 2 - 1 / 2 by ring, Real.rpow_sub hr]
        ring
      rw [heq1, heq2] at hmul
      linarith [Real.rpow_nonneg hr.le (η / 2)]
  have hmax : |z| + Real.sqrt r ≤ 2 * max |z| (Real.sqrt r) := by
    linarith [le_max_left |z| (Real.sqrt r), le_max_right |z| (Real.sqrt r)]
  have h2pow : (2 : ℝ) ^ η ≤ 2 := by
    calc (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη.2.le
      _ = 2 := Real.rpow_one 2
  have hpow_m : (|z| + Real.sqrt r) ^ η ≤ (2 * max |z| (Real.sqrt r)) ^ η :=
    Real.rpow_le_rpow (by positivity) hmax hη.1.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_m
  have hmax_le : (max |z| (Real.sqrt r)) ^ η ≤ |z| ^ η + (Real.sqrt r) ^ η := by
    rcases le_total |z| (Real.sqrt r) with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg z) η]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hsq_pos.le η]
  calc (|z| + Real.sqrt r) ^ η ≤ (2 : ℝ) ^ η * (max |z| (Real.sqrt r)) ^ η := hpow_m
    _ ≤ 2 * (|z| ^ η + (Real.sqrt r) ^ η) :=
        mul_le_mul h2pow hmax_le (by positivity) (by norm_num)
    _ ≤ 2 * ((r ^ (η / 2) + r ^ ((η - 1) / 2) * |z|) + r ^ (η / 2)) := by
        rw [hr_eta]; linarith
    _ ≤ 2 * (2 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |z|)) := by
        linarith [mul_nonneg (Real.rpow_nonneg hr.le ((η - 1) / 2)) (abs_nonneg z)]
    _ = 4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |z|) := by ring

end Rev129PeriodicTransmission
