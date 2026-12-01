import SingularPerturbation.Rev129D2InteriorBox

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma ParabolicHolderOn.continuousOn_uncurry {f : Field} {η : ℝ} {S : Set (ℝ × ℝ)}
    (hη : 0 < η) (hf : ParabolicHolderOn f η S) :
    ContinuousOn (Function.uncurry f) S := by
  rcases hf with ⟨L_h, hLh, h_bd⟩
  rw [Metric.continuousOn_iff]
  intro p _hp δ hδ
  have hLh1_pos : 0 < 2 * (L_h + 1) := by linarith
  let ρ : ℝ := (δ / (2 * (L_h + 1))) ^ (1 / η)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hδ hLh1_pos) _
  let δ₀ : ℝ := min (ρ / 2) ((ρ / 2) ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (sq_pos_of_pos (by positivity))
  refine ⟨δ₀, hδ₀_pos, fun q hq hqp => ?_⟩
  have hq1 : |q.1 - p.1| < ρ / 2 := by
    have h1 : |q.1 - p.1| ≤ dist q p := by
      simpa [Real.dist_eq] using ((le_max_left _ _).trans_eq (Prod.dist_eq (x := q) (y := p)).symm : dist q.1 p.1 ≤ dist q p)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hqp (min_le_left _ _))
  have hq2 : |q.2 - p.2| < (ρ / 2) ^ 2 := by
    have h2 : |q.2 - p.2| ≤ dist q p := by
      simpa [Real.dist_eq] using ((le_max_right _ _).trans_eq (Prod.dist_eq (x := q) (y := p)).symm : dist q.2 p.2 ≤ dist q p)
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le hqp (min_le_right _ _))
  have hsq2 : Real.sqrt |q.2 - p.2| < ρ / 2 := by
    calc Real.sqrt |q.2 - p.2| < Real.sqrt ((ρ / 2) ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hq2
      _ = ρ / 2 := Real.sqrt_sq (by positivity)
  have hpd : parabolicDist q p < ρ := by
    dsimp [parabolicDist]; linarith
  have hpd_nn : 0 ≤ parabolicDist q p := by
    dsimp [parabolicDist]; positivity
  have hpow_le : (parabolicDist q p) ^ η ≤ ρ ^ η :=
    Real.rpow_le_rpow hpd_nn hpd.le hη.le
  have hρ_eta : ρ ^ η = δ / (2 * (L_h + 1)) := by
    dsimp [ρ]
    rw [← Real.rpow_mul (div_pos hδ hLh1_pos).le, one_div_mul_cancel hη.ne', Real.rpow_one]
  have h_diff := h_bd q hq p _hp
  rw [Real.dist_eq]
  change |f q.1 q.2 - f p.1 p.2| < δ
  calc |f q.1 q.2 - f p.1 p.2|
      ≤ L_h * (parabolicDist q p) ^ η := h_diff
    _ ≤ L_h * ρ ^ η := mul_le_mul_of_nonneg_left hpow_le hLh
    _ < (L_h + 1) * ρ ^ η := by
        have hpos : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ_pos η
        linarith
    _ = δ / 2 := by
        rw [hρ_eta]
        have hne : L_h + 1 ≠ 0 := by linarith
        field_simp
    _ < δ := by linarith

lemma JEps_pointwise_rate {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ lam η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (_hs₀ : s₀ < t₁) (_ht : t₁ ≤ t₂) (_ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hlam : 0 < lam) (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ∃ C_J ≥ 0, ∀ {ε x t : ℝ}, 0 < ε → ε ≤ r₀ → x ∈ Icc a₁ a₂ → t ∈ Icc t₁ t₂ →
      AEStronglyMeasurable (fun y : ℝ => g y (t - ε)) (volume.restrict (Icc (-1 : ℝ) 1)) →
      |JEps ε lam g x t - g x t| ≤ C_J * ε ^ (η / 2) := by
  let d := min (a₁ - L) (R - a₂)
  obtain ⟨hd_pos, hd_le2, hd_x, hd_out⟩ := box_tail_dist_props hL1 hLa ha haR hR1
  obtain ⟨C_lin, hClin_nn, hlin_bd⟩ := GderivX_sub_Hderiv_box_linear_bound 0 hL1 hLa.le ha haR.le hR1 hr₀
  have hd16 : 0 < d ^ 2 / 16 := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  have hd8 : 0 < d ^ 2 / 8 := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  let C_out : ℝ := G0 * (4 * Real.sqrt Real.pi * Dconst 0) * (1 + 1 / (d ^ 2 / 16))
  let C_diff : ℝ := G0 * (R - L) * C_lin
  let C_tail : ℝ := G0 * Real.sqrt 2 * (1 + 1 / (d ^ 2 / 8))
  let C_hol : ℝ := C_h * (4 * (1 + 2 / Real.sqrt Real.pi))
  let C_lam : ℝ := G0 * lam
  let C_lin_tot : ℝ := C_out + C_diff + C_tail + C_lam
  let C_J : ℝ := C_lin_tot * r₀ ^ (1 - η / 2) + C_hol
  have hG0 := hg.nonneg
  have hLR : L ≤ R := by linarith
  have hC_out_nn : 0 ≤ C_out :=
    mul_nonneg (mul_nonneg hG0 (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Dconst_nonneg 0)))
      (add_nonneg zero_le_one (div_nonneg zero_le_one hd16.le))
  have hC_diff_nn : 0 ≤ C_diff := mul_nonneg (mul_nonneg hG0 (by linarith)) hClin_nn
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (mul_nonneg hG0 (Real.sqrt_nonneg _)) (add_nonneg zero_le_one (div_nonneg zero_le_one hd8.le))
  have hClin_tot_nn : 0 ≤ C_lin_tot :=
    add_nonneg (add_nonneg (add_nonneg hC_out_nn hC_diff_nn) hC_tail_nn) (mul_nonneg hG0 hlam.le)
  have hCJ_nn : 0 ≤ C_J := add_nonneg (mul_nonneg hClin_tot_nn (Real.rpow_nonneg hr₀.le _))
    (mul_nonneg hCh (by positivity))
  have hg_cont_box : ContinuousOn (Function.uncurry g) (Icc L R ×ˢ Icc s₀ s₁) :=
    ParabolicHolderOn.continuousOn_uncurry hη.1 ⟨C_h, hCh, hh⟩
  refine ⟨C_J, hCJ_nn, fun {ε x t} hε hεr₀ hx ht hm_g => ?_⟩
  have hsub_LR : Icc L R ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hL1.le hR1.le
  let B_out : Set ℝ := Icc (-1 : ℝ) 1 \ Icc L R
  have hB_meas : MeasurableSet B_out := measurableSet_Icc.diff measurableSet_Icc
  have hGm : AEStronglyMeasurable (fun y => G ε x y) (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun y : ℝ => GderivX 0 ε x y) (Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn 0).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hε, trivial⟩).congr fun _ _ => rfl
    exact (hcont.congr fun y _ => G_eq_GderivX_zero hε x y).aestronglyMeasurable measurableSet_Icc
  have hint_all : IntegrableOn (fun y => G ε x y * g y (t - ε)) (Icc (-1 : ℝ) 1) := by
    refine ((GderivX_integrable_y 0 hε x).abs.const_mul G0).mono' (hGm.mul hm_g) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, G_eq_GderivX_zero hε x y, mul_comm G0]
    exact mul_le_mul_of_nonneg_left (hg.bound (y, t - ε) ⟨hy, trivial⟩) (abs_nonneg _)
  have hsplit_all : ∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε) =
      (∫ y in B_out, G ε x y * g y (t - ε)) + ∫ y in Icc L R, G ε x y * g y (t - ε) := by
    rw [← sdiff_union_of_subset hsub_LR]
    exact setIntegral_union disjoint_sdiff_self_left measurableSet_Icc
      (hint_all.mono_set sdiff_subset) (hint_all.mono_set hsub_LR)
  have h_out_bd : |∫ y in B_out, G ε x y * g y (t - ε)| ≤ C_out * ε := by
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict B_out) (fun y => G ε x y * g y (t - ε))
    have hmono := setIntegral_mono_on (hint_all.mono_set sdiff_subset).norm
      (((GderivX_integrable_y 0 hε x).mono_set sdiff_subset).abs.const_mul G0) hB_meas fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, G_eq_GderivX_zero hε x y, mul_comm G0]
        exact mul_le_mul_of_nonneg_left (hg.bound (y, t - ε) ⟨hy.1, trivial⟩) (abs_nonneg _)
    rw [integral_const_mul] at hmono
    have htail := GderivX_tail_integral_le 0 hε hd_pos hd_le2 (hd_x x hx) hB_meas sdiff_subset (hd_out x hx)
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at htail
    have hexp := exp_neg_div_le_mul_r hd16 hε
    rw [show -(d ^ 2) / (16 * ε) = -(d ^ 2 / 16) / ε by ring] at htail
    have htail_e : ∫ y in B_out, |GderivX 0 ε x y| ≤
        (4 * Real.sqrt Real.pi * Dconst 0) * ((1 + 1 / (d ^ 2 / 16)) * ε) :=
      htail.trans (mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Dconst_nonneg 0)))
    exact hnorm.trans ((hmono.trans (mul_le_mul_of_nonneg_left htail_e hG0)).trans_eq (by dsimp [C_out]; ring))
  have hH_cont : Continuous (fun y : ℝ => H ε (x - y)) :=
    (H_continuous ε).comp (continuous_const.sub continuous_id)
  have hint_H : IntegrableOn (fun y => H ε (x - y)) (Icc L R) := hH_cont.continuousOn.integrableOn_Icc
  have hGH_cont : ContinuousOn (fun y : ℝ => G ε x y - H ε (x - y)) (Icc L R) := by
    have hGc : ContinuousOn (fun y : ℝ => GderivX 0 ε x y) (Icc L R) :=
      ((GderivX_continuousOn 0).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hε, trivial⟩).congr fun _ _ => rfl
    exact (hGc.congr fun y _ => G_eq_GderivX_zero hε x y).sub hH_cont.continuousOn
  have hg_cont_LR : ContinuousOn (fun y : ℝ => g y (t - ε)) (Icc L R) := by
    have hcomp := hg_cont_box.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => t - ε)).continuousOn
      (fun y hy => ⟨hy, ⟨by linarith [ht.1, hs₀r₀, hεr₀], by linarith [ht.2, _ht₁, hε]⟩⟩)
    exact hcomp.congr fun _ _ => rfl
  have hint_diff : IntegrableOn (fun y => (G ε x y - H ε (x - y)) * g y (t - ε)) (Icc L R) :=
    (hGH_cont.mul hg_cont_LR).integrableOn_Icc
  have hint_hol : IntegrableOn (fun y => H ε (x - y) * (g y (t - ε) - g x t)) (Icc L R) :=
    (hH_cont.continuousOn.mul (hg_cont_LR.sub continuousOn_const)).integrableOn_Icc
  have hint_cH : IntegrableOn (fun y => g x t * H ε (x - y)) (Icc L R) := hint_H.const_mul _
  have hint_sum2 : IntegrableOn
      (fun y => H ε (x - y) * (g y (t - ε) - g x t) + g x t * H ε (x - y)) (Icc L R) :=
    hint_hol.add hint_cH
  have hsplit_LR : ∫ y in Icc L R, G ε x y * g y (t - ε) =
      (∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε)) +
        ((∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)) +
          ∫ y in Icc L R, g x t * H ε (x - y)) := by
    have ha1 := integral_add hint_hol hint_cH
    have ha2 := integral_add hint_diff hint_sum2
    rw [← ha1, ← ha2]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
  have hdiff_bd : |∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε)| ≤ C_diff * ε := by
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Icc L R))
      (fun y => (G ε x y - H ε (x - y)) * g y (t - ε))
    have hmono := setIntegral_mono_on hint_diff.norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := C_lin * ε * G0)) measurableSet_Icc
      fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        have hb1 := hlin_bd hε hεr₀ hx hy
        rw [← G_eq_GderivX_zero hε x y, Hderiv_zero hε] at hb1
        exact mul_le_mul hb1 (hg.bound (y, t - ε) ⟨hsub_LR hy, trivial⟩) (abs_nonneg _) (by positivity)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hLR] at hmono
    exact hnorm.trans (hmono.trans_eq (by dsimp [C_diff]; ring))
  have hhol_bd : |∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)| ≤ C_hol * ε ^ (η / 2) := by
    have hpt_x : (x, t) ∈ Icc L R ×ˢ Icc s₀ s₁ :=
      ⟨⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hH_hol_cont : Continuous (fun y : ℝ => H ε (x - y) * (|x - y| + Real.sqrt ε) ^ η) :=
      hH_cont.mul (Continuous.rpow_const ((continuous_const.sub continuous_id).abs.add continuous_const)
        fun _ => Or.inr hη.1.le)
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Icc L R))
      (fun y => H ε (x - y) * (g y (t - ε) - g x t))
    have hmono := setIntegral_mono_on hint_hol.norm
      (hH_hol_cont.continuousOn.integrableOn_Icc.const_mul C_h) measurableSet_Icc fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H_nonneg hε (x - y))]
        have hpt_y : (y, t - ε) ∈ Icc L R ×ˢ Icc s₀ s₁ :=
          ⟨hy, ⟨by linarith [ht.1, hs₀r₀, hεr₀], by linarith [ht.2, _ht₁, hε]⟩⟩
        have hp := hh (y, t - ε) hpt_y (x, t) hpt_x
        have htr : |(t - ε) - t| = ε := by rw [show (t - ε) - t = -ε by ring, abs_neg, abs_of_pos hε]
        have hpd : parabolicDist (y, t - ε) (x, t) = |x - y| + Real.sqrt ε := by
          dsimp [parabolicDist]; rw [abs_sub_comm y x, htr]
        rw [hpd] at hp
        calc H ε (x - y) * |g y (t - ε) - g x t|
            ≤ H ε (x - y) * (C_h * (|x - y| + Real.sqrt ε) ^ η) :=
              mul_le_mul_of_nonneg_left hp (H_nonneg hε _)
          _ = C_h * (H ε (x - y) * (|x - y| + Real.sqrt ε) ^ η) := by ring
    rw [integral_const_mul] at hmono
    have hH_int := H_holder_integral_le hη hε L R x
    exact hnorm.trans (hmono.trans ((mul_le_mul_of_nonneg_left hH_int hCh).trans_eq (by dsimp [C_hol]; ring)))
  have htail_bd : |(∫ y in Icc L R, g x t * H ε (x - y)) - g x t| ≤ C_tail * ε := by
    rw [integral_const_mul, show g x t * (∫ y in Icc L R, H ε (x - y)) - g x t =
      -(g x t * (1 - ∫ y in Icc L R, H ε (x - y))) by ring, abs_neg, abs_mul]
    have h_gxt : |g x t| ≤ G0 := hg.bound (x, t) ⟨hsub_LR ⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩, trivial⟩
    have ht1 := H_tail_Icc_compl_bound hLa ha haR hε hx
    have hexp := exp_neg_div_le_mul_r hd8 hε
    rw [show -(d ^ 2) / (8 * ε) = -(d ^ 2 / 8) / ε by ring] at ht1
    have ht2 : |1 - ∫ y in Icc L R, H ε (x - y)| ≤ Real.sqrt 2 * ((1 + 1 / (d ^ 2 / 8)) * ε) :=
      ht1.trans (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _))
    exact (mul_le_mul h_gxt ht2 (abs_nonneg _) hG0).trans_eq (by dsimp [C_tail]; ring)
  have hexp_le1 : Real.exp (-lam * ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hε.le)
  have hexp_sub : |Real.exp (-lam * ε) - 1| ≤ lam * ε := by
    have hge : 1 - lam * ε ≤ Real.exp (-lam * ε) := by linarith [Real.add_one_le_exp (-lam * ε)]
    rw [abs_of_nonpos (by linarith)]; linarith
  have h_gxt : |g x t| ≤ G0 := hg.bound (x, t) ⟨hsub_LR ⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩, trivial⟩
  have h_core : |(∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)) - g x t| ≤
      (C_out + C_diff + C_tail) * ε + C_hol * ε ^ (η / 2) := by
    rw [hsplit_all, hsplit_LR]
    have hre : ((∫ y in B_out, G ε x y * g y (t - ε)) +
        ((∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε)) +
          ((∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)) +
            ∫ y in Icc L R, g x t * H ε (x - y)))) - g x t =
        (∫ y in B_out, G ε x y * g y (t - ε)) +
        ((∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε)) +
          ((∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)) +
            ((∫ y in Icc L R, g x t * H ε (x - y)) - g x t))) := by ring
    rw [hre]
    have htri1 := abs_add_le (∫ y in B_out, G ε x y * g y (t - ε))
      ((∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε)) +
        ((∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)) +
          ((∫ y in Icc L R, g x t * H ε (x - y)) - g x t)))
    have htri2 := abs_add_le (∫ y in Icc L R, (G ε x y - H ε (x - y)) * g y (t - ε))
      ((∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t)) +
        ((∫ y in Icc L R, g x t * H ε (x - y)) - g x t))
    have htri3 := abs_add_le (∫ y in Icc L R, H ε (x - y) * (g y (t - ε) - g x t))
      ((∫ y in Icc L R, g x t * H ε (x - y)) - g x t)
    linarith
  have h_decomp : JEps ε lam g x t - g x t =
      Real.exp (-lam * ε) * ((∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)) - g x t) +
        (Real.exp (-lam * ε) - 1) * g x t := by
    dsimp [JEps]; ring
  rw [h_decomp]
  have h1 : |Real.exp (-lam * ε) * ((∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)) - g x t)| ≤
      (C_out + C_diff + C_tail) * ε + C_hol * ε ^ (η / 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp_le1 h_core (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : |(Real.exp (-lam * ε) - 1) * g x t| ≤ C_lam * ε := by
    rw [abs_mul]
    exact (mul_le_mul hexp_sub h_gxt (abs_nonneg _) (by positivity)).trans_eq (by dsimp [C_lam]; ring)
  have hε_r₀ := rpow_le_mul_rpow_r₀ hη hε hεr₀
  calc |Real.exp (-lam * ε) * ((∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)) - g x t) +
        (Real.exp (-lam * ε) - 1) * g x t|
      ≤ |Real.exp (-lam * ε) * ((∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)) - g x t)| +
          |(Real.exp (-lam * ε) - 1) * g x t| := abs_add_le _ _
    _ ≤ C_lin_tot * ε + C_hol * ε ^ (η / 2) := by dsimp [C_lin_tot]; linarith
    _ ≤ C_lin_tot * (r₀ ^ (1 - η / 2) * ε ^ (η / 2)) + C_hol * ε ^ (η / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hε_r₀ hClin_tot_nn) le_rfl
    _ = C_J * ε ^ (η / 2) := by dsimp [C_J]; ring

theorem JEps_ae_rate {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ lam η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (hs₀ : s₀ < t₁) (ht : t₁ ≤ t₂) (ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hlam : 0 < lam) (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ∃ C_J ≥ 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ r₀ →
      ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), ∀ x ∈ Icc a₁ a₂,
        |JEps ε lam g x t - g x t| ≤ C_J * ε ^ (η / 2) := by
  obtain ⟨C_J, hCJ_nn, hpt⟩ := JEps_pointwise_rate hL1 hLa ha haR hR1 hs₀ ht ht₁ hr₀ hs₀r₀
    hlam hη hg hCh hh
  refine ⟨C_J, hCJ_nn, fun {ε} hε hεr₀ => ?_⟩
  have hm := (aestronglyMeasurable_slice_2D_shift (t₀ := t₁) (t₁ := t₂) (ε := ε) hg).prodMk_left
  filter_upwards [ae_restrict_mem measurableSet_Icc, hm] with t ht_mem hm_g x hx
  exact hpt hε hεr₀ hx ht_mem hm_g

end Rev129PeriodicTransmission
