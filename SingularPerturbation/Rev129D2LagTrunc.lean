import SingularPerturbation.Rev129D2FixedPoint

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

noncomputable def GderivXPotIci (m : ℕ) (ε lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  ∫ r in Ici ε, Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)

noncomputable def zEps (ε lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  ∫ r in Ici ε, Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, G r x y * g y (t - r)

noncomputable def Z1Eps (ε lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  GderivXPotIci 1 ε lam g x t

noncomputable def Z2Eps (ε lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  GderivXPotIci 2 ε lam g x t

noncomputable def JEps (ε lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  Real.exp (-lam * ε) * ∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)

lemma zEps_eq_GderivXPotIci_zero {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (g : Field) (x t : ℝ) :
    zEps ε lam g x t = GderivXPotIci 0 ε lam g x t := by
  refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
  have hr_pos : 0 < r := lt_of_lt_of_le hε hr
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [G_eq_GderivX_zero hr_pos x y]

lemma zEps_sub_Rlam_abs_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    |zEps ε lam g x t - Rlam lam g x t| ≤ G0 * ε := by
  have hsp := GderivXPot_split_Ioo_Ici (m := 0) (by norm_num) hlam hε hg x t
  have htail := GderivXPot_tail_piece_le (m := 0) (by norm_num) hlam hε hg x t
  simp only [↓reduceIte] at htail
  rw [Rlam_eq_GderivXPot_zero lam, hsp, zEps_eq_GderivXPotIci_zero hε lam g x t]
  have heq : GderivXPotIci 0 ε lam g x t -
      ((∫ r in Ioo (0 : ℝ) ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 0 r x y * g y (t - r)) +
        ∫ r in Ici ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 0 r x y * g y (t - r)) =
      -(∫ r in Ioo (0 : ℝ) ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 0 r x y * g y (t - r)) := by
    dsimp [GderivXPotIci]; ring
  rw [heq, abs_neg]
  exact htail

lemma Z1Eps_sub_Plam_abs_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    |Z1Eps ε lam g x t - Plam lam g x t| ≤ 2 * G0 * Real.sqrt (ε / Real.pi) := by
  have hsp := GderivXPot_split_Ioo_Ici (m := 1) le_rfl hlam hε hg x t
  have htail := GderivXPot_tail_piece_le (m := 1) le_rfl hlam hε hg x t
  simp only [Nat.one_ne_zero, ↓reduceIte] at htail
  have hplam : Plam lam g x t = GderivXPot 1 lam g x t := rfl
  rw [hplam, hsp]
  have heq : Z1Eps ε lam g x t -
      ((∫ r in Ioo (0 : ℝ) ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 1 r x y * g y (t - r)) +
        ∫ r in Ici ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 1 r x y * g y (t - r)) =
      -(∫ r in Ioo (0 : ℝ) ε, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX 1 r x y * g y (t - r)) := by
    dsimp [Z1Eps, GderivXPotIci]; ring
  rw [heq, abs_neg]
  exact htail.trans_eq (by ring)

private lemma aestronglyMeasurable_slice_sub_Ici {ε : ℝ} (hε : 0 < ε)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (t : ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 (t - q.1))
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hm_g0 := aestronglyMeasurable_slice_sub hg t
  rw [Measure.prod_restrict] at hm_g0 ⊢
  exact hm_g0.mono_measure (Measure.restrict_mono (prod_mono (Ici_subset_Ioi.mpr hε) Subset.rfl) le_rfl)

lemma GderivX_Ici_norm_ae_le (m : ℕ) {ε lam : ℝ} (hε : 0 < ε)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    ∀ᵐ r ∂(volume.restrict (Ici ε)),
      ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
        G0 * Cconst m * ε ^ (-(m : ℝ) / 2) * Real.exp (-lam * r) := by
  have hm_g := aestronglyMeasurable_slice_sub_Ici hε hg t
  filter_upwards [ae_restrict_mem measurableSet_Ici, hm_g.prodMk_left] with r hr_mem hgr
  have h_rge : ε ≤ r := mem_Ici.mp hr_mem
  have hr : 0 < r := lt_of_lt_of_le hε h_rge
  have hGm : AEStronglyMeasurable (fun y => Real.exp (-lam * r) * GderivX m r x y)
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have h1 : Continuous (fun y : ℝ => (r, x, y)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hc : ContinuousOn (fun y : ℝ => GderivX m r x y) (Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn m).comp h1.continuousOn fun _ _ => ⟨hr, trivial⟩).congr
        fun _ _ => rfl
    exact (continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Icc
  have hint_y : IntegrableOn (fun y => ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖)
      (Icc (-1 : ℝ) 1) :=
    ((GderivX_integrable_y m hr x).abs.const_mul (Real.exp (-lam * r) * G0)).mono'
      (hGm.mul hgr).norm (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
        calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
            ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 :=
              mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) h0
          _ = Real.exp (-lam * r) * G0 * |GderivX m r x y| := by ring)
  have h_mono : ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖ ≤
      ∫ y in Icc (-1 : ℝ) 1, Real.exp (-lam * r) * G0 * |GderivX m r x y| := by
    refine setIntegral_mono_on hint_y ((GderivX_integrable_y m hr x).abs.const_mul _)
      measurableSet_Icc fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
    calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
        ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 :=
          mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) h0
      _ = Real.exp (-lam * r) * G0 * |GderivX m r x y| := by ring
  rw [integral_const_mul] at h_mono
  have hrpow : r ^ (-(m : ℝ) / 2) ≤ ε ^ (-(m : ℝ) / 2) := by
    rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg hr.le, Real.rpow_neg hε.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le h_rge (by positivity))
  have hL1 := GderivX_L1_le m hr x
  have hCm_nn : 0 ≤ G0 * Cconst m := mul_nonneg hg.nonneg (Cconst_nonneg m)
  calc ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖
      ≤ Real.exp (-lam * r) * G0 * (Cconst m * r ^ (-(m : ℝ) / 2)) :=
        h_mono.trans (mul_le_mul_of_nonneg_left hL1 (mul_nonneg (Real.exp_pos _).le hg.nonneg))
    _ = Real.exp (-lam * r) * (G0 * Cconst m * r ^ (-(m : ℝ) / 2)) := by ring
    _ ≤ Real.exp (-lam * r) * (G0 * Cconst m * ε ^ (-(m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hCm_nn) (Real.exp_pos _).le
    _ = G0 * Cconst m * ε ^ (-(m : ℝ) / 2) * Real.exp (-lam * r) := by ring

lemma GderivX_prod_integrable_Ici (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    Integrable (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hm_g := aestronglyMeasurable_slice_sub_Ici hε hg t
  have hm_exp : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-lam * q.1))
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    ((continuous_const.mul (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))).rexp).aestronglyMeasurable
  have hm_G : AEStronglyMeasurable (fun q : ℝ × ℝ => GderivX m q.1 x q.2)
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    have h1 : Continuous (fun q : ℝ × ℝ => (q.1, x, q.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hcont : ContinuousOn (fun q : ℝ × ℝ => GderivX m q.1 x q.2) (Ici ε ×ˢ Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn m).comp h1.continuousOn fun q hq =>
        ⟨lt_of_lt_of_le hε hq.1, trivial⟩).congr fun _ _ => rfl
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ici.prod measurableSet_Icc)
  have hm_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    (hm_exp.mul hm_G).mul hm_g
  rw [integrable_prod_iff hm_prod]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ici, hm_g.prodMk_left] with r hr_mem hgr
    have hr : 0 < r := lt_of_lt_of_le hε (mem_Ici.mp hr_mem)
    have hGm : AEStronglyMeasurable (fun y => Real.exp (-lam * r) * GderivX m r x y)
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      have h1 : Continuous (fun y : ℝ => (r, x, y)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hc : ContinuousOn (fun y : ℝ => GderivX m r x y) (Icc (-1 : ℝ) 1) :=
        ((GderivX_continuousOn m).comp h1.continuousOn fun _ _ => ⟨hr, trivial⟩).congr
          fun _ _ => rfl
      exact (continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Icc
    refine ((GderivX_integrable_y m hr x).abs.const_mul (Real.exp (-lam * r) * G0)).mono'
      (hGm.mul hgr) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgb : |g y (t - r)| ≤ G0 := hg.bound (y, t - r) ⟨hy, trivial⟩
    have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX m r x y| := by positivity
    calc Real.exp (-lam * r) * |GderivX m r x y| * |g y (t - r)|
        ≤ Real.exp (-lam * r) * |GderivX m r x y| * G0 := mul_le_mul_of_nonneg_left hgb h0
      _ = Real.exp (-lam * r) * G0 * |GderivX m r x y| := by ring
  · let C_m : ℝ := G0 * Cconst m * ε ^ (-(m : ℝ) / 2)
    have h_r_dom : Integrable (fun r : ℝ => C_m * Real.exp (-lam * r))
        (volume.restrict (Ici ε)) :=
      ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hε)).const_mul C_m
    have h_meas_norm : AEStronglyMeasurable (fun r => ∫ y in Icc (-1 : ℝ) 1,
        ‖Real.exp (-lam * r) * GderivX m r x y * g y (t - r)‖) (volume.restrict (Ici ε)) :=
      hm_prod.norm.integral_prod_right'
    refine h_r_dom.mono' h_meas_norm ?_
    filter_upwards [GderivX_Ici_norm_ae_le m hε hg x t] with r hr_le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hr_le

lemma GderivXPotIci_eq_integral_prod (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    GderivXPotIci m ε lam g x t =
      ∫ q : ℝ × ℝ, Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)
        ∂((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hint := GderivX_prod_integrable_Ici m hε hlam hg x t
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ici fun r _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  ring

lemma GderivXPotIci_abs_le (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    |GderivXPotIci m ε lam g x t| ≤ G0 * Cconst m * ε ^ (-(m : ℝ) / 2) / lam := by
  have hint := GderivX_prod_integrable_Ici m hε hlam hg x t
  rw [GderivXPotIci_eq_integral_prod m hε hlam hg x t]
  have hnorm : |∫ q, Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)
      ∂((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))| ≤
      ∫ q, ‖Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1)‖
        ∂((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := (volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))
      (fun q : ℝ × ℝ => Real.exp (-lam * q.1) * GderivX m q.1 x q.2 * g q.2 (t - q.1))
  rw [integral_prod _ hint.norm] at hnorm
  let C_m : ℝ := G0 * Cconst m * ε ^ (-(m : ℝ) / 2)
  have hdom : Integrable (fun r : ℝ => C_m * Real.exp (-lam * r)) (volume.restrict (Ici ε)) :=
    ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hε)).const_mul C_m
  have hle_int := integral_mono_ae hint.norm.integral_prod_left hdom
    (GderivX_Ici_norm_ae_le m hε hg x t)
  have h_exp_le : ∫ r in Ici ε, C_m * Real.exp (-lam * r) ≤ C_m / lam := by
    rw [integral_const_mul]
    have hsub := setIntegral_mono_set (Ioi_exp_neg_mul_integrable hlam)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hr => lt_of_lt_of_le hε hr)
    rw [Ioi_exp_neg_mul_integral hlam] at hsub
    have hCm_nn : 0 ≤ C_m := mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg m)) (Real.rpow_nonneg hε.le _)
    exact (mul_le_mul_of_nonneg_left hsub hCm_nn).trans_eq (by ring)
  exact hnorm.trans (hle_int.trans h_exp_le)

lemma GderivXPotIci_ftc_integral (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x₀ b t : ℝ) :
    ∫ u in x₀..b, GderivXPotIci (m + 1) ε lam g u t =
      GderivXPotIci m ε lam g b t - GderivXPotIci m ε lam g x₀ t := by
  let a : ℝ := min x₀ b
  let c : ℝ := max x₀ b
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    Real.exp (-lam * p.2.1) * GderivX (m + 1) p.2.1 p.1 p.2.2 * g p.2.2 (t - p.2.1)
  have hm_k : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => Real.exp (-lam * p.2.1) * GderivX (m + 1) p.2.1 p.1 p.2.2)
      ((volume.restrict (Icc a c)).prod ν) := by
    have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) => (p.2.1, p.1, p.2.2)) :=
      continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
    have hG_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => GderivX (m + 1) p.2.1 p.1 p.2.2)
        (Icc a c ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) :=
      ((GderivX_continuousOn (m + 1)).comp h1.continuousOn fun _ hp =>
        ⟨lt_of_lt_of_le hε hp.2.1, trivial⟩).congr fun _ _ => rfl
    have hexp_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Real.exp (-lam * p.2.1))
        (Icc a c ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) :=
      ((continuous_const.mul continuous_snd.fst).rexp).continuousOn
    have hmul := hexp_cont.mul hG_cont
    have h_eq : ν = (volume.prod volume).restrict (Ici ε ×ˢ Icc (-1 : ℝ) 1) :=
      Measure.prod_restrict _ _
    rw [h_eq, Measure.prod_restrict]
    exact hmul.aestronglyMeasurable (measurableSet_Icc.prod (measurableSet_Ici.prod measurableSet_Icc))
  have hm_g : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => g p.2.2 (t - p.2.1))
      ((volume.restrict (Icc a c)).prod ν) := by
    have hm2 := aestronglyMeasurable_slice_sub_Ici hε hg t
    exact hm2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm_F : AEStronglyMeasurable F ((volume.restrict (Icc a c)).prod ν) := hm_k.mul hm_g
  have hint_F : Integrable F ((volume.restrict (Icc a c)).prod ν) := by
    rw [integrable_prod_iff hm_F]
    refine ⟨?_, ?_⟩
    · refine ae_of_all _ fun u => GderivX_prod_integrable_Ici (m + 1) hε hlam hg u t
    · let C_m1 : ℝ := G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2) / lam
      have h_dom : Integrable (fun _ : ℝ => C_m1) (volume.restrict (Icc a c)) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine h_dom.mono' hm_F.norm.integral_prod_right' (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hint_u := GderivX_prod_integrable_Ici (m + 1) hε hlam hg u t
      rw [integral_prod _ hint_u.norm]
      let C_raw : ℝ := G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2)
      have hdom_u : Integrable (fun r : ℝ => C_raw * Real.exp (-lam * r)) (volume.restrict (Ici ε)) :=
        ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hε)).const_mul C_raw
      have hle_u := integral_mono_ae hint_u.norm.integral_prod_left hdom_u
        (GderivX_Ici_norm_ae_le (m + 1) hε hg u t)
      have h_exp_le : ∫ r in Ici ε, C_raw * Real.exp (-lam * r) ≤ C_m1 := by
        rw [integral_const_mul]
        have hsub := setIntegral_mono_set (Ioi_exp_neg_mul_integrable hlam)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hr => lt_of_lt_of_le hε hr)
        rw [Ioi_exp_neg_mul_integral hlam] at hsub
        have hnn : 0 ≤ C_raw := mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg (m + 1)))
          (Real.rpow_nonneg hε.le _)
        exact (mul_le_mul_of_nonneg_left hsub hnn).trans_eq (by dsimp [C_m1]; ring)
      exact hle_u.trans h_exp_le
  have hfub_on : ∀ xlo xhi : ℝ, xlo ≤ xhi → Icc xlo xhi ⊆ Icc a c →
      ∫ u in xlo..xhi, GderivXPotIci (m + 1) ε lam g u t =
        GderivXPotIci m ε lam g xhi t - GderivXPotIci m ε lam g xlo t := by
    intro xlo xhi hxle hsub
    have hres : Integrable F ((volume.restrict (Icc xlo xhi)).prod ν) :=
      hint_F.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hfub := integral_prod_symm F hres
    have hlhs : ∫ u in xlo..xhi, GderivXPotIci (m + 1) ε lam g u t =
        ∫ u in Icc xlo xhi, ∫ q, F (u, q) ∂ν := by
      rw [intervalIntegral.integral_of_le hxle, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      exact GderivXPotIci_eq_integral_prod (m + 1) hε hlam hg u t
    rw [hlhs, ← integral_prod F hres, hfub]
    have h_inner_eq : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1,
        ∫ u in Icc xlo xhi, F (u, q) =
          Real.exp (-lam * q.1) * GderivX m q.1 xhi q.2 * g q.2 (t - q.1) -
          Real.exp (-lam * q.1) * GderivX m q.1 xlo q.2 * g q.2 (t - q.1) := by
      intro q hq
      have hq_cont : Continuous (fun u => GderivX (m + 1) q.1 u q.2) :=
        continuous_iff_continuousAt.mpr fun u => (GderivX_hasDerivAt_x (m + 1) hq.1 u q.2).continuousAt
      have hftc : ∫ u in xlo..xhi, GderivX (m + 1) q.1 u q.2 =
          GderivX m q.1 xhi q.2 - GderivX m q.1 xlo q.2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => GderivX_hasDerivAt_x m hq.1 u q.2) (hq_cont.intervalIntegrable _ _)
      calc ∫ u in Icc xlo xhi, F (u, q)
          = ∫ u in Icc xlo xhi, (Real.exp (-lam * q.1) * g q.2 (t - q.1)) *
              GderivX (m + 1) q.1 u q.2 := by
            congr 1 with u; dsimp [F]; ring
        _ = (Real.exp (-lam * q.1) * g q.2 (t - q.1)) * ∫ u in Icc xlo xhi,
              GderivX (m + 1) q.1 u q.2 := integral_const_mul _ _
        _ = (Real.exp (-lam * q.1) * g q.2 (t - q.1)) *
              (GderivX m q.1 xhi q.2 - GderivX m q.1 xlo q.2) := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxle, hftc]
        _ = _ := by ring
    have hcongr : (fun q => ∫ u in Icc xlo xhi, F (u, q)) =ᵐ[ν] fun q =>
        Real.exp (-lam * q.1) * GderivX m q.1 xhi q.2 * g q.2 (t - q.1) -
          Real.exp (-lam * q.1) * GderivX m q.1 xlo q.2 * g q.2 (t - q.1) := by
      have hν_eq : ν = (volume.prod volume).restrict (Ici ε ×ˢ Icc (-1 : ℝ) 1) :=
        Measure.prod_restrict _ _
      rw [hν_eq]
      refine Eventually.mono (ae_restrict_mem (measurableSet_Ici.prod measurableSet_Icc)) fun q hq => ?_
      exact h_inner_eq q ⟨lt_of_lt_of_le hε hq.1, hq.2⟩
    rw [integral_congr_ae hcongr]
    have hi_xhi := GderivX_prod_integrable_Ici m hε hlam hg xhi t
    have hi_xlo := GderivX_prod_integrable_Ici m hε hlam hg xlo t
    rw [integral_sub hi_xhi hi_xlo,
      ← GderivXPotIci_eq_integral_prod m hε hlam hg xhi t,
      ← GderivXPotIci_eq_integral_prod m hε hlam hg xlo t]
  rcases le_total x₀ b with hle | hle
  · exact hfub_on x₀ b hle (Icc_subset_Icc (min_le_left x₀ b) (le_max_right x₀ b))
  · have h := hfub_on b x₀ hle (Icc_subset_Icc (min_le_right x₀ b) (le_max_left x₀ b))
    rw [intervalIntegral.integral_symm, h]
    ring

lemma GderivXPotIci_lipschitz_x (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x₁ x₂ t : ℝ) :
    |GderivXPotIci m ε lam g x₁ t - GderivXPotIci m ε lam g x₂ t| ≤
      (G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2) / lam) * |x₁ - x₂| := by
  rw [← GderivXPotIci_ftc_integral m hε hlam hg x₂ x₁ t]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x₂) (b := x₁)
    (f := fun u => GderivXPotIci (m + 1) ε lam g u t)
    (C := G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2) / lam)
    fun u _ => by
      simpa only [Real.norm_eq_abs] using GderivXPotIci_abs_le (m + 1) hε hlam hg u t
  simpa only [Real.norm_eq_abs, abs_sub_comm x₁ x₂] using hnorm

lemma GderivXPotIci_continuous_x (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (t : ℝ) :
    Continuous (fun x => GderivXPotIci m ε lam g x t) := by
  let L : ℝ := G0 * Cconst (m + 1) * ε ^ (-((m + 1 : ℕ) : ℝ) / 2) / lam
  have hL0 : 0 ≤ L := div_nonneg
    (mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg (m + 1))) (Real.rpow_nonneg hε.le _)) hlam.le
  rw [Metric.continuous_iff]
  intro x η hη
  refine ⟨η / (L + 1), div_pos hη (by linarith), fun {y} hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hlip := GderivXPotIci_lipschitz_x m hε hlam hg y x t
  calc |GderivXPotIci m ε lam g y t - GderivXPotIci m ε lam g x t|
      ≤ L * |y - x| := hlip
    _ ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL0
    _ < (L + 1) * (η / (L + 1)) := by
        have hdiv : 0 < η / (L + 1) := div_pos hη (by linarith)
        linarith
    _ = η := mul_div_cancel₀ η (by linarith)

lemma GderivXPotIci_hasDerivAt_x (m : ℕ) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    HasDerivAt (fun x' => GderivXPotIci m ε lam g x' t) (GderivXPotIci (m + 1) ε lam g x t) x := by
  have hcont : Continuous (fun x' => GderivXPotIci (m + 1) ε lam g x' t) :=
    GderivXPotIci_continuous_x (m + 1) hε hlam hg t
  have hprim : HasDerivAt (fun x' => ∫ u in (0 : ℝ)..x', GderivXPotIci (m + 1) ε lam g u t)
      (GderivXPotIci (m + 1) ε lam g x t) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have heq : (fun x' => GderivXPotIci m ε lam g x' t) =
      fun x' => (∫ u in (0 : ℝ)..x', GderivXPotIci (m + 1) ε lam g u t) +
        GderivXPotIci m ε lam g 0 t := by
    funext x'
    rw [GderivXPotIci_ftc_integral m hε hlam hg 0 x' t]
    ring
  rw [heq]
  simpa using hprim.add_const (GderivXPotIci m ε lam g 0 t)

lemma zEps_hasDerivAt_x {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    HasDerivAt (fun x' => zEps ε lam g x' t) (Z1Eps ε lam g x t) x := by
  have heq : (fun x' => zEps ε lam g x' t) = fun x' => GderivXPotIci 0 ε lam g x' t :=
    funext fun x' => zEps_eq_GderivXPotIci_zero hε lam g x' t
  rw [heq]
  exact GderivXPotIci_hasDerivAt_x 0 hε hlam hg x t

lemma Z1Eps_hasDerivAt_x {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    HasDerivAt (fun x' => Z1Eps ε lam g x' t) (Z2Eps ε lam g x t) x :=
  GderivXPotIci_hasDerivAt_x 1 hε hlam hg x t

lemma GderivXPotIci_periodic (m : ℕ) (ε lam T : ℝ) (g : Field)
    (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    GderivXPotIci m ε lam g x (t + T) = GderivXPotIci m ε lam g x t := by
  refine setIntegral_congr_fun measurableSet_Ici fun r _ => ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [show t + T - r = (t - r) + T by ring, hg_per (y, t - r) ⟨hy, trivial⟩]

lemma JEps_periodic (ε lam T : ℝ) (g : Field)
    (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    JEps ε lam g x (t + T) = JEps ε lam g x t := by
  dsimp [JEps]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [show t + T - ε = (t - ε) + T by ring, hg_per (y, t - ε) ⟨hy, trivial⟩]

end Rev129PeriodicTransmission
