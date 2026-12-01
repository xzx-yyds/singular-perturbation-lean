import SingularPerturbation.Rev129D2LagTrunc

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

private lemma measurePreserving_sub_right_vol (c : ℝ) :
    MeasurePreserving (fun v : ℝ => v - c) volume volume := by
  have heq : (fun v : ℝ => v + (-c)) = fun v => v - c := funext fun v => by ring
  rw [← heq]
  exact measurePreserving_add_right volume (-c)

lemma shearSlice2D_mp (c : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - c))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  have h2 : MeasurePreserving (Prod.map id (fun v : ℝ => v - c))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).prod (measurePreserving_sub_right_vol c)
  exact h2.comp h1

lemma shear3D_qmp :
    QuasiMeasurePreserving (fun q : ℝ × (ℝ × ℝ) => (q.2.2, q.1 - q.2.1))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (q.2.2, q.1 - q.2.1)
  have hΨ_meas : Measurable Ψ :=
    measurable_snd.snd.prodMk (measurable_fst.sub measurable_snd.fst)
  refine ⟨hΨ_meas, Measure.AbsolutelyContinuous.mk fun E hEm hE0 => ?_⟩
  rw [Measure.map_apply hΨ_meas hEm]
  have hpre_meas : MeasurableSet (Ψ ⁻¹' E) := hΨ_meas hEm
  rw [← lintegral_indicator_one hpre_meas]
  have h_ind_meas : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      E.indicator (fun _ => (1 : ENNReal)) (q.2.2, q.1 - q.2.1)) :=
    (measurable_const.indicator hEm).comp hΨ_meas
  change ∫⁻ q : ℝ × (ℝ × ℝ), E.indicator (fun _ => (1 : ENNReal)) (q.2.2, q.1 - q.2.1)
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0
  rw [lintegral_prod _ h_ind_meas.aemeasurable]
  have h_inner : ∀ v : ℝ,
      ∫⁻ p : ℝ × ℝ, E.indicator (fun _ => (1 : ENNReal)) (p.2, v - p.1)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫⁻ r : ℝ, ∫⁻ y : ℝ, E.indicator (fun _ => (1 : ENNReal)) (y, v - r) := fun v =>
    lintegral_prod _ (h_ind_meas.comp measurable_prodMk_left).aemeasurable
  simp_rw [h_inner]
  rw [lintegral_lintegral_swap]
  · have h_zero : ∀ r : ℝ,
        ∫⁻ v : ℝ, ∫⁻ y : ℝ, E.indicator (fun _ => (1 : ENNReal)) (y, v - r) = 0 := by
      intro r
      have h_mp := shearSlice2D_mp r
      have hm_e : Measurable (fun p : ℝ × ℝ =>
          E.indicator (fun _ => (1 : ENNReal)) (p.2, p.1 - r)) :=
        (measurable_const.indicator hEm).comp
          (measurable_snd.prodMk (measurable_fst.sub measurable_const))
      have h_prod : ∫⁻ v : ℝ, ∫⁻ y : ℝ, E.indicator (fun _ => (1 : ENNReal)) (y, v - r) =
          ∫⁻ p : ℝ × ℝ, E.indicator (fun _ => (1 : ENNReal)) (p.2, p.1 - r)
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        (lintegral_prod _ hm_e.aemeasurable).symm
      rw [h_prod, h_mp.lintegral_comp (measurable_const.indicator hEm)]
      have h_one_eq : ∫⁻ b : ℝ × ℝ, E.indicator (fun _ => (1 : ENNReal)) b ∂volume.prod volume =
          (volume.prod volume) E :=
        lintegral_indicator_one hEm
      rw [h_one_eq, hE0]
    simp only [h_zero, lintegral_zero]
  · have hm_curried : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        E.indicator (fun _ => (1 : ENNReal)) (p.2, p.1.1 - p.1.2)) :=
      (measurable_const.indicator hEm).comp
        (measurable_snd.prodMk (measurable_fst.fst.sub measurable_fst.snd))
    exact hm_curried.lintegral_prod_right.aemeasurable

lemma aestronglyMeasurable_slice_3D {t₀ t₁ ε : ℝ}
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g q.2.2 (q.1 - q.2.1))
      ((volume.restrict (Icc t₀ t₁)).prod
        ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) := by
  let g_ind : ℝ × ℝ → ℝ := closedStrip.indicator (Function.uncurry g)
  have hg_ind : AEStronglyMeasurable g_ind (volume : Measure (ℝ × ℝ)) :=
    (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr hg.meas
  have hcomp : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g_ind (q.2.2, q.1 - q.2.1))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    hg_ind.comp_quasiMeasurePreserving shear3D_qmp
  have hμ : ((volume.restrict (Icc t₀ t₁)).prod
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) =
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
        (Icc t₀ t₁ ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
  have hrest : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g_ind (q.2.2, q.1 - q.2.1))
      ((volume.restrict (Icc t₀ t₁)).prod
        ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) := by
    rw [hμ]
    exact hcomp.mono_measure Measure.restrict_le_self
  refine hrest.congr ?_
  rw [hμ]
  refine Eventually.mono (ae_restrict_mem
    (measurableSet_Icc.prod (measurableSet_Ici.prod measurableSet_Icc))) fun q hq => ?_
  have hmem : (q.2.2, q.1 - q.2.1) ∈ closedStrip := ⟨hq.2.2, trivial⟩
  simp [g_ind, Set.indicator_of_mem hmem]

lemma aestronglyMeasurable_slice_2D_shift {t₀ t₁ ε : ℝ}
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 (q.1 - ε))
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  let g_ind : ℝ × ℝ → ℝ := closedStrip.indicator (Function.uncurry g)
  have hg_ind : AEStronglyMeasurable g_ind (volume : Measure (ℝ × ℝ)) :=
    (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr hg.meas
  have hcomp := hg_ind.comp_quasiMeasurePreserving (shearSlice2D_mp ε).quasiMeasurePreserving
  have hrest : AEStronglyMeasurable (fun q : ℝ × ℝ => g_ind (q.2, q.1 - ε))
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hcomp.mono_measure Measure.restrict_le_self
  refine hrest.congr ?_
  rw [Measure.prod_restrict]
  refine Eventually.mono (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)) fun q hq => ?_
  have hmem : (q.2, q.1 - ε) ∈ closedStrip := ⟨hq.2, trivial⟩
  simp [g_ind, Set.indicator_of_mem hmem]

lemma JEps_prod_integrable {ε lam t₀ t₁ x : ℝ} (hε : 0 < ε)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    Integrable (fun q : ℝ × ℝ => Real.exp (-lam * ε) * G ε x q.2 * g q.2 (q.1 - ε))
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hm_g := aestronglyMeasurable_slice_2D_shift (t₀ := t₀) (t₁ := t₁) (ε := ε) hg
  have hG_c : ContinuousOn (fun y => Real.exp (-lam * ε) * G ε x y) (Icc (-1 : ℝ) 1) := by
    have h1 : Continuous (fun y : ℝ => (ε, x, y)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have h0 : ContinuousOn (fun y : ℝ => GderivX 0 ε x y) (Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn 0).comp h1.continuousOn fun _ _ => ⟨hε, trivial⟩).congr
        fun _ _ => rfl
    exact continuousOn_const.mul (h0.congr fun y _ => by dsimp; exact G_eq_GderivX_zero hε x y)
  have hm_G : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-lam * ε) * G ε x q.2)
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    have h1 : Continuous (fun q : ℝ × ℝ => (ε, x, q.2)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_snd)
    have hG0 : ContinuousOn (fun q : ℝ × ℝ => GderivX 0 ε x q.2) (Icc t₀ t₁ ×ˢ Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn 0).comp h1.continuousOn fun _ _ => ⟨hε, trivial⟩).congr
        fun _ _ => rfl
    have hG_cont : ContinuousOn (fun q : ℝ × ℝ => G ε x q.2) (Icc t₀ t₁ ×ˢ Icc (-1 : ℝ) 1) :=
      hG0.congr fun q _ => by dsimp; exact G_eq_GderivX_zero hε x q.2
    rw [Measure.prod_restrict]
    exact (continuousOn_const.mul hG_cont).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-lam * ε) * G ε x q.2 * g q.2 (q.1 - ε))
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := hm_G.mul hm_g
  rw [integrable_prod_iff hm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hm_g.prodMk_left] with v _ hgv
    refine ((G_integrable_y hε x).abs.const_mul (Real.exp (-lam * ε) * G0)).mono'
      ((hG_c.aestronglyMeasurable measurableSet_Icc).mul hgv) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ Real.exp (-lam * ε) * |G ε x y| := by positivity
    calc Real.exp (-lam * ε) * |G ε x y| * |g y (v - ε)|
        ≤ Real.exp (-lam * ε) * |G ε x y| * G0 :=
          mul_le_mul_of_nonneg_left (hg.bound (y, v - ε) ⟨hy, trivial⟩) h0
      _ = Real.exp (-lam * ε) * G0 * |G ε x y| := by ring
  · have h_dom : Integrable (fun _ : ℝ => G0 * Real.exp (-lam * ε))
        (volume.restrict (Icc t₀ t₁)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine h_dom.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hm_g.prodMk_left] with v _ hgv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hy_int : IntegrableOn (fun y => ‖Real.exp (-lam * ε) * G ε x y * g y (v - ε)‖)
        (Icc (-1 : ℝ) 1) :=
      ((G_integrable_y hε x).abs.const_mul (Real.exp (-lam * ε) * G0)).mono'
        ((hG_c.aestronglyMeasurable measurableSet_Icc).mul hgv).norm (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h0 : 0 ≤ Real.exp (-lam * ε) * |G ε x y| := by positivity
          calc Real.exp (-lam * ε) * |G ε x y| * |g y (v - ε)|
              ≤ Real.exp (-lam * ε) * |G ε x y| * G0 :=
                mul_le_mul_of_nonneg_left (hg.bound (y, v - ε) ⟨hy, trivial⟩) h0
            _ = Real.exp (-lam * ε) * G0 * |G ε x y| := by ring)
    have hmono : ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * ε) * G ε x y * g y (v - ε)‖ ≤
        ∫ y in Icc (-1 : ℝ) 1, Real.exp (-lam * ε) * G0 * |G ε x y| := by
      refine setIntegral_mono_on hy_int ((G_integrable_y hε x).abs.const_mul _)
        measurableSet_Icc fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ Real.exp (-lam * ε) * |G ε x y| := by positivity
      calc Real.exp (-lam * ε) * |G ε x y| * |g y (v - ε)|
          ≤ Real.exp (-lam * ε) * |G ε x y| * G0 :=
            mul_le_mul_of_nonneg_left (hg.bound (y, v - ε) ⟨hy, trivial⟩) h0
        _ = Real.exp (-lam * ε) * G0 * |G ε x y| := by ring
    rw [integral_const_mul] at hmono
    calc ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * ε) * G ε x y * g y (v - ε)‖
        ≤ Real.exp (-lam * ε) * G0 * ∫ y in Icc (-1 : ℝ) 1, |G ε x y| := hmono
      _ ≤ Real.exp (-lam * ε) * G0 * 1 :=
          mul_le_mul_of_nonneg_left (G_L1_le hε x) (mul_nonneg (Real.exp_pos _).le hg.nonneg)
      _ = G0 * Real.exp (-lam * ε) := by ring

lemma GderivX_prod3D_integrable (m : ℕ) {ε lam t₀ t₁ x : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-lam * q.2.1) * GderivX m q.2.1 x q.2.2 * g q.2.2 (q.1 - q.2.1))
      ((volume.restrict (Icc t₀ t₁)).prod
        ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q => Real.exp (-lam * q.2.1) * GderivX m q.2.1 x q.2.2 * g q.2.2 (q.1 - q.2.1)
  have hm_g := aestronglyMeasurable_slice_3D (t₀ := t₀) (t₁ := t₁) (ε := ε) hg
  have hm_k : AEStronglyMeasurable
      (fun q : ℝ × (ℝ × ℝ) => Real.exp (-lam * q.2.1) * GderivX m q.2.1 x q.2.2)
      ((volume.restrict (Icc t₀ t₁)).prod ν) := by
    have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.2.1, x, q.2.2)) :=
      continuous_snd.fst.prodMk (continuous_const.prodMk continuous_snd.snd)
    have hG_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => GderivX m q.2.1 x q.2.2)
        (Icc t₀ t₁ ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) :=
      ((GderivX_continuousOn m).comp h1.continuousOn fun _ hq =>
        ⟨lt_of_lt_of_le hε hq.2.1, trivial⟩).congr fun _ _ => rfl
    have hexp_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Real.exp (-lam * q.2.1))
        (Icc t₀ t₁ ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) :=
      ((continuous_const.mul continuous_snd.fst).rexp).continuousOn
    have hμ : (volume.restrict (Icc t₀ t₁)).prod ν =
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
          (Icc t₀ t₁ ×ˢ (Ici ε ×ˢ Icc (-1 : ℝ) 1)) := by
      dsimp only [ν]
      rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [hμ]
    exact (hexp_cont.mul hG_cont).aestronglyMeasurable
      (measurableSet_Icc.prod (measurableSet_Ici.prod measurableSet_Icc))
  have hm_F : AEStronglyMeasurable F ((volume.restrict (Icc t₀ t₁)).prod ν) := hm_k.mul hm_g
  rw [integrable_prod_iff hm_F]
  refine ⟨ae_of_all _ fun v => GderivX_prod_integrable_Ici m hε hlam hg x v, ?_⟩
  let C_m : ℝ := G0 * Cconst m * ε ^ (-(m : ℝ) / 2) / lam
  have h_dom : Integrable (fun _ : ℝ => C_m) (volume.restrict (Icc t₀ t₁)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine h_dom.mono' hm_F.norm.integral_prod_right' (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hint_v := GderivX_prod_integrable_Ici m hε hlam hg x v
  rw [integral_prod _ hint_v.norm]
  let C_raw : ℝ := G0 * Cconst m * ε ^ (-(m : ℝ) / 2)
  have hdom_v : Integrable (fun r : ℝ => C_raw * Real.exp (-lam * r)) (volume.restrict (Ici ε)) :=
    ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hε)).const_mul C_raw
  have hle_v := integral_mono_ae hint_v.norm.integral_prod_left hdom_v
    (GderivX_Ici_norm_ae_le m hε hg x v)
  have h_exp_le : ∫ r in Ici ε, C_raw * Real.exp (-lam * r) ≤ C_m := by
    rw [integral_const_mul]
    have hsub := setIntegral_mono_set (Ioi_exp_neg_mul_integrable hlam)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hr => lt_of_lt_of_le hε hr)
    rw [Ioi_exp_neg_mul_integral hlam] at hsub
    have hnn : 0 ≤ C_raw := mul_nonneg (mul_nonneg hg.nonneg (Cconst_nonneg m)) (Real.rpow_nonneg hε.le _)
    exact (mul_le_mul_of_nonneg_left hsub hnn).trans_eq (by dsimp [C_m]; ring)
  exact hle_v.trans h_exp_le

lemma kernel_1D_time_identity {K K' h : ℝ → ℝ} {ε t₀ t₁ G0 : ℝ}
    (_hε : 0 < ε) (ht : t₀ ≤ t₁) (_hG0 : 0 ≤ G0)
    (hderiv : ∀ r ∈ Ici ε, HasDerivAt K (K' r) r)
    (hK_int : IntegrableOn K (Ici ε)) (hK'_int : IntegrableOn K' (Ici ε))
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ w, |h w| ≤ G0) :
    (K ε * ∫ v in Icc t₀ t₁, h (v - ε)) +
      (∫ r in Ici ε, K' r * ∫ v in Icc t₀ t₁, h (v - r)) =
      (∫ r in Ici ε, K r * h (t₁ - r)) - (∫ r in Ici ε, K r * h (t₀ - r)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | t₀ ≤ q.2 + q.1 ∧ q.2 + q.1 ≤ t₁}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (continuous_snd.add continuous_fst)).inter
      (isClosed_le (continuous_snd.add continuous_fst) continuous_const)
  let Φ : ℝ × ℝ → ℝ := fun q => S.indicator (fun q => K' q.1 * h q.2) q
  have hΦ_meas : AEStronglyMeasurable Φ ((volume.restrict (Ici ε)).prod volume) := by
    have hm_K' : AEStronglyMeasurable (fun q : ℝ × ℝ => K' q.1) ((volume.restrict (Ici ε)).prod volume) :=
      hK'_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm_h : AEStronglyMeasurable (fun q : ℝ × ℝ => h q.2) ((volume.restrict (Ici ε)).prod volume) :=
      hh_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (hm_K'.mul hm_h).indicator hS_closed.measurableSet
  have hΦ_int : Integrable Φ ((volume.restrict (Ici ε)).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
      have hslice_eq : (fun w => Φ (r, w)) =
          (Icc (t₀ - r) (t₁ - r)).indicator (fun w => K' r * h w) := by
        funext w
        have hmem : (r, w) ∈ S ↔ w ∈ Icc (t₀ - r) (t₁ - r) := by
          simp only [S, mem_ofPred_eq, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
        by_cases hw : w ∈ Icc (t₀ - r) (t₁ - r)
        · simp [Φ, hmem.mpr hw, hw]
        · have hw' : (r, w) ∉ S := fun h => hw (hmem.mp h)
          simp [Φ, hw, hw']
      rw [hslice_eq]
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |K' r| * G0)).mono'
        (hh_meas.const_mul _).restrict ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hh_bd w) (abs_nonneg _)
    · have h_r_dom : Integrable (fun r => G0 * (t₁ - t₀) * |K' r|) (volume.restrict (Ici ε)) :=
        hK'_int.abs.const_mul (G0 * (t₁ - t₀))
      refine h_r_dom.mono' hΦ_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hslice_eq : (fun w => ‖Φ (r, w)‖) =
          (Icc (t₀ - r) (t₁ - r)).indicator (fun w => |K' r * h w|) := by
        funext w
        have hmem : (r, w) ∈ S ↔ w ∈ Icc (t₀ - r) (t₁ - r) := by
          simp only [S, mem_ofPred_eq, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
        by_cases hw : w ∈ Icc (t₀ - r) (t₁ - r)
        · simp [Φ, hmem.mpr hw, hw, Real.norm_eq_abs]
        · have hw' : (r, w) ∉ S := fun h => hw (hmem.mp h)
          simp [Φ, hw, hw']
      rw [hslice_eq, integral_indicator measurableSet_Icc]
      have h_int_w : IntegrableOn (fun w => |K' r * h w|) (Icc (t₀ - r) (t₁ - r)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |K' r| * G0)).mono'
          (continuous_abs.comp_aestronglyMeasurable (hh_meas.const_mul (K' r))).restrict
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hh_bd w) (abs_nonneg _))
      have h_mono : ∫ w in Icc (t₀ - r) (t₁ - r), |K' r * h w| ≤
          ∫ _ in Icc (t₀ - r) (t₁ - r), |K' r| * G0 := by
        refine setIntegral_mono_on h_int_w (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun w _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh_bd w) (abs_nonneg _)
      refine h_mono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
  have hterm2_fub : ∫ r in Ici ε, K' r * ∫ v in Icc t₀ t₁, h (v - r) =
      ∫ w : ℝ, h w * ∫ r in Ici ε, (Icc (t₀ - w) (t₁ - w)).indicator K' r := by
    have h_inner_r : ∀ r : ℝ,
        K' r * ∫ v in Icc t₀ t₁, h (v - r) = ∫ w : ℝ, Φ (r, w) := by
      intro r
      have hmp := measurePreserving_sub_right_vol r
      have hpre : (fun v => v - r) ⁻¹' Icc (t₀ - r) (t₁ - r) = Icc t₀ t₁ := by
        ext v; simp only [mem_preimage, mem_Icc]; constructor <;> intro hv <;> constructor <;> linarith [hv.1, hv.2]
      have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight r).measurableEmbedding
        h (Icc (t₀ - r) (t₁ - r))
      rw [hpre] at hs
      rw [hs, ← integral_indicator measurableSet_Icc, ← integral_const_mul]
      congr 1 with w
      have hmem : (r, w) ∈ S ↔ w ∈ Icc (t₀ - r) (t₁ - r) := by
        simp only [S, mem_ofPred_eq, mem_Icc]; constructor <;> intro hm <;> constructor <;> linarith
      by_cases hw : w ∈ Icc (t₀ - r) (t₁ - r)
      · simp [Φ, hmem.mpr hw, hw]
      · have hw' : (r, w) ∉ S := fun hm => hw (hmem.mp hm)
        simp [Φ, hw, hw']
    simp_rw [h_inner_r]
    rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
    congr 1 with w
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun r _ => ?_
    have hmem : (r, w) ∈ S ↔ r ∈ Icc (t₀ - w) (t₁ - w) := by
      simp only [S, mem_ofPred_eq, mem_Icc]; constructor <;> intro hm <;> constructor <;> linarith
    by_cases hr : r ∈ Icc (t₀ - w) (t₁ - w)
    · simp [Φ, hmem.mpr hr, hr]; ring
    · have hr' : (r, w) ∉ S := fun hm => hr (hmem.mp hm)
      simp [Φ, hr, hr']
  have hterm1_eq : K ε * ∫ v in Icc t₀ t₁, h (v - ε) =
      ∫ w : ℝ, h w * (Icc (t₀ - ε) (t₁ - ε)).indicator (fun _ => K ε) w := by
    have hmp := measurePreserving_sub_right_vol ε
    have hpre : (fun v => v - ε) ⁻¹' Icc (t₀ - ε) (t₁ - ε) = Icc t₀ t₁ := by
      ext v; simp only [mem_preimage, mem_Icc]; constructor <;> intro hv <;> constructor <;> linarith [hv.1, hv.2]
    have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight ε).measurableEmbedding
      h (Icc (t₀ - ε) (t₁ - ε))
    rw [hpre] at hs
    rw [hs, ← integral_indicator measurableSet_Icc, ← integral_const_mul]
    congr 1 with w
    by_cases hw : w ∈ Icc (t₀ - ε) (t₁ - ε)
    · simp [hw]; ring
    · simp [hw]
  have hint1 : Integrable (fun w : ℝ => h w * (Icc (t₀ - ε) (t₁ - ε)).indicator (fun _ => K ε) w) := by
    have heq : (fun w : ℝ => h w * (Icc (t₀ - ε) (t₁ - ε)).indicator (fun _ => K ε) w) =
        (Icc (t₀ - ε) (t₁ - ε)).indicator (fun w => h w * K ε) := by
      funext w; by_cases hw : w ∈ Icc (t₀ - ε) (t₁ - ε) <;> simp [hw]
    rw [heq]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := G0 * |K ε|)).mono'
      (hh_meas.mul_const (K ε)).restrict ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh_bd w) (abs_nonneg _)
  have hint2 : Integrable (fun w : ℝ => h w * ∫ r in Ici ε, (Icc (t₀ - w) (t₁ - w)).indicator K' r) := by
    refine hΦ_int.integral_prod_right.congr ?_
    refine Eventually.of_forall fun w => ?_
    dsimp only
    symm
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun r _ => ?_
    have hmem : (r, w) ∈ S ↔ r ∈ Icc (t₀ - w) (t₁ - w) := by
      simp only [S, mem_ofPred_eq, mem_Icc]; constructor <;> intro hm <;> constructor <;> linarith
    by_cases hr : r ∈ Icc (t₀ - w) (t₁ - w)
    · simp [Φ, hmem.mpr hr, hr]; ring
    · have hr' : (r, w) ∉ S := fun hm => hr (hmem.mp hm)
      simp [Φ, hr, hr']
  have helper_rhs : ∀ c : ℝ,
      Integrable (fun w : ℝ => (Iio (c - ε)).indicator (fun w => K (c - w) * h w) w) ∧
      ∫ w : ℝ, (Iio (c - ε)).indicator (fun w => K (c - w) * h w) w =
        ∫ r in Ici ε, K r * h (c - r) := by
    intro c
    have hmp := volume.measurePreserving_sub_left c
    have hint_oi : Integrable (fun r : ℝ => (Ioi ε).indicator (fun r => K r * h (c - r)) r) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
      have hm_hc : AEStronglyMeasurable (fun r => h (c - r)) (volume.restrict (Ioi ε)) :=
        (hh_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).restrict
      have hK_oi : IntegrableOn K (Ioi ε) := hK_int.mono_set Ioi_subset_Ici_self
      refine (hK_oi.abs.const_mul G0).mono' (hK_oi.aestronglyMeasurable.mul hm_hc) ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_mul, mul_comm G0 _]
      exact mul_le_mul_of_nonneg_left (hh_bd (c - r)) (abs_nonneg _)
    have hcomp_eq : (fun w : ℝ => (Iio (c - ε)).indicator (fun w => K (c - w) * h w) w) =
        (fun r : ℝ => (Ioi ε).indicator (fun r => K r * h (c - r)) r) ∘ (fun w => c - w) := by
      funext w
      have hmem : c - w ∈ Ioi ε ↔ w ∈ Iio (c - ε) := by
        simp only [mem_Ioi, mem_Iio]; constructor <;> intro hm <;> linarith
      by_cases hw : w ∈ Iio (c - ε)
      · simp [hw, hmem.mpr hw]
      · have hw' : c - w ∉ Ioi ε := fun hm => hw (hmem.mp hm)
        simp [hw, hw']
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]
      exact (hmp.integrable_comp_emb (MeasurableEquiv.subLeft c).measurableEmbedding).mpr hint_oi
    · have hpre : (fun w => c - w) ⁻¹' Ioi ε = Iio (c - ε) := by
        ext w; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro hm <;> linarith
      have hs := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft c).measurableEmbedding
        (fun r => K r * h (c - r)) (Ioi ε)
      simp only [sub_sub_cancel] at hs
      rw [hpre] at hs
      rw [integral_indicator measurableSet_Iio, hs, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  obtain ⟨hint_r1, heq_r1⟩ := helper_rhs t₁
  obtain ⟨hint_r0, heq_r0⟩ := helper_rhs t₀
  have hae_ne0 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ t₀ - ε := by
    rw [ae_iff]; simp
  have hae_ne1 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ t₁ - ε := by
    rw [ae_iff]; simp
  have hae_id : (fun w => h w * (Icc (t₀ - ε) (t₁ - ε)).indicator (fun _ => K ε) w +
      h w * ∫ r in Ici ε, (Icc (t₀ - w) (t₁ - w)).indicator K' r) =ᵐ[volume]
      fun w => (Iio (t₁ - ε)).indicator (fun w => K (t₁ - w) * h w) w -
        (Iio (t₀ - ε)).indicator (fun w => K (t₀ - w) * h w) w := by
    filter_upwards [hae_ne0, hae_ne1] with w hw0 hw1
    rw [setIntegral_indicator measurableSet_Icc]
    have hftc_sub : ∀ a b : ℝ, a ≤ b → ε ≤ a →
        ∫ r in Icc a b, K' r = K b - K a := fun a b hab haε => by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hderiv r (haε.trans ((Set.uIcc_of_le hab ▸ hr : r ∈ Icc a b).1))) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hK'_int.mono_set (Ioc_subset_Icc_self.trans fun _ h => haε.trans h.1)
    rcases lt_or_gt_of_ne hw1 with hlt1 | hgt1
    · have hw1_iio : w ∈ Iio (t₁ - ε) := hlt1
      have h_eps_lt : ε < t₁ - w := by linarith
      rcases lt_or_gt_of_ne hw0 with hlt0 | hgt0
      · have hw0_iio : w ∈ Iio (t₀ - ε) := hlt0
        have h_t0_gt : ε < t₀ - w := by linarith
        have hinter : Ici ε ∩ Icc (t₀ - w) (t₁ - w) = Icc (t₀ - w) (t₁ - w) :=
          inter_eq_right.mpr fun r hr => h_t0_gt.le.trans hr.1
        have hw_notin : w ∉ Icc (t₀ - ε) (t₁ - ε) := fun h => not_lt.mpr h.1 hlt0
        rw [hinter, hftc_sub (t₀ - w) (t₁ - w) (by linarith) h_t0_gt.le,
          Set.indicator_of_notMem hw_notin, Set.indicator_of_mem hw1_iio,
          Set.indicator_of_mem hw0_iio]
        ring
      · have hw0_not : w ∉ Iio (t₀ - ε) := fun h => by linarith [hgt0, mem_Iio.mp h]
        have hw_in : w ∈ Icc (t₀ - ε) (t₁ - ε) := ⟨hgt0.le, hlt1.le⟩
        have hinter : Ici ε ∩ Icc (t₀ - w) (t₁ - w) = Icc ε (t₁ - w) := by
          ext r; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
          · rintro ⟨hr, _, hr2⟩; exact ⟨hr, hr2⟩
          · rintro ⟨hr1, hr2⟩; exact ⟨hr1, by linarith, hr2⟩
        rw [hinter, hftc_sub ε (t₁ - w) h_eps_lt.le le_rfl,
          Set.indicator_of_mem hw_in, Set.indicator_of_mem hw1_iio,
          Set.indicator_of_notMem hw0_not]
        ring
    · have hw1_not : w ∉ Iio (t₁ - ε) := fun h => by linarith [hgt1, mem_Iio.mp h]
      have hw0_not : w ∉ Iio (t₀ - ε) := fun h => by linarith [ht, hgt1, mem_Iio.mp h]
      have hw_notin : w ∉ Icc (t₀ - ε) (t₁ - ε) := fun h => not_lt.mpr h.2 hgt1
      have hinter : Ici ε ∩ Icc (t₀ - w) (t₁ - w) = ∅ := by
        ext r; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hr _ hr2; linarith
      rw [hinter, setIntegral_empty, Set.indicator_of_notMem hw_notin,
        Set.indicator_of_notMem hw1_not, Set.indicator_of_notMem hw0_not]
      ring
  rw [hterm1_eq, hterm2_fub, ← integral_add hint1 hint2, integral_congr_ae hae_id,
    integral_sub hint_r1 hint_r0, heq_r1, heq_r0]

end Rev129PeriodicTransmission
