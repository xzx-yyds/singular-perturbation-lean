import SingularPerturbation.Rev129D2LagMeasure

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma JEps_abs_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t : ℝ) :
    |JEps ε lam g x t| ≤ G0 := by
  dsimp [JEps]
  by_cases hint : IntegrableOn (fun y => G ε x y * g y (t - ε)) (Icc (-1 : ℝ) 1)
  · have hexp_le : Real.exp (-lam * ε) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hnorm : |∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)| ≤
        ∫ y in Icc (-1 : ℝ) 1, G0 * |G ε x y| := by
      have h1 : |∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)| ≤
          ∫ y in Icc (-1 : ℝ) 1, ‖G ε x y * g y (t - ε)‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Icc (-1 : ℝ) 1)) (fun y => G ε x y * g y (t - ε))
      refine h1.trans (setIntegral_mono_on hint.norm ((G_integrable_y hε x).abs.const_mul G0)
        measurableSet_Icc fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm G0 _]
      exact mul_le_mul_of_nonneg_left (hg.bound (y, t - ε) ⟨hy, trivial⟩) (abs_nonneg _)
    rw [integral_const_mul] at hnorm
    have hG1 := G_L1_le hε x
    have h_in_le : |∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)| ≤ G0 :=
      hnorm.trans ((mul_le_mul_of_nonneg_left hG1 hg.nonneg).trans_eq (mul_one G0))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * ε) * |∫ y in Icc (-1 : ℝ) 1, G ε x y * g y (t - ε)|
        ≤ 1 * G0 := mul_le_mul hexp_le h_in_le (abs_nonneg _) zero_le_one
      _ = G0 := one_mul G0
  · rw [integral_undef hint, mul_zero, abs_zero]
    exact hg.nonneg

lemma zEps_periodic (ε lam T : ℝ) (g : Field)
    (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    zEps ε lam g x (t + T) = zEps ε lam g x t := by
  refine setIntegral_congr_fun measurableSet_Ici fun r _ => ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [show t + T - r = (t - r) + T by ring, hg_per (y, t - r) ⟨hy, trivial⟩]

lemma Z1Eps_periodic (ε lam T : ℝ) (g : Field)
    (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    Z1Eps ε lam g x (t + T) = Z1Eps ε lam g x t :=
  GderivXPotIci_periodic 1 ε lam T g hg_per x t

lemma Z2Eps_periodic (ε lam T : ℝ) (g : Field)
    (hg_per : ∀ p ∈ closedStrip, g p.1 (p.2 + T) = g p.1 p.2) (x t : ℝ) :
    Z2Eps ε lam g x (t + T) = Z2Eps ε lam g x t :=
  GderivXPotIci_periodic 2 ε lam T g hg_per x t

theorem zEps_time_integral_identity {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t₀ t₁ : ℝ) :
    zEps ε lam g x t₁ - zEps ε lam g x t₀ =
      ∫ v in t₀..t₁, (JEps ε lam g x v + Z2Eps ε lam g x v - lam * zEps ε lam g x v) := by
  suffices hmono : ∀ a b : ℝ, a ≤ b →
      zEps ε lam g x b - zEps ε lam g x a =
        ∫ v in a..b, (JEps ε lam g x v + Z2Eps ε lam g x v - lam * zEps ε lam g x v) by
    rcases le_total t₀ t₁ with hle | hle
    · exact hmono t₀ t₁ hle
    · rw [intervalIntegral.integral_symm, ← hmono t₁ t₀ hle]
      ring
  intro a b hab
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hint_J := JEps_prod_integrable (t₀ := a) (t₁ := b) (x := x) (lam := lam) hε hg
  have hint_0 := GderivX_prod3D_integrable 0 (t₀ := a) (t₁ := b) (x := x) hε hlam hg
  have hint_2 := GderivX_prod3D_integrable 2 (t₀ := a) (t₁ := b) (x := x) hε hlam hg
  have hint_J_v : Integrable (fun v => JEps ε lam g x v) (volume.restrict (Icc a b)) := by
    refine hint_J.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    dsimp [JEps]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    ring
  have hint_z_v : Integrable (fun v => zEps ε lam g x v) (volume.restrict (Icc a b)) := by
    refine hint_0.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    exact (GderivXPotIci_eq_integral_prod 0 hε hlam hg x v).symm.trans
      (zEps_eq_GderivXPotIci_zero hε lam g x v).symm
  have hint_Z2_v : Integrable (fun v => Z2Eps ε lam g x v) (volume.restrict (Icc a b)) := by
    refine hint_2.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    exact (GderivXPotIci_eq_integral_prod 2 hε hlam hg x v).symm
  have h_sub_int := integral_sub (hint_J_v.add hint_Z2_v) (hint_z_v.const_mul lam)
  simp only [Pi.add_apply] at h_sub_int
  have hsplit_lhs : ∫ v in Icc a b, JEps ε lam g x v + Z2Eps ε lam g x v - lam * zEps ε lam g x v =
      (∫ v in Icc a b, JEps ε lam g x v) +
        ((∫ v in Icc a b, Z2Eps ε lam g x v) - lam * ∫ v in Icc a b, zEps ε lam g x v) := by
    rw [h_sub_int, integral_add hint_J_v hint_Z2_v, integral_const_mul]
    ring
  have hJ_fub : ∫ v in Icc a b, JEps ε lam g x v =
      ∫ y in Icc (-1 : ℝ) 1, (Real.exp (-lam * ε) * G ε x y) * ∫ v in Icc a b, g y (v - ε) := by
    calc ∫ v in Icc a b, JEps ε lam g x v
        = ∫ v in Icc a b, ∫ y in Icc (-1 : ℝ) 1,
            Real.exp (-lam * ε) * G ε x y * g y (v - ε) := by
          refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
          dsimp [JEps]; rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
      _ = ∫ y in Icc (-1 : ℝ) 1, ∫ v in Icc a b,
            Real.exp (-lam * ε) * G ε x y * g y (v - ε) := by
          rw [← integral_prod _ hint_J, integral_prod_symm _ hint_J]
      _ = ∫ y in Icc (-1 : ℝ) 1, (Real.exp (-lam * ε) * G ε x y) *
            ∫ v in Icc a b, g y (v - ε) := by
          refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
          exact integral_const_mul _ _
  let F_diff : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    Real.exp (-lam * q.2.1) * (GderivX 2 q.2.1 x q.2.2 - lam * GderivX 0 q.2.1 x q.2.2) *
      g q.2.2 (q.1 - q.2.1)
  have hint_Fdiff : Integrable F_diff ((volume.restrict (Icc a b)).prod
      ((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) := by
    refine (hint_2.sub (hint_0.const_mul lam)).congr (Eventually.of_forall fun q => ?_)
    dsimp [F_diff]; ring
  have hZ2_sub_z : (∫ v in Icc a b, Z2Eps ε lam g x v) - lam * ∫ v in Icc a b, zEps ε lam g x v =
      ∫ y in Icc (-1 : ℝ) 1, ∫ r in Ici ε,
        (Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) *
          ∫ v in Icc a b, g y (v - r) := by
    have hlhs : (∫ v in Icc a b, Z2Eps ε lam g x v) - lam * ∫ v in Icc a b, zEps ε lam g x v =
        ∫ v in Icc a b, ∫ q, F_diff (v, q)
          ∂((volume.restrict (Ici ε)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      have h_sub2 := integral_sub hint_Z2_v (hint_z_v.const_mul lam)
      rw [← integral_const_mul, ← h_sub2]
      refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
      have hz0 : zEps ε lam g x v = GderivXPotIci 0 ε lam g x v :=
        zEps_eq_GderivXPotIci_zero hε lam g x v
      have hz2 : Z2Eps ε lam g x v = GderivXPotIci 2 ε lam g x v := rfl
      rw [hz0, hz2, GderivXPotIci_eq_integral_prod 2 hε hlam hg x v,
        GderivXPotIci_eq_integral_prod 0 hε hlam hg x v, ← integral_const_mul,
        ← integral_sub (GderivX_prod_integrable_Ici 2 hε hlam hg x v)
          ((GderivX_prod_integrable_Ici 0 hε hlam hg x v).const_mul lam)]
      congr 1 with q
      dsimp [F_diff]; ring
    rw [hlhs, ← integral_prod F_diff hint_Fdiff, integral_prod_symm F_diff hint_Fdiff]
    have h_sw := integral_prod_symm (fun q : ℝ × ℝ => ∫ v in Icc a b, F_diff (v, q))
      hint_Fdiff.integral_prod_right
    rw [h_sw]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    dsimp [F_diff]
    rw [G_eq_GderivX_zero hr_pos x y]
  have h_one : MeasBounded (fun _ _ => (1 : ℝ)) 1 :=
    ⟨zero_le_one, continuous_const.aestronglyMeasurable, fun _ _ => by simp⟩
  have hK_ae : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      IntegrableOn (fun r => Real.exp (-lam * r) * G r x y) (Ici ε) := by
    have h0 : Integrable (fun q : ℝ × ℝ =>
        Real.exp (-lam * q.2) * GderivX 0 q.2 x q.1 * (1 : ℝ))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ici ε))) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr (GderivX_prod_integrable_Ici 0 hε hlam h_one x 0)
    have h0' := (integrable_prod_iff h0.aestronglyMeasurable).mp h0
    filter_upwards [h0'.1] with y hy
    have hy' : IntegrableOn (fun r => Real.exp (-lam * r) * GderivX 0 r x y * 1) (Ici ε) := hy
    refine hy'.congr_fun (fun r hr => ?_) measurableSet_Ici
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    simp [G_eq_GderivX_zero hr_pos x y]
  have hK'_ae : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      IntegrableOn (fun r => Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) (Ici ε) := by
    have h2 : Integrable (fun q : ℝ × ℝ =>
        Real.exp (-lam * q.2) * GderivX 2 q.2 x q.1 * (1 : ℝ))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ici ε))) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr (GderivX_prod_integrable_Ici 2 hε hlam h_one x 0)
    have h0 : Integrable (fun q : ℝ × ℝ =>
        Real.exp (-lam * q.2) * GderivX 0 q.2 x q.1 * (1 : ℝ))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ici ε))) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr (GderivX_prod_integrable_Ici 0 hε hlam h_one x 0)
    have h2' := ((integrable_prod_iff h2.aestronglyMeasurable).mp h2).1
    have h0' := ((integrable_prod_iff h0.aestronglyMeasurable).mp h0).1
    filter_upwards [h2', h0'] with y hy2 hy0
    have hsub' : IntegrableOn (fun r => Real.exp (-lam * r) * GderivX 2 r x y * 1 -
        lam * (Real.exp (-lam * r) * GderivX 0 r x y * 1)) (Ici ε) :=
      (hy2 : Integrable _ _).sub ((hy0 : Integrable _ _).const_mul lam)
    refine hsub'.congr_fun (fun r hr => ?_) measurableSet_Ici
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    simp [G_eq_GderivX_zero hr_pos x y]; ring
  have hh_ae : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      AEStronglyMeasurable (fun s => g y s) volume := by
    let g_ind : ℝ × ℝ → ℝ := closedStrip.indicator (Function.uncurry g)
    have hg_ind : AEStronglyMeasurable g_ind (volume : Measure (ℝ × ℝ)) :=
      (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr hg.meas
    have hsub : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        AEStronglyMeasurable (fun s => g_ind (y, s)) volume :=
      ae_restrict_of_ae hg_ind.prodMk_left
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsub] with y hy hgy
    refine hgy.congr (Eventually.of_forall fun s => ?_)
    have hmem : (y, s) ∈ closedStrip := ⟨hy, trivial⟩
    change closedStrip.indicator (Function.uncurry g) (y, s) = g y s
    rw [Set.indicator_of_mem hmem]
    rfl
  have h_y_eq : (fun y => (Real.exp (-lam * ε) * G ε x y) * (∫ v in Icc a b, g y (v - ε)) +
      ∫ r in Ici ε, (Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) *
        ∫ v in Icc a b, g y (v - r)) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
      fun y => (∫ r in Ici ε, (Real.exp (-lam * r) * G r x y) * g y (b - r)) -
        (∫ r in Ici ε, (Real.exp (-lam * r) * G r x y) * g y (a - r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hK_ae, hK'_ae, hh_ae] with y hy hKy hK'y hhy
    refine kernel_1D_time_identity hε hab hg.nonneg (fun r hr => ?_) hKy hK'y hhy
      (fun w => hg.bound (y, w) ⟨hy, trivial⟩)
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    have hG_dr : HasDerivAt (fun s => G s x y) (GderivX 2 r x y) r := by
      refine (GderivX_hasDerivAt_r 0 hr_pos x y).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr_pos] with s hs
      exact G_eq_GderivX_zero hs x y
    have hexp_d : HasDerivAt (fun s => Real.exp (-lam * s)) (-lam * Real.exp (-lam * r)) r :=
      (((hasDerivAt_id r).const_mul (-lam)).exp).congr_deriv (by dsimp; ring)
    convert hexp_d.mul hG_dr using 1; ring
  have hint_y_J : Integrable (fun y => (Real.exp (-lam * ε) * G ε x y) * ∫ v in Icc a b, g y (v - ε))
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
    refine hint_J.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    exact integral_const_mul _ _
  have hint_y_F : Integrable (fun y => ∫ r in Ici ε,
      (Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) * ∫ v in Icc a b, g y (v - r))
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
    refine hint_Fdiff.integral_prod_right.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
    refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    dsimp [F_diff]; rw [G_eq_GderivX_zero hr_pos x y]
  have hint_y_t : ∀ t : ℝ,
      Integrable (fun y => ∫ r in Ici ε, (Real.exp (-lam * r) * G r x y) * g y (t - r))
        (volume.restrict (Icc (-1 : ℝ) 1)) := fun t => by
    refine (GderivX_prod_integrable_Ici 0 hε hlam hg x t).integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
    refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
    rw [G_eq_GderivX_zero (lt_of_lt_of_le hε hr) x y]
  have hz_fub : ∀ t : ℝ, zEps ε lam g x t =
      ∫ y in Icc (-1 : ℝ) 1, ∫ r in Ici ε, (Real.exp (-lam * r) * G r x y) * g y (t - r) := fun t => by
    have h0 := GderivX_prod_integrable_Ici 0 hε hlam hg x t
    rw [zEps_eq_GderivXPotIci_zero hε lam g x t, GderivXPotIci_eq_integral_prod 0 hε hlam hg x t,
      integral_prod_symm _ h0]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
    rw [G_eq_GderivX_zero (lt_of_lt_of_le hε hr) x y]
  have hadd_y : (∫ y in Icc (-1 : ℝ) 1,
        (Real.exp (-lam * ε) * G ε x y) * (∫ v in Icc a b, g y (v - ε))) +
      (∫ y in Icc (-1 : ℝ) 1, ∫ r in Ici ε,
        (Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) * ∫ v in Icc a b, g y (v - r)) =
      ∫ y in Icc (-1 : ℝ) 1,
        ((Real.exp (-lam * ε) * G ε x y) * (∫ v in Icc a b, g y (v - ε)) +
          ∫ r in Ici ε,
            (Real.exp (-lam * r) * (GderivX 2 r x y - lam * G r x y)) *
              ∫ v in Icc a b, g y (v - r)) :=
    (integral_add hint_y_J hint_y_F).symm
  rw [hsplit_lhs, hJ_fub, hZ2_sub_z, hadd_y, integral_congr_ae h_y_eq,
    integral_sub (hint_y_t b) (hint_y_t a), ← hz_fub b, ← hz_fub a]

end Rev129PeriodicTransmission
