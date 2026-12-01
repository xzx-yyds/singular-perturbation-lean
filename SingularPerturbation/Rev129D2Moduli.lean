import SingularPerturbation.Rev129D2Potential

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

theorem Ioo_exp_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) ≤ δ := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-lam * r)) (Ioo 0 δ) :=
    (Ioi_exp_neg_mul_integrable hlam).mono_set Ioo_subset_Ioi_self
  have h1 : ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) ≤ ∫ _r in Ioo (0 : ℝ) δ, (1 : ℝ) := by
    refine setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun r hr => ?_
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hr.1.le
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hδ.le]
  ring

theorem Ioo_exp_div_sqrt_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) / Real.sqrt (Real.pi * r) ≤
      2 * Real.sqrt (δ / Real.pi) := by
  let g : ℝ → ℝ := fun r => 2 * Real.sqrt (r / Real.pi)
  have hcont : ContinuousWithinAt g (Icc (0 : ℝ) δ) 0 :=
    (continuous_const.mul (continuous_id.div_const Real.pi).sqrt).continuousWithinAt
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) δ, HasDerivAt g (1 / Real.sqrt (Real.pi * r)) r := fun r hr => by
    have hrpos : 0 < r := hr.1
    have h1 : HasDerivAt (fun s : ℝ => s / Real.pi) (1 / Real.pi) r := by
      simpa using (hasDerivAt_id r).div_const Real.pi
    have hsq := h1.sqrt (div_pos hrpos Real.pi_pos).ne'
    have h2 := hsq.const_mul (2 : ℝ)
    convert h2 using 1
    rw [Real.sqrt_div hrpos.le, Real.sqrt_mul Real.pi_pos.le]
    have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hint_rhs : IntegrableOn (fun r : ℝ => 1 / Real.sqrt (Real.pi * r)) (Ioc (0 : ℝ) δ) := by
    have h_eq : Set.EqOn (fun r : ℝ => 1 / Real.sqrt (Real.pi * r))
        (fun r : ℝ => (1 / Real.sqrt Real.pi) * r ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) δ) := fun r hr => by
      have hrpos : 0 < r := hr.1
      dsimp only
      rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hrpos.le, ← Real.sqrt_eq_rpow]
      ring
    have hrpow : IntervalIntegrable (fun r : ℝ => (1 / Real.sqrt Real.pi) * r ^ (-(1 / 2 : ℝ)))
        volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le] at hrpow
    exact hrpow.congr_fun h_eq.symm measurableSet_Ioc
  have hftc : ∫ r in (0 : ℝ)..δ, 1 / Real.sqrt (Real.pi * r) = g δ - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hδ
      (fun r hr => hderiv r hr) ?_ ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]; exact hint_rhs
    · exact (continuous_const.mul (continuous_id.div_const Real.pi).sqrt).continuousAt.continuousWithinAt
    · exact (continuous_const.mul (continuous_id.div_const Real.pi).sqrt).continuousAt.continuousWithinAt
  have hint_lhs : IntegrableOn (fun r : ℝ => Real.exp (-lam * r) / Real.sqrt (Real.pi * r))
      (Ioo (0 : ℝ) δ) :=
    (Ioi_exp_div_sqrt_integrable hlam).mono_set Ioo_subset_Ioi_self
  have hint_rhs_Ioo : IntegrableOn (fun r : ℝ => 1 / Real.sqrt (Real.pi * r)) (Ioo (0 : ℝ) δ) :=
    hint_rhs.mono_set Ioo_subset_Ioc_self
  have hmono : ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) / Real.sqrt (Real.pi * r) ≤
      ∫ r in Ioo (0 : ℝ) δ, 1 / Real.sqrt (Real.pi * r) := by
    refine setIntegral_mono_on hint_lhs hint_rhs_Ioo measurableSet_Ioo fun r hr => ?_
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hr.1.le
  refine hmono.trans_eq ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ.le, hftc]
  simp [g]

theorem Ici_exp_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∫ r in Ici δ, Real.exp (-lam * r) ≤ 1 / lam := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-lam * r)) (Ici δ) :=
    (Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)
  have h1 : ∫ r in Ici δ, Real.exp (-lam * r) ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) :=
    setIntegral_mono_set (Ioi_exp_neg_mul_integrable hlam)
      (Eventually.of_forall fun r => (Real.exp_pos _).le)
      (Ici_subset_Ioi.mpr hδ).eventuallyLE
  exact h1.trans_eq (Ioi_exp_neg_mul_integral hlam)

theorem GderivXPot_split_Ioo_Ici {m : ℕ} (hm : m ≤ 1) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    GderivXPot m lam g x t =
      (∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)) +
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)) := by
  let φ : ℝ → ℝ := fun r => Real.exp (-lam * r) *
    ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)
  have hint_prod := GderivX_prod_integrable hm hlam hg x t
  have hint_r : IntegrableOn φ (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ => ∫ y in Icc (-1 : ℝ) 1,
        Real.exp (-lam * r) * GderivX m r x y * g y (t - r)) (Ioi 0) :=
      hint_prod.integral_prod_left
    refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only [φ]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    ring
  have huni : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
    · intro hr; by_cases h : r < δ <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr (not_lt.mp h)]
    · rintro (⟨hr, _⟩ | hr); exact hr; exact lt_of_lt_of_le hδ hr
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ici δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
  rw [GderivXPot, huni]
  exact setIntegral_union hdisj measurableSet_Ici
    (hint_r.mono_set Ioo_subset_Ioi_self) (hint_r.mono_set (Ici_subset_Ioi.mpr hδ))

theorem GderivXPot_tail_piece_le {m : ℕ} (hm : m ≤ 1) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)| ≤
      G0 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) := by
  have hint_prod := GderivX_prod_integrable hm hlam hg x t
  have hint_slice : IntegrableOn (fun r : ℝ =>
      Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r))
      (Ioo (0 : ℝ) δ) := by
    have h1 : IntegrableOn (fun r : ℝ => ∫ y in Icc (-1 : ℝ) 1,
        Real.exp (-lam * r) * GderivX m r x y * g y (t - r)) (Ioi 0) :=
      hint_prod.integral_prod_left
    refine (h1.mono_set Ioo_subset_Ioi_self).congr_fun (fun r _ => ?_) measurableSet_Ioo
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_; ring
  have hnorm1 : |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)| ≤
      ∫ r in Ioo (0 : ℝ) δ,
        ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioo (0 : ℝ) δ))
      (fun r => Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r))
  have h_dom : IntegrableOn (fun r : ℝ =>
      if m = 0 then G0 * Real.exp (-lam * r)
      else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r))) (Ioo (0 : ℝ) δ) := by
    by_cases hm0 : m = 0
    · subst hm0; exact ((Ioi_exp_neg_mul_integrable hlam).mono_set Ioo_subset_Ioi_self).const_mul G0
    · simp only [hm0, ↓reduceIte]
      exact ((Ioi_exp_div_sqrt_integrable hlam).mono_set Ioo_subset_Ioi_self).const_mul G0
  have h_ae : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) δ)),
      ‖Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)‖ ≤
        if m = 0 then G0 * Real.exp (-lam * r)
        else G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by
    have hprod_ae := (integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (fun (_ : ℝ) (hr : _ ∈ Ioo (0 : ℝ) δ) => (hr.1 : _ ∈ Ioi (0 : ℝ))) hprod_ae.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub] with r hr_mem hr_int
    have hr : 0 < r := hr_mem.1
    have hr_int' : IntegrableOn (fun y => GderivX m r x y * g y (t - r)) (Icc (-1 : ℝ) 1) := by
      have hexp : Real.exp (-lam * r) ≠ 0 := (Real.exp_pos _).ne'
      have heq : (fun y => GderivX m r x y * g y (t - r)) = fun y =>
          (Real.exp (-lam * r))⁻¹ * (Real.exp (-lam * r) * GderivX m r x y * g y (t - r)) := by
        funext y; field_simp
      rw [heq]; exact hr_int.const_mul _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h_in : |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)| ≤
        G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := by
      calc |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)|
          ≤ ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y * g y (t - r)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Icc (-1 : ℝ) 1)) (fun y => GderivX m r x y * g y (t - r))
        _ ≤ ∫ y in Icc (-1 : ℝ) 1, G0 * |GderivX m r x y| := by
            refine setIntegral_mono_on hr_int'.norm ((GderivX_integrable_y m hr x).abs.const_mul G0)
              measurableSet_Icc fun y hy => ?_
            rw [abs_mul, mul_comm G0 _]
            exact mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) (abs_nonneg _)
        _ = G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| := integral_const_mul _ _
    have h_outer : Real.exp (-lam * r) * |∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)| ≤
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
  · subst hm0; simp only [↓reduceIte, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Ioo_exp_le hlam hδ) hg.nonneg
  · simp only [hm0, ↓reduceIte, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Ioo_exp_div_sqrt_le hlam hδ) hg.nonneg

private lemma GderivX_space_diff_L1 {m : ℕ} (hm : m ≤ 1) {r : ℝ} (hr : 0 < r) (x₁ x₂ : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| ≤
      |x₁ - x₂| * (if m = 0 then 1 / Real.sqrt (Real.pi * r) else 1 / r) := by
  let a : ℝ := min x₁ x₂
  let b : ℝ := max x₁ x₂
  have hab : a ≤ b := min_le_max
  have hba : b - a = |x₁ - x₂| := (max_sub_min_eq_abs x₁ x₂).trans (abs_sub_comm x₂ x₁)
  have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| ≤
      ∫ u in Icc a b, |GderivX (m + 1) r u y| := fun y _ => by
    have hcomp : Continuous (fun u : ℝ => (r, u, y)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hc : Continuous ((fun p : ℝ × ℝ × ℝ => GderivX (m + 1) p.1 p.2.1 p.2.2) ∘
        fun u : ℝ => (r, u, y)) :=
      continuousOn_univ.mp ((GderivX_continuousOn (m + 1)).comp hcomp.continuousOn
        fun _ _ => ⟨hr, trivial⟩)
    have hftc : GderivX m r x₁ y - GderivX m r x₂ y =
        ∫ u in x₂..x₁, GderivX (m + 1) r u y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => GderivX_hasDerivAt_x m hr u y) (hc.intervalIntegrable _ _)).symm
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_abs_integral_norm (μ := volume)
      (a := x₂) (b := x₁) (f := fun u => GderivX (m + 1) r u y)
    have h_abs_eq : |∫ u in x₂..x₁, ‖GderivX (m + 1) r u y‖| =
        ∫ u in Icc a b, |GderivX (m + 1) r u y| := by
      rcases le_total x₂ x₁ with hle | hle
      · have ha : a = x₂ := min_eq_right hle
        have hb : b = x₁ := max_eq_left hle
        rw [intervalIntegral.integral_of_le hle, ha, hb]
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), ← integral_Icc_eq_integral_Ioc]
      · have ha : a = x₁ := min_eq_left hle
        have hb : b = x₂ := max_eq_right hle
        rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle, ha, hb]
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), ← integral_Icc_eq_integral_Ioc]
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans_eq h_abs_eq
  have hprod_cont : Continuous (fun q : ℝ × ℝ => |GderivX (m + 1) r q.2 q.1|) := by
    have h1 : Continuous (fun q : ℝ × ℝ => (r, q.2, q.1)) :=
      continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
    have h2 : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX (m + 1) p.1 p.2.1 p.2.2) ∘
        fun q : ℝ × ℝ => (r, q.2, q.1)) univ :=
      (GderivX_continuousOn (m + 1)).comp h1.continuousOn fun _ _ => ⟨hr, trivial⟩
    exact (continuousOn_univ.mp h2).abs
  have hprod_int : Integrable (fun q : ℝ × ℝ => |GderivX (m + 1) r q.2 q.1|)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hprod_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h_lhs_int : IntegrableOn (fun y => |GderivX m r x₁ y - GderivX m r x₂ y|)
      (Icc (-1 : ℝ) 1) :=
    ((GderivX_integrable_y m hr x₁).sub (GderivX_integrable_y m hr x₂)).abs
  have h_rhs_int : IntegrableOn (fun y => ∫ u in Icc a b, |GderivX (m + 1) r u y|)
      (Icc (-1 : ℝ) 1) := hprod_int.integral_prod_left
  have hmono : ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| ≤
      ∫ y in Icc (-1 : ℝ) 1, ∫ u in Icc a b, |GderivX (m + 1) r u y| :=
    setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Icc hpt
  have hfub : ∫ y in Icc (-1 : ℝ) 1, ∫ u in Icc a b, |GderivX (m + 1) r u y| =
      ∫ u in Icc a b, ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 1) r u y| := by
    rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  have h_u_bd : ∫ u in Icc a b, ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 1) r u y| ≤
      ∫ _u in Icc a b, (if m = 0 then 1 / Real.sqrt (Real.pi * r) else 1 / r) := by
    have h_int_u : IntegrableOn (fun u => ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 1) r u y|)
        (Icc a b) := hprod_int.integral_prod_right
    refine setIntegral_mono_on h_int_u (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun u _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [↓reduceIte, zero_add]; exact G_dx_L1_le hr u
    · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.reduceAdd]; exact G_dxx_L1_le hr u
  refine hmono.trans ((hfub ▸ h_u_bd).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, hba]

theorem GderivXPot_Ici_integrable {m : ℕ} (hm : m ≤ 1) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x t : ℝ) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x y * g y (t - r)) (Ici δ) := by
  have hx : IntegrableOn (fun r : ℝ => ∫ y in Icc (-1 : ℝ) 1,
      Real.exp (-lam * r) * GderivX m r x y * g y (t - r)) (Ioi 0) :=
    (GderivX_prod_integrable hm hlam hg x t).integral_prod_left
  refine (hx.mono_set (Ici_subset_Ioi.mpr hδ)).congr_fun (fun r _ => ?_) measurableSet_Ici
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  ring

theorem GderivXPot_space_diff_le {m : ℕ} (hm : m ≤ 1) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {g : Field} {G0 : ℝ} (hg : MeasBounded g G0)
    (x₁ x₂ t : ℝ) :
    |GderivXPot m lam g x₁ t - GderivXPot m lam g x₂ t| ≤
      G0 * (2 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
        |x₁ - x₂| * (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ))) := by
  rw [GderivXPot_split_Ioo_Ici hm hlam hδ hg x₁ t,
    GderivXPot_split_Ioo_Ici hm hlam hδ hg x₂ t]
  let tailB : ℝ := G0 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi))
  have ht1 : |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)| ≤ tailB :=
    GderivXPot_tail_piece_le hm hlam hδ hg x₁ t
  have ht2 : |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)| ≤ tailB :=
    GderivXPot_tail_piece_le hm hlam hδ hg x₂ t
  have hi1_r := GderivXPot_Ici_integrable hm hlam hδ hg x₁ t
  have hi2_r := GderivXPot_Ici_integrable hm hlam hδ hg x₂ t
  let C_mid : ℝ := if m = 0 then 1 / Real.sqrt (Real.pi * δ) else 1 / δ
  have hC_mid : 0 ≤ C_mid := by dsimp [C_mid]; split_ifs <;> positivity
  have hmid : |∫ r in Ici δ, Real.exp (-lam * r) *
      (∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
      Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)| ≤
      G0 * |x₁ - x₂| * C_mid / lam := by
    have hnorm : |∫ r in Ici δ, Real.exp (-lam * r) *
        (∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
        Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)| ≤
        ∫ r in Ici δ, ‖Real.exp (-lam * r) *
          (∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
          Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ici δ))
        (fun r => Real.exp (-lam * r) *
          (∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
          Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r))
    have h_dom : IntegrableOn (fun r : ℝ => (G0 * |x₁ - x₂| * C_mid) * Real.exp (-lam * r))
        (Ici δ) :=
      ((Ioi_exp_neg_mul_integrable hlam).mono_set (Ici_subset_Ioi.mpr hδ)).const_mul _
    have h_ae : ∀ᵐ r ∂(volume.restrict (Ici δ)),
        ‖Real.exp (-lam * r) *
          (∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
          Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)‖ ≤
          (G0 * |x₁ - x₂| * C_mid) * Real.exp (-lam * r) := by
      have hp1 := (integrable_prod_iff (GderivX_prod_integrable hm hlam hg x₁ t).aestronglyMeasurable).mp
        (GderivX_prod_integrable hm hlam hg x₁ t)
      have hp2 := (integrable_prod_iff (GderivX_prod_integrable hm hlam hg x₂ t).aestronglyMeasurable).mp
        (GderivX_prod_integrable hm hlam hg x₂ t)
      have hsub1 := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ioi.mpr hδ) hp1.1
      have hsub2 := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ioi.mpr hδ) hp2.1
      filter_upwards [ae_restrict_mem measurableSet_Ici, hsub1, hsub2] with r hr_mem hr1 hr2
      have hdr : δ ≤ r := hr_mem
      have hr : 0 < r := lt_of_lt_of_le hδ hdr
      have hexp : Real.exp (-lam * r) ≠ 0 := (Real.exp_pos _).ne'
      have h_i1 : IntegrableOn (fun y => GderivX m r x₁ y * g y (t - r)) (Icc (-1 : ℝ) 1) := by
        have : (fun y => GderivX m r x₁ y * g y (t - r)) = fun y =>
            (Real.exp (-lam * r))⁻¹ * (Real.exp (-lam * r) * GderivX m r x₁ y * g y (t - r)) := by
          funext y; field_simp
        rw [this]; exact hr1.const_mul _
      have h_i2 : IntegrableOn (fun y => GderivX m r x₂ y * g y (t - r)) (Icc (-1 : ℝ) 1) := by
        have : (fun y => GderivX m r x₂ y * g y (t - r)) = fun y =>
            (Real.exp (-lam * r))⁻¹ * (Real.exp (-lam * r) * GderivX m r x₂ y * g y (t - r)) := by
          funext y; field_simp
        rw [this]; exact hr2.const_mul _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← integral_sub h_i1 h_i2]
      have h_in : |∫ y in Icc (-1 : ℝ) 1,
          (GderivX m r x₁ y * g y (t - r) - GderivX m r x₂ y * g y (t - r))| ≤
          G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| := by
        calc |∫ y in Icc (-1 : ℝ) 1,
              (GderivX m r x₁ y * g y (t - r) - GderivX m r x₂ y * g y (t - r))|
            ≤ ∫ y in Icc (-1 : ℝ) 1,
              |GderivX m r x₁ y * g y (t - r) - GderivX m r x₂ y * g y (t - r)| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (μ := volume.restrict (Icc (-1 : ℝ) 1))
                (fun y => GderivX m r x₁ y * g y (t - r) - GderivX m r x₂ y * g y (t - r))
          _ ≤ ∫ y in Icc (-1 : ℝ) 1, G0 * |GderivX m r x₁ y - GderivX m r x₂ y| := by
              refine setIntegral_mono_on (h_i1.sub h_i2).norm
                (((GderivX_integrable_y m hr x₁).sub (GderivX_integrable_y m hr x₂)).abs.const_mul G0)
                measurableSet_Icc fun y hy => ?_
              rw [← sub_mul, abs_mul, mul_comm G0 _]
              exact mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) (abs_nonneg _)
          _ = G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| :=
              integral_const_mul _ _
      have h_l1 := GderivX_space_diff_L1 hm hr x₁ x₂
      have h_cmp : (if m = 0 then 1 / Real.sqrt (Real.pi * r) else 1 / r) ≤ C_mid := by
        dsimp [C_mid]; split_ifs
        · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hδ))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdr Real.pi_pos.le))
        · exact one_div_le_one_div_of_le hδ hdr
      have h_l1' : G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y| ≤
          G0 * |x₁ - x₂| * C_mid := by
        calc G0 * ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x₁ y - GderivX m r x₂ y|
            ≤ G0 * (|x₁ - x₂| * (if m = 0 then 1 / Real.sqrt (Real.pi * r) else 1 / r)) :=
              mul_le_mul_of_nonneg_left h_l1 hg.nonneg
          _ ≤ G0 * (|x₁ - x₂| * C_mid) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h_cmp (abs_nonneg _)) hg.nonneg
          _ = G0 * |x₁ - x₂| * C_mid := by ring
      calc Real.exp (-lam * r) * |∫ y in Icc (-1 : ℝ) 1,
            (GderivX m r x₁ y * g y (t - r) - GderivX m r x₂ y * g y (t - r))|
          ≤ Real.exp (-lam * r) * (G0 * |x₁ - x₂| * C_mid) :=
            mul_le_mul_of_nonneg_left (h_in.trans h_l1') (Real.exp_pos _).le
        _ = (G0 * |x₁ - x₂| * C_mid) * Real.exp (-lam * r) := by ring
    have hmono := integral_mono_ae (hi1_r.sub hi2_r).norm h_dom h_ae
    refine hnorm.trans (hmono.trans ?_)
    rw [integral_const_mul]
    have h_exp_le := mul_le_mul_of_nonneg_left (Ici_exp_le hlam hδ)
      (mul_nonneg (mul_nonneg hg.nonneg (abs_nonneg (x₁ - x₂))) hC_mid)
    refine h_exp_le.trans_eq ?_
    ring
  have hmid' : |(∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r))| ≤
      G0 * |x₁ - x₂| * C_mid / lam := by
    rw [← integral_sub hi1_r hi2_r]
    exact hmid
  have htri_all :
      |(∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) +
        (∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
        ((∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)) +
        (∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)))| ≤
      |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)| +
        |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)| +
        |(∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
         (∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r))| := by
    let A1 := ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)
    let B1 := ∫ r in Ici δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)
    let A2 := ∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)
    let B2 := ∫ r in Ici δ, Real.exp (-lam * r) *
      ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)
    calc |(A1 + B1) - (A2 + B2)| = |(A1 - A2) + (B1 - B2)| := by congr 1; ring
      _ ≤ |A1 - A2| + |B1 - B2| := abs_add_le _ _
      _ ≤ (|A1| + |A2|) + |B1 - B2| := add_le_add (abs_sub A1 A2) le_rfl
  calc |(∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) +
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
      ((∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)) +
      (∫ r in Ici δ, Real.exp (-lam * r) *
        ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)))|
      ≤ |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)| +
        |∫ r in Ioo (0 : ℝ) δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r)| +
        |(∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₁ y * g y (t - r)) -
         (∫ r in Ici δ, Real.exp (-lam * r) *
          ∫ y in Icc (-1 : ℝ) 1, GderivX m r x₂ y * g y (t - r))| := htri_all
    _ ≤ tailB + tailB + G0 * |x₁ - x₂| * C_mid / lam :=
        add_le_add (add_le_add ht1 ht2) hmid'
    _ = G0 * (2 * (if m = 0 then δ else 2 * Real.sqrt (δ / Real.pi)) +
          |x₁ - x₂| * (if m = 0 then 1 / (lam * Real.sqrt (Real.pi * δ)) else 1 / (lam * δ))) := by
        dsimp [tailB, C_mid]; split_ifs <;> ring

theorem GderivX_time_diff_L1 {m : ℕ} (hm : m ≤ 1) {r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX m (r + h) x y - GderivX m r x y| ≤
      h * (if m = 0 then 1 / r else 5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r)) := by
  have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, |GderivX m (r + h) x y - GderivX m r x y| ≤
      ∫ u in Icc r (r + h), |GderivX (m + 2) u x y| := fun y _ => by
    have hcomp : Continuous (fun u : ℝ => (u, x, y)) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hc : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX (m + 2) p.1 p.2.1 p.2.2) ∘
        fun u : ℝ => (u, x, y)) (Icc r (r + h)) :=
      (GderivX_continuousOn (m + 2)).comp hcomp.continuousOn fun u hu => ⟨lt_of_lt_of_le hr hu.1, trivial⟩
    have hftc : GderivX m (r + h) x y - GderivX m r x y =
        ∫ u in r..(r + h), GderivX (m + 2) u x y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => GderivX_hasDerivAt_r m (by
          rw [uIcc_of_le (by linarith : r ≤ r + h)] at hu; exact lt_of_lt_of_le hr hu.1) x y)
        (hc.intervalIntegrable_of_Icc (by linarith))).symm
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := r) (b := r + h)
      (f := fun u => GderivX (m + 2) u x y) (by linarith : r ≤ r + h)
    refine hnorm.trans_eq ?_
    rw [intervalIntegral.integral_of_le (by linarith : r ≤ r + h)]
    simp only [Real.norm_eq_abs, ← integral_Icc_eq_integral_Ioc]
  have hprod_cont : ContinuousOn (fun q : ℝ × ℝ => |GderivX (m + 2) q.2 x q.1|)
      (Icc (-1 : ℝ) 1 ×ˢ Icc r (r + h)) := by
    have h1 : Continuous (fun q : ℝ × ℝ => (q.2, x, q.1)) :=
      continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
    have h2 : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX (m + 2) p.1 p.2.1 p.2.2) ∘
        fun q : ℝ × ℝ => (q.2, x, q.1)) (Icc (-1 : ℝ) 1 ×ˢ Icc r (r + h)) :=
      (GderivX_continuousOn (m + 2)).comp h1.continuousOn fun q hq => ⟨lt_of_lt_of_le hr hq.2.1, trivial⟩
    exact h2.abs
  have hprod_int : Integrable (fun q : ℝ × ℝ => |GderivX (m + 2) q.2 x q.1|)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc r (r + h)))) := by
    rw [Measure.prod_restrict]
    exact hprod_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h_lhs_int : IntegrableOn (fun y => |GderivX m (r + h) x y - GderivX m r x y|)
      (Icc (-1 : ℝ) 1) :=
    ((GderivX_integrable_y m (by linarith) x).sub (GderivX_integrable_y m hr x)).abs
  have h_rhs_int : IntegrableOn (fun y => ∫ u in Icc r (r + h), |GderivX (m + 2) u x y|)
      (Icc (-1 : ℝ) 1) := hprod_int.integral_prod_left
  have hmono := setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Icc hpt
  have hfub : ∫ y in Icc (-1 : ℝ) 1, ∫ u in Icc r (r + h), |GderivX (m + 2) u x y| =
      ∫ u in Icc r (r + h), ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y| := by
    rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  have h_int_u : IntegrableOn (fun u => ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y|)
      (Icc r (r + h)) := hprod_int.integral_prod_right
  have h_u_bd : ∫ u in Icc r (r + h), ∫ y in Icc (-1 : ℝ) 1, |GderivX (m + 2) u x y| ≤
      ∫ _u in Icc r (r + h),
        (if m = 0 then 1 / r else 5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r)) := by
    refine setIntegral_mono_on h_int_u (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun u hu => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hr hu.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp only [↓reduceIte, zero_add]
      exact (G_dxx_L1_le hu_pos x).trans (one_div_le_one_div_of_le hr hu.1)
    · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.reduceAdd]
      refine (G_drdx_L1_le hu_pos x).trans ?_
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hs : Real.sqrt r ≤ Real.sqrt u := Real.sqrt_le_sqrt hu.1
      have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      nlinarith [mul_le_mul hu.1 hs (Real.sqrt_nonneg _) hu_pos.le]
  refine hmono.trans ((hfub ▸ h_u_bd).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  ring_nf

end Rev129PeriodicTransmission
