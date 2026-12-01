import SingularPerturbation.Rev129D2LagCont

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma rpow_neg_mul_exp_neg_div_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    {r : ℝ} (hr : 0 < r) :
    r ^ (-a) * Real.exp (-c / r) ≤
      1 + ((Nat.factorial (Nat.ceil a) : ℝ) / c ^ (Nat.ceil a)) := by
  let N : ℕ := Nat.ceil a
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have ha_le_N : a ≤ (N : ℝ) := Nat.le_ceil a
  rcases le_or_gt 1 r with hge1 | hlt1
  · have h1 : r ^ (-a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr ha)
    have h2 : Real.exp (-c / r) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hr.le
    have hprod : r ^ (-a) * Real.exp (-c / r) ≤ 1 :=
      (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have hrem : 0 ≤ (Nat.factorial N : ℝ) / c ^ N := by positivity
    linarith
  · have h1 : r ^ (-a) ≤ r ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hr hlt1.le (neg_le_neg ha_le_N)
    have hrN : r ^ (-(N : ℝ)) = (1 / r) ^ N := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast, one_div, inv_pow]
    have hexp_tay := Real.pow_div_factorial_le_exp (c / r) (div_nonneg hc.le hr.le) N
    have hc_pos : 0 < c ^ N := pow_pos hc N
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hdiv_pow : (c / r) ^ N = c ^ N * (1 / r) ^ N := by
      rw [div_pow, one_div, inv_pow]; ring
    rw [hdiv_pow] at hexp_tay
    have h2 : (1 / r) ^ N * Real.exp (-c / r) ≤ (Nat.factorial N : ℝ) / c ^ N := by
      have hexp_pos : 0 < Real.exp (c / r) := Real.exp_pos _
      have heq_neg : Real.exp (-c / r) = (Real.exp (c / r))⁻¹ := by
        rw [show -c / r = -(c / r) by ring, Real.exp_neg]
      rw [heq_neg]
      calc (1 / r) ^ N * (Real.exp (c / r))⁻¹
          = ((c ^ N * (1 / r) ^ N / (Nat.factorial N : ℝ)) / Real.exp (c / r)) *
              ((Nat.factorial N : ℝ) / c ^ N) := by
            field_simp [hc_pos.ne', hfac_pos.ne', hexp_pos.ne']
        _ ≤ 1 * ((Nat.factorial N : ℝ) / c ^ N) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (div_le_one hexp_pos).mpr hexp_tay
        _ = (Nat.factorial N : ℝ) / c ^ N := one_mul _
    calc r ^ (-a) * Real.exp (-c / r)
        ≤ r ^ (-(N : ℝ)) * Real.exp (-c / r) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / r) ^ N * Real.exp (-c / r) := by rw [hrN]
      _ ≤ (Nat.factorial N : ℝ) / c ^ N := h2
      _ ≤ 1 + (Nat.factorial N : ℝ) / c ^ N := by linarith

lemma H_holder_integral_le {η r : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (L R x : ℝ) :
    ∫ y in Icc L R, H r (x - y) * (|x - y| + Real.sqrt r) ^ η ≤
      4 * (1 + 2 / Real.sqrt Real.pi) * r ^ (η / 2) := by
  have h1 : Integrable (fun z : ℝ => H r z) := H_integrable hr
  have h2 : Integrable (fun z : ℝ => |z| * H r z) := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1
    funext z
    simp only [H_def, pow_one]
    ring_nf
  have hdom : Integrable (fun z : ℝ => 4 * (r ^ (η / 2) * H r z + r ^ ((η - 1) / 2) * (|z| * H r z))) :=
    ((h1.const_mul _).add (h2.const_mul _)).const_mul 4
  have hmeas_y : AEStronglyMeasurable
      (fun y : ℝ => H r (x - y) * (|x - y| + Real.sqrt r) ^ η) (volume.restrict (Icc L R)) := by
    have hcont : Continuous (fun y : ℝ => H r (x - y) * (|x - y| + Real.sqrt r) ^ η) := by
      refine ((H_continuous r).comp (continuous_const.sub continuous_id)).mul ?_
      refine Continuous.rpow_const ((continuous_const.sub continuous_id).abs.add continuous_const) ?_
      intro y; right; exact hη.1.le
    exact hcont.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hdom_y : IntegrableOn
      (fun y : ℝ => 4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))))
      (Icc L R) :=
    (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hdom).integrableOn
  have hmono : ∫ y in Icc L R, H r (x - y) * (|x - y| + Real.sqrt r) ^ η ≤
      ∫ y in Icc L R,
        4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))) := by
    refine setIntegral_mono_on ?_ hdom_y measurableSet_Icc fun y _ => ?_
    · refine hdom_y.mono' hmeas_y ?_
      filter_upwards with y
      have hHnn : 0 ≤ H r (x - y) := H_nonneg hr (x - y)
      have hsp := parabolic_rpow_split hη hr (x - y)
      have h0 : 0 ≤ H r (x - y) * (|x - y| + Real.sqrt r) ^ η :=
        mul_nonneg hHnn (Real.rpow_nonneg (by positivity) _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      calc H r (x - y) * (|x - y| + Real.sqrt r) ^ η
          ≤ H r (x - y) * (4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |x - y|)) :=
            mul_le_mul_of_nonneg_left hsp hHnn
        _ = 4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))) := by ring
    · have hHnn : 0 ≤ H r (x - y) := H_nonneg hr (x - y)
      calc H r (x - y) * (|x - y| + Real.sqrt r) ^ η
          ≤ H r (x - y) * (4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |x - y|)) :=
            mul_le_mul_of_nonneg_left (parabolic_rpow_split hη hr (x - y)) hHnn
        _ = 4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))) := by ring
  have hfull : ∫ y in Icc L R,
        4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))) ≤
      ∫ z : ℝ, 4 * (r ^ (η / 2) * H r z + r ^ ((η - 1) / 2) * (|z| * H r z)) := by
    have hnn_f : ∀ y : ℝ,
        0 ≤ 4 * (r ^ (η / 2) * H r (x - y) + r ^ ((η - 1) / 2) * (|x - y| * H r (x - y))) := fun y =>
      mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (Real.rpow_nonneg hr.le _) (H_nonneg hr _))
        (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg (abs_nonneg _) (H_nonneg hr _))))
    have hle_univ := setIntegral_mono_set (s := Icc L R) (t := univ)
      ((((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hdom).integrableOn)
      (Eventually.of_forall hnn_f) (Eventually.of_forall fun _ _ => mem_univ _)
    simpa only [Function.comp_def, setIntegral_univ,
      integral_sub_left_eq_self (fun z : ℝ => 4 * (r ^ (η / 2) * H r z + r ^ ((η - 1) / 2) * (|z| * H r z))) volume x]
      using hle_univ
  have heval : ∫ z : ℝ, 4 * (r ^ (η / 2) * H r z + r ^ ((η - 1) / 2) * (|z| * H r z)) =
      4 * (1 + 2 / Real.sqrt Real.pi) * r ^ (η / 2) := by
    rw [integral_const_mul, integral_add (h1.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul, H_integral_eq_one hr, H_integral_abs hr]
    have hsq : Real.sqrt (r / Real.pi) = Real.sqrt r / Real.sqrt Real.pi :=
      Real.sqrt_div hr.le Real.pi
    have hpow : r ^ ((η - 1) / 2) * Real.sqrt r = r ^ (η / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
      congr 1; ring
    calc 4 * (r ^ (η / 2) * 1 + r ^ ((η - 1) / 2) * (2 * Real.sqrt (r / Real.pi)))
        = 4 * (r ^ (η / 2) + 2 / Real.sqrt Real.pi * (r ^ ((η - 1) / 2) * Real.sqrt r)) := by
          rw [hsq]; ring
      _ = 4 * (1 + 2 / Real.sqrt Real.pi) * r ^ (η / 2) := by rw [hpow]; ring
  exact hmono.trans (hfull.trans_eq heval)

lemma H2_holder_integral_le {η r : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (L R x : ℝ) :
    ∫ y in Icc L R, |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η ≤
      4 * (1 + 3 / Real.sqrt Real.pi) * r ^ (η / 2 - 1) := by
  have h0 : Integrable (fun z : ℝ => H r z) := H_integrable hr
  have h1 : Integrable (fun z : ℝ => |z| * H r z) := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1; funext z; simp only [H_def, pow_one]; ring_nf
  have h2 : Integrable (fun z : ℝ => z ^ 2 * H r z) := by
    have h := (integrable_pow_mul_exp_neg_sq 2 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1; funext z; simp only [H_def]; ring_nf
  have h3 : Integrable (fun z : ℝ => |z| ^ 3 * H r z) := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 3 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1; funext z; simp only [H_def]; ring_nf
  let Maj : ℝ → ℝ := fun z => (z ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * H r z
  have hMaj_int : Integrable Maj :=
    ((h2.div_const (4 * r ^ 2)).add (h0.div_const (2 * r))).congr (Eventually.of_forall fun z => by
      dsimp [Maj]; ring)
  have hMaj_abs_int : Integrable (fun z => |z| * Maj z) :=
    ((h3.div_const (4 * r ^ 2)).add (h1.div_const (2 * r))).congr (Eventually.of_forall fun z => by
      dsimp [Maj]
      have hz3 : |z| ^ 3 = |z| * z ^ 2 := by rw [pow_succ, sq_abs]; ring
      rw [hz3]; ring)
  have hH2_maj : ∀ z, |Hderiv 2 r z| ≤ Maj z := fun z => by
    rw [Hderiv_two hr z]
    dsimp [H2, Maj]
    rw [abs_mul, abs_of_nonneg (H_nonneg hr z)]
    refine mul_le_mul_of_nonneg_right ?_ (H_nonneg hr z)
    calc |z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)|
        ≤ |z ^ 2 / (4 * r ^ 2)| + |1 / (2 * r)| := abs_sub _ _
      _ = z ^ 2 / (4 * r ^ 2) + 1 / (2 * r) := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have hdom : Integrable (fun z : ℝ => 4 * (r ^ (η / 2) * Maj z + r ^ ((η - 1) / 2) * (|z| * Maj z))) :=
    ((hMaj_int.const_mul _).add (hMaj_abs_int.const_mul _)).const_mul 4
  have hmeas_y : AEStronglyMeasurable
      (fun y : ℝ => |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η)
      (volume.restrict (Icc L R)) := by
    have hH2_c : Continuous (fun y : ℝ => Hderiv 2 r (x - y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ((Hderiv_hasDerivAt_x 2 hr (x - y)).continuousAt).comp
          (continuous_const.sub continuous_id).continuousAt
    have hcont : Continuous (fun y : ℝ => |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η) :=
      hH2_c.abs.mul (Continuous.rpow_const
        ((continuous_const.sub continuous_id).abs.add continuous_const) fun _ => Or.inr hη.1.le)
    exact hcont.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hdom_y : IntegrableOn
      (fun y : ℝ => 4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))))
      (Icc L R) :=
    (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hdom).integrableOn
  have hMaj_nn : ∀ z, 0 ≤ Maj z := fun z =>
    mul_nonneg (add_nonneg (by positivity) (by positivity)) (H_nonneg hr z)
  have hmono : ∫ y in Icc L R, |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η ≤
      ∫ y in Icc L R,
        4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))) := by
    refine setIntegral_mono_on ?_ hdom_y measurableSet_Icc fun y _ => ?_
    · refine hdom_y.mono' hmeas_y ?_
      filter_upwards with y
      have h0_nn : 0 ≤ |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0_nn]
      calc |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η
          ≤ Maj (x - y) * (4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |x - y|)) :=
            mul_le_mul (hH2_maj _) (parabolic_rpow_split hη hr (x - y))
              (Real.rpow_nonneg (by positivity) _) (hMaj_nn _)
        _ = 4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))) := by ring
    · calc |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η
          ≤ Maj (x - y) * (4 * (r ^ (η / 2) + r ^ ((η - 1) / 2) * |x - y|)) :=
            mul_le_mul (hH2_maj _) (parabolic_rpow_split hη hr (x - y))
              (Real.rpow_nonneg (by positivity) _) (hMaj_nn _)
        _ = 4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))) := by ring
  have hfull : ∫ y in Icc L R,
        4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))) ≤
      ∫ z : ℝ, 4 * (r ^ (η / 2) * Maj z + r ^ ((η - 1) / 2) * (|z| * Maj z)) := by
    have hnn_f : ∀ y : ℝ,
        0 ≤ 4 * (r ^ (η / 2) * Maj (x - y) + r ^ ((η - 1) / 2) * (|x - y| * Maj (x - y))) := fun y =>
      mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (Real.rpow_nonneg hr.le _) (hMaj_nn _))
        (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg (abs_nonneg _) (hMaj_nn _))))
    have hle_univ := setIntegral_mono_set (s := Icc L R) (t := univ)
      ((((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hdom).integrableOn)
      (Eventually.of_forall hnn_f) (Eventually.of_forall fun _ _ => mem_univ _)
    simpa only [Function.comp_def, setIntegral_univ,
      integral_sub_left_eq_self (fun z : ℝ => 4 * (r ^ (η / 2) * Maj z + r ^ ((η - 1) / 2) * (|z| * Maj z))) volume x]
      using hle_univ
  have hMaj_eval : ∫ z : ℝ, Maj z = 1 / r := by
    have hsub : Maj = fun z => z ^ 2 * H r z / (4 * r ^ 2) + H r z / (2 * r) := by
      funext z; dsimp [Maj]; ring
    rw [hsub, integral_add (h2.div_const _) (h0.div_const _), integral_div, integral_div,
      H_integral_sq hr, H_integral_eq_one hr]
    field_simp
    ring
  have hMaj_abs_eval : ∫ z : ℝ, |z| * Maj z = 3 / (Real.sqrt Real.pi * Real.sqrt r) := by
    have hsub : (fun z => |z| * Maj z) = fun z =>
        (|z| ^ 3 * H r z) / (4 * r ^ 2) + (|z| * H r z) / (2 * r) := by
      funext z; dsimp [Maj]
      have hz3 : |z| ^ 3 = |z| * z ^ 2 := by rw [pow_succ, sq_abs]; ring
      rw [hz3]; ring
    rw [hsub, integral_add (h3.div_const _) (h1.div_const _), integral_div, integral_div,
      H_integral_abs_cube hr, H_integral_abs hr]
    rw [Real.sqrt_div hr.le Real.pi]
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  have heval : ∫ z : ℝ, 4 * (r ^ (η / 2) * Maj z + r ^ ((η - 1) / 2) * (|z| * Maj z)) =
      4 * (1 + 3 / Real.sqrt Real.pi) * r ^ (η / 2 - 1) := by
    rw [integral_const_mul, integral_add (hMaj_int.const_mul _) (hMaj_abs_int.const_mul _),
      integral_const_mul, integral_const_mul, hMaj_eval, hMaj_abs_eval]
    have h1_pow : r ^ (η / 2) * (1 / r) = r ^ (η / 2 - 1) := by
      rw [Real.rpow_sub hr, Real.rpow_one, mul_one_div]
    have h2_pow : r ^ ((η - 1) / 2) / Real.sqrt r = r ^ (η / 2 - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hr]
      congr 1; ring
    calc 4 * (r ^ (η / 2) * (1 / r) + r ^ ((η - 1) / 2) * (3 / (Real.sqrt Real.pi * Real.sqrt r)))
        = 4 * (r ^ (η / 2) * (1 / r) + 3 / Real.sqrt Real.pi * (r ^ ((η - 1) / 2) / Real.sqrt r)) := by
          ring
      _ = 4 * (1 + 3 / Real.sqrt Real.pi) * r ^ (η / 2 - 1) := by rw [h1_pow, h2_pow]; ring
  exact hmono.trans (hfull.trans_eq heval)

lemma Hderiv_one_tail_Icc_bound {L R a₁ a₂ r x : ℝ} (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R)
    (hx : x ∈ Icc a₁ a₂) (hr : 0 < r) :
    |∫ y in Icc L R, Hderiv 2 r (x - y)| ≤
      2 * Dconst 1 * r ^ (-1 : ℝ) * Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) := by
  have hLR : L ≤ R := by linarith
  have hd_pos : 0 < min (a₁ - L) (R - a₂) := lt_min (by linarith) (by linarith)
  have hcont : Continuous (fun y : ℝ => Hderiv 2 r (x - y)) :=
    continuousOn_univ.mp (((Hderiv_continuousOn 2).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
      fun _ _ => ⟨hr, trivial⟩).congr fun _ _ => rfl)
  have hftc : ∫ y in L..R, Hderiv 2 r (x - y) = Hderiv 1 r (x - L) - Hderiv 1 r (x - R) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -Hderiv 1 r (x - y))
      (fun y _ => ?_) (hcont.intervalIntegrable _ _) |>.trans (by ring)
    have h1 : HasDerivAt (fun z => -Hderiv 1 r (x - z)) (Hderiv 2 r (x - y)) y := by
      convert (((Hderiv_hasDerivAt_x 1 hr (x - y)).comp y ((hasDerivAt_const y x).sub (hasDerivAt_id y))).neg) using 1
      · funext _; rfl
      · change Hderiv 2 r (x - y) = -(Hderiv 2 r (x - y) * (0 - 1)); ring
    exact h1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR, hftc]
  have hpt1 := Hderiv_pointwise_bound 1 hr (x - L)
  have hpt2 := Hderiv_pointwise_bound 1 hr (x - R)
  have hexp1 : Real.exp (-((x - L) ^ 2) / (8 * r)) ≤
      Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) := by
    rw [Real.exp_le_exp]
    have hsq : (min (a₁ - L) (R - a₂)) ^ 2 ≤ (x - L) ^ 2 := by
      have : min (a₁ - L) (R - a₂) ≤ x - L := (min_le_left _ _).trans (by linarith [hx.1])
      exact pow_le_pow_left₀ hd_pos.le this 2
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hexp2 : Real.exp (-((x - R) ^ 2) / (8 * r)) ≤
      Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) := by
    rw [Real.exp_le_exp]
    have hsq : (min (a₁ - L) (R - a₂)) ^ 2 ≤ (x - R) ^ 2 := by
      have : min (a₁ - L) (R - a₂) ≤ R - x := (min_le_right _ _).trans (by linarith [hx.2])
      calc (min (a₁ - L) (R - a₂)) ^ 2 ≤ (R - x) ^ 2 := pow_le_pow_left₀ hd_pos.le this 2
        _ = (x - R) ^ 2 := by ring
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hpow : -(((1 : ℕ) : ℝ) + 1) / 2 = (-1 : ℝ) := by norm_num
  rw [hpow] at hpt1 hpt2
  have hD1 := Dconst_nonneg 1
  have hrp : 0 ≤ r ^ (-1 : ℝ) := Real.rpow_nonneg hr.le _
  have b1 : |Hderiv 1 r (x - L)| ≤
      Dconst 1 * r ^ (-1 : ℝ) * Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) :=
    hpt1.trans (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hD1 hrp))
  have b2 : |Hderiv 1 r (x - R)| ≤
      Dconst 1 * r ^ (-1 : ℝ) * Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) :=
    hpt2.trans (mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hD1 hrp))
  exact (abs_sub _ _).trans (by linarith)

lemma GderivX_sub_Hderiv_box_decay (m : ℕ) {L a₁ a₂ R r₀ : ℝ}
    (hL1 : -1 < L) (hLa : L ≤ a₁) (ha : a₁ ≤ a₂) (haR : a₂ ≤ R) (hR1 : R < 1)
    (hr₀ : 0 < r₀) :
    ∃ A_b ≥ 0, ∃ d_b > 0, ∀ {r x y : ℝ}, 0 < r → r ≤ r₀ → x ∈ Icc a₁ a₂ → y ∈ Icc L R →
      |GderivX m r x y - Hderiv m r (x - y)| ≤
        A_b * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d_b ^ 2) / (16 * r)) := by
  let d_b : ℝ := min (2 + a₁ + L) (2 - a₂ - R)
  have hd_pos : 0 < d_b := lt_min (by linarith) (by linarith)
  have hd_le2 : d_b ≤ 2 := by
    have hm := min_le_left (2 + a₁ + L) (2 - a₂ - R)
    have hm2 := min_le_right (2 + a₁ + L) (2 - a₂ - R)
    linarith
  let A_b : ℝ := 2 * Dconst m * (1 + 2 * Real.sqrt (Real.pi * r₀))
  have hAb_nn : 0 ≤ A_b := mul_nonneg (mul_nonneg (by norm_num) (Dconst_nonneg m)) (by positivity)
  refine ⟨A_b, hAb_nn, d_b, hd_pos, fun {r x y} hr hrr₀ hx hy => ?_⟩
  let S₀ : Set ℤ := (({0} : Finset ℤ) : Set ℤ)ᶜ
  have htail1 : ∑' k : S₀, |Hderiv m r ((x - y) + 4 * (k : ℝ))| ≤
      Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
        Real.exp (-(d_b ^ 2) / (16 * r)) := by
    refine lattice_Hderiv_tail_le m hr hrr₀ hd_pos (x - y) S₀ fun k hk => ?_
    have hk_ne : k ≠ 0 := by simpa [S₀] using hk
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℕ) ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
      have hcast : ((1 : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_le.mpr this
      simpa [← Int.cast_abs] using hcast
    have hxy : |x - y| < 2 := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have htri : 4 * |(k : ℝ)| - |x - y| ≤ |(x - y) + 4 * (k : ℝ)| := by
      have := abs_sub_abs_le_abs_add (4 * (k : ℝ)) (x - y)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), add_comm] at this
      exact this
    linarith
  have htail2 : ∑' k : (univ : Set ℤ), |Hderiv m r ((x + y + 2) + 4 * (k : ℝ))| ≤
      Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
        Real.exp (-(d_b ^ 2) / (16 * r)) := by
    refine lattice_Hderiv_tail_le m hr hrr₀ hd_pos (x + y + 2) univ fun k _ => ?_
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hle2
      · have hle : 2 - a₂ - R ≤ |(x + y + 2) + 4 * ((-1 : ℤ) : ℝ)| := by
          push_cast
          have heq : x + y + 2 + 4 * (-1 : ℝ) = -(2 - x - y) := by ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith [hx.2, hy.2])]
          linarith [hx.2, hy.2]
        exact (min_le_right _ _).trans hle
      · have hk_le : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
        have : (x + y + 2) + 4 * (k : ℝ) ≤ -2 := by linarith [hx.2, hy.2]
        have habs : 2 ≤ |(x + y + 2) + 4 * (k : ℝ)| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact hd_le2.trans habs
    · have hle : 2 + a₁ + L ≤ |(x + y + 2) + 4 * ((0 : ℤ) : ℝ)| := by
        push_cast
        rw [mul_zero, add_zero, abs_of_nonneg (by linarith [hx.1, hy.1])]
        linarith [hx.1, hy.1]
      exact (min_le_left _ _).trans hle
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have : 2 ≤ (x + y + 2) + 4 * (k : ℝ) := by linarith [hx.1, hy.1]
      have habs : 2 ≤ |(x + y + 2) + 4 * (k : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact hd_le2.trans habs
  have hsum1 := summable_Theta4Deriv m hr (x - y)
  have hsum2 := summable_Theta4Deriv m hr (x + y + 2)
  have hsplit1 := hsum1.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton, Int.cast_zero, mul_zero, add_zero] at hsplit1
  have hdiff1 : Theta4Deriv m r (x - y) - Hderiv m r (x - y) =
      ∑' k : S₀, Hderiv m r ((x - y) + 4 * (k : ℝ)) := by
    have ht : Theta4Deriv m r (x - y) = ∑' k : ℤ, Hderiv m r ((x - y) + 4 * (k : ℝ)) := rfl
    linarith
  have hbd1 : |Theta4Deriv m r (x - y) - Hderiv m r (x - y)| ≤
      ∑' k : S₀, |Hderiv m r ((x - y) + 4 * (k : ℝ))| := by
    rw [hdiff1, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hsum1.norm.subtype S₀)).trans_eq (by
      simp only [Real.norm_eq_abs]; rfl)
  have hbd2 : |Theta4Deriv m r (x + y + 2)| ≤
      ∑' k : (univ : Set ℤ), |Hderiv m r ((x + y + 2) + 4 * (k : ℝ))| := by
    have ht : Theta4Deriv m r (x + y + 2) =
        ∑' k : (univ : Set ℤ), Hderiv m r ((x + y + 2) + 4 * (k : ℝ)) :=
      (tsum_univ fun k : ℤ => Hderiv m r ((x + y + 2) + 4 * (k : ℝ))).symm
    rw [ht, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hsum2.norm.subtype univ)).trans_eq (by
      simp only [Real.norm_eq_abs]; rfl)
  have hg : GderivX m r x y - Hderiv m r (x - y) =
      (Theta4Deriv m r (x - y) - Hderiv m r (x - y)) - Theta4Deriv m r (x + y + 2) := by
    simp only [GderivX]; ring
  rw [hg]
  calc |(Theta4Deriv m r (x - y) - Hderiv m r (x - y)) - Theta4Deriv m r (x + y + 2)|
      ≤ |Theta4Deriv m r (x - y) - Hderiv m r (x - y)| + |Theta4Deriv m r (x + y + 2)| := abs_sub _ _
    _ ≤ Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
          Real.exp (-(d_b ^ 2) / (16 * r)) +
        Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
          Real.exp (-(d_b ^ 2) / (16 * r)) := add_le_add (hbd1.trans htail1) (hbd2.trans htail2)
    _ = A_b * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d_b ^ 2) / (16 * r)) := by
        dsimp [A_b]; ring

lemma GderivX_sub_Hderiv_box_bound (m : ℕ) {L a₁ a₂ R r₀ : ℝ}
    (hL1 : -1 < L) (hLa : L ≤ a₁) (ha : a₁ ≤ a₂) (haR : a₂ ≤ R) (hR1 : R < 1)
    (hr₀ : 0 < r₀) :
    ∃ C_box ≥ 0, ∀ {r x y : ℝ}, 0 < r → r ≤ r₀ → x ∈ Icc a₁ a₂ → y ∈ Icc L R →
      |GderivX m r x y - Hderiv m r (x - y)| ≤ C_box := by
  obtain ⟨A_b, hAb, d_b, hd_pos, hdec⟩ := GderivX_sub_Hderiv_box_decay m hL1 hLa ha haR hR1 hr₀
  let a : ℝ := (m + 1 : ℝ) / 2
  let c : ℝ := d_b ^ 2 / 16
  have ha_nn : 0 ≤ a := by positivity
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  let K : ℝ := 1 + (Nat.factorial (Nat.ceil a) : ℝ) / c ^ (Nat.ceil a)
  refine ⟨A_b * K, mul_nonneg hAb (by positivity), fun {r x y} hr hrr₀ hx hy => ?_⟩
  have h1 := hdec hr hrr₀ hx hy
  have h2 := rpow_neg_mul_exp_neg_div_le a c ha_nn hc_pos hr
  have hpow : -(m + 1 : ℝ) / 2 = -a := by dsimp [a]; ring
  have hexp : -(d_b ^ 2) / (16 * r) = -c / r := by dsimp [c]; ring
  rw [hpow, hexp, mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hAb)

lemma GderivX_sub_Hderiv_box_linear_bound (m : ℕ) {L a₁ a₂ R r₀ : ℝ}
    (hL1 : -1 < L) (hLa : L ≤ a₁) (ha : a₁ ≤ a₂) (haR : a₂ ≤ R) (hR1 : R < 1)
    (hr₀ : 0 < r₀) :
    ∃ C_lin ≥ 0, ∀ {r x y : ℝ}, 0 < r → r ≤ r₀ → x ∈ Icc a₁ a₂ → y ∈ Icc L R →
      |GderivX m r x y - Hderiv m r (x - y)| ≤ C_lin * r := by
  obtain ⟨A_b, hAb, d_b, hd_pos, hdec⟩ := GderivX_sub_Hderiv_box_decay m hL1 hLa ha haR hR1 hr₀
  let a : ℝ := (m + 1 : ℝ) / 2 + 1
  let c : ℝ := d_b ^ 2 / 16
  have ha_nn : 0 ≤ a := by positivity
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  let K : ℝ := 1 + (Nat.factorial (Nat.ceil a) : ℝ) / c ^ (Nat.ceil a)
  refine ⟨A_b * K, mul_nonneg hAb (by positivity), fun {r x y} hr hrr₀ hx hy => ?_⟩
  have h1 := hdec hr hrr₀ hx hy
  have h2 := rpow_neg_mul_exp_neg_div_le a c ha_nn hc_pos hr
  have hrpow : r ^ (-(m + 1 : ℝ) / 2) = r * r ^ (-a) := by
    have h1 : r ^ (-(m + 1 : ℝ) / 2) = r ^ (1 : ℝ) * r ^ (-a) := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [a]; ring
    simpa [Real.rpow_one] using h1
  have hexp : -(d_b ^ 2) / (16 * r) = -c / r := by dsimp [c]; ring
  rw [hrpow, hexp] at h1
  calc |GderivX m r x y - Hderiv m r (x - y)|
      ≤ A_b * (r * r ^ (-a)) * Real.exp (-c / r) := h1
    _ = A_b * (r ^ (-a) * Real.exp (-c / r)) * r := by ring
    _ ≤ A_b * K * r := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hAb) hr.le

lemma H_tail_Icc_compl_bound {L a₁ a₂ R : ℝ} (hLa : L < a₁) (_ha : a₁ ≤ a₂) (haR : a₂ < R)
    {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc a₁ a₂) :
    |1 - ∫ y in Icc L R, H r (x - y)| ≤
      Real.sqrt 2 * Real.exp (-((min (a₁ - L) (R - a₂)) ^ 2) / (8 * r)) := by
  let d_H : ℝ := min (a₁ - L) (R - a₂)
  have hd_pos : 0 < d_H := lt_min (by linarith) (by linarith)
  have hH_sub_int : Integrable (fun y : ℝ => H r (x - y)) :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr (H_integrable hr)
  have htot : ∫ y : ℝ, H r (x - y) = 1 := by
    rw [integral_sub_left_eq_self (H r) volume x, H_integral_eq_one hr]
  have hsplit := integral_add_compl (measurableSet_Icc : MeasurableSet (Icc L R)) hH_sub_int
  have hdiff : 1 - ∫ y in Icc L R, H r (x - y) = ∫ y in (Icc L R)ᶜ, H r (x - y) := by linarith
  have hnonneg : 0 ≤ ∫ y in (Icc L R)ᶜ, H r (x - y) :=
    setIntegral_nonneg measurableSet_Icc.compl fun y _ => H_nonneg hr (x - y)
  rw [hdiff, abs_of_nonneg hnonneg]
  let g_dom : ℝ → ℝ := fun y => (Real.sqrt (4 * Real.pi * r))⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * r))
  have hg_dom_full : Integrable g_dom := by
    have hg := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (8 * r))
    have hcomp := (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hg).const_mul
      (Real.sqrt (4 * Real.pi * r))⁻¹
    convert hcomp using 1
    funext y; dsimp [g_dom, Function.comp_def]; congr 2; ring
  have hg_dom_compl : IntegrableOn (fun y => Real.exp (-(d_H ^ 2) / (8 * r)) * g_dom y) (Icc L R)ᶜ :=
    (hg_dom_full.const_mul _).integrableOn
  have hpt : ∀ y ∈ (Icc L R)ᶜ, H r (x - y) ≤ Real.exp (-(d_H ^ 2) / (8 * r)) * g_dom y := by
    intro y hy
    have hy_not : ¬(L ≤ y ∧ y ≤ R) := by simpa [mem_compl_iff, mem_Icc] using hy
    have hd_sq : d_H ^ 2 ≤ (x - y) ^ 2 := by
      rcases not_and_or.mp hy_not with hyL | hyR
      · have hyL' : y < L := lt_of_not_ge hyL
        have h1 : d_H ≤ x - y := by linarith [min_le_left (a₁ - L) (R - a₂), hx.1]
        exact pow_le_pow_left₀ hd_pos.le h1 2
      · have hyR' : R < y := lt_of_not_ge hyR
        have h1 : d_H ≤ y - x := by linarith [min_le_right (a₁ - L) (R - a₂), hx.2]
        calc d_H ^ 2 ≤ (y - x) ^ 2 := pow_le_pow_left₀ hd_pos.le h1 2
          _ = (x - y) ^ 2 := by ring
    have hexp_le : Real.exp (-(x - y) ^ 2 / (8 * r)) ≤ Real.exp (-(d_H ^ 2) / (8 * r)) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (neg_le_neg hd_sq) (by positivity)
    have hH_eq : H r (x - y) = Real.exp (-(x - y) ^ 2 / (8 * r)) * g_dom y := by
      rw [H_def, div_eq_mul_inv, mul_comm]
      dsimp [g_dom]
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hH_eq]
    refine mul_le_mul_of_nonneg_right hexp_le ?_
    dsimp [g_dom]; positivity
  have hmono : ∫ y in (Icc L R)ᶜ, H r (x - y) ≤
      ∫ y in (Icc L R)ᶜ, Real.exp (-(d_H ^ 2) / (8 * r)) * g_dom y :=
    setIntegral_mono_on hH_sub_int.integrableOn hg_dom_compl measurableSet_Icc.compl hpt
  have hg_compl_le : ∫ y in (Icc L R)ᶜ, g_dom y ≤ ∫ y : ℝ, g_dom y :=
    setIntegral_le_integral hg_dom_full (ae_of_all _ fun y => by dsimp [g_dom]; positivity)
  have hg_eval : ∫ y : ℝ, g_dom y = Real.sqrt 2 := by
    have h1 : ∫ y : ℝ, g_dom y = (Real.sqrt (4 * Real.pi * r))⁻¹ * ∫ z : ℝ, Real.exp (-z ^ 2 / (8 * r)) := by
      dsimp [g_dom]
      rw [integral_const_mul, integral_sub_left_eq_self (fun z => Real.exp (-z ^ 2 / (8 * r))) volume x]
    have h2 : ∫ z : ℝ, Real.exp (-z ^ 2 / (8 * r)) = Real.sqrt (8 * Real.pi * r) := by
      have hg := integral_gaussian (1 / (8 * r))
      have hconv : (fun z : ℝ => Real.exp (-z ^ 2 / (8 * r))) = fun z : ℝ => Real.exp (-(1 / (8 * r)) * z ^ 2) := by
        funext z; ring_nf
      rw [hconv, hg, div_div_eq_mul_div]; congr 1; ring
    rw [h1, h2]
    have h8 : Real.sqrt (8 * Real.pi * r) = Real.sqrt 2 * Real.sqrt (4 * Real.pi * r) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [h8, mul_comm (Real.sqrt 2) _, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  calc ∫ y in (Icc L R)ᶜ, H r (x - y)
      ≤ ∫ y in (Icc L R)ᶜ, Real.exp (-(d_H ^ 2) / (8 * r)) * g_dom y := hmono
    _ = Real.exp (-(d_H ^ 2) / (8 * r)) * ∫ y in (Icc L R)ᶜ, g_dom y := integral_const_mul _ _
    _ ≤ Real.exp (-(d_H ^ 2) / (8 * r)) * ∫ y : ℝ, g_dom y :=
        mul_le_mul_of_nonneg_left hg_compl_le (Real.exp_pos _).le
    _ = Real.sqrt 2 * Real.exp (-(d_H ^ 2) / (8 * r)) := by rw [hg_eval, mul_comm]

end Rev129PeriodicTransmission
