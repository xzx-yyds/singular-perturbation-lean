import SingularPerturbation.Rev129D2TimeModuli

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

theorem Plam_parabolicHolder {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) :
    ParabolicHolderOn (Plam lam g) (1 / 3 : ℝ) closedStrip := by
  have hG0 : 0 ≤ G0 := hg.nonneg
  have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let Cx : ℝ := G0 * (4 / Real.sqrt Real.pi + 1 / lam)
  let Ct : ℝ := G0 * (4 / Real.sqrt Real.pi + 1 / Real.sqrt Real.pi + Real.sqrt lam +
    5 / (2 * Real.sqrt Real.pi * lam))
  let Cbig : ℝ := 2 * (G0 / Real.sqrt lam)
  let L : ℝ := Cx + Ct + Cbig
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun p _ q _ => ?_⟩
  let d : ℝ := parabolicDist p q
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hx_le_d : |p.1 - q.1| ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs_le_d : Real.sqrt |p.2 - q.2| ≤ d := le_add_of_nonneg_left (abs_nonneg _)
  by_cases hbig : 1 ≤ d
  · have h1 : |Plam lam g p.1 p.2| ≤ G0 / Real.sqrt lam := Plam_abs_le hlam hg p.1 p.2
    have h2 : |Plam lam g q.1 q.2| ≤ G0 / Real.sqrt lam := Plam_abs_le hlam hg q.1 q.2
    have hd_rpow : (1 : ℝ) ≤ d ^ (1 / 3 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    calc |Plam lam g p.1 p.2 - Plam lam g q.1 q.2|
        ≤ |Plam lam g p.1 p.2| + |Plam lam g q.1 q.2| := abs_sub _ _
      _ ≤ Cbig := by dsimp [Cbig]; linarith
      _ = Cbig * 1 := (mul_one _).symm
      _ ≤ Cbig * d ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ ≤ L * d ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp [L]; linarith [show 0 ≤ Cx + Ct by positivity])
            (Real.rpow_nonneg hd_nn _)
  · push Not at hbig
    have hx_lt1 : |p.1 - q.1| < 1 := lt_of_le_of_lt hx_le_d hbig
    have hs_lt1 : Real.sqrt |p.2 - q.2| < 1 := lt_of_le_of_lt hs_le_d hbig
    have ht_lt1 : |p.2 - q.2| < 1 := by
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hs_lt1
      rwa [Real.mul_self_sqrt (abs_nonneg _), one_mul] at hsq
    have hspace : |Plam lam g p.1 q.2 - Plam lam g q.1 q.2| ≤
        Cx * d ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg (p.1 - q.1)) with hx0 | hxpos
      · have heq : p.1 = q.1 := sub_eq_zero.mp (abs_eq_zero.mp hx0.symm)
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hd_nn _)
      · let δ : ℝ := |p.1 - q.1| ^ (2 / 3 : ℝ)
        have hδ : 0 < δ := Real.rpow_pos_of_pos hxpos _
        have hsp := GderivXPot_space_diff_le (m := 1) (by norm_num) hlam hδ hg p.1 q.1 q.2
        have hsqrt_eq : Real.sqrt (δ / Real.pi) = |p.1 - q.1| ^ (1 / 3 : ℝ) / Real.sqrt Real.pi := by
          rw [Real.sqrt_div hδ.le, Real.sqrt_eq_rpow, show δ = |p.1 - q.1| ^ (2 / 3 : ℝ) from rfl,
            ← Real.rpow_mul hxpos.le]
          norm_num
        have hdiv_eq : |p.1 - q.1| * (1 / (lam * δ)) = |p.1 - q.1| ^ (1 / 3 : ℝ) / lam := by
          have h1 : |p.1 - q.1| = |p.1 - q.1| ^ (1 / 3 : ℝ) * δ := by
            dsimp [δ]
            rw [← Real.rpow_add hxpos]
            norm_num
          have hδne : δ ≠ 0 := hδ.ne'
          calc |p.1 - q.1| * (1 / (lam * δ)) = (|p.1 - q.1| ^ (1 / 3 : ℝ) * δ) * (1 / (lam * δ)) := by
                conv_lhs => rw [h1]
            _ = |p.1 - q.1| ^ (1 / 3 : ℝ) / lam := by field_simp
        have hbd1 : |Plam lam g p.1 q.2 - Plam lam g q.1 q.2| ≤ Cx * |p.1 - q.1| ^ (1 / 3 : ℝ) := by
          change |GderivXPot 1 lam g p.1 q.2 - GderivXPot 1 lam g q.1 q.2| ≤ _
          refine hsp.trans_eq ?_
          simp only [Nat.one_ne_zero, ↓reduceIte, hsqrt_eq, hdiv_eq, Cx]
          ring
        have hrpow_mono : |p.1 - q.1| ^ (1 / 3 : ℝ) ≤ d ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hx_le_d (by norm_num)
        exact hbd1.trans (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
    have htime : |Plam lam g p.1 p.2 - Plam lam g p.1 q.2| ≤
        Ct * d ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg (p.2 - q.2)) with ht0 | htpos
      · have heq : p.2 = q.2 := sub_eq_zero.mp (abs_eq_zero.mp ht0.symm)
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hd_nn _)
      · let s : ℝ := Real.sqrt |p.2 - q.2|
        have hs_pos : 0 < s := Real.sqrt_pos.mpr htpos
        have hs_le1 : s ≤ 1 := hs_lt1.le
        have hs2 : s ^ 2 = |p.2 - q.2| := Real.sq_sqrt htpos.le
        have h_half_le_third : s ^ (1 / 2 : ℝ) ≤ s ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by norm_num)
        let δ : ℝ := s
        have h_sqrt_δ : Real.sqrt (δ / Real.pi) = s ^ (1 / 2 : ℝ) / Real.sqrt Real.pi := by
          rw [Real.sqrt_div hs_pos.le, Real.sqrt_eq_rpow]
        have h_term2 : |p.2 - q.2| * (1 / Real.sqrt (Real.pi * δ)) ≤
            s ^ (1 / 2 : ℝ) / Real.sqrt Real.pi := by
          rw [← hs2, Real.sqrt_mul Real.pi_pos.le δ]
          have h1 : s ^ 2 * (1 / (Real.sqrt Real.pi * Real.sqrt s)) =
              s ^ (3 / 2 : ℝ) / Real.sqrt Real.pi := by
            rw [Real.sqrt_eq_rpow s]
            have hpow : s ^ 2 = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
            have hdiv : s ^ (2 : ℝ) / s ^ (1 / 2 : ℝ) = s ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_sub hs_pos]; norm_num
            calc s ^ 2 * (1 / (Real.sqrt Real.pi * s ^ (1 / 2 : ℝ)))
                = (s ^ (2 : ℝ) / s ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi := by rw [hpow]; ring
              _ = s ^ (3 / 2 : ℝ) / Real.sqrt Real.pi := by rw [hdiv]
          rw [h1]
          refine div_le_div_of_nonneg_right ?_ hpp.le
          exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by norm_num)
        have h_term3 : |p.2 - q.2| * Real.sqrt lam ≤ Real.sqrt lam * s ^ (1 / 2 : ℝ) := by
          rw [← hs2]
          have h1 : s ^ 2 ≤ s ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast s 2]
            exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by norm_num)
          nlinarith
        have h_term4 : |p.2 - q.2| * (5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ)) =
            5 / (2 * Real.sqrt Real.pi * lam) * s ^ (1 / 2 : ℝ) := by
          rw [← hs2]
          have hsq : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
          have hdiv : s ^ 2 / (s * s ^ (1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
            have h1 : s * s ^ (1 / 2 : ℝ) = s ^ (3 / 2 : ℝ) := by
              nth_rw 1 [← Real.rpow_one s]
              rw [← Real.rpow_add hs_pos]; norm_num
            rw [h1, ← Real.rpow_natCast s 2, ← Real.rpow_sub hs_pos]; norm_num
          calc s ^ 2 * (5 / (2 * Real.sqrt Real.pi * lam * s * Real.sqrt s))
              = 5 / (2 * Real.sqrt Real.pi * lam) * (s ^ 2 / (s * s ^ (1 / 2 : ℝ))) := by
                rw [hsq]; ring
            _ = 5 / (2 * Real.sqrt Real.pi * lam) * s ^ (1 / 2 : ℝ) := by rw [hdiv]
        have h_both : |Plam lam g p.1 p.2 - Plam lam g p.1 q.2| ≤ Ct * s ^ (1 / 2 : ℝ) := by
          have hdiff_le : |Plam lam g p.1 p.2 - Plam lam g p.1 q.2| ≤
              G0 * (4 * Real.sqrt (δ / Real.pi) +
                |p.2 - q.2| * (1 / Real.sqrt (Real.pi * δ)) +
                |p.2 - q.2| * Real.sqrt lam +
                |p.2 - q.2| * (5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ))) := by
            rcases le_total q.2 p.2 with hle | hle
            · have htm := GderivXPot_time_diff_le (m := 1) (by norm_num) hlam hs_pos hg p.1 hle
              simp only [Nat.one_ne_zero, ↓reduceIte] at htm
              rw [abs_of_nonneg (sub_nonneg.mpr hle)]
              exact htm.trans_eq (by ring)
            · have htm := GderivXPot_time_diff_le (m := 1) (by norm_num) hlam hs_pos hg p.1 hle
              simp only [Nat.one_ne_zero, ↓reduceIte] at htm
              rw [abs_sub_comm, abs_sub_comm p.2 q.2, abs_of_nonneg (sub_nonneg.mpr hle)]
              exact htm.trans_eq (by ring)
          refine hdiff_le.trans ?_
          have hsum_le : 4 * Real.sqrt (δ / Real.pi) +
              |p.2 - q.2| * (1 / Real.sqrt (Real.pi * δ)) +
              |p.2 - q.2| * Real.sqrt lam +
              |p.2 - q.2| * (5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ)) ≤
              (4 / Real.sqrt Real.pi + 1 / Real.sqrt Real.pi + Real.sqrt lam +
                5 / (2 * Real.sqrt Real.pi * lam)) * s ^ (1 / 2 : ℝ) := by
            rw [h_sqrt_δ, h_term4]
            calc 4 * (s ^ (1 / 2 : ℝ) / Real.sqrt Real.pi) +
                  |p.2 - q.2| * (1 / Real.sqrt (Real.pi * δ)) +
                  |p.2 - q.2| * Real.sqrt lam +
                  5 / (2 * Real.sqrt Real.pi * lam) * s ^ (1 / 2 : ℝ)
                ≤ 4 * (s ^ (1 / 2 : ℝ) / Real.sqrt Real.pi) +
                    s ^ (1 / 2 : ℝ) / Real.sqrt Real.pi +
                    Real.sqrt lam * s ^ (1 / 2 : ℝ) +
                    5 / (2 * Real.sqrt Real.pi * lam) * s ^ (1 / 2 : ℝ) := by
                  gcongr
              _ = (4 / Real.sqrt Real.pi + 1 / Real.sqrt Real.pi + Real.sqrt lam +
                    5 / (2 * Real.sqrt Real.pi * lam)) * s ^ (1 / 2 : ℝ) := by ring
          calc G0 * (4 * Real.sqrt (δ / Real.pi) +
                |p.2 - q.2| * (1 / Real.sqrt (Real.pi * δ)) +
                |p.2 - q.2| * Real.sqrt lam +
                |p.2 - q.2| * (5 / (2 * Real.sqrt Real.pi * lam * δ * Real.sqrt δ)))
              ≤ G0 * ((4 / Real.sqrt Real.pi + 1 / Real.sqrt Real.pi + Real.sqrt lam +
                  5 / (2 * Real.sqrt Real.pi * lam)) * s ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_le hG0
            _ = Ct * s ^ (1 / 2 : ℝ) := by dsimp [Ct]; ring
        have hrpow_mono : s ^ (1 / 3 : ℝ) ≤ d ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hs_pos.le hs_le_d (by norm_num)
        exact h_both.trans (mul_le_mul_of_nonneg_left (h_half_le_third.trans hrpow_mono) (by positivity))
    calc |Plam lam g p.1 p.2 - Plam lam g q.1 q.2|
        ≤ |Plam lam g p.1 p.2 - Plam lam g p.1 q.2| +
            |Plam lam g p.1 q.2 - Plam lam g q.1 q.2| := abs_sub_le _ _ _
      _ ≤ Ct * d ^ (1 / 3 : ℝ) + Cx * d ^ (1 / 3 : ℝ) := add_le_add htime hspace
      _ ≤ L * d ^ (1 / 3 : ℝ) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_nn _)
          dsimp [L]; linarith [show 0 ≤ Cbig by positivity]

private lemma Rlam_ftc_integral {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (b t : ℝ) :
    ∫ u in (0 : ℝ)..b, Plam lam g u t = Rlam lam g b t - Rlam lam g 0 t := by
  let a : ℝ := min 0 b
  let c : ℝ := max 0 b
  have hac : a ≤ c := min_le_max
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    Real.exp (-lam * p.2.1) * GderivX 1 p.2.1 p.1 p.2.2 * g p.2.2 (t - p.2.1)
  have hm_k : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => Real.exp (-lam * p.2.1) * GderivX 1 p.2.1 p.1 p.2.2)
      ((volume.restrict (Icc a c)).prod ν) := by
    have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) => (p.2.1, p.1, p.2.2)) :=
      continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
    have hG_cont : ContinuousOn ((fun q : ℝ × ℝ × ℝ => GderivX 1 q.1 q.2.1 q.2.2) ∘
        fun p : ℝ × (ℝ × ℝ) => (p.2.1, p.1, p.2.2)) (Icc a c ×ˢ (Ioi 0 ×ˢ Icc (-1 : ℝ) 1)) :=
      (GderivX_continuousOn 1).comp h1.continuousOn fun _ hp => ⟨hp.2.1, trivial⟩
    have hexp_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Real.exp (-lam * p.2.1))
        (Icc a c ×ˢ (Ioi 0 ×ˢ Icc (-1 : ℝ) 1)) :=
      ((continuous_const.mul continuous_snd.fst).rexp).continuousOn
    have hmul := hexp_cont.mul hG_cont
    have h_eq : ν = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
      Measure.prod_restrict _ _
    rw [h_eq, Measure.prod_restrict]
    exact hmul.aestronglyMeasurable
      (measurableSet_Icc.prod (measurableSet_Ioi.prod measurableSet_Icc))
  have hm_g : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => g p.2.2 (t - p.2.1))
      ((volume.restrict (Icc a c)).prod ν) :=
    (aestronglyMeasurable_slice_sub hg t).comp_snd
  have hm_F : AEStronglyMeasurable F ((volume.restrict (Icc a c)).prod ν) := hm_k.mul hm_g
  have hint_F : Integrable F ((volume.restrict (Icc a c)).prod ν) := by
    rw [integrable_prod_iff hm_F]
    refine ⟨Eventually.of_forall fun u => GderivX_prod_integrable (m := 1) (by norm_num) hlam hg u t, ?_⟩
    have h_meas_n : AEStronglyMeasurable (fun u => ∫ q, ‖F (u, q)‖ ∂ν)
        (volume.restrict (Icc a c)) := hm_F.norm.integral_prod_right'
    have h_dom : Integrable (fun _ : ℝ => G0 / Real.sqrt lam) (volume.restrict (Icc a c)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine h_dom.mono' h_meas_n ?_
    refine Eventually.of_forall fun u => ?_
    have hnn : 0 ≤ ∫ q, ‖F (u, q)‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 := GderivX_prod_integrable (m := 1) (by norm_num) hlam hg u t
    have h_l1 : ∫ q, ‖F (u, q)‖ ∂ν ≤ G0 / Real.sqrt lam := by
      have h_eq : ∫ q, ‖F (u, q)‖ ∂ν =
          ∫ r in Ioi (0 : ℝ), ∫ y in Icc (-1 : ℝ) 1,
            ‖Real.exp (-lam * r) * GderivX 1 r u y * g y (t - r)‖ :=
        integral_prod _ h1.norm
      rw [h_eq]
      have h_dom_r : IntegrableOn (fun r => G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)))
          (Ioi 0) :=
        (Ioi_exp_div_sqrt_integrable hlam).const_mul G0
      have h_ae_r : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
          ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX 1 r u y * g y (t - r)‖ ≤
            G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, h1.norm.aestronglyMeasurable.prodMk_left]
          with r hr_mem h_ms
        have hr : 0 < r := mem_Ioi.mp hr_mem
        have h_int_dom : IntegrableOn (fun y => (G0 * Real.exp (-lam * r)) * |GderivX 1 r u y|)
            (Icc (-1 : ℝ) 1) :=
          (GderivX_integrable_y 1 hr u).abs.const_mul (G0 * Real.exp (-lam * r))
        have hpt : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
            ‖Real.exp (-lam * r) * GderivX 1 r u y * g y (t - r)‖ ≤
              (G0 * Real.exp (-lam * r)) * |GderivX 1 r u y| := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h0 : 0 ≤ Real.exp (-lam * r) * |GderivX 1 r u y| := by positivity
          calc Real.exp (-lam * r) * |GderivX 1 r u y| * |g y (t - r)|
              ≤ Real.exp (-lam * r) * |GderivX 1 r u y| * G0 :=
                mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) h0
            _ = G0 * Real.exp (-lam * r) * |GderivX 1 r u y| := by ring
        have h_int_norm : IntegrableOn (fun y =>
            ‖Real.exp (-lam * r) * GderivX 1 r u y * g y (t - r)‖) (Icc (-1 : ℝ) 1) :=
          h_int_dom.mono' h_ms (by filter_upwards [hpt] with y hy; simpa using hy)
        calc ∫ y in Icc (-1 : ℝ) 1, ‖Real.exp (-lam * r) * GderivX 1 r u y * g y (t - r)‖
            ≤ ∫ y in Icc (-1 : ℝ) 1, (G0 * Real.exp (-lam * r)) * |GderivX 1 r u y| :=
              integral_mono_ae h_int_norm h_int_dom hpt
          _ = (G0 * Real.exp (-lam * r)) * ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r u y| :=
              integral_const_mul _ _
          _ ≤ (G0 * Real.exp (-lam * r)) * (1 / Real.sqrt (Real.pi * r)) :=
              mul_le_mul_of_nonneg_left (G_dx_L1_le hr u) (mul_nonneg hg.nonneg (Real.exp_pos _).le)
          _ = G0 * (Real.exp (-lam * r) / Real.sqrt (Real.pi * r)) := by ring
      have h_mono := integral_mono_ae h1.integral_norm_prod_left h_dom_r h_ae_r
      refine h_mono.trans_eq ?_
      rw [integral_const_mul, Ioi_exp_div_sqrt_integral hlam]
      ring
    exact h_l1
  have hfub_on (xlo xhi : ℝ) (hxle : xlo ≤ xhi) (hsub : Icc xlo xhi ⊆ Icc a c) :
      ∫ u in (xlo : ℝ)..xhi, Plam lam g u t = Rlam lam g xhi t - Rlam lam g xlo t := by
    have hint_sub : Integrable F ((volume.restrict (Icc xlo xhi)).prod ν) :=
      hint_F.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h1 : ∫ u in (xlo : ℝ)..xhi, Plam lam g u t =
        ∫ u in Icc xlo xhi, ∫ q, F (u, q) ∂ν := by
      rw [intervalIntegral.integral_of_le hxle, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      rw [Plam_eq_GderivXPot_one, GderivXPot_eq_integral_prod 1 hlam (by norm_num) hg u t]
    rw [h1, ← integral_prod _ hint_sub, integral_prod_symm _ hint_sub]
    have h_inner_eq : ∀ q : ℝ × ℝ, q ∈ Ioi (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1 →
        (∫ u in Icc xlo xhi, F (u, q)) =
          Real.exp (-lam * q.1) * GderivX 0 q.1 xhi q.2 * g q.2 (t - q.1) -
            Real.exp (-lam * q.1) * GderivX 0 q.1 xlo q.2 * g q.2 (t - q.1) := fun q hq => by
      have hq_cont : Continuous (fun u : ℝ => GderivX 1 q.1 u q.2) :=
        continuous_iff_continuousAt.mpr fun u => (GderivX_hasDerivAt_x 1 hq.1 u q.2).continuousAt
      have hftc : ∫ u in xlo..xhi, GderivX 1 q.1 u q.2 =
          GderivX 0 q.1 xhi q.2 - GderivX 0 q.1 xlo q.2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => GderivX_hasDerivAt_x 0 hq.1 u q.2) (hq_cont.intervalIntegrable _ _)
      calc ∫ u in Icc xlo xhi, F (u, q)
          = ∫ u in Icc xlo xhi, (Real.exp (-lam * q.1) * g q.2 (t - q.1)) * GderivX 1 q.1 u q.2 := by
            congr 1 with u; dsimp [F]; ring
        _ = (Real.exp (-lam * q.1) * g q.2 (t - q.1)) * ∫ u in Icc xlo xhi, GderivX 1 q.1 u q.2 :=
            integral_const_mul _ _
        _ = (Real.exp (-lam * q.1) * g q.2 (t - q.1)) * (GderivX 0 q.1 xhi q.2 - GderivX 0 q.1 xlo q.2) := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxle, hftc]
        _ = _ := by ring
    have hcongr : (fun q => ∫ u in Icc xlo xhi, F (u, q)) =ᵐ[ν] fun q =>
        Real.exp (-lam * q.1) * GderivX 0 q.1 xhi q.2 * g q.2 (t - q.1) -
          Real.exp (-lam * q.1) * GderivX 0 q.1 xlo q.2 * g q.2 (t - q.1) := by
      have hν_eq : ν = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
        Measure.prod_restrict _ _
      rw [hν_eq]
      exact Eventually.mono (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)) h_inner_eq
    rw [integral_congr_ae hcongr]
    have hi_xhi := GderivX_prod_integrable (m := 0) (by norm_num) hlam hg xhi t
    have hi_xlo := GderivX_prod_integrable (m := 0) (by norm_num) hlam hg xlo t
    rw [integral_sub hi_xhi hi_xlo,
      ← GderivXPot_eq_integral_prod 0 hlam (by norm_num) hg xhi t,
      ← GderivXPot_eq_integral_prod 0 hlam (by norm_num) hg xlo t,
      ← Rlam_eq_GderivXPot_zero, ← Rlam_eq_GderivXPot_zero]
  rcases le_total 0 b with hle | hle
  · exact hfub_on 0 b hle (Icc_subset_Icc (min_le_left 0 b) (le_max_right 0 b))
  · have h := hfub_on b 0 hle (Icc_subset_Icc (min_le_right 0 b) (le_max_left 0 b))
    rw [intervalIntegral.integral_symm, h]
    ring

theorem Rlam_hasDerivAt_x {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t : ℝ) :
    HasDerivAt (fun x' => Rlam lam g x' t) (Plam lam g x t) x := by
  have hcont : Continuous (fun x' => Plam lam g x' t) :=
    (Plam_continuous hlam hg).comp (continuous_id.prodMk continuous_const)
  have hprim : HasDerivAt (fun x' => ∫ u in (0 : ℝ)..x', Plam lam g u t) (Plam lam g x t) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have heq : (fun x' => Rlam lam g x' t) = fun x' => (∫ u in (0 : ℝ)..x', Plam lam g u t) + Rlam lam g 0 t := by
    funext x'
    rw [Rlam_ftc_integral hlam hg x' t]
    ring
  rw [heq]
  simpa using hprim.add_const (Rlam lam g 0 t)

theorem Rlam_dx_eq_Plam {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x t : ℝ) :
    dx (Rlam lam g) x t = Plam lam g x t :=
  (Rlam_hasDerivAt_x hlam hg x t).deriv

theorem Rlam_spatialC1On {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) :
    SpatialC1On (Rlam lam g) openStrip where
  continuous := (Rlam_continuous hlam hg).continuousOn
  has_dx := fun p _ => by
    rw [Rlam_dx_eq_Plam hlam hg p.1 p.2]
    exact Rlam_hasDerivAt_x hlam hg p.1 p.2
  continuous_dx := by
    have hcont : Continuous (fun p : ℝ × ℝ => Plam lam g p.1 p.2) := Plam_continuous hlam hg
    have hc_on : ContinuousOn (fun p : ℝ × ℝ => Plam lam g p.1 p.2) openStrip := hcont.continuousOn
    refine hc_on.congr fun p _ => ?_
    exact Rlam_dx_eq_Plam hlam hg p.1 p.2

end Rev129PeriodicTransmission
