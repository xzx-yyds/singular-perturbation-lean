import SingularPerturbation.Rev129D2LocalMoments

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma Ico_rpow_sub_one_le {η ε₁ ε₂ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hε₁ : 0 < ε₁)
    (h₁₂ : ε₁ ≤ ε₂) :
    IntegrableOn (fun r : ℝ => r ^ (η / 2 - 1)) (Ico ε₁ ε₂) ∧
      ∫ r in Ico ε₁ ε₂, r ^ (η / 2 - 1) ≤ (2 / η) * ε₂ ^ (η / 2) := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ h₁₂
  have hlt : -(1 : ℝ) < η / 2 - 1 := by linarith [hη.1]
  have hint_02 : IntervalIntegrable (fun r : ℝ => r ^ (η / 2 - 1)) volume 0 ε₂ :=
    intervalIntegral.intervalIntegrable_rpow' hlt
  have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ (η / 2 - 1)) (Ioc 0 ε₂) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε₂.le).mp hint_02
  have hsub : Ico ε₁ ε₂ ⊆ Ioc 0 ε₂ := fun r hr => ⟨lt_of_lt_of_le hε₁ hr.1, hr.2.le⟩
  refine ⟨hint_Ioc.mono_set hsub, ?_⟩
  have hmono : ∫ r in Ico ε₁ ε₂, r ^ (η / 2 - 1) ≤ ∫ r in Ioc 0 ε₂, r ^ (η / 2 - 1) :=
    setIntegral_mono_set hint_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => Real.rpow_nonneg hr.1.le _)
      (Eventually.of_forall hsub)
  have heval : ∫ r in Ioc 0 ε₂, r ^ (η / 2 - 1) = (2 / η) * ε₂ ^ (η / 2) := by
    rw [← intervalIntegral.integral_of_le hε₂.le, integral_rpow (Or.inl hlt)]
    have hη_ne : η ≠ 0 := hη.1.ne'
    have hpow : η / 2 - 1 + 1 = η / 2 := by ring
    rw [hpow, Real.zero_rpow (by positivity), sub_zero]
    field_simp
  exact hmono.trans_eq heval

lemma rpow_le_mul_rpow_r₀ {η r r₀ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (hrr₀ : r ≤ r₀) :
    r ≤ r₀ ^ (1 - η / 2) * r ^ (η / 2) := by
  have h1 : 0 ≤ 1 - η / 2 := by linarith [hη.2]
  have hrp : r ^ (1 - η / 2) ≤ r₀ ^ (1 - η / 2) := Real.rpow_le_rpow hr.le hrr₀ h1
  have hmul : r ^ (1 - η / 2) * r ^ (η / 2) = r := by
    rw [← Real.rpow_add hr, show (1 - η / 2) + η / 2 = 1 by ring, Real.rpow_one]
  calc r = r ^ (1 - η / 2) * r ^ (η / 2) := hmul.symm
    _ ≤ r₀ ^ (1 - η / 2) * r ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hr.le _)

lemma exp_neg_div_le_mul_r {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Real.exp (-c / r) ≤ (1 + (1 : ℝ) / c) * r := by
  have h1 := rpow_neg_mul_exp_neg_div_le 1 c zero_le_one hc hr
  have hceil : Nat.ceil (1 : ℝ) = 1 := by norm_num
  rw [hceil, Nat.factorial_one, Nat.cast_one, pow_one, Real.rpow_neg_one] at h1
  calc Real.exp (-c / r) = (r⁻¹ * Real.exp (-c / r)) * r := by field_simp [hr.ne']
    _ ≤ (1 + 1 / c) * r := mul_le_mul_of_nonneg_right h1 hr.le

lemma box_tail_dist_props {L a₁ a₂ R : ℝ}
    (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1) :
    let d := min (a₁ - L) (R - a₂)
    0 < d ∧ d ≤ 2 ∧ (∀ x ∈ Icc a₁ a₂, d ≤ 1 - |x|) ∧
      (∀ x ∈ Icc a₁ a₂, ∀ y ∈ Icc (-1 : ℝ) 1 \ Icc L R, d ≤ |x - y|) := by
  intro d
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  have hd_le2 : d ≤ 2 := (min_le_left (a₁ - L) (R - a₂)).trans (by linarith)
  refine ⟨hd_pos, hd_le2, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h1 : d ≤ 1 + x := (min_le_left _ _).trans (by linarith [hx.1])
    have h2 : d ≤ 1 - x := (min_le_right _ _).trans (by linarith [hx.2])
    rcases abs_choice x with h_eq | h_eq <;> rw [h_eq] <;> linarith
  · have hy_not : ¬(L ≤ y ∧ y ≤ R) := fun h => hy.2 h
    rcases not_and_or.mp hy_not with hyL | hyR
    · have h1 : d ≤ x - y := (min_le_left _ _).trans (by linarith [hx.1])
      exact h1.trans (le_abs_self _)
    · have h1 : d ≤ y - x := (min_le_right _ _).trans (by linarith [hx.2])
      exact h1.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma Z2Eps_inner_slice_bound {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (_hs₀ : s₀ < t₁) (_ht : t₁ ≤ t₂) (_ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ∃ C_A ≥ 0, ∃ C_B ≥ 0,
      ∀ {r x t : ℝ}, 0 < r → r ≤ r₀ → x ∈ Icc a₁ a₂ → t ∈ Icc t₁ t₂ →
        AEStronglyMeasurable (fun y : ℝ => g y (t - r)) (volume.restrict (Icc (-1 : ℝ) 1)) →
        |∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r)| ≤
          C_A + C_B * r ^ (η / 2 - 1) := by
  let d := min (a₁ - L) (R - a₂)
  obtain ⟨hd_pos, hd_le2, hd_x, hd_out⟩ := box_tail_dist_props hL1 hLa ha haR hR1
  obtain ⟨C_box, hCbox_nn, hbox_bd⟩ := GderivX_sub_Hderiv_box_bound 2 hL1 hLa.le ha haR.le hR1 hr₀
  have hd16 : 0 < d ^ 2 / 16 := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  have hd8 : 0 < d ^ 2 / 8 := div_pos (sq_pos_of_pos hd_pos) (by norm_num)
  let K16 : ℝ := 1 + (Nat.factorial (Nat.ceil (1 : ℝ)) : ℝ) / (d ^ 2 / 16) ^ (Nat.ceil (1 : ℝ))
  let K8 : ℝ := 1 + (Nat.factorial (Nat.ceil (1 : ℝ)) : ℝ) / (d ^ 2 / 8) ^ (Nat.ceil (1 : ℝ))
  have hK16_nn : 0 ≤ K16 := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd16.le _))
  have hK8_nn : 0 ≤ K8 := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd8.le _))
  let C_out : ℝ := G0 * (4 * Real.sqrt Real.pi * Dconst 2) * K16
  let C_H1 : ℝ := 2 * Dconst 1 * K8
  let C_const : ℝ := G0 * ((R - L) * C_box + C_H1)
  let C_rem_box : ℝ := C_box * C_h * (R - L) * (2 + Real.sqrt r₀) ^ η
  let C_B : ℝ := C_h * (4 * (1 + 3 / Real.sqrt Real.pi))
  let C_A : ℝ := C_out + C_const + C_rem_box
  have hG0 := hg.nonneg
  have hLR : L ≤ R := by linarith
  have hC_out_nn : 0 ≤ C_out :=
    mul_nonneg (mul_nonneg hG0 (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Dconst_nonneg 2)))
      hK16_nn
  have hC_H1_nn : 0 ≤ C_H1 := mul_nonneg (mul_nonneg (by norm_num) (Dconst_nonneg 1)) hK8_nn
  have hC_const_nn : 0 ≤ C_const :=
    mul_nonneg hG0 (add_nonneg (mul_nonneg (by linarith) hCbox_nn) hC_H1_nn)
  have hC_rem_nn : 0 ≤ C_rem_box :=
    mul_nonneg (mul_nonneg (mul_nonneg hCbox_nn hCh) (by linarith)) (Real.rpow_nonneg (by positivity) _)
  have hCA_nn : 0 ≤ C_A := add_nonneg (add_nonneg hC_out_nn hC_const_nn) hC_rem_nn
  have hCB_nn : 0 ≤ C_B := mul_nonneg hCh (by positivity)
  refine ⟨C_A, hCA_nn, C_B, hCB_nn, fun {r x t} hr hrr₀ hx ht hm_g => ?_⟩
  have hsub_LR : Icc L R ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hL1.le hR1.le
  let B_out : Set ℝ := Icc (-1 : ℝ) 1 \ Icc L R
  have hB_meas : MeasurableSet B_out := measurableSet_Icc.diff measurableSet_Icc
  have hGm : AEStronglyMeasurable (fun y => GderivX 2 r x y) (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun y : ℝ => GderivX 2 r x y) (Icc (-1 : ℝ) 1) :=
      ((GderivX_continuousOn 2).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hr, trivial⟩).congr fun _ _ => rfl
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hint_all : IntegrableOn (fun y => GderivX 2 r x y * g y (t - r)) (Icc (-1 : ℝ) 1) := by
    refine ((GderivX_integrable_y 2 hr x).abs.const_mul G0).mono' (hGm.mul hm_g) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, mul_comm G0]
    exact mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy, trivial⟩) (abs_nonneg _)
  have hsplit_all : ∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r) =
      (∫ y in B_out, GderivX 2 r x y * g y (t - r)) +
        ∫ y in Icc L R, GderivX 2 r x y * g y (t - r) := by
    have hunion : B_out ∪ Icc L R = Icc (-1 : ℝ) 1 := sdiff_union_of_subset hsub_LR
    rw [← hunion]
    exact setIntegral_union disjoint_sdiff_self_left measurableSet_Icc
      (hint_all.mono_set sdiff_subset) (hint_all.mono_set hsub_LR)
  have h_out_bd : |∫ y in B_out, GderivX 2 r x y * g y (t - r)| ≤ C_out := by
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict B_out) (fun y => GderivX 2 r x y * g y (t - r))
    have hmono := setIntegral_mono_on (hint_all.mono_set sdiff_subset).norm
      (((GderivX_integrable_y 2 hr x).mono_set sdiff_subset).abs.const_mul G0) hB_meas fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm G0]
        exact mul_le_mul_of_nonneg_left (hg.bound (y, t - r) ⟨hy.1, trivial⟩) (abs_nonneg _)
    rw [integral_const_mul] at hmono
    have htail := GderivX_tail_integral_le 2 hr hd_pos hd_le2 (hd_x x hx) hB_meas sdiff_subset (hd_out x hx)
    have hrpow := rpow_neg_mul_exp_neg_div_le 1 (d ^ 2 / 16) zero_le_one hd16 hr
    have hcast : -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) := by norm_num
    rw [hcast, show -(d ^ 2) / (16 * r) = -(d ^ 2 / 16) / r by ring,
      mul_assoc (4 * Real.sqrt Real.pi * Dconst 2)] at htail
    have htail_K : ∫ y in B_out, |GderivX 2 r x y| ≤ 4 * Real.sqrt Real.pi * Dconst 2 * K16 :=
      htail.trans (mul_le_mul_of_nonneg_left hrpow
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Dconst_nonneg 2)))
    exact hnorm.trans (hmono.trans ((mul_le_mul_of_nonneg_left htail_K hG0).trans_eq (by dsimp [C_out]; ring)))
  have hint_LR : IntegrableOn (fun y => GderivX 2 r x y * g y (t - r)) (Icc L R) :=
    hint_all.mono_set hsub_LR
  have hint_LR_G : IntegrableOn (fun y => GderivX 2 r x y) (Icc L R) :=
    (GderivX_integrable_y 2 hr x).mono_set hsub_LR
  have hint_LR_c : IntegrableOn (fun y => GderivX 2 r x y * g x t) (Icc L R) :=
    hint_LR_G.mul_const (g x t)
  have hint_LR_rem : IntegrableOn (fun y => GderivX 2 r x y * (g y (t - r) - g x t)) (Icc L R) :=
    (hint_LR.sub hint_LR_c).congr_fun (fun y _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc
  have hsplit_LR : ∫ y in Icc L R, GderivX 2 r x y * g y (t - r) =
      (∫ y in Icc L R, GderivX 2 r x y * g x t) +
        ∫ y in Icc L R, GderivX 2 r x y * (g y (t - r) - g x t) := by
    have hadd := integral_add hint_LR_c hint_LR_rem
    rw [← hadd]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
  have hconst_bd : |∫ y in Icc L R, GderivX 2 r x y * g x t| ≤ C_const := by
    rw [integral_mul_const, abs_mul]
    have h_gxt : |g x t| ≤ G0 := hg.bound (x, t) ⟨hsub_LR ⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩, trivial⟩
    have hH2_cont : Continuous (fun y : ℝ => Hderiv 2 r (x - y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ((Hderiv_hasDerivAt_x 2 hr (x - y)).continuousAt).comp
          (continuous_const.sub continuous_id).continuousAt
    have hint_H2 : IntegrableOn (fun y => Hderiv 2 r (x - y)) (Icc L R) :=
      hH2_cont.continuousOn.integrableOn_Icc
    have hsplit_G : ∫ y in Icc L R, GderivX 2 r x y =
        (∫ y in Icc L R, (GderivX 2 r x y - Hderiv 2 r (x - y))) +
          ∫ y in Icc L R, Hderiv 2 r (x - y) := by
      have hsub_int : IntegrableOn (fun y => GderivX 2 r x y - Hderiv 2 r (x - y)) (Icc L R) :=
        hint_LR_G.sub hint_H2
      rw [← integral_add hsub_int hint_H2]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
    have h1 : |∫ y in Icc L R, (GderivX 2 r x y - Hderiv 2 r (x - y))| ≤ (R - L) * C_box := by
      have hnorm := norm_integral_le_integral_norm
        (μ := volume.restrict (Icc L R)) (fun y => GderivX 2 r x y - Hderiv 2 r (x - y))
      have hmono := setIntegral_mono_on (hint_LR_G.sub hint_H2).norm
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := C_box)) measurableSet_Icc fun y hy => by
          rw [Real.norm_eq_abs]
          exact hbox_bd hr hrr₀ hx hy
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hLR] at hmono
      exact hnorm.trans hmono
    have h2 : |∫ y in Icc L R, Hderiv 2 r (x - y)| ≤ C_H1 := by
      have htail := Hderiv_one_tail_Icc_bound hLa ha haR hx hr
      have hrpow := rpow_neg_mul_exp_neg_div_le 1 (d ^ 2 / 8) zero_le_one hd8 hr
      rw [show -(d ^ 2) / (8 * r) = -(d ^ 2 / 8) / r by ring, mul_assoc] at htail
      exact htail.trans (mul_le_mul_of_nonneg_left hrpow (mul_nonneg (by norm_num) (Dconst_nonneg 1)))
    have h_G_int : |∫ y in Icc L R, GderivX 2 r x y| ≤ (R - L) * C_box + C_H1 := by
      rw [hsplit_G]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
    calc |∫ y in Icc L R, GderivX 2 r x y| * |g x t|
        ≤ ((R - L) * C_box + C_H1) * G0 :=
          mul_le_mul h_G_int h_gxt (abs_nonneg _) (add_nonneg (mul_nonneg (by linarith) hCbox_nn) hC_H1_nn)
      _ = C_const := by dsimp [C_const]; ring
  have hrem_bd : |∫ y in Icc L R, GderivX 2 r x y * (g y (t - r) - g x t)| ≤
      C_rem_box + C_B * r ^ (η / 2 - 1) := by
    have hpt_x : (x, t) ∈ Icc L R ×ˢ Icc s₀ s₁ :=
      ⟨⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have h_maj : ∀ y ∈ Icc L R, |GderivX 2 r x y * (g y (t - r) - g x t)| ≤
        C_box * C_h * (2 + Real.sqrt r₀) ^ η +
          C_h * (|Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η) := by
      intro y hy
      have hpt_y : (y, t - r) ∈ Icc L R ×ˢ Icc s₀ s₁ :=
        ⟨hy, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hdiff_g : |g y (t - r) - g x t| ≤ C_h * (|x - y| + Real.sqrt r) ^ η := by
        have hp := hh (y, t - r) hpt_y (x, t) hpt_x
        have htr : |(t - r) - t| = r := by rw [show (t - r) - t = -r by ring, abs_neg, abs_of_pos hr]
        have hpd : parabolicDist (y, t - r) (x, t) = |x - y| + Real.sqrt r := by
          dsimp [parabolicDist]; rw [abs_sub_comm y x, htr]
        rwa [hpd] at hp
      have hG_bd : |GderivX 2 r x y| ≤ C_box + |Hderiv 2 r (x - y)| := by
        have hb := hbox_bd hr hrr₀ hx hy
        have htri := abs_sub_abs_le_abs_sub (GderivX 2 r x y) (Hderiv 2 r (x - y))
        linarith [le_abs_self (|GderivX 2 r x y| - |Hderiv 2 r (x - y)|)]
      have hpar_le : (|x - y| + Real.sqrt r) ^ η ≤ (2 + Real.sqrt r₀) ^ η := by
        refine Real.rpow_le_rpow (by positivity) ?_ hη.1.le
        have hxy : |x - y| ≤ 2 := by
          have hx1 := hsub_LR ⟨hLa.le.trans hx.1, hx.2.trans haR.le⟩
          have hy1 := hsub_LR hy
          rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hy1.1, hy1.2]
        exact add_le_add hxy (Real.sqrt_le_sqrt hrr₀)
      rw [abs_mul]
      calc |GderivX 2 r x y| * |g y (t - r) - g x t|
          ≤ (C_box + |Hderiv 2 r (x - y)|) * (C_h * (|x - y| + Real.sqrt r) ^ η) :=
            mul_le_mul hG_bd hdiff_g (abs_nonneg _) (by positivity)
        _ = C_box * C_h * (|x - y| + Real.sqrt r) ^ η +
              C_h * (|Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η) := by ring
        _ ≤ C_box * C_h * (2 + Real.sqrt r₀) ^ η +
              C_h * (|Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η) :=
            add_le_add (mul_le_mul_of_nonneg_left hpar_le (mul_nonneg hCbox_nn hCh)) le_rfl
    have hH2_cont : Continuous (fun y : ℝ => |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η) := by
      have hH2_c : Continuous (fun y : ℝ => Hderiv 2 r (x - y)) :=
        continuous_iff_continuousAt.mpr fun y =>
          ((Hderiv_hasDerivAt_x 2 hr (x - y)).continuousAt).comp
            (continuous_const.sub continuous_id).continuousAt
      exact hH2_c.abs.mul (Continuous.rpow_const
        ((continuous_const.sub continuous_id).abs.add continuous_const) fun _ => Or.inr hη.1.le)
    have hint_rhs : IntegrableOn (fun y : ℝ => C_box * C_h * (2 + Real.sqrt r₀) ^ η +
        C_h * (|Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η)) (Icc L R) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hH2_cont.continuousOn.integrableOn_Icc.const_mul C_h)
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Icc L R))
      (fun y => GderivX 2 r x y * (g y (t - r) - g x t))
    have hmono := setIntegral_mono_on hint_LR_rem.norm hint_rhs measurableSet_Icc fun y hy => by
      rw [Real.norm_eq_abs]; exact h_maj y hy
    rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hH2_cont.continuousOn.integrableOn_Icc.const_mul C_h),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hLR, integral_const_mul] at hmono
    have hH2_int := H2_holder_integral_le hη hr L R x
    have hmul_H2 := mul_le_mul_of_nonneg_left hH2_int hCh
    calc |∫ y in Icc L R, GderivX 2 r x y * (g y (t - r) - g x t)|
        ≤ (R - L) * (C_box * C_h * (2 + Real.sqrt r₀) ^ η) +
            C_h * ∫ y in Icc L R, |Hderiv 2 r (x - y)| * (|x - y| + Real.sqrt r) ^ η :=
          hnorm.trans hmono
      _ ≤ (R - L) * (C_box * C_h * (2 + Real.sqrt r₀) ^ η) +
            C_h * (4 * (1 + 3 / Real.sqrt Real.pi) * r ^ (η / 2 - 1)) :=
          add_le_add le_rfl hmul_H2
      _ = C_rem_box + C_B * r ^ (η / 2 - 1) := by dsimp [C_rem_box, C_B]; ring
  rw [hsplit_all, hsplit_LR]
  have htri : |(∫ y in B_out, GderivX 2 r x y * g y (t - r)) +
        ((∫ y in Icc L R, GderivX 2 r x y * g x t) +
          ∫ y in Icc L R, GderivX 2 r x y * (g y (t - r) - g x t))| ≤
      |∫ y in B_out, GderivX 2 r x y * g y (t - r)| +
        (|∫ y in Icc L R, GderivX 2 r x y * g x t| +
          |∫ y in Icc L R, GderivX 2 r x y * (g y (t - r) - g x t)|) :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  linarith

theorem Z2Eps_uniform_cauchy {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ lam η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (hs₀ : s₀ < t₁) (ht : t₁ ≤ t₂) (ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hlam : 0 < lam) (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ∃ C₂ ≥ 0, ∀ {ε₁ ε₂ x t : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ r₀ → x ∈ Icc a₁ a₂ → t ∈ Icc t₁ t₂ →
      |Z2Eps ε₁ lam g x t - Z2Eps ε₂ lam g x t| ≤ C₂ * ε₂ ^ (η / 2) := by
  obtain ⟨C_A, hCA, C_B, hCB, h_slice⟩ := Z2Eps_inner_slice_bound hL1 hLa ha haR hR1
    hs₀ ht ht₁ hr₀ hs₀r₀ hη hg hCh hh
  let C₂ : ℝ := C_A * r₀ ^ (1 - η / 2) + C_B * (2 / η)
  have h2η : 0 ≤ 2 / η := div_nonneg (by norm_num) hη.1.le
  refine ⟨C₂, add_nonneg (mul_nonneg hCA (Real.rpow_nonneg hr₀.le _)) (mul_nonneg hCB h2η),
    fun {ε₁ ε₂ x t} hε₁ h₁₂ hε₂ hx ht_mem => ?_⟩
  have hint₁ := GderivX_prod_integrable_Ici 2 hε₁ hlam hg x t
  let F : ℝ → ℝ := fun r => Real.exp (-lam * r) * ∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r)
  have hF_Ici₁ : IntegrableOn F (Ici ε₁) :=
    hint₁.integral_prod_left.congr (Eventually.of_forall fun r => by
      dsimp [F]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring)
  have hF_Ico : IntegrableOn F (Ico ε₁ ε₂) := hF_Ici₁.mono_set fun _ hr => hr.1
  have hF_Ici₂ : IntegrableOn F (Ici ε₂) := hF_Ici₁.mono_set (Ici_subset_Ici.mpr h₁₂)
  have hsplit : Z2Eps ε₁ lam g x t - Z2Eps ε₂ lam g x t = ∫ r in Ico ε₁ ε₂, F r := by
    have hu : Ico ε₁ ε₂ ∪ Ici ε₂ = Ici ε₁ := Ico_union_Ici_eq_Ici h₁₂
    have hdisj : Disjoint (Ico ε₁ ε₂) (Ici ε₂) :=
      disjoint_left.mpr fun r hr1 hr2 => not_lt_of_ge hr2 hr1.2
    have hadd := setIntegral_union hdisj measurableSet_Ici hF_Ico hF_Ici₂
    rw [hu] at hadd
    have h1 : Z2Eps ε₁ lam g x t = ∫ r in Ici ε₁, F r := rfl
    have h2 : Z2Eps ε₂ lam g x t = ∫ r in Ici ε₂, F r := rfl
    linarith
  rw [hsplit]
  obtain ⟨hint_rpow, h_rpow_le⟩ := Ico_rpow_sub_one_le hη hε₁ h₁₂
  have hint_maj : IntegrableOn (fun r : ℝ => C_A + C_B * r ^ (η / 2 - 1)) (Ico ε₁ ε₂) :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).add (hint_rpow.const_mul C_B)
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Ico ε₁ ε₂)) F
  have hm_g0 := aestronglyMeasurable_slice_sub hg t
  have hm_g_Ico : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 (t - q.1))
      ((volume.restrict (Ico ε₁ ε₂)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict] at hm_g0 ⊢
    exact hm_g0.mono_measure (Measure.restrict_mono
      (prod_mono (fun r hr => lt_of_lt_of_le hε₁ hr.1) Subset.rfl) le_rfl)
  have h_ae : ∀ᵐ r ∂(volume.restrict (Ico ε₁ ε₂)), ‖F r‖ ≤ C_A + C_B * r ^ (η / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hm_g_Ico.prodMk_left] with r hr hmg
    have hr_pos : 0 < r := lt_of_lt_of_le hε₁ hr.1
    have hrr₀ : r ≤ r₀ := hr.2.le.trans hε₂
    have hexp : Real.exp (-lam * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hr_pos.le)
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * r) * |∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r)|
        ≤ 1 * |∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r)| :=
          mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = |∫ y in Icc (-1 : ℝ) 1, GderivX 2 r x y * g y (t - r)| := one_mul _
      _ ≤ C_A + C_B * r ^ (η / 2 - 1) := h_slice hr_pos hrr₀ hx ht_mem hmg
  have hmono : ∫ r in Ico ε₁ ε₂, ‖F r‖ ≤ ∫ r in Ico ε₁ ε₂, (C_A + C_B * r ^ (η / 2 - 1)) :=
    integral_mono_ae hF_Ico.norm hint_maj h_ae
  have heval_maj : ∫ r in Ico ε₁ ε₂, (C_A + C_B * r ^ (η / 2 - 1)) ≤
      C_A * (ε₂ - ε₁) + C_B * ((2 / η) * ε₂ ^ (η / 2)) := by
    rw [integral_add (integrableOn_const (hs := measure_Ico_lt_top.ne)) (hint_rpow.const_mul C_B),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le h₁₂, integral_const_mul]
    exact add_le_add (le_of_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_left h_rpow_le hCB)
  have hr₂ : ε₂ - ε₁ ≤ r₀ ^ (1 - η / 2) * ε₂ ^ (η / 2) := by
    have hε₂_pos : 0 < ε₂ := lt_of_lt_of_le hε₁ h₁₂
    exact (by linarith : ε₂ - ε₁ ≤ ε₂).trans (rpow_le_mul_rpow_r₀ hη hε₂_pos hε₂)
  calc |∫ r in Ico ε₁ ε₂, F r|
      ≤ C_A * (ε₂ - ε₁) + C_B * ((2 / η) * ε₂ ^ (η / 2)) := hnorm.trans (hmono.trans heval_maj)
    _ ≤ C_A * (r₀ ^ (1 - η / 2) * ε₂ ^ (η / 2)) + C_B * ((2 / η) * ε₂ ^ (η / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₂ hCA) le_rfl
    _ = C₂ * ε₂ ^ (η / 2) := by dsimp [C₂]; ring

noncomputable def Z2Limit (r₀ lam : ℝ) (g : Field) (x t : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => Z2Eps (r₀ / ((n : ℝ) + 2)) lam g x t)

lemma Z2Eps_tendsto_Z2Limit {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ lam η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (hs₀ : s₀ < t₁) (ht : t₁ ≤ t₂) (ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hlam : 0 < lam) (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ∃ C₂ ≥ 0,
      (∀ {ε x t : ℝ}, 0 < ε → ε ≤ r₀ → x ∈ Icc a₁ a₂ → t ∈ Icc t₁ t₂ →
        |Z2Eps ε lam g x t - Z2Limit r₀ lam g x t| ≤ C₂ * ε ^ (η / 2)) ∧
      ContinuousOn (Function.uncurry (Z2Limit r₀ lam g)) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  obtain ⟨C₂, hC2_nn, h_cauchy⟩ := Z2Eps_uniform_cauchy hL1 hLa ha haR hR1
    hs₀ ht ht₁ hr₀ hs₀r₀ hlam hη hg hCh hh
  let seq : ℕ → ℝ × ℝ → ℝ := fun n p => Z2Eps (r₀ / ((n : ℝ) + 2)) lam g p.1 p.2
  have h_rn_pos : ∀ n : ℕ, 0 < r₀ / ((n : ℝ) + 2) := fun n => by positivity
  have h_rn_le : ∀ n : ℕ, r₀ / ((n : ℝ) + 2) ≤ r₀ := fun n =>
    div_le_self hr₀.le (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have h_den_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun n hn => by
      have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have h2 : (Nat.ceil b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith⟩
  have h_rn_tend : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_den_atTop
  have h_rate_tend : Tendsto (fun n : ℕ => C₂ * (r₀ / ((n : ℝ) + 2)) ^ (η / 2)) atTop (𝓝 0) := by
    have hrp : Tendsto (fun n : ℕ => (r₀ / ((n : ℝ) + 2)) ^ (η / 2)) atTop (𝓝 ((0 : ℝ) ^ (η / 2))) :=
      (continuousAt_id.rpow_const (Or.inr (by linarith [hη.1]))).tendsto.comp h_rn_tend
    rw [Real.zero_rpow (by linarith [hη.1])] at hrp
    simpa using hrp.const_mul C₂
  have h_pt_tend : ∀ p ∈ Icc a₁ a₂ ×ˢ Icc t₁ t₂,
      Tendsto (fun n => seq n p) atTop (𝓝 (Z2Limit r₀ lam g p.1 p.2)) := by
    intro p hp
    have hcs : CauchySeq (fun n => seq n p) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_rate_tend) δ hδ
      refine ⟨N, fun m hm n hn => ?_⟩
      have hCN : C₂ * (r₀ / ((N : ℝ) + 2)) ^ (η / 2) < δ := by
        have h1 := hN N le_rfl
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg hC2_nn (Real.rpow_nonneg (h_rn_pos N).le _))] at h1
      rcases le_total m n with hmn | hnm
      · have hr_le : r₀ / ((n : ℝ) + 2) ≤ r₀ / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left hr₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        have hrm_N : r₀ / ((m : ℝ) + 2) ≤ r₀ / ((N : ℝ) + 2) :=
          div_le_div_of_nonneg_left hr₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
        have h1 := h_cauchy (h_rn_pos n) hr_le (h_rn_le m) hp.1 hp.2
        have hpow : (r₀ / ((m : ℝ) + 2)) ^ (η / 2) ≤ (r₀ / ((N : ℝ) + 2)) ^ (η / 2) :=
          Real.rpow_le_rpow (h_rn_pos m).le hrm_N (by linarith [hη.1])
        rw [Real.dist_eq, abs_sub_comm]
        exact (h1.trans (mul_le_mul_of_nonneg_left hpow hC2_nn)).trans_lt hCN
      · have hr_le : r₀ / ((m : ℝ) + 2) ≤ r₀ / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_left hr₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)
        have hrn_N : r₀ / ((n : ℝ) + 2) ≤ r₀ / ((N : ℝ) + 2) :=
          div_le_div_of_nonneg_left hr₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)
        have h1 := h_cauchy (h_rn_pos m) hr_le (h_rn_le n) hp.1 hp.2
        have hpow : (r₀ / ((n : ℝ) + 2)) ^ (η / 2) ≤ (r₀ / ((N : ℝ) + 2)) ^ (η / 2) :=
          Real.rpow_le_rpow (h_rn_pos n).le hrn_N (by linarith [hη.1])
        rw [Real.dist_eq]
        exact (h1.trans (mul_le_mul_of_nonneg_left hpow hC2_nn)).trans_lt hCN
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcs)
  have h_rate : ∀ {ε x t : ℝ}, 0 < ε → ε ≤ r₀ → x ∈ Icc a₁ a₂ → t ∈ Icc t₁ t₂ →
      |Z2Eps ε lam g x t - Z2Limit r₀ lam g x t| ≤ C₂ * ε ^ (η / 2) := by
    intro ε x t hε hεr₀ hx ht_mem
    have h_ev : ∀ᶠ n in atTop, |Z2Eps ε lam g x t - seq n (x, t)| ≤ C₂ * ε ^ (η / 2) := by
      filter_upwards [(h_rn_tend.eventually_le_const hε)] with n hn
      rw [abs_sub_comm]
      exact h_cauchy (h_rn_pos n) hn hεr₀ hx ht_mem
    have ht_abs : Tendsto (fun n => |Z2Eps ε lam g x t - seq n (x, t)|) atTop
        (𝓝 |Z2Eps ε lam g x t - Z2Limit r₀ lam g x t|) :=
      (tendsto_const_nhds.sub (h_pt_tend (x, t) ⟨hx, ht_mem⟩)).abs
    exact le_of_tendsto ht_abs h_ev
  refine ⟨C₂, hC2_nn, h_rate, ?_⟩
  have h_unif : TendstoUniformlyOn seq (Function.uncurry (Z2Limit r₀ lam g)) atTop
      (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_rate_tend) δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn p hp
    have hrn_lt : C₂ * (r₀ / ((n : ℝ) + 2)) ^ (η / 2) < δ := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC2_nn (Real.rpow_nonneg (h_rn_pos n).le _))] at h1
    have hdist : dist (Function.uncurry (Z2Limit r₀ lam g) p) (seq n p) ≤
        C₂ * (r₀ / ((n : ℝ) + 2)) ^ (η / 2) := by
      rw [Real.dist_eq, abs_sub_comm]
      exact h_rate (h_rn_pos n) (h_rn_le n) hp.1 hp.2
    exact hdist.trans_lt hrn_lt
  refine h_unif.continuousOn (Eventually.of_forall fun n => ?_).frequently
  exact (GderivXPotIci_continuous 2 (h_rn_pos n) hlam hg).continuousOn

end Rev129PeriodicTransmission
