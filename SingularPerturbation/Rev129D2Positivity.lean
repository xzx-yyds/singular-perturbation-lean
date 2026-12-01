import SingularPerturbation.Rev129D2PositivityPrep

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter
open scoped Topology Interval

theorem G_conv_tendsto_zero_unif {φ : ℝ → ℝ} {δ L r₀ : ℝ}
    (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hφ_cont : Continuous φ)
    (hφ_supp : ∀ y, y ∉ Icc (-1 + δ) (1 - δ) → φ y = 0)
    (hφ_bound : ∀ y, |φ y| ≤ 1)
    (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    ∀ ε > 0, ∃ r₁ ∈ Ioo 0 r₀, ∀ r ∈ Ioo 0 r₁, ∀ x ∈ Icc (-1 : ℝ) 1,
      |(∫ y in (-1 : ℝ)..1, G r x y * φ y) - φ x| ≤ ε := by
  have hL_nn : 0 ≤ L := by
    have h := hφ_lip 0 1
    simp only [zero_sub, abs_neg, abs_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  let C_tail : ℝ := 4 * Dconst 0 * (1 + 2 * Real.sqrt (Real.pi * r₀))
  have hC_tail : 0 ≤ C_tail := by have := Dconst_nonneg 0; positivity
  let a_tail : ℝ := δ ^ 2 / 16
  have ha_tail : 0 < a_tail := by positivity
  have h_rpow_lim : Tendsto (fun r : ℝ => r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r))
      (𝓝[>] 0) (𝓝 0) := by
    have h_bd_fn : ∀ r > (0 : ℝ),
        0 ≤ r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r) ∧
        r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r) ≤
          (16 / (Real.exp 1 * δ ^ 2)) ^ (1 / 2 : ℝ) *
            ((32 / (Real.exp 1 * δ ^ 2)) * r) := by
      intro r hrpos
      refine ⟨by positivity, ?_⟩
      have h1 := rpow_neg_mul_exp_neg_le (β := (1 / 2 : ℝ)) (by norm_num) hδ hrpos
      have hconst1 : 32 * (1 / 2 : ℝ) / (Real.exp 1 * δ ^ 2) = 16 / (Real.exp 1 * δ ^ 2) := by
        ring
      have hexp1 : -(1 / 2 : ℝ) = -(1 : ℝ) / 2 := by ring
      have ha1 : -(δ ^ 2) / (16 * r) = -a_tail / r := by simp only [a_tail]; ring
      rw [hconst1, hexp1, ha1] at h1
      have h2 := mul_exp_neg_le_exp_neg_one (δ ^ 2 / (32 * r))
      have hexp2 : Real.exp (-(δ ^ 2) / (32 * r)) ≤ (32 / (Real.exp 1 * δ ^ 2)) * r := by
        have hpos2 : 0 < (32 / δ ^ 2) * r := by positivity
        have h2' : (δ ^ 2 / (32 * r)) * Real.exp (-(δ ^ 2) / (32 * r)) ≤ Real.exp (-1) := by
          simpa [neg_div] using h2
        have hmul := mul_le_mul_of_nonneg_left h2' hpos2.le
        have hl : ((32 / δ ^ 2) * r) * ((δ ^ 2 / (32 * r)) * Real.exp (-(δ ^ 2) / (32 * r))) =
            Real.exp (-(δ ^ 2) / (32 * r)) := by
          field_simp
        have hr_eq : ((32 / δ ^ 2) * r) * Real.exp (-1) = (32 / (Real.exp 1 * δ ^ 2)) * r := by
          rw [Real.exp_neg]; field_simp
        linarith
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
    let K0 : ℝ := (16 / (Real.exp 1 * δ ^ 2)) ^ (1 / 2 : ℝ) * (32 / (Real.exp 1 * δ ^ 2))
    have hK0_lim : Tendsto (fun r : ℝ => K0 * r) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ => K0 * r) 0 := continuousAt_const.mul continuousAt_id
      have h0 : ContinuousWithinAt (fun r : ℝ => K0 * r) (Ioi 0) 0 := hc.continuousWithinAt
      simpa [ContinuousWithinAt] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK0_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact (h_bd_fn r (mem_Ioi.mp hr)).1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [K0, mul_assoc] using (h_bd_fn r (mem_Ioi.mp hr)).2
  have h_sqrt_lim : Tendsto (fun r : ℝ => L * (2 * Real.sqrt (r / Real.pi))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => L * (2 * Real.sqrt (r / Real.pi))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        ((continuous_id.div_const Real.pi).continuousAt.sqrt))
    have h0 : ContinuousWithinAt (fun r : ℝ => L * (2 * Real.sqrt (r / Real.pi))) (Ioi 0) 0 :=
      hc.continuousWithinAt
    simpa [ContinuousWithinAt] using h0
  intro ε hε
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      C_tail * (r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r)) ≤ ε / 2 := by
    have hlim := (tendsto_const_nhds (x := C_tail)).mul h_rpow_lim
    rw [mul_zero] at hlim
    exact hlim.eventually (Iic_mem_nhds (by linarith))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      L * (2 * Real.sqrt (r / Real.pi)) ≤ ε / 2 :=
    h_sqrt_lim.eventually (Iic_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at h1 h2
  rcases Metric.mem_nhds_iff.mp (h1.and h2) with ⟨ρ, hρ, hB⟩
  let r₁ : ℝ := min r₀ ρ / 2
  have hr1_pos : 0 < r₁ := half_pos (lt_min hr₀ hρ)
  have hr1_lt : r₁ < r₀ := by
    dsimp only [r₁]
    linarith [min_le_left r₀ ρ]
  refine ⟨r₁, ⟨hr1_pos, hr1_lt⟩, fun r hr x hx => ?_⟩
  have hrpos : 0 < r := hr.1
  have hrr₀ : r ≤ r₀ := hr.2.le.trans hr1_lt.le
  have hr_lt_rho : r < ρ := by
    have hle : r₁ ≤ ρ / 2 := by dsimp only [r₁]; linarith [min_le_right r₀ ρ]
    linarith [hr.2]
  have hB_r := hB (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrpos]
    exact hr_lt_rho)
  have hB_r1 : C_tail * (r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r)) ≤ ε / 2 :=
    hB_r.1 (mem_Ioi.mpr hrpos)
  have hB_r2 : L * (2 * Real.sqrt (r / Real.pi)) ≤ ε / 2 :=
    hB_r.2 (mem_Ioi.mpr hrpos)
  let Ktail : ℝ → ℝ → ℝ := fun x y =>
    (∑' k : (({0} : Set ℤ)ᶜ : Set ℤ), Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ))) -
      Theta4Deriv 0 r (x + y + 2)
  have hG_split : ∀ y : ℝ, G r x y = H r (x - y) + Ktail x y := fun y => by
    rw [G_eq_GderivX_zero hrpos, GderivX, Theta4Deriv]
    have hsum0 := (summable_Theta4Deriv 0 hrpos (x - y)).tsum_subtype_add_tsum_subtype_compl {(0 : ℤ)}
    have hs : ∑' k : ({(0 : ℤ)} : Set ℤ), Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ)) =
        Hderiv 0 r (x - y) := by simp
    rw [← hsum0, hs, ← Hderiv_zero hrpos (x - y)]
    dsimp only [Ktail]
    ring
  have hφ_ext : ∫ y in (-1 : ℝ)..1, H r (x - y) * φ y = ∫ y : ℝ, H r (x - y) * φ y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hy_not : y ∉ Icc (-1 + δ) (1 - δ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hφ_supp y hy_not, mul_zero]
  have h_conv_eq : ∫ y : ℝ, H r (x - y) * φ y = ∫ z : ℝ, H r z * φ (x - z) := by
    have h := integral_sub_left_eq_self (fun z => H r z * φ (x - z)) volume x
    simpa [sub_sub_cancel] using h
  have hφ_x : φ x = ∫ z : ℝ, H r z * φ x := by
    rw [integral_mul_const, H_integral_eq_one hrpos, one_mul]
  have h_diff_split : (∫ y in (-1 : ℝ)..1, G r x y * φ y) - φ x =
      (∫ z : ℝ, H r z * (φ (x - z) - φ x)) + ∫ y in (-1 : ℝ)..1, Ktail x y * φ y := by
    have h1_int : IntervalIntegrable (fun y => H r (x - y) * φ y) volume (-1) 1 :=
      (((H_continuous r).comp (continuous_const.sub continuous_id)).mul hφ_cont).intervalIntegrable _ _
    have h2_int : IntervalIntegrable (fun y => G r x y * φ y) volume (-1) 1 := by
      have heq : (fun y => G r x y * φ y) = fun y => GderivX 0 r x y * φ y := by
        funext y; rw [G_eq_GderivX_zero hrpos]
      rw [heq]
      exact ((GderivX_continuous_y 0 hrpos x).mul hφ_cont).intervalIntegrable _ _
    have h3_int : IntervalIntegrable (fun y => Ktail x y * φ y) volume (-1) 1 := by
      have heq : (fun y => Ktail x y * φ y) = fun y => G r x y * φ y - H r (x - y) * φ y := by
        funext y; rw [hG_split y]; ring
      rw [heq]; exact h2_int.sub h1_int
    have h_add : ∫ y in (-1 : ℝ)..1, G r x y * φ y =
        (∫ y in (-1 : ℝ)..1, H r (x - y) * φ y) + ∫ y in (-1 : ℝ)..1, Ktail x y * φ y := by
      rw [← intervalIntegral.integral_add h1_int h3_int]
      congr 1 with y; rw [hG_split y]; ring
    have hHz_int : Integrable (fun z => H r z * φ (x - z)) := by
      have h1 := (H_integrable hrpos).bdd_mul (c := (1 : ℝ))
        (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφ_bound (x - z))
      exact h1.congr (Eventually.of_forall fun z => mul_comm (φ (x - z)) (H r z))
    have hHx_int : Integrable (fun z => H r z * φ x) := (H_integrable hrpos).mul_const (φ x)
    have hsub : (∫ z, H r z * φ (x - z)) - (∫ z, H r z * φ x) =
        ∫ z, H r z * (φ (x - z) - φ x) := by
      rw [← integral_sub hHz_int hHx_int]
      congr 1 with z; ring
    calc (∫ y in (-1 : ℝ)..1, G r x y * φ y) - φ x
        = ((∫ z, H r z * φ (x - z)) + ∫ y in (-1 : ℝ)..1, Ktail x y * φ y) - φ x := by
          rw [h_add, hφ_ext, h_conv_eq]
      _ = ((∫ z, H r z * φ (x - z)) + ∫ y in (-1 : ℝ)..1, Ktail x y * φ y) -
            ∫ z, H r z * φ x := by
          rw [← hφ_x]
      _ = ((∫ z, H r z * φ (x - z)) - ∫ z, H r z * φ x) +
            ∫ y in (-1 : ℝ)..1, Ktail x y * φ y := by ring
      _ = (∫ z, H r z * (φ (x - z) - φ x)) + ∫ y in (-1 : ℝ)..1, Ktail x y * φ y := by
          rw [hsub]
  have hmain_bd : |∫ z : ℝ, H r z * (φ (x - z) - φ x)| ≤ L * (2 * Real.sqrt (r / Real.pi)) := by
    have h_int_abs : Integrable (fun z : ℝ => H r z * (L * |z|)) := by
      have h0 := (integrable_abs_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).const_mul
        (L / Real.sqrt (4 * Real.pi * r))
      refine h0.congr (Eventually.of_forall fun z => ?_)
      simp only [H_def, pow_one]
      ring
    have h1 : |∫ z : ℝ, H r z * (φ (x - z) - φ x)| ≤ ∫ z : ℝ, |H r z * (φ (x - z) - φ x)| :=
      by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun z : ℝ => H r z * (φ (x - z) - φ x))
    have h2 : ∫ z : ℝ, |H r z * (φ (x - z) - φ x)| ≤ ∫ z : ℝ, H r z * (L * |z|) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) h_int_abs
        (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [abs_mul, abs_of_pos (H_pos hrpos z)]
      refine mul_le_mul_of_nonneg_left ?_ (H_pos hrpos z).le
      simpa using hφ_lip (x - z) x
    have h3 : ∫ z : ℝ, H r z * (L * |z|) = L * (2 * Real.sqrt (r / Real.pi)) := by
      have heq : (fun z : ℝ => H r z * (L * |z|)) = fun z => L * (|z| * H r z) := by
        funext z; ring
      rw [heq, integral_const_mul, H_integral_abs hrpos]
    exact h1.trans (h2.trans_eq h3)
  have htail_bd : |∫ y in (-1 : ℝ)..1, Ktail x y * φ y| ≤
      C_tail * (r ^ (-(1 : ℝ) / 2) * Real.exp (-a_tail / r)) := by
    let Btail : ℝ := Dconst 0 * r ^ (-(1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
      Real.exp (-a_tail / r)
    have hD0 : 0 ≤ Dconst 0 := Dconst_nonneg 0
    have hK_pt : ∀ y ∈ Icc (-1 : ℝ) 1, |Ktail x y * φ y| ≤ 2 * Btail := by
      intro y _hy
      by_cases hy_supp : y ∈ Icc (-1 + δ) (1 - δ)
      · have h1 := lattice_Hderiv_tail_le 0 hrpos hrr₀ hδ (x - y) (({0} : Set ℤ)ᶜ) (fun k hk => by
          have hkne : k ≠ 0 := by simpa using hk
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
          have hxy : |x - y| ≤ 2 - δ := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy_supp.1, hy_supp.2]
          have htri : |4 * (k : ℝ)| ≤ |x - y + 4 * (k : ℝ)| + |x - y| := by
            calc |4 * (k : ℝ)| = |(x - y + 4 * (k : ℝ)) + -(x - y)| := by congr 1; ring
              _ ≤ |x - y + 4 * (k : ℝ)| + |-(x - y)| := abs_add_le _ _
              _ = |x - y + 4 * (k : ℝ)| + |x - y| := by rw [abs_neg]
          have h4 : |4 * (k : ℝ)| = 4 * |(k : ℝ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith)
        have h2 := lattice_Hderiv_tail_le 0 hrpos hrr₀ hδ (x + y + 2) univ (fun k _ => by
          have hlow : δ ≤ x + y + 2 := by linarith [hx.1, hy_supp.1]
          have hhigh : x + y + 2 ≤ 4 - δ := by linarith [hx.2, hy_supp.2]
          rcases le_or_gt (0 : ℤ) k with hk | hk
          · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            exact (by linarith : δ ≤ x + y + 2 + 4 * (k : ℝ)).trans (le_abs_self _)
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
            exact (by linarith : δ ≤ -(x + y + 2 + 4 * (k : ℝ))).trans (neg_le_abs _))
        have h1' : ∑' k : (({0} : Set ℤ)ᶜ : Set ℤ),
            ‖Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ))‖ ≤ Btail := by
          refine h1.trans_eq ?_
          simp only [Nat.cast_zero, zero_add, Btail, a_tail]
          ring
        have ht1 : |∑' k : (({0} : Set ℤ)ᶜ : Set ℤ),
            Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ))| ≤ Btail := by
          have hsum_k : Summable (fun k : (({0} : Set ℤ)ᶜ : Set ℤ) =>
              Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ))) :=
            (summable_Theta4Deriv 0 hrpos (x - y)).subtype _
          exact (norm_tsum_le_tsum_norm hsum_k.norm).trans h1'
        have h2' : ∑' k : (univ : Set ℤ), ‖Hderiv 0 r (x + y + 2 + 4 * ((k : ℤ) : ℝ))‖ ≤ Btail := by
          refine h2.trans_eq ?_
          simp only [Nat.cast_zero, zero_add, Btail, a_tail]
          ring
        have ht2 : |Theta4Deriv 0 r (x + y + 2)| ≤ Btail := by
          have hsum_u : Summable (fun k : (univ : Set ℤ) =>
              Hderiv 0 r (x + y + 2 + 4 * ((k : ℤ) : ℝ))) :=
            (summable_Theta4Deriv 0 hrpos (x + y + 2)).subtype _
          have h_univ : Theta4Deriv 0 r (x + y + 2) =
              ∑' k : (univ : Set ℤ), Hderiv 0 r (x + y + 2 + 4 * ((k : ℤ) : ℝ)) := by
            unfold Theta4Deriv
            exact ((Equiv.Set.univ ℤ).tsum_eq
              (fun k : ℤ => Hderiv 0 r (x + y + 2 + 4 * (k : ℝ)))).symm
          rw [h_univ]
          exact (norm_tsum_le_tsum_norm hsum_u.norm).trans h2'
        have htri_k : |Ktail x y| ≤
            |∑' k : (({0} : Set ℤ)ᶜ : Set ℤ), Hderiv 0 r (x - y + 4 * ((k : ℤ) : ℝ))| +
              |Theta4Deriv 0 r (x + y + 2)| := abs_sub _ _
        rw [abs_mul]
        calc |Ktail x y| * |φ y| ≤ |Ktail x y| * 1 :=
              mul_le_mul_of_nonneg_left (hφ_bound y) (abs_nonneg _)
          _ = |Ktail x y| := mul_one _
          _ ≤ Btail + Btail := htri_k.trans (add_le_add ht1 ht2)
          _ = 2 * Btail := by ring
      · rw [hφ_supp y hy_supp, mul_zero, abs_zero]
        have hBpos : 0 ≤ Btail := by positivity
        linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := fun y => Ktail x y * φ y) (C := 2 * Btail)
      fun y hy => by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        exact hK_pt y ⟨hy.1.le, hy.2⟩
    refine hnorm.trans_eq ?_
    rw [show |(1 : ℝ) - -1| = 2 by norm_num]
    simp only [C_tail, Btail]
    ring
  rw [h_diff_split]
  exact (abs_add_le _ _).trans ((add_le_add (hmain_bd.trans hB_r2) (htail_bd.trans hB_r1)).trans_eq
    (add_halves ε))

theorem G_nonneg {r₀ : ℝ} (hr : 0 < r₀) {x₀ y₀ : ℝ}
    (hx : x₀ ∈ Icc (-1 : ℝ) 1) (hy : y₀ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ G r₀ x₀ y₀ := by
  by_contra hneg
  push Not at hneg
  have hx_open : x₀ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl; rw [G_boundary_left hr] at hneg; exact lt_irrefl 0 hneg
    · rintro rfl; rw [G_boundary_right hr] at hneg; exact lt_irrefl 0 hneg
  have hy_open : y₀ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
    · rintro rfl; rw [G_boundary_y_left hr] at hneg; exact lt_irrefl 0 hneg
    · rintro rfl; rw [G_boundary_y_right hr] at hneg; exact lt_irrefl 0 hneg
  let δ : ℝ := min (1 - |y₀|) (1 / 2) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 - |y₀| := sub_pos.mpr (abs_lt.mpr hy_open)
    positivity
  have hy_cont : ContinuousAt (fun y => G r₀ x₀ y) y₀ := by
    have h0 : ContinuousAt (fun y => GderivX 0 r₀ x₀ y) y₀ :=
      (GderivX_continuous_y 0 hr x₀).continuousAt
    exact h0.congr (Eventually.of_forall fun y => (G_eq_GderivX_zero hr x₀ y).symm)
  let c₀ : ℝ := -G r₀ x₀ y₀ / 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith
  rcases Metric.continuousAt_iff.mp hy_cont c₀ hc₀ with ⟨η, hη, hη_ball⟩
  let δ' : ℝ := min δ η / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le_δ : δ' ≤ δ := by
    dsimp [δ']
    linarith [min_le_left δ η]
  have hδ'_lt_η : δ' < η := by
    dsimp [δ']
    linarith [min_le_right δ η]
  let φ : ℝ → ℝ := fun y => max 0 (1 - |y - y₀| / δ')
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  have hφ_le1 : ∀ y, φ y ≤ 1 := fun y =>
    max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (y - y₀)) hδ'_pos.le])
  have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y => abs_le.mpr ⟨by linarith [hφ_nn y], hφ_le1 y⟩
  have hφ_lip : ∀ a b, |φ a - φ b| ≤ (1 / δ') * |a - b| := fun a b => by
    have hmax : |max (0 : ℝ) (1 - |a - y₀| / δ') - max (0 : ℝ) (1 - |b - y₀| / δ')| ≤
        |(1 - |a - y₀| / δ') - (1 - |b - y₀| / δ')| := by
      rcases le_total 0 (1 - |a - y₀| / δ') with ha | ha <;>
      rcases le_total 0 (1 - |b - y₀| / δ') with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        calc 1 - |a - y₀| / δ' ≤ (1 - |a - y₀| / δ') - (1 - |b - y₀| / δ') := by linarith
          _ ≤ |(1 - |a - y₀| / δ') - (1 - |b - y₀| / δ')| := le_abs_self _
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        calc 1 - |b - y₀| / δ' ≤ -((1 - |a - y₀| / δ') - (1 - |b - y₀| / δ')) := by linarith
          _ ≤ |(1 - |a - y₀| / δ') - (1 - |b - y₀| / δ')| := neg_le_abs _
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _
    refine hmax.trans ?_
    rw [show (1 - |a - y₀| / δ') - (1 - |b - y₀| / δ') = (|b - y₀| - |a - y₀|) / δ' by ring,
      abs_div, abs_of_pos hδ'_pos, div_eq_mul_inv, one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ'_pos.le)
    calc abs (|b - y₀| - |a - y₀|) ≤ |(b - y₀) - (a - y₀)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |a - b| := by rw [show (b - y₀) - (a - y₀) = -(a - b) by ring, abs_neg]
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const _))
  have hy0_bd : -1 + 2 * δ ≤ y₀ ∧ y₀ ≤ 1 - 2 * δ := by
    have h1 : 2 * δ ≤ 1 - |y₀| := by
      dsimp [δ]
      linarith [min_le_left (1 - |y₀|) (1 / 2)]
    have h2 := abs_le.mp (show |y₀| ≤ 1 - 2 * δ by linarith)
    exact ⟨by linarith, by linarith⟩
  have hφ_supp : ∀ y, y ∉ Icc (-1 + δ) (1 - δ) → φ y = 0 := fun y hy_not => by
    have hge : δ ≤ |y - y₀| := by
      by_cases hlo : y < -1 + δ
      · exact (by linarith [hy0_bd.1] : δ ≤ -(y - y₀)).trans (neg_le_abs _)
      · have hhi : 1 - δ < y := by by_contra hle; exact hy_not ⟨not_lt.mp hlo, not_lt.mp hle⟩
        exact (by linarith [hy0_bd.2] : δ ≤ y - y₀).trans (le_abs_self _)
    have hdiv : 1 ≤ |y - y₀| / δ' := by
      rw [one_le_div hδ'_pos]
      exact hδ'_le_δ.trans hge
    exact max_eq_left (by linarith)

  have hu_neg : ∫ y in (-1 : ℝ)..1, G r₀ x₀ y * φ y < 0 := by
    have hsupp_sub : Icc (y₀ - δ') (y₀ + δ') ⊆ Icc (-1 : ℝ) 1 := fun y hyy =>
      ⟨by linarith [hyy.1, hy0_bd.1], by linarith [hyy.2, hy0_bd.2]⟩
    have hmid_sub : Icc (y₀ - δ' / 2) (y₀ + δ' / 2) ⊆ Icc (-1 : ℝ) 1 :=
      (Icc_subset_Icc (by linarith) (by linarith)).trans hsupp_sub
    have hG_neg_on : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), G r₀ x₀ y ≤ -c₀ := fun y hyy => by
      have hd : dist y y₀ < η := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyy.1, hyy.2, hδ'_lt_η]
      have hdist := hη_ball hd
      rw [Real.dist_eq, abs_lt] at hdist
      have hc₀_eq : c₀ = -G r₀ x₀ y₀ / 2 := rfl
      linarith [hdist.2, hc₀_eq]
    have h_zero_out : ∀ y, y ∉ Icc (y₀ - δ') (y₀ + δ') → G r₀ x₀ y * φ y = 0 := fun y hyy => by
      have : δ' ≤ |y - y₀| := by
        by_cases hlo : y < y₀ - δ'
        · exact (by linarith : δ' ≤ -(y - y₀)).trans (neg_le_abs _)
        · have hhi : y₀ + δ' < y := by by_contra hle; exact hyy ⟨not_lt.mp hlo, not_lt.mp hle⟩
          exact (by linarith : δ' ≤ y - y₀).trans (le_abs_self _)
      have hdiv : 1 ≤ |y - y₀| / δ' := (one_le_div hδ'_pos).mpr this
      have hφ0 : φ y = 0 := max_eq_left (by linarith)
      rw [hφ0, mul_zero]
    have hpt_le : ∀ y ∈ Icc (-1 : ℝ) 1,
        G r₀ x₀ y * φ y ≤ Set.indicator (Icc (y₀ - δ' / 2) (y₀ + δ' / 2)) (fun _ => -c₀ / 2) y := by
      intro y _
      by_cases hm : y ∈ Icc (y₀ - δ' / 2) (y₀ + δ' / 2)
      · rw [Set.indicator_of_mem hm]
        have hys : y ∈ Icc (y₀ - δ') (y₀ + δ') := ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hG := hG_neg_on y hys
        have habs : |y - y₀| ≤ δ' / 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hφ_ge : (1 : ℝ) / 2 ≤ φ y := by
          have : |y - y₀| / δ' ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hδ'_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          exact le_max_of_le_right (by linarith)
        nlinarith
      · rw [Set.indicator_of_notMem hm]
        by_cases hys : y ∈ Icc (y₀ - δ') (y₀ + δ')
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hG_neg_on y hys]) (hφ_nn y)
        · rw [h_zero_out y hys]
    have hcont_lhs : ContinuousOn (fun y => G r₀ x₀ y * φ y) (Icc (-1 : ℝ) 1) := by
      have heq : (fun y => G r₀ x₀ y * φ y) = fun y => GderivX 0 r₀ x₀ y * φ y := by
        funext y; rw [G_eq_GderivX_zero hr]
      rw [heq]
      exact ((GderivX_continuous_y 0 hr x₀).mul hφ_cont).continuousOn
    have hint_lhs : IntegrableOn (fun y => G r₀ x₀ y * φ y) (Icc (-1 : ℝ) 1) :=
      hcont_lhs.integrableOn_compact isCompact_Icc
    have hint_rhs : IntegrableOn
        (Set.indicator (Icc (y₀ - δ' / 2) (y₀ + δ' / 2)) (fun _ => -c₀ / 2)) (Icc (-1 : ℝ) 1) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt_le
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    refine hmono.trans_lt ?_
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hmid_sub,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    nlinarith

  let u : ℝ → ℝ → ℝ := fun s x => if 0 < s then ∫ y in (-1 : ℝ)..1, G s x y * φ y else φ x
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨s, x⟩ ⟨⟨hs0, hsr⟩, hx_mem⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      rcases G_conv_tendsto_zero_unif hδ_pos hr hφ_cont hφ_supp hφ_bd hφ_lip (ε / 2) (by linarith) with
        ⟨r₁, hr₁, h_unif⟩
      rcases Metric.continuousAt_iff.mp hφ_cont.continuousAt (ε / 2) (by linarith) with
        ⟨ρx, hρx, hφ_x⟩
      refine ⟨min r₁ ρx, lt_min hr₁.1 hρx, fun q hq hdist => ?_⟩
      simp only [Function.uncurry, u, lt_irrefl (0 : ℝ), ↓reduceIte]
      have hdist_max : max (dist q.1 (0 : ℝ)) (dist q.2 x) < min r₁ ρx := by
        have hp : dist q (0, x) = max (dist q.1 (0 : ℝ)) (dist q.2 x) := Prod.dist_eq
        linarith
      have hdist_r : |q.1 - 0| < min r₁ ρx := by
        rw [← Real.dist_eq]
        exact (le_max_left (dist q.1 (0 : ℝ)) (dist q.2 x)).trans_lt hdist_max
      have hdist_x : |q.2 - x| < min r₁ ρx := by
        rw [← Real.dist_eq]
        exact (le_max_right (dist q.1 (0 : ℝ)) (dist q.2 x)).trans_lt hdist_max
      have hφ_bd_x : |φ q.2 - φ x| < ε / 2 :=
        hφ_x ((Real.dist_eq q.2 x).symm ▸ (hdist_x.trans_le (min_le_right _ _)))
      rcases eq_or_lt_of_le hq.1.1 with hq0 | hq_pos
      · rw [← hq0]
        simp only [lt_irrefl (0 : ℝ), ↓reduceIte]
        exact hφ_bd_x.trans (by linarith)
      · have hq_ite : (if 0 < q.1 then ∫ y in (-1 : ℝ)..1, G q.1 q.2 y * φ y else φ q.2) =
            ∫ y in (-1 : ℝ)..1, G q.1 q.2 y * φ y := by
          split_ifs with hlt
          · rfl
          · exact absurd hq_pos hlt
        rw [hq_ite]
        have hq_r1 : q.1 ∈ Ioo 0 r₁ :=
          ⟨hq_pos, by
            have : |q.1| < r₁ := by simpa using hdist_r.trans_le (min_le_left r₁ ρx)
            exact (abs_of_pos hq_pos) ▸ this⟩
        have h1 := h_unif q.1 hq_r1 q.2 hq.2
        rw [Real.dist_eq]
        calc |(∫ y in (-1 : ℝ)..1, G q.1 q.2 y * φ y) - φ x|
            ≤ |(∫ y in (-1 : ℝ)..1, G q.1 q.2 y * φ y) - φ q.2| + |φ q.2 - φ x| :=
              abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
    · have hcont_a := G_conv_continuousOn hφ_cont (a := s / 2) (b := r₀) (by linarith)
      have h_ev : Function.uncurry u =ᶠ[𝓝[Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1] (s, x)]
          fun p : ℝ × ℝ => ∫ y in (-1 : ℝ)..1, G p.1 p.2 y * φ y := by
        have hmem : Ioo (s / 2) (r₀ + 1) ×ˢ univ ∈ 𝓝 (s, x) :=
          prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
        filter_upwards [nhdsWithin_le_nhds hmem] with p hp
        dsimp only [Function.uncurry, u]
        split_ifs with hlt
        · rfl
        · exfalso; exact hlt (by linarith [hp.1.1])
      have hcwa : ContinuousWithinAt (fun p : ℝ × ℝ => ∫ y in (-1 : ℝ)..1, G p.1 p.2 y * φ y)
          (Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1) (s, x) := by
        have h1 := hcont_a (s, x) ⟨⟨by linarith, hsr⟩, hx_mem⟩
        have hnh : (Icc (s / 2) r₀ ×ˢ Icc (-1 : ℝ) 1) ∈
            𝓝[Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1] (s, x) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Ioo (s / 2) (r₀ + 1) ×ˢ univ,
            prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem, fun p hp => ?_⟩
          exact ⟨⟨hp.1.1.1.le, hp.2.1.2⟩, hp.2.2⟩
        exact h1.mono_left (nhdsWithin_le_iff.mpr hnh)
      exact hcwa.congr_of_eventuallyEq h_ev (by
        dsimp only [Function.uncurry, u]; split_ifs with hlt; rfl; exact absurd hs_pos hlt)
  let ε_p : ℝ := (-u r₀ x₀) / (2 * r₀)
  have hu_r : u r₀ x₀ = ∫ y in (-1 : ℝ)..1, G r₀ x₀ y * φ y := by
    dsimp only [u]; split_ifs; rfl
  have hε_p : 0 < ε_p := by
    dsimp only [ε_p]; rw [hu_r]
    exact div_pos (neg_pos.mpr hu_neg) (by positivity)
  let v : ℝ × ℝ → ℝ := fun p => u p.1 p.2 + ε_p * p.1
  have hv_cont : ContinuousOn v (Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1) :=
    hu_cont.add (continuousOn_const.mul continuousOn_fst)
  have hK_comp : IsCompact (Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc 0 r₀ ×ˢ Icc (-1 : ℝ) 1).Nonempty := ⟨(r₀, x₀), ⟨hr.le, le_rfl⟩, hx⟩
  rcases hK_comp.exists_isMinOn hK_ne hv_cont with ⟨⟨r_star, x_star⟩, h_mem, h_isMin⟩
  have hv_rx0 : v (r₀, x₀) < 0 := by
    have : v (r₀, x₀) = u r₀ x₀ / 2 := by
      simp only [v, ε_p]; field_simp; ring
    linarith [hu_r ▸ hu_neg]
  have hv_min_neg : v (r_star, x_star) < 0 :=
    lt_of_le_of_lt (h_isMin ⟨⟨hr.le, le_rfl⟩, hx⟩) hv_rx0
  have hr_star_pos : 0 < r_star := by
    by_contra hle
    have hr0 : r_star = 0 := le_antisymm (not_lt.mp hle) h_mem.1.1
    have hv0 : 0 ≤ v (r_star, x_star) := by
      dsimp only [v, u]
      rw [hr0]
      simp only [lt_irrefl (0 : ℝ), ↓reduceIte, mul_zero, add_zero]
      exact hφ_nn x_star
    linarith
  have hx_star_open : x_star ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne h_mem.2.1 ?_, lt_of_le_of_ne h_mem.2.2 ?_⟩
    · rintro rfl
      have h0 : u r_star (-1) = 0 := by
        dsimp only [u]; split_ifs
        simp [G_boundary_left hr_star_pos]
      have : 0 < v (r_star, -1) := by simp only [v, h0, zero_add]; positivity
      linarith
    · rintro rfl
      have h0 : u r_star 1 = 0 := by
        dsimp only [u]; split_ifs
        simp [G_boundary_right hr_star_pos]
      have : 0 < v (r_star, 1) := by simp only [v, h0, zero_add]; positivity
      linarith
  have hdr_u : HasDerivAt (fun s => u s x_star)
      (∫ y in (-1 : ℝ)..1, GderivX 2 r_star x_star y * φ y) r_star := by
    have heq : (fun s => u s x_star) =ᶠ[𝓝 r_star] (fun s => ∫ y in (-1 : ℝ)..1, G s x_star y * φ y) := by
      filter_upwards [Ioi_mem_nhds hr_star_pos] with s hs
      dsimp only [u]
      split_ifs with hlt
      · rfl
      · exact absurd (mem_Ioi.mp hs) hlt
    exact (G_conv_hasDerivAt_r hφ_cont hr_star_pos).congr_of_eventuallyEq heq
  have hdr_v : HasDerivAt (fun s => v (s, x_star))
      ((∫ y in (-1 : ℝ)..1, GderivX 2 r_star x_star y * φ y) + ε_p) r_star := by
    have heq := (hasDerivAt_id r_star).const_mul ε_p
    convert hdr_u.add heq using 1
    · funext s; rfl
    · ring
  have hv_r_nonpos : (∫ y in (-1 : ℝ)..1, GderivX 2 r_star x_star y * φ y) + ε_p ≤ 0 :=
    deriv_nonpos_of_isMinOn_Ioc ⟨hr_star_pos, h_mem.1.2⟩
      (fun s hs => show v (r_star, x_star) ≤ v (s, x_star) from h_isMin ⟨hs, h_mem.2⟩) hdr_v
  let u₁ : ℝ → ℝ := fun x => ∫ y in (-1 : ℝ)..1, GderivX 1 r_star x y * φ y
  have hx_localMin : IsLocalMin (fun x => u r_star x) x_star := by
    refine eventually_of_mem (Ioo_mem_nhds hx_star_open.1 hx_star_open.2) fun x hx' => ?_
    have hle : v (r_star, x_star) ≤ v (r_star, x) :=
      h_isMin ⟨h_mem.1, ⟨hx'.1.le, hx'.2.le⟩⟩
    dsimp [v] at hle
    linarith
  have hdx_all : ∀ x, HasDerivAt (fun x' => u r_star x') (u₁ x) x := fun x => by
    have heq : (fun x' => u r_star x') = fun x' => ∫ y in (-1 : ℝ)..1, GderivX 0 r_star x' y * φ y := by
      funext x'
      dsimp only [u]
      split_ifs
      congr 1 with y; rw [G_eq_GderivX_zero hr_star_pos]
    rw [heq]
    exact G_conv_hasDerivAt_x 0 hφ_cont hr_star_pos
  have hdxx : HasDerivAt u₁ (∫ y in (-1 : ℝ)..1, GderivX 2 r_star x_star y * φ y) x_star :=
    G_conv_hasDerivAt_x 1 hφ_cont hr_star_pos
  have hu_xx_nonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, GderivX 2 r_star x_star y * φ y :=
    second_deriv_nonneg_of_isLocalMin hx_localMin hdx_all hdxx
  linarith

end Rev129PeriodicTransmission
