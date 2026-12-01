import SingularPerturbation.Rev129D2Contract

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace Rev129PeriodicTransmission

noncomputable def H (r z : ℝ) : ℝ := DiplomEngine.heatKernel r z

theorem H_def (r z : ℝ) :
    H r z = Real.exp (-(z ^ 2) / (4 * r)) / Real.sqrt (4 * Real.pi * r) := rfl

theorem H_pos {r : ℝ} (hr : 0 < r) (z : ℝ) : 0 < H r z :=
  DiplomEngine.heatKernel_pos r z hr

theorem H_nonneg {r : ℝ} (hr : 0 < r) (z : ℝ) : 0 ≤ H r z :=
  DiplomEngine.heatKernel_nonneg r z hr

theorem H_neg (r z : ℝ) : H r (-z) = H r z :=
  DiplomEngine.heatKernel_neg r z

theorem H_continuous (r : ℝ) : Continuous (H r) :=
  DiplomEngine.heatKernel_continuous r

theorem H_integrable {r : ℝ} (hr : 0 < r) : Integrable (H r) :=
  DiplomEngine.heatKernel_integrable r hr

theorem H_integral_eq_one {r : ℝ} (hr : 0 < r) : ∫ z, H r z = 1 :=
  DiplomEngine.heatKernel_integral_eq_one r hr

theorem H_le_inv_sqrt {r : ℝ} (hr : 0 < r) (z : ℝ) :
    H r z ≤ 1 / Real.sqrt (4 * Real.pi * r) :=
  DiplomEngine.heatKernel_le_inv_sqrt r z hr

theorem H_hasDerivAt_x {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (H r) (-(z / (2 * r)) * H r z) z :=
  DiplomEngine.heatKernel_hasDerivAt_x r z hr

theorem H_hasDerivAt_t {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun s => H s z) ((z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) * H r z) r :=
  DiplomEngine.heatKernel_hasDerivAt_t r z hr

theorem mul_exp_neg_le_exp_neg_one (y : ℝ) :
    y * Real.exp (-y) ≤ Real.exp (-1) := by
  have h1 : y ≤ Real.exp (y - 1) := by
    have := Real.add_one_le_exp (y - 1)
    linarith
  have h2 : Real.exp (y - 1) * Real.exp (-y) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  calc y * Real.exp (-y)
      ≤ Real.exp (y - 1) * Real.exp (-y) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := h2

noncomputable def Dpow (j : ℕ) : ℝ :=
  if j = 0 then 1 else Real.sqrt ((4 * (j : ℝ) * Real.exp (-1)) ^ j)

theorem Dpow_nonneg (j : ℕ) : 0 ≤ Dpow j := by
  unfold Dpow
  split_ifs
  · norm_num
  · exact Real.sqrt_nonneg _

theorem abs_pow_mul_exp_neg_sq_le (j : ℕ) (u : ℝ) :
    |u| ^ j * Real.exp (-(u ^ 2) / 8) ≤ Dpow j := by
  by_cases hj : j = 0
  · subst hj
    simp only [Dpow, ↓reduceIte, pow_zero, one_mul, Real.exp_le_one_iff]
    have : 0 ≤ u ^ 2 / 8 := by positivity
    linarith
  · have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hy := mul_exp_neg_le_exp_neg_one (u ^ 2 / (4 * (j : ℝ)))
    have hmul : u ^ 2 * Real.exp (-(u ^ 2) / (4 * (j : ℝ))) ≤ 4 * (j : ℝ) * Real.exp (-1) := by
      have hne : (0 : ℝ) < 4 * (j : ℝ) := by positivity
      have h1 : (u ^ 2 / (4 * (j : ℝ))) * Real.exp (-(u ^ 2 / (4 * (j : ℝ)))) ≤ Real.exp (-1) := hy
      rw [show -(u ^ 2 / (4 * (j : ℝ))) = -(u ^ 2) / (4 * (j : ℝ)) by ring] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hne.le
      calc u ^ 2 * Real.exp (-(u ^ 2) / (4 * (j : ℝ)))
          = (4 * (j : ℝ)) * ((u ^ 2 / (4 * (j : ℝ))) * Real.exp (-(u ^ 2) / (4 * (j : ℝ)))) := by
            field_simp
        _ ≤ 4 * (j : ℝ) * Real.exp (-1) := by linarith
    have hpow : (u ^ 2 * Real.exp (-(u ^ 2) / (4 * (j : ℝ)))) ^ j ≤
        (4 * (j : ℝ) * Real.exp (-1)) ^ j :=
      pow_le_pow_left₀ (by positivity) hmul j
    have h1 : (u ^ 2) ^ j = (|u| ^ j) ^ 2 := by
      rw [← sq_abs u, ← pow_mul, mul_comm 2 j, pow_mul]
    have h2 : (Real.exp (-(u ^ 2) / (4 * (j : ℝ)))) ^ j = (Real.exp (-(u ^ 2) / 8)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      have hne : (j : ℝ) ≠ 0 := hjpos.ne'
      field_simp
      ring
    have hpow_eq : (u ^ 2 * Real.exp (-(u ^ 2) / (4 * (j : ℝ)))) ^ j =
        (|u| ^ j * Real.exp (-(u ^ 2) / 8)) ^ 2 := by
      rw [mul_pow, h1, h2, mul_pow]
    rw [hpow_eq] at hpow
    have hsq := Real.sqrt_le_sqrt hpow
    rw [Real.sqrt_sq (by positivity)] at hsq
    simpa [Dpow, hj] using hsq

theorem rpow_neg_mul_exp_neg_le {β d r : ℝ} (hβ : 0 < β) (hd : 0 < d) (hr : 0 < r) :
    r ^ (-β) * Real.exp (-(d ^ 2) / (16 * r)) ≤
      (32 * β / (Real.exp 1 * d ^ 2)) ^ β * Real.exp (-(d ^ 2) / (32 * r)) := by
  have hy := mul_exp_neg_le_exp_neg_one (d ^ 2 / (32 * β * r))
  have h1 : r⁻¹ * Real.exp (-(d ^ 2) / (32 * β * r)) ≤
      32 * β / (Real.exp 1 * d ^ 2) := by
    have hne : (0 : ℝ) < 32 * β / d ^ 2 := by positivity
    have h2 : (d ^ 2 / (32 * β * r)) * Real.exp (-(d ^ 2) / (32 * β * r)) ≤ Real.exp (-1) := by
      simpa [neg_div] using hy
    have h3 := mul_le_mul_of_nonneg_left h2 hne.le
    have hlhs : (32 * β / d ^ 2) * ((d ^ 2 / (32 * β * r)) * Real.exp (-(d ^ 2) / (32 * β * r))) =
        r⁻¹ * Real.exp (-(d ^ 2) / (32 * β * r)) := by
      field_simp
    have hrhs : (32 * β / d ^ 2) * Real.exp (-1) = 32 * β / (Real.exp 1 * d ^ 2) := by
      rw [Real.exp_neg]; field_simp
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) h1 hβ.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le] at hrpow
  rw [← Real.rpow_neg_one r, ← Real.rpow_mul hr.le, neg_one_mul] at hrpow
  rw [← Real.exp_mul] at hrpow
  have hexp_eq : Real.exp (-(d ^ 2) / (32 * β * r) * β) * Real.exp (-(d ^ 2) / (32 * r)) =
      Real.exp (-(d ^ 2) / (16 * r)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_right hrpow (Real.exp_pos (-(d ^ 2) / (32 * r))).le
  rw [mul_assoc, hexp_eq] at h4
  exact h4

theorem abs_pow_mul_exp_neg_sq_bound (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ 0, ∀ z : ℝ, |z| ^ k * Real.exp (-c * z ^ 2) ≤ C * Real.exp (-(c / 2) * z ^ 2) := by
  have hDp := Dpow_nonneg k
  refine ⟨Dpow k * (4 * c) ^ (-(k : ℝ) / 2), by positivity, fun z => ?_⟩
  have h1 := abs_pow_mul_exp_neg_sq_le k (Real.sqrt (4 * c) * z)
  have h2 : |Real.sqrt (4 * c) * z| ^ k = (Real.sqrt (4 * c)) ^ k * |z| ^ k := by
    rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : -((Real.sqrt (4 * c) * z) ^ 2) / 8 = -(c / 2) * z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [h2, h3] at h1
  have hspos : 0 < Real.sqrt (4 * c) := Real.sqrt_pos.mpr (by positivity)
  have hk : (Real.sqrt (4 * c)) ^ k = (Real.sqrt (4 * c)) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
  have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hspos k).le
  have h4 : |z| ^ k * Real.exp (-(c / 2) * z ^ 2) ≤ Dpow k * (Real.sqrt (4 * c)) ^ (-(k : ℝ)) := by
    calc |z| ^ k * Real.exp (-(c / 2) * z ^ 2)
        = (Real.sqrt (4 * c) ^ k * |z| ^ k * Real.exp (-(c / 2) * z ^ 2)) / Real.sqrt (4 * c) ^ k := by
          field_simp
      _ ≤ Dpow k / Real.sqrt (4 * c) ^ k := hdiv
      _ = Dpow k * (Real.sqrt (4 * c)) ^ (-(k : ℝ)) := by
          rw [div_eq_mul_inv, hk, ← Real.rpow_neg hspos.le]
  have h5 : (Real.sqrt (4 * c)) ^ (-(k : ℝ)) = (4 * c) ^ (-(k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [h5] at h4
  have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(c / 2) * z ^ 2)).le
  calc |z| ^ k * Real.exp (-c * z ^ 2)
      = (|z| ^ k * Real.exp (-(c / 2) * z ^ 2)) * Real.exp (-(c / 2) * z ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (Dpow k * (4 * c) ^ (-(k : ℝ) / 2)) * Real.exp (-(c / 2) * z ^ 2) := hmul

theorem tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ => z ^ k * Real.exp (-c * z ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := abs_pow_mul_exp_neg_sq_bound k hc
  have hexp : Tendsto (fun z : ℝ => C * Real.exp (-(c / 2) * z ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun z : ℝ => -(c / 2) * z ^ 2) atTop atBot := by
      have h1 : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact h1.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact mul_nonneg (pow_nonneg hz k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have := hbd z
    rwa [abs_of_nonneg hz] at this

theorem integrable_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ => z ^ k * Real.exp (-c * z ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  convert h using 1
  funext z
  rw [Real.rpow_natCast]

theorem integrable_abs_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ => |z| ^ k * Real.exp (-c * z ^ 2)) := by
  refine (integrable_pow_mul_exp_neg_sq k hc).abs.congr ?_
  filter_upwards with z
  simp only [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private theorem integral_even_of_antideriv {g F : ℝ → ℝ}
    (hg_int : Integrable g) (hg_even : ∀ z, g (-z) = g z)
    (hg_cont : Continuous g)
    (hF_deriv : ∀ z, HasDerivAt F (g z) z)
    {L : ℝ} (hF_lim : Tendsto F atTop (𝓝 L)) :
    ∫ z, g z = 2 * (L - F 0) := by
  have h1 : ∀ R : ℝ, 0 ≤ R → ∫ z in (-R)..R, g z = 2 * (F R - F 0) := by
    intro R _hR
    have hsplit : ∫ z in (-R)..R, g z =
        (∫ z in (-R)..0, g z) + (∫ z in (0 : ℝ)..R, g z) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hleft : ∫ z in (-R)..0, g z = ∫ z in (0 : ℝ)..R, g z := by
      have hc := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := R)
      simp only [neg_zero] at hc
      calc ∫ z in (-R)..0, g z = ∫ z in (0 : ℝ)..R, g (-z) := hc.symm
        _ = ∫ z in (0 : ℝ)..R, g z := by congr 1; funext z; exact hg_even z
    have hright : ∫ z in (0 : ℝ)..R, g z = F R - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
        (hg_cont.intervalIntegrable _ _)
    rw [hsplit, hleft, hright]
    ring
  have htend_rhs : Tendsto (fun R : ℝ => ∫ z in (-R)..R, g z) atTop (𝓝 (2 * (L - F 0))) := by
    have h2 : Tendsto (fun R : ℝ => 2 * (F R - F 0)) atTop (𝓝 (2 * (L - F 0))) :=
      tendsto_const_nhds.mul (hF_lim.sub tendsto_const_nhds)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (h1 R hR).symm
  have htend_int : Tendsto (fun R : ℝ => ∫ z in (-R)..R, g z) atTop (𝓝 (∫ z, g z)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  exact tendsto_nhds_unique htend_int htend_rhs

private theorem integral_zero_to_top_of_even_diff {g F : ℝ → ℝ}
    (hg_int : Integrable g) (hg_even : ∀ z, g (-z) = g z)
    (hg_cont : Continuous g)
    (hF_deriv : ∀ z, 0 < z → HasDerivAt F (g z) z)
    (hF_cont : Continuous F)
    {L : ℝ} (hF_lim : Tendsto F atTop (𝓝 L)) :
    ∫ z, g z = 2 * (L - F 0) := by
  have h1 : ∀ R : ℝ, 0 ≤ R → ∫ z in (-R)..R, g z = 2 * (F R - F 0) := by
    intro R hR
    by_cases hR0 : R = 0
    · subst hR0; simp
    · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hsplit : ∫ z in (-R)..R, g z =
          (∫ z in (-R)..0, g z) + (∫ z in (0 : ℝ)..R, g z) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
      have hleft : ∫ z in (-R)..0, g z = ∫ z in (0 : ℝ)..R, g z := by
        have hc := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := R)
        simp only [neg_zero] at hc
        calc ∫ z in (-R)..0, g z = ∫ z in (0 : ℝ)..R, g (-z) := hc.symm
          _ = ∫ z in (0 : ℝ)..R, g z := by congr 1; funext z; exact hg_even z
      have hright : ∫ z in (0 : ℝ)..R, g z = F R - F 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hRpos
        · exact fun x hx => hF_deriv x hx.1
        · exact hg_cont.intervalIntegrable _ _
        · exact hF_cont.continuousWithinAt
        · exact hF_cont.continuousWithinAt
      rw [hsplit, hleft, hright]
      ring
  have htend_rhs : Tendsto (fun R : ℝ => ∫ z in (-R)..R, g z) atTop (𝓝 (2 * (L - F 0))) := by
    have h2 : Tendsto (fun R : ℝ => 2 * (F R - F 0)) atTop (𝓝 (2 * (L - F 0))) :=
      tendsto_const_nhds.mul (hF_lim.sub tendsto_const_nhds)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (h1 R hR).symm
  have htend_int : Tendsto (fun R : ℝ => ∫ z in (-R)..R, g z) atTop (𝓝 (∫ z, g z)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  exact tendsto_nhds_unique htend_int htend_rhs

theorem H_integral_abs {r : ℝ} (hr : 0 < r) :
    ∫ z, |z| * H r z = 2 * Real.sqrt (r / Real.pi) := by
  let g : ℝ → ℝ := fun z => |z| * H r z
  let F : ℝ → ℝ := fun z => -(2 * r) * H r z
  have hg_int : Integrable g := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1
    funext z
    simp only [g, H_def, pow_one]
    ring_nf
  have hg_even : ∀ z, g (-z) = g z := fun z => by simp [g, abs_neg, H_neg]
  have hg_cont : Continuous g := continuous_abs.mul (H_continuous r)
  have hF_deriv : ∀ z, 0 < z → HasDerivAt F (g z) z := by
    intro z hz
    have hd := (H_hasDerivAt_x hr z).const_mul (-(2 * r))
    convert hd using 1
    simp only [g, abs_of_pos hz]
    field_simp
  have hF_cont : Continuous F := continuous_const.mul (H_continuous r)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hlim := tendsto_pow_mul_exp_neg_sq_atTop 0 (by positivity : (0 : ℝ) < 1 / (4 * r))
    have hlim2 := (hlim.div_const (Real.sqrt (4 * Real.pi * r))).const_mul (-(2 * r))
    convert hlim2 using 1
    · funext z
      simp only [F, H_def, pow_zero, one_mul]
      ring_nf
    · simp
  have hint := integral_zero_to_top_of_even_diff hg_int hg_even hg_cont hF_deriv hF_cont hF_lim
  rw [hint]
  simp only [F, H_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt (Real.pi * r) := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * (Real.pi * r) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hsq, Real.sqrt_div hr.le, Real.sqrt_mul Real.pi_pos.le]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem H_integral_sq {r : ℝ} (hr : 0 < r) :
    ∫ z, z ^ 2 * H r z = 2 * r := by
  let g : ℝ → ℝ := fun z => z ^ 2 * H r z - 2 * r * H r z
  let F : ℝ → ℝ := fun z => -(2 * r) * z * H r z
  have hz2_int : Integrable (fun z => z ^ 2 * H r z) := by
    have h := (integrable_pow_mul_exp_neg_sq 2 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1
    funext z
    simp only [H_def]
    ring_nf
  have hH_int : Integrable (fun z => 2 * r * H r z) := (H_integrable hr).const_mul (2 * r)
  have hg_int : Integrable g := hz2_int.sub hH_int
  have hg_even : ∀ z, g (-z) = g z := fun z => by simp [g, H_neg]
  have hg_cont : Continuous g :=
    ((continuous_pow 2).mul (H_continuous r)).sub (continuous_const.mul (H_continuous r))
  have hF_deriv : ∀ z, HasDerivAt F (g z) z := by
    intro z
    have hd1 : HasDerivAt (fun x => -(2 * r) * x) (-(2 * r)) z := by
      simpa using (hasDerivAt_id z).const_mul (-(2 * r))
    have hd := hd1.mul (H_hasDerivAt_x hr z)
    convert hd using 1
    simp only [g]
    field_simp
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hlim := tendsto_pow_mul_exp_neg_sq_atTop 1 (by positivity : (0 : ℝ) < 1 / (4 * r))
    have hlim2 := (hlim.div_const (Real.sqrt (4 * Real.pi * r))).const_mul (-(2 * r))
    convert hlim2 using 1
    · funext z
      simp only [F, H_def, pow_one]
      ring_nf
    · simp
  have hint := integral_even_of_antideriv hg_int hg_even hg_cont hF_deriv hF_lim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, mul_zero] at hint
  have hsub : ∫ z, g z = (∫ z, z ^ 2 * H r z) - ∫ z, 2 * r * H r z :=
    integral_sub hz2_int hH_int
  rw [hint] at hsub
  have hconst : ∫ z, 2 * r * H r z = 2 * r := by
    rw [integral_const_mul, H_integral_eq_one hr, mul_one]
  linarith

theorem H_integral_abs_cube {r : ℝ} (hr : 0 < r) :
    ∫ z, |z| ^ 3 * H r z = 8 * r * Real.sqrt r / Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun z => |z| ^ 3 * H r z
  let F : ℝ → ℝ := fun z => -(2 * r * z ^ 2 + 8 * r ^ 2) * H r z
  have hg_int : Integrable g := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 3 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    convert h using 1
    funext z
    simp only [g, H_def]
    ring_nf
  have hg_even : ∀ z, g (-z) = g z := fun z => by simp [g, abs_neg, H_neg]
  have hg_cont : Continuous g := (continuous_abs.pow 3).mul (H_continuous r)
  have hF_deriv : ∀ z, 0 < z → HasDerivAt F (g z) z := by
    intro z hz
    have hd1 : HasDerivAt (fun x : ℝ => -(2 * r * x ^ 2 + 8 * r ^ 2)) (-(4 * r * z)) z := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have hpoly := ((hsq.const_mul (2 * r)).add_const (8 * r ^ 2)).neg
      convert hpoly using 1; ring
    have hd := hd1.mul (H_hasDerivAt_x hr z)
    convert hd using 1
    simp only [g, abs_of_pos hz]
    field_simp
    ring
  have hF_cont : Continuous F :=
    (((continuous_const.mul (continuous_pow 2)).add continuous_const).neg).mul (H_continuous r)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h2 := tendsto_pow_mul_exp_neg_sq_atTop 2 (by positivity : (0 : ℝ) < 1 / (4 * r))
    have h0 := tendsto_pow_mul_exp_neg_sq_atTop 0 (by positivity : (0 : ℝ) < 1 / (4 * r))
    have h2' := (h2.div_const (Real.sqrt (4 * Real.pi * r))).const_mul (-(2 * r))
    have h0' := (h0.div_const (Real.sqrt (4 * Real.pi * r))).const_mul (-(8 * r ^ 2))
    have hsum := h2'.add h0'
    convert hsum using 1
    · funext z
      simp only [F, H_def, pow_zero, one_mul]
      ring_nf
    · simp
  have hint := integral_zero_to_top_of_even_diff hg_int hg_even hg_cont hF_deriv hF_cont hF_lim
  rw [hint]
  simp only [F, H_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, neg_zero, zero_div, Real.exp_zero, zero_sub]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt (Real.pi * r) := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * (Real.pi * r) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hsq, Real.sqrt_mul Real.pi_pos.le]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt hr.le]

noncomputable def H1 (r z : ℝ) : ℝ := -(z / (2 * r)) * H r z
noncomputable def H2 (r z : ℝ) : ℝ := (z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) * H r z
noncomputable def H3 (r z : ℝ) : ℝ := (3 * z / (4 * r ^ 2) - z ^ 3 / (8 * r ^ 3)) * H r z

theorem H_hasDerivAt_x1 {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (H r) (H1 r z) z := H_hasDerivAt_x hr z

theorem H_hasDerivAt_x2 {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (H1 r) (H2 r z) z :=
  DiplomEngine.heatKernel_hasDerivAt_xx r z hr

theorem H_hasDerivAt_x3 {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (H2 r) (H3 r z) z := by
  have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) (z / (2 * r ^ 2)) z := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have h1 := (hsq.div_const (4 * r ^ 2)).sub_const (1 / (2 * r))
    convert h1 using 1; ring
  have hd := hd1.mul (H_hasDerivAt_x hr z)
  convert hd using 1
  · funext x; simp only [H2, Pi.mul_apply]
  · simp only [H3, H]
    field_simp
    ring

theorem H1_hasDerivAt_r {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun s => H1 s z) (H3 r z) r := by
  have h1 : HasDerivAt (fun s : ℝ => -(z / (2 * s))) (z / (2 * r ^ 2)) r := by
    have h2 : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 r := by
      simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
    have hq := ((hasDerivAt_const (x := r) z).div h2 (by positivity)).neg
    convert hq using 1
    ring
  have hd := h1.mul (H_hasDerivAt_t hr z)
  convert! hd using 1
  simp only [H, H3]
  field_simp
  ring

theorem H_L1_eq {r : ℝ} (hr : 0 < r) : ∫ z, |H r z| = 1 :=
  DiplomEngine.abs_heatKernel_integral_self r hr

theorem H1_integrable {r : ℝ} (hr : 0 < r) : Integrable (H1 r) := by
  have h := (integrable_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).const_mul
    (-(1 / (2 * r * Real.sqrt (4 * Real.pi * r))))
  convert h using 1
  funext z
  simp only [H1, H_def, pow_one]
  ring_nf

theorem H1_L1_eq {r : ℝ} (hr : 0 < r) :
    ∫ z, |H1 r z| = 1 / Real.sqrt (Real.pi * r) := by
  have heq : (fun z => |H1 r z|) = fun z => (1 / (2 * r)) * (|z| * H r z) := by
    funext z
    simp only [H1, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * r),
      abs_of_nonneg (H_nonneg hr z)]
    ring
  rw [heq, integral_const_mul, H_integral_abs hr, Real.sqrt_div hr.le, Real.sqrt_mul Real.pi_pos.le]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt hr.le]

theorem H2_integrable {r : ℝ} (hr : 0 < r) : Integrable (H2 r) := by
  have h2 := (integrable_pow_mul_exp_neg_sq 2 (by positivity : (0 : ℝ) < 1 / (4 * r))).const_mul
    (1 / (4 * r ^ 2 * Real.sqrt (4 * Real.pi * r)))
  have h0 := (H_integrable hr).const_mul (-(1 / (2 * r)))
  convert h2.add h0 using 1
  funext z
  simp only [H2, H_def, Pi.add_apply]
  ring_nf

theorem H2_L1_le {r : ℝ} (hr : 0 < r) :
    ∫ z, |H2 r z| ≤ 1 / r := by
  have hle : ∀ z, |H2 r z| ≤ (1 / (4 * r ^ 2)) * (z ^ 2 * H r z) + (1 / (2 * r)) * H r z := by
    intro z
    have hH := H_nonneg hr z
    simp only [H2, abs_mul, abs_of_nonneg hH]
    have htri : |z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)| ≤ z ^ 2 / (4 * r ^ 2) + 1 / (2 * r) := by
      calc |z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)|
          ≤ |z ^ 2 / (4 * r ^ 2)| + |1 / (2 * r)| := abs_sub _ _
        _ = z ^ 2 / (4 * r ^ 2) + 1 / (2 * r) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc |z ^ 2 / (4 * r ^ 2) - 1 / (2 * r)| * H r z
        ≤ (z ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * H r z := mul_le_mul_of_nonneg_right htri hH
      _ = 1 / (4 * r ^ 2) * (z ^ 2 * H r z) + 1 / (2 * r) * H r z := by ring
  have hz2_int : Integrable (fun z => (1 / (4 * r ^ 2)) * (z ^ 2 * H r z)) := by
    have h := (integrable_pow_mul_exp_neg_sq 2 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    refine (h.congr ?_).const_mul (1 / (4 * r ^ 2))
    filter_upwards with z
    simp only [H_def]; ring_nf
  have h0_int : Integrable (fun z => (1 / (2 * r)) * H r z) := (H_integrable hr).const_mul _
  have hint := integral_mono (H2_integrable hr).abs (hz2_int.add h0_int) hle
  have hadd := integral_add hz2_int h0_int
  simp only [Pi.add_apply] at hint
  rw [hadd, integral_const_mul, integral_const_mul, H_integral_sq hr, H_integral_eq_one hr] at hint
  have hcalc : (1 / (4 * r ^ 2)) * (2 * r) + (1 / (2 * r)) * 1 = 1 / r := by
    field_simp; ring
  linarith

theorem H3_integrable {r : ℝ} (hr : 0 < r) : Integrable (H3 r) := by
  have h1 := (integrable_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).const_mul
    (3 / (4 * r ^ 2 * Real.sqrt (4 * Real.pi * r)))
  have h3 := (integrable_pow_mul_exp_neg_sq 3 (by positivity : (0 : ℝ) < 1 / (4 * r))).const_mul
    (-(1 / (8 * r ^ 3 * Real.sqrt (4 * Real.pi * r))))
  convert h1.add h3 using 1
  funext z
  simp only [H3, H_def, Pi.add_apply, pow_one]
  ring_nf

theorem H3_L1_le {r : ℝ} (hr : 0 < r) :
    ∫ z, |H3 r z| ≤ 5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r) := by
  have hle : ∀ z, |H3 r z| ≤
      (3 / (4 * r ^ 2)) * (|z| * H r z) + (1 / (8 * r ^ 3)) * (|z| ^ 3 * H r z) := by
    intro z
    have hH := H_nonneg hr z
    simp only [H3, abs_mul, abs_of_nonneg hH]
    have htri : |3 * z / (4 * r ^ 2) - z ^ 3 / (8 * r ^ 3)| ≤
        3 * |z| / (4 * r ^ 2) + |z| ^ 3 / (8 * r ^ 3) := by
      calc |3 * z / (4 * r ^ 2) - z ^ 3 / (8 * r ^ 3)|
          ≤ |3 * z / (4 * r ^ 2)| + |z ^ 3 / (8 * r ^ 3)| := abs_sub _ _
        _ = 3 * |z| / (4 * r ^ 2) + |z| ^ 3 / (8 * r ^ 3) := by
            rw [abs_div, abs_div, abs_mul, abs_pow,
              abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (by positivity : 0 < 4 * r ^ 2),
              abs_of_pos (by positivity : 0 < 8 * r ^ 3)]
    calc |3 * z / (4 * r ^ 2) - z ^ 3 / (8 * r ^ 3)| * H r z
        ≤ (3 * |z| / (4 * r ^ 2) + |z| ^ 3 / (8 * r ^ 3)) * H r z :=
          mul_le_mul_of_nonneg_right htri hH
      _ = 3 / (4 * r ^ 2) * (|z| * H r z) + 1 / (8 * r ^ 3) * (|z| ^ 3 * H r z) := by ring
  have h1_int : Integrable (fun z => (3 / (4 * r ^ 2)) * (|z| * H r z)) := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 1 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    refine (h.congr ?_).const_mul (3 / (4 * r ^ 2))
    filter_upwards with z
    simp only [H_def, pow_one]; ring_nf
  have h3_int : Integrable (fun z => (1 / (8 * r ^ 3)) * (|z| ^ 3 * H r z)) := by
    have h := (integrable_abs_pow_mul_exp_neg_sq 3 (by positivity : (0 : ℝ) < 1 / (4 * r))).div_const
      (Real.sqrt (4 * Real.pi * r))
    refine (h.congr ?_).const_mul (1 / (8 * r ^ 3))
    filter_upwards with z
    simp only [H_def]; ring_nf
  have hint := integral_mono (H3_integrable hr).abs (h1_int.add h3_int) hle
  have hadd := integral_add h1_int h3_int
  simp only [Pi.add_apply] at hint
  rw [hadd, integral_const_mul, integral_const_mul,
    H_integral_abs hr, H_integral_abs_cube hr, Real.sqrt_div hr.le] at hint
  have hcalc : (3 / (4 * r ^ 2)) * (2 * (Real.sqrt r / Real.sqrt Real.pi)) +
      (1 / (8 * r ^ 3)) * (8 * r * Real.sqrt r / Real.sqrt Real.pi) =
      5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r) := by
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  linarith

end Rev129PeriodicTransmission
