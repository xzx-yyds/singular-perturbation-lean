import SingularPerturbation.Rev129D2GaussianBase

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace Rev129PeriodicTransmission

noncomputable def hermiteP : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.derivative (hermiteP m) -
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X * hermiteP m

theorem hermiteP_one : hermiteP 1 = -Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
  simp [hermiteP]

theorem hermiteP_two :
    hermiteP 2 = Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  have h2 : hermiteP 2 = hermiteP (1 + 1) := rfl
  rw [h2, hermiteP, hermiteP_one]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_neg, Polynomial.derivative_C,
    neg_zero, zero_mul, Polynomial.derivative_X, mul_one, zero_add]
  have hc : Polynomial.C (1 / 2 : ℝ) ^ 2 = Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_pow]; norm_num
  linear_combination Polynomial.X ^ 2 * hc

theorem hermiteP_three :
    hermiteP 3 = Polynomial.C (3 / 4 : ℝ) * Polynomial.X -
      Polynomial.C (1 / 8 : ℝ) * Polynomial.X ^ 3 := by
  have h3 : hermiteP 3 = hermiteP (2 + 1) := rfl
  rw [h3, hermiteP, hermiteP_two]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.C_ofNat]
  have hc1 : Polynomial.C (1 / 4 : ℝ) * (2 : Polynomial ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) =
      Polynomial.C (3 / 4 : ℝ) := by
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul, ← Polynomial.C_mul,
      ← Polynomial.C_add]; norm_num
  have hc2 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 8 : ℝ) := by
    rw [← Polynomial.C_mul]; norm_num
  linear_combination Polynomial.X * hc1 - Polynomial.X ^ 3 * hc2

theorem hermiteP_ode (m : ℕ) :
    Polynomial.derivative (Polynomial.derivative (hermiteP m)) -
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X * Polynomial.derivative (hermiteP m) +
      Polynomial.C ((m : ℝ) / 2) * hermiteP m = 0 := by
  induction m with
  | zero => simp [hermiteP]
  | succ m ih =>
    set p := hermiteP m
    have h1 : hermiteP (m + 1) = Polynomial.derivative p - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p := rfl
    rw [h1]
    have hd1 : Polynomial.derivative (Polynomial.derivative p - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p) =
        Polynomial.derivative (Polynomial.derivative p) -
          Polynomial.C (1 / 2 : ℝ) * p -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X * Polynomial.derivative p := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X, mul_one]
      ring
    have hdih := congrArg Polynomial.derivative ih
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_zero] at hdih
    have hcast : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
    rw [hd1]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one]
    rw [hcast, Polynomial.C_add]
    linear_combination hdih - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * ih

noncomputable def Hderiv (m : ℕ) (r z : ℝ) : ℝ :=
  r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi) *
    (hermiteP m).eval (z / Real.sqrt r) * Real.exp (-(z ^ 2) / (4 * r))

theorem Hderiv_zero {r : ℝ} (hr : 0 < r) (z : ℝ) : Hderiv 0 r z = H r z := by
  simp only [Hderiv, H_def, hermiteP, Polynomial.eval_one, mul_one, Nat.cast_zero, zero_add]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt Real.pi * Real.sqrt r := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * Real.pi * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq, show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem Hderiv_one {r : ℝ} (hr : 0 < r) (z : ℝ) : Hderiv 1 r z = H1 r z := by
  simp only [Hderiv, H1, H_def, hermiteP_one, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt Real.pi * Real.sqrt r := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * Real.pi * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq, show -((1 : ℝ) + 1) / 2 = -1 by ring, Real.rpow_neg_one]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  field_simp

theorem Hderiv_two {r : ℝ} (hr : 0 < r) (z : ℝ) : Hderiv 2 r z = H2 r z := by
  simp only [Hderiv, H2, H_def, hermiteP_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt Real.pi * Real.sqrt r := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * Real.pi * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq, show -((2 : ℝ) + 1) / 2 = -(1 + 1 / 2 : ℝ) by ring,
    Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]

theorem Hderiv_three {r : ℝ} (hr : 0 < r) (z : ℝ) : Hderiv 3 r z = H3 r z := by
  simp only [Hderiv, H3, H_def, hermiteP_three, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]
  have hsq : Real.sqrt (4 * Real.pi * r) = 2 * Real.sqrt Real.pi * Real.sqrt r := by
    rw [show 4 * Real.pi * r = 2 ^ 2 * Real.pi * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq, show -((3 : ℝ) + 1) / 2 = (-2 : ℝ) by ring,
    Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem Hderiv_hasDerivAt_x (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (Hderiv m r) (Hderiv (m + 1) r z) z := by
  let c : ℝ := r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi)
  have hP : HasDerivAt (fun x : ℝ => (hermiteP m).eval (x / Real.sqrt r))
      ((Polynomial.derivative (hermiteP m)).eval (z / Real.sqrt r) * (1 / Real.sqrt r)) z := by
    simpa [Function.comp_def, one_div] using
      ((hermiteP m).hasDerivAt (z / Real.sqrt r)).comp z ((hasDerivAt_id z).div_const (Real.sqrt r))
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * r)))
      ((-(2 * z) / (4 * r)) * Real.exp (-(z ^ 2) / (4 * r))) z := by
    have hinner : HasDerivAt (fun x : ℝ => -(x ^ 2) / (4 * r)) (-(2 * z) / (4 * r)) z := by
      convert ((hasDerivAt_pow 2 z).neg.div_const (4 * r)) using 1
      norm_num
    have hex := hinner.exp
    convert hex using 1; ring
  have hmul := (hP.mul hE).const_mul c
  unfold Hderiv
  convert hmul using 1
  · funext y; simp only [c, Pi.mul_apply]; ring
  · have hpow : r ^ (-((m + 1 : ℕ) + 1 : ℝ) / 2) = r ^ (-(m + 1 : ℝ) / 2) * (1 / Real.sqrt r) := by
      rw [show -((m + 1 : ℕ) + 1 : ℝ) / 2 = (-(m + 1 : ℝ) / 2) + (-(1 / 2 : ℝ)) by push_cast; ring,
        Real.rpow_add hr, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, one_div]
    simp only [c, hermiteP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [hpow]
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    field_simp
    ring_nf
    rw [Real.sq_sqrt hr.le]
    ring

theorem Hderiv_hasDerivAt_r (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun s => Hderiv m s z) (Hderiv (m + 2) r z) r := by
  have hrpow : HasDerivAt (fun s : ℝ => s ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi))
      ((-(m + 1 : ℝ) / 2) * r ^ (-(m + 1 : ℝ) / 2 - 1) / (2 * Real.sqrt Real.pi)) r :=
    (Real.hasDerivAt_rpow_const (p := -(m + 1 : ℝ) / 2) (x := r) (Or.inl hr.ne')).div_const _
  have hsqrt : HasDerivAt (fun s : ℝ => z / Real.sqrt s)
      (-(z / (2 * r * Real.sqrt r))) r := by
    have hs := Real.hasDerivAt_sqrt hr.ne'
    have hdiv := (hasDerivAt_const (x := r) z).div hs (Real.sqrt_pos.mpr hr).ne'
    convert hdiv using 1
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  have hP : HasDerivAt (fun s : ℝ => (hermiteP m).eval (z / Real.sqrt s))
      ((Polynomial.derivative (hermiteP m)).eval (z / Real.sqrt r) *
        (-(z / (2 * r * Real.sqrt r)))) r := by
    simpa [Function.comp_def] using ((hermiteP m).hasDerivAt (z / Real.sqrt r)).comp r hsqrt
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-(z ^ 2) / (4 * s)))
      ((z ^ 2 / (4 * r ^ 2)) * Real.exp (-(z ^ 2) / (4 * r))) r := by
    have h4 : HasDerivAt (fun s : ℝ => (4 : ℝ) * s) 4 r := by
      simpa using (hasDerivAt_id r).const_mul (4 : ℝ)
    have hq : HasDerivAt (fun s : ℝ => -(z ^ 2) / (4 * s)) (z ^ 2 / (4 * r ^ 2)) r := by
      convert (hasDerivAt_const (x := r) (-(z ^ 2))).div h4 (by positivity) using 1
      field_simp; ring
    have he := hq.exp
    convert he using 1; ring
  have htot := (hrpow.mul hP).mul hE
  change HasDerivAt (fun s => (s ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi) *
    (hermiteP m).eval (z / Real.sqrt s)) * Real.exp (-(z ^ 2) / (4 * s))) _ r
  convert htot using 1
  have hode := congrArg (Polynomial.eval (z / Real.sqrt r)) (hermiteP_ode m)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hm2 : (hermiteP (m + 2)).eval (z / Real.sqrt r) =
      (Polynomial.derivative (Polynomial.derivative (hermiteP m))).eval (z / Real.sqrt r) -
        (z / Real.sqrt r) * (Polynomial.derivative (hermiteP m)).eval (z / Real.sqrt r) -
        (1 / 2 : ℝ) * (hermiteP m).eval (z / Real.sqrt r) +
        ((z / Real.sqrt r) ^ 2 / 4) * (hermiteP m).eval (z / Real.sqrt r) := by
    have hrec : hermiteP (m + 2) =
        Polynomial.derivative (Polynomial.derivative (hermiteP m) -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X * hermiteP m) -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X *
          (Polynomial.derivative (hermiteP m) -
            Polynomial.C (1 / 2 : ℝ) * Polynomial.X * hermiteP m) := rfl
    rw [hrec]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hrpow_id : r ^ (-((m + 2 : ℕ) + 1 : ℝ) / 2) = r ^ (-(m + 1 : ℝ) / 2 - 1) := by
    congr 1; push_cast; ring
  have hrpow_id2 : r ^ (-(m + 1 : ℝ) / 2) = r * r ^ (-(m + 1 : ℝ) / 2 - 1) := by
    rw [show -(m + 1 : ℝ) / 2 = (-(m + 1 : ℝ) / 2 - 1) + 1 by ring, Real.rpow_add hr,
      Real.rpow_one]
    ring
  simp only [Hderiv]
  change r ^ (-((m + 2 : ℕ) + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi) *
      (hermiteP (m + 2)).eval (z / Real.sqrt r) * Real.exp (-(z ^ 2) / (4 * r)) =
    (-(m + 1 : ℝ) / 2 * r ^ (-(m + 1 : ℝ) / 2 - 1) / (2 * Real.sqrt Real.pi) *
        (hermiteP m).eval (z / Real.sqrt r) +
        r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi) *
          ((Polynomial.derivative (hermiteP m)).eval (z / Real.sqrt r) * -(z / (2 * r * Real.sqrt r)))) *
      Real.exp (-(z ^ 2) / (4 * r)) +
    r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi) * (hermiteP m).eval (z / Real.sqrt r) *
      (z ^ 2 / (4 * r ^ 2) * Real.exp (-(z ^ 2) / (4 * r)))
  rw [hm2, hrpow_id, hrpow_id2]
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hPi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  set P0 := (hermiteP m).eval (z / Real.sqrt r)
  set P1 := (Polynomial.derivative (hermiteP m)).eval (z / Real.sqrt r)
  set P2 := (Polynomial.derivative (Polynomial.derivative (hermiteP m))).eval (z / Real.sqrt r)
  set R0 := r ^ (-(m + 1 : ℝ) / 2 - 1)
  set E0 := Real.exp (-(z ^ 2) / (4 * r))
  have hzw : z / Real.sqrt r * Real.sqrt r = z := div_mul_cancel₀ z hrp.ne'
  have hz2 : (z / Real.sqrt r) ^ 2 = z ^ 2 / r := by rw [div_pow, hsq]
  rw [hz2]
  have hode' : P2 * Real.sqrt r - 1 / 2 * z * P1 + (m : ℝ) / 2 * (Real.sqrt r * P0) = 0 := by
    have hmul := congrArg (· * Real.sqrt r) hode
    simp only [zero_mul] at hmul
    linear_combination hmul + (1 / 2 * P1) * hzw
  field_simp
  linear_combination 8 * R0 * r * E0 * hode'

theorem Hderiv_continuousOn (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => Hderiv m p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold Hderiv
  refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.div ?_ continuousOn_const ?_) ?_) ?_
  · exact ContinuousOn.rpow_const continuous_fst.continuousOn (fun p hp => Or.inl hp.1.ne')
  · intro _ _; positivity
  · refine (hermiteP m).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
    exact continuous_snd.continuousOn.div
      (continuous_fst.sqrt.continuousOn) (fun p hp => (Real.sqrt_pos.mpr hp.1).ne')
  · refine ContinuousOn.rexp ?_
    exact (continuous_snd.pow 2).neg.continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn
      (fun p hp => (show (0 : ℝ) < 4 * p.1 by have h := hp.1; dsimp [Ioi] at h; linarith).ne')

noncomputable def Dconst (m : ℕ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) *
    ∑ j ∈ (hermiteP m).support, |(hermiteP m).coeff j| * Dpow j

theorem Dconst_nonneg (m : ℕ) : 0 ≤ Dconst m := by
  unfold Dconst
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Dpow_nonneg j))

noncomputable def Cconst (m : ℕ) : ℝ :=
  if m = 0 then 1
  else if m = 1 then 1 / Real.sqrt Real.pi
  else if m = 2 then 1
  else if m = 3 then 5 / (2 * Real.sqrt Real.pi)
  else Real.sqrt (8 * Real.pi) * Dconst m

theorem Cconst_nonneg (m : ℕ) : 0 ≤ Cconst m := by
  unfold Cconst
  have hD := Dconst_nonneg m
  split_ifs <;> positivity

theorem Hderiv_pointwise_bound (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |Hderiv m r z| ≤ Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(z ^ 2) / (8 * r)) := by
  unfold Hderiv Dconst
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hr.le _),
    abs_of_pos (by positivity : 0 < 2 * Real.sqrt Real.pi), abs_of_pos (Real.exp_pos _)]
  have hsum : |(hermiteP m).eval (z / Real.sqrt r)| * Real.exp (-(z ^ 2) / (8 * r)) ≤
      ∑ j ∈ (hermiteP m).support, |(hermiteP m).coeff j| * Dpow j := by
    rw [Polynomial.eval_eq_sum]
    have htri : |∑ j ∈ (hermiteP m).support, (hermiteP m).coeff j * (z / Real.sqrt r) ^ j| ≤
        ∑ j ∈ (hermiteP m).support, |(hermiteP m).coeff j| * |z / Real.sqrt r| ^ j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_mul, abs_pow]
    have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (-(z ^ 2) / (8 * r))).le
    rw [Finset.sum_mul] at hmul
    refine hmul.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hbd := abs_pow_mul_exp_neg_sq_le j (z / Real.sqrt r)
    have hsq : -((z / Real.sqrt r) ^ 2) / 8 = -(z ^ 2) / (8 * r) := by
      rw [div_pow, Real.sq_sqrt hr.le]; ring
    rwa [hsq] at hbd
  have hexp_split : Real.exp (-(z ^ 2) / (4 * r)) =
      Real.exp (-(z ^ 2) / (8 * r)) * Real.exp (-(z ^ 2) / (8 * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have h1 := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(z ^ 2) / (8 * r))).le
  calc (r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi)) *
          |(hermiteP m).eval (z / Real.sqrt r)| *
          (Real.exp (-(z ^ 2) / (8 * r)) * Real.exp (-(z ^ 2) / (8 * r)))
      = (r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi)) *
          (|(hermiteP m).eval (z / Real.sqrt r)| * Real.exp (-(z ^ 2) / (8 * r))) *
          Real.exp (-(z ^ 2) / (8 * r)) := by ring
    _ ≤ (r ^ (-(m + 1 : ℝ) / 2) / (2 * Real.sqrt Real.pi)) *
          (∑ j ∈ (hermiteP m).support, |(hermiteP m).coeff j| * Dpow j) *
          Real.exp (-(z ^ 2) / (8 * r)) := h2
    _ = ((1 / (2 * Real.sqrt Real.pi)) *
          ∑ j ∈ (hermiteP m).support, |(hermiteP m).coeff j| * Dpow j) *
          r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(z ^ 2) / (8 * r)) := by ring

theorem Hderiv_integrable (m : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (Hderiv m r) := by
  have hD := Dconst_nonneg m
  have hdom := (integrable_pow_mul_exp_neg_sq 0 (by positivity : (0 : ℝ) < 1 / (8 * r))).const_mul
    (Dconst m * r ^ (-(m + 1 : ℝ) / 2))
  refine hdom.mono ?_ ?_
  · have hcont : Continuous (Hderiv m r) :=
      (Hderiv_continuousOn m).comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨hr, trivial⟩)
    exact hcont.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hbd := Hderiv_pointwise_bound m hr z
    convert hbd using 1
    ring

theorem Hderiv_L1_bound (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ z, |Hderiv m r z| ≤ Cconst m * r ^ (-(m : ℝ) / 2) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Cconst, ↓reduceIte, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    rw [show (fun z => |Hderiv 0 r z|) = fun z => |H r z| from funext fun z => by rw [Hderiv_zero hr z],
      H_L1_eq hr]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Cconst, one_ne_zero, ↓reduceIte, Nat.cast_one]
    rw [show (fun z => |Hderiv 1 r z|) = fun z => |H1 r z| from funext fun z => by rw [Hderiv_one hr z],
      H1_L1_eq hr, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le]
    have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    apply le_of_eq; field_simp
  by_cases hm2 : m = 2
  · subst hm2
    simp only [Cconst, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat]
    rw [show (fun z => |Hderiv 2 r z|) = fun z => |H2 r z| from funext fun z => by rw [Hderiv_two hr z],
      show -((2 : ℝ)) / 2 = -1 by ring, Real.rpow_neg_one, one_mul, ← one_div]
    exact H2_L1_le hr
  by_cases hm3 : m = 3
  · subst hm3
    simp only [Cconst, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat]
    rw [show (fun z => |Hderiv 3 r z|) = fun z => |H3 r z| from funext fun z => by rw [Hderiv_three hr z]]
    refine (H3_L1_le hr).trans_eq ?_
    rw [show -((3 : ℝ)) / 2 = -(1 + 1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_add hr,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    field_simp
  have hC : Cconst m = Real.sqrt (8 * Real.pi) * Dconst m := by
    simp [Cconst, hm0, hm1, hm2, hm3]
  rw [hC]
  have hD := Dconst_nonneg m
  have hdom : Integrable (fun z => Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(z ^ 2) / (8 * r))) := by
    have h := (integrable_pow_mul_exp_neg_sq 0 (by positivity : (0 : ℝ) < 1 / (8 * r))).const_mul
      (Dconst m * r ^ (-(m + 1 : ℝ) / 2))
    have heq : (fun z => Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (z ^ 0 * Real.exp (-(1 / (8 * r)) * z ^ 2))) =
        fun z => Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(z ^ 2) / (8 * r)) := by
      funext z; simp only [pow_zero, one_mul]; congr 2; ring
    rwa [← heq]
  have hint := integral_mono (Hderiv_integrable m hr).abs hdom (Hderiv_pointwise_bound m hr)
  have hexp_int : ∫ z : ℝ, Real.exp (-(z ^ 2) / (8 * r)) = Real.sqrt (8 * Real.pi * r) := by
    have h1 := H_integral_eq_one (r := 2 * r) (by positivity)
    have heq : (fun z => H (2 * r) z) =
        fun z => Real.exp (-(z ^ 2) / (8 * r)) / Real.sqrt (8 * Real.pi * r) := by
      funext z; simp only [H_def]; congr 2 <;> ring
    rw [heq, integral_div, div_eq_one_iff_eq (Real.sqrt_pos.mpr (by positivity)).ne'] at h1
    exact h1
  rw [integral_const_mul, hexp_int] at hint
  refine hint.trans_eq ?_
  rw [show 8 * Real.pi * r = (8 * Real.pi) * r by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow r]
  have hrpow : r ^ (-(m + 1 : ℝ) / 2) * r ^ (1 / 2 : ℝ) = r ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  calc Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (Real.sqrt (8 * Real.pi) * r ^ (1 / 2 : ℝ))
      = Real.sqrt (8 * Real.pi) * Dconst m * (r ^ (-(m + 1 : ℝ) / 2) * r ^ (1 / 2 : ℝ)) := by ring
    _ = Real.sqrt (8 * Real.pi) * Dconst m * r ^ (-(m : ℝ) / 2) := by rw [hrpow]

theorem Hderiv_tail_bound (m : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∫ z in {z : ℝ | d ≤ |z|}, |Hderiv m r z| ≤
      4 * Real.sqrt Real.pi * Dconst m * r ^ (-(m : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) := by
  let S : Set ℝ := {z : ℝ | d ≤ |z|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hD := Dconst_nonneg m
  have hbd : ∀ z ∈ S, |Hderiv m r z| ≤
      Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) *
        Real.exp (-(z ^ 2) / (16 * r)) := by
    intro z hz
    have h1 := Hderiv_pointwise_bound m hr z
    have hz2 : d ^ 2 ≤ z ^ 2 := by
      have hz' : d ≤ |z| := hz
      have hsq : d ^ 2 ≤ |z| ^ 2 := sq_le_sq' (by linarith) hz'
      simpa [sq_abs] using hsq
    have hexp : Real.exp (-(z ^ 2) / (16 * r)) ≤ Real.exp (-(d ^ 2) / (16 * r)) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (neg_le_neg hz2) (by positivity)
    have hsplit : Real.exp (-(z ^ 2) / (8 * r)) =
        Real.exp (-(z ^ 2) / (16 * r)) * Real.exp (-(z ^ 2) / (16 * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at h1
    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(z ^ 2) / (16 * r))).le
    calc Dconst m * r ^ (-(m + 1 : ℝ) / 2) *
            (Real.exp (-(z ^ 2) / (16 * r)) * Real.exp (-(z ^ 2) / (16 * r)))
        ≤ Dconst m * r ^ (-(m + 1 : ℝ) / 2) *
            (Real.exp (-(d ^ 2) / (16 * r)) * Real.exp (-(z ^ 2) / (16 * r))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hdom_all : Integrable (fun z : ℝ =>
      Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) *
        Real.exp (-(z ^ 2) / (16 * r))) := by
    have h := (integrable_pow_mul_exp_neg_sq 0 (by positivity : (0 : ℝ) < 1 / (16 * r))).const_mul
      (Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)))
    have heq : (fun z : ℝ =>
        Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) *
          (z ^ 0 * Real.exp (-(1 / (16 * r)) * z ^ 2))) =
        fun z : ℝ =>
          Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) *
            Real.exp (-(z ^ 2) / (16 * r)) := by
      funext z; simp only [pow_zero, one_mul]; congr 2; ring
    rwa [← heq]
  have h1 := setIntegral_mono_on (Hderiv_integrable m hr).abs.integrableOn hdom_all.integrableOn hS hbd
  have h2 := setIntegral_le_integral (s := S) hdom_all (by filter_upwards with z; positivity)
  have hexp_int : ∫ z : ℝ, Real.exp (-(z ^ 2) / (16 * r)) = Real.sqrt (16 * Real.pi * r) := by
    have h := H_integral_eq_one (r := 4 * r) (by positivity)
    have heq : (fun z => H (4 * r) z) =
        fun z => Real.exp (-(z ^ 2) / (16 * r)) / Real.sqrt (16 * Real.pi * r) := by
      funext z; simp only [H_def]; congr 2 <;> ring
    rw [heq, integral_div, div_eq_one_iff_eq (Real.sqrt_pos.mpr (by positivity)).ne'] at h
    exact h
  have htot := h1.trans h2
  rw [integral_const_mul, hexp_int] at htot
  refine htot.trans_eq ?_
  rw [show 16 * Real.pi * r = 4 ^ 2 * Real.pi * r by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow r]
  have hrpow : r ^ (-(m + 1 : ℝ) / 2) * r ^ (1 / 2 : ℝ) = r ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  calc Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) *
          (4 * Real.sqrt Real.pi * r ^ (1 / 2 : ℝ))
      = 4 * Real.sqrt Real.pi * Dconst m * (r ^ (-(m + 1 : ℝ) / 2) * r ^ (1 / 2 : ℝ)) *
          Real.exp (-(d ^ 2) / (16 * r)) := by ring
    _ = 4 * Real.sqrt Real.pi * Dconst m * r ^ (-(m : ℝ) / 2) *
          Real.exp (-(d ^ 2) / (16 * r)) := by rw [hrpow]

end Rev129PeriodicTransmission
