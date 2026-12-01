import SingularPerturbation.MathlibBridge

open Real
noncomputable def reg (b : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ x => b x
  | n + 1 => fun ε x => reg b n ε x + ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b x)
lemma reg_diff (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (n : ℕ) (ε : ℝ) : Differentiable ℝ (reg b n ε) := by
  induction n with
  | zero => simpa [reg] using hb 0
  | succ n ih =>
      have h1 : Differentiable ℝ
          (fun x => (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b x) :=
        (hb (n + 1)).const_mul ((-1 : ℝ) ^ (n + 1))
      have hterm : Differentiable ℝ
          (fun x => ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b x)) :=
        h1.const_mul (ε ^ (n + 1))
      convert ih.add hterm using 1
      ext x
      rfl
lemma reg_deriv_succ (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (n : ℕ) (ε x : ℝ) :
    deriv (reg b (n + 1) ε) x
      = deriv (reg b n ε) x + ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 2) b x) := by
  have hregdiff : DifferentiableAt ℝ (reg b n ε) x := (reg_diff b hb n ε) x
  have hterm : DifferentiableAt ℝ
      (fun y => ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b y)) x :=
    ((hb (n + 1) x).const_mul _).const_mul _
  have hfun : reg b (n + 1) ε
      = reg b n ε + fun y => ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b y) := rfl
  rw [hfun, deriv_add hregdiff hterm]
  congr 1
  have hk : HasDerivAt (iteratedDeriv (n + 1) b) (iteratedDeriv (n + 2) b x) x := by
    have h := (hb (n + 1) x).hasDerivAt
    have h1 : iteratedDeriv (n + 2) b = deriv (iteratedDeriv (n + 1) b) := by
      simpa [Nat.add_assoc] using (iteratedDeriv_succ (f := b) (n := n + 1))
    rw [h1]
    exact h
  have h := ((hk.const_mul ((-1 : ℝ) ^ (n + 1))).const_mul (ε ^ (n + 1)))
  convert h.deriv using 1
theorem reg_residual (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (n : ℕ) (ε x : ℝ) :
    ε * deriv (reg b n ε) x + reg b n ε x - b x
      = ε ^ (n + 1) * ((-1 : ℝ) ^ n * iteratedDeriv (n + 1) b x) := by
  induction n with
  | zero =>
      have hfun : reg b 0 ε = b := rfl
      rw [hfun]
      have hd : HasDerivAt b (iteratedDeriv 1 b x) x := by
        have h := (hb 0 x).hasDerivAt
        have h1 : iteratedDeriv 1 b = deriv (iteratedDeriv 0 b) :=
          (iteratedDeriv_succ (f := b) (n := 0))
        rw [iteratedDeriv_zero] at h1
        rw [h1]
        exact h
      rw [hd.deriv]
      norm_num
  | succ n ih =>
      rw [reg_deriv_succ b hb n ε x]
      have hreg : reg b (n + 1) ε x
          = reg b n ε x + ε ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b x) := rfl
      rw [hreg]
      have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
        rw [pow_succ]
        ring
      have hεpow : ε * ε ^ (n + 1) = ε ^ (n + 2) := by
        rw [mul_comm, ← pow_succ]
      have hn : n + 1 + 1 = n + 2 := by omega
      rw [hn] at *
      rw [hpow]
      linear_combination ih
noncomputable def bl (b : ℝ → ℝ) (y0 : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ ξ => (y0 - b 0) * Real.exp (-ξ)
  | n + 1 => fun ε ξ => bl b y0 n ε ξ
      + ε ^ (n + 1) * (-((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b 0))
        * Real.exp (-ξ)
noncomputable def comp (b : ℝ → ℝ) (y0 : ℝ) (n : ℕ) (ε x : ℝ) : ℝ :=
  reg b n ε x + bl b y0 n ε (x / ε)
theorem comp_initial (b : ℝ → ℝ) (y0 : ℝ) (n : ℕ) (ε : ℝ) :
    comp b y0 n ε 0 = y0 := by
  induction n with
  | zero => simp [comp, reg, bl]
  | succ n ih =>
      have hstep : comp b y0 (n + 1) ε 0 = comp b y0 n ε 0 := by
        simp [comp, reg, bl]
        ring
      rw [hstep, ih]
theorem bl_hasDeriv (b : ℝ → ℝ) (y0 : ℝ) (n : ℕ) (ε x : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun x => bl b y0 n ε (x / ε)) (-(bl b y0 n ε (x / ε)) / ε) x := by
  induction n with
  | zero =>
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x / ε)))
          (Real.exp (-(x / ε)) * (-(1 / ε))) x := by
        have hlin : HasDerivAt (fun x : ℝ => -(x / ε)) (-(1 / ε)) x := by
          convert ((hasDerivAt_id x).div_const ε).neg using 1
          ext s; simp
        convert hlin.exp using 1
      have h := hexp.const_mul (y0 - b 0)
      have hfun : (fun x => bl b y0 0 ε (x / ε))
          = fun x => (y0 - b 0) * Real.exp (-(x / ε)) := by
        funext s; simp [bl]
      rw [hfun]
      convert h using 1
      simp [bl]
      field_simp [hε]
  | succ n ih =>
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x / ε)))
          (Real.exp (-(x / ε)) * (-(1 / ε))) x := by
        have hlin : HasDerivAt (fun x : ℝ => -(x / ε)) (-(1 / ε)) x := by
          convert ((hasDerivAt_id x).div_const ε).neg using 1
          ext s; simp
        convert hlin.exp using 1
      have hnew : HasDerivAt
          (fun x => ε ^ (n + 1) * (-((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b 0))
            * Real.exp (-(x / ε)))
          (ε ^ (n + 1) * (-((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b 0))
            * (Real.exp (-(x / ε)) * (-(1 / ε)))) x :=
        hexp.const_mul _
      have h := ih.add hnew
      have hfun : (fun x => bl b y0 (n + 1) ε (x / ε))
          = fun x => bl b y0 n ε (x / ε)
            + ε ^ (n + 1) * (-((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) b 0))
              * Real.exp (-(x / ε)) := by
        funext s; simp [bl]
      rw [hfun]
      convert h using 1
      simp [bl]
      field_simp [hε]
      ring
theorem comp_residual (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (y0 : ℝ) (n : ℕ) (ε x : ℝ) (hε : ε ≠ 0) :
    ε * deriv (comp b y0 n ε) x + comp b y0 n ε x - b x
      = ε ^ (n + 1) * ((-1 : ℝ) ^ n * iteratedDeriv (n + 1) b x) := by
  have hreg : HasDerivAt (reg b n ε) (deriv (reg b n ε) x) x :=
    ((reg_diff b hb n ε) x).hasDerivAt
  have hbl := bl_hasDeriv b y0 n ε x hε
  have hcomp : HasDerivAt (comp b y0 n ε)
      (deriv (reg b n ε) x + (-(bl b y0 n ε (x / ε)) / ε)) x := by
    have h := hreg.add hbl
    have hfun : comp b y0 n ε
        = reg b n ε + fun y => bl b y0 n ε (y / ε) := rfl
    rw [hfun]
    exact h
  rw [hcomp.deriv]
  have hres := reg_residual b hb n ε x
  simp only [comp]
  field_simp [hε]
  linear_combination hres
theorem comparison_decay_eps {v : ℝ → ℝ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (hd : Differentiable ℝ v)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv v y ≤ -lam * v y + μ)
    {x : ℝ} (hx : 0 ≤ x) :
    v x ≤ v 0 * Real.exp (-(lam * x)) + μ / lam := by
  have hW : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y))
      ((deriv v y) * Real.exp (lam * y) + (v y - μ / lam) * (Real.exp (lam * y) * lam)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => v y - μ / lam) (deriv v y) y :=
      (hd y).hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (Real.exp (lam * y) * lam) y := by
      have h := (hasDerivAt_id y).const_mul lam
      simpa [mul_comm] using h.exp
    exact h1.mul h2
  have hWnonpos : ∀ y ∈ interior (Set.Ici (0 : ℝ)),
      deriv (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) y ≤ 0 := by
    intro y hy
    rw [interior_Ici] at hy
    have hbal := hineq y hy.le
    have hder := (hW y).deriv
    rw [hder]
    have hexp : 0 < Real.exp (lam * y) := Real.exp_pos _
    have h1 : deriv v y + lam * v y - μ ≤ 0 := by linarith [hbal]
    have h2 : Real.exp (lam * y) * (deriv v y + lam * v y - μ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp.le h1
    calc deriv v y * Real.exp (lam * y) + (v y - μ / lam) * (Real.exp (lam * y) * lam)
        = Real.exp (lam * y) * (deriv v y + lam * v y - μ) := by
          field_simp
          ring
      _ ≤ 0 := h2
  have hWall : Differentiable ℝ (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) :=
    fun y => (hW y).differentiableAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hWall.continuous.continuousOn
    hWall.differentiableOn hWnonpos
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hW0 : (fun y : ℝ => (v y - μ / lam) * Real.exp (lam * y)) 0 = v 0 - μ / lam := by simp
  rw [hW0] at hle
  simp only at hle
  have hexp : 0 < Real.exp (lam * x) := Real.exp_pos _
  have h1 : v x - μ / lam ≤ (v 0 - μ / lam) * Real.exp (-(lam * x)) := by
    have h := (le_div_iff₀ hexp).mpr hle
    have h' : (v 0 - μ / lam) / Real.exp (lam * x) = (v 0 - μ / lam) * Real.exp (-(lam * x)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
    rwa [h'] at h
  have hexp_le : Real.exp (-(lam * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hlam, hx]
  have hμlam : 0 ≤ μ / lam := div_nonneg hμ hlam.le
  have h2 : v x ≤ v 0 * Real.exp (-(lam * x)) + (μ / lam) * (1 - Real.exp (-(lam * x))) := by
    nlinarith [h1]
  have h4 : (μ / lam) * (1 - Real.exp (-(lam * x))) ≤ μ / lam :=
    mul_le_of_le_one_right hμlam (by
      have hp := Real.exp_pos (-(lam * x))
      linarith)
  linarith [h2, h4]
theorem abs_le_sqrt_of_ineq_eps {u : ℝ → ℝ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (hd : Differentiable ℝ u)
    (hineq : ∀ y : ℝ, 0 ≤ y → deriv (fun x : ℝ => u x ^ 2) y ≤ -lam * u y ^ 2 + μ)
    {x : ℝ} (hx : 0 ≤ x) :
    |u x| ≤ Real.sqrt (u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam) := by
  have hd2 : Differentiable ℝ (fun y : ℝ => u y ^ 2) := by
    intro y
    exact ((hd y).hasDerivAt.pow 2).differentiableAt
  have h := comparison_decay_eps (v := fun y : ℝ => u y ^ 2) hlam hμ hd2 hineq hx
  have hnn : 0 ≤ u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam := by
    have h1 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ Real.exp (-(lam * x)) := (Real.exp_pos _).le
    have h3 : 0 ≤ μ / lam := div_nonneg hμ hlam.le
    nlinarith [mul_nonneg h1 h2]
  have hsq : u x ^ 2 ≤ (Real.sqrt (u 0 ^ 2 * Real.exp (-(lam * x)) + μ / lam)) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    exact h
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
theorem linear_remainder_bound {u ρ : ℝ → ℝ} {ε C : ℝ} {m : ℕ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hu : Differentiable ℝ u)
    (heq : ∀ x, HasDerivAt u ((-u x - ρ x) / ε) x)
    (hρ : ∀ x, 0 ≤ x → |ρ x| ≤ C * ε ^ m)
    (hu0 : u 0 = 0) :
    ∀ x, 0 ≤ x → |u x| ≤ C * ε ^ m := by
  have hlam : 0 < (1 : ℝ) / ε := by positivity
  have hμ : 0 ≤ C ^ 2 * ε ^ (2 * m) / ε := by positivity
  have hineq : ∀ y : ℝ, 0 ≤ y →
      deriv (fun x : ℝ => u x ^ 2) y ≤ -(1 / ε) * u y ^ 2 + C ^ 2 * ε ^ (2 * m) / ε := by
    intro y hy
    have hd2 : HasDerivAt (fun x : ℝ => u x ^ 2)
        (2 * u y * ((-u y - ρ y) / ε)) y := by
      have h := (heq y).pow 2
      convert h using 1
      ring
    rw [hd2.deriv]
    have hρy := hρ y hy

    have h1 : -2 * u y * ρ y / ε ≤ 2 * C * ε ^ m * |u y| / ε := by
      have h2 : -u y * ρ y ≤ C * ε ^ m * |u y| := by
        have h3 : -u y * ρ y ≤ |u y * ρ y| := by
          have heq' : -u y * ρ y = -(u y * ρ y) := by ring
          rw [heq']
          exact neg_le_abs _
        have h4 : |u y * ρ y| ≤ |u y| * (C * ε ^ m) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hρy (abs_nonneg _)
        linarith
      have h5 : 2 * (-u y * ρ y) ≤ 2 * (C * ε ^ m * |u y|) := by linarith
      have h6 : 2 * C * ε ^ m * |u y| / ε = 2 * (C * ε ^ m * |u y|) / ε := by ring
      have h7 : -2 * u y * ρ y / ε = 2 * (-u y * ρ y) / ε := by ring
      rw [h7, h6]
      exact div_le_div_of_nonneg_right h5 hε.le

    have hbase : 2 * C * ε ^ m * |u y| ≤ u y ^ 2 + C ^ 2 * ε ^ (2 * m) := by
      have hsq : 0 ≤ (|u y| - C * ε ^ m) ^ 2 := sq_nonneg _
      have hexp : (|u y| - C * ε ^ m) ^ 2
          = |u y| ^ 2 - 2 * C * ε ^ m * |u y| + C ^ 2 * (ε ^ m) ^ 2 := by ring
      have hεsq : (ε ^ m) ^ 2 = ε ^ (2 * m) := by
        rw [sq, ← pow_add]
        congr 1
        omega
      rw [hexp, hεsq] at hsq
      have habs : |u y| ^ 2 = u y ^ 2 := sq_abs _
      rw [habs] at hsq
      linarith
    have h1' : -2 * u y * ρ y ≤ 2 * C * ε ^ m * |u y| := by
      have hm := mul_le_mul_of_nonneg_right h1 hε.le
      field_simp [hε.ne'] at hm ⊢
      linarith
    have hmain : 2 * u y * ((-u y - ρ y) / ε) = -2 * u y ^ 2 / ε - 2 * u y * ρ y / ε := by ring
    rw [hmain]
    have hcombL : -2 * u y ^ 2 / ε - 2 * u y * ρ y / ε
        = (-2 * u y ^ 2 - 2 * u y * ρ y) / ε := by field_simp [hε.ne']
    rw [hcombL, div_le_iff₀ hε]
    have hR : (-(1 / ε) * u y ^ 2 + C ^ 2 * ε ^ (2 * m) / ε) * ε
        = -u y ^ 2 + C ^ 2 * ε ^ (2 * m) := by field_simp [hε.ne']
    rw [hR]
    linarith [h1', hbase]
  intro x hx
  have h := abs_le_sqrt_of_ineq_eps (u := u) hlam hμ hu hineq hx
  have hzero : u 0 ^ 2 = 0 := by rw [hu0]; ring
  have harg : (C ^ 2 * ε ^ (2 * m) / ε) / (1 / ε) = (C * ε ^ m) ^ 2 := by
    field_simp [hε.ne']
    ring
  rw [hzero, zero_mul, zero_add, harg,
    Real.sqrt_sq (mul_nonneg hC (pow_nonneg hε.le m))] at h
  exact h
theorem comp_diff (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (y0 : ℝ) (n : ℕ) (ε : ℝ) (hε : ε ≠ 0) :
    Differentiable ℝ (comp b y0 n ε) := by
  have h1 : Differentiable ℝ (reg b n ε) := reg_diff b hb n ε
  have h2 : Differentiable ℝ (fun x => bl b y0 n ε (x / ε)) := by
    intro x
    exact (bl_hasDeriv b y0 n ε x hε).differentiableAt
  have hfun : comp b y0 n ε = reg b n ε + fun x => bl b y0 n ε (x / ε) := rfl
  rw [hfun]
  exact h1.add h2
theorem nth_order_remainder
    (b : ℝ → ℝ) (hb : ∀ k, Differentiable ℝ (iteratedDeriv k b))
    (y : ℝ → ℝ) (y0 ε C : ℝ) (n : ℕ)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hy0 : y 0 = y0)
    (hy : ∀ x, HasDerivAt y ((b x - y x) / ε) x)
    (hbound : ∀ x, 0 ≤ x → |iteratedDeriv (n + 1) b x| ≤ C) :
    ∀ x, 0 ≤ x → |y x - comp b y0 n ε x| ≤ C * ε ^ (n + 1) := by
  let u : ℝ → ℝ := fun x => y x - comp b y0 n ε x
  let ρ : ℝ → ℝ := fun x => ε * deriv (comp b y0 n ε) x + comp b y0 n ε x - b x
  have hcomp_diff : Differentiable ℝ (comp b y0 n ε) := comp_diff b hb y0 n ε hε.ne'
  have hu : Differentiable ℝ u := by
    have hy_diff : Differentiable ℝ y := fun x => (hy x).differentiableAt
    exact hy_diff.sub hcomp_diff
  have heq : ∀ x, HasDerivAt u ((-u x - ρ x) / ε) x := by
    intro x
    have hcomp_h : HasDerivAt (comp b y0 n ε) (deriv (comp b y0 n ε) x) x :=
      (hcomp_diff x).hasDerivAt
    have h := (hy x).sub hcomp_h
    have hfun : u = fun x => y x - comp b y0 n ε x := rfl
    rw [hfun]
    convert h using 1
    simp only [ρ]
    field_simp [hε.ne']
    ring
  have hρ : ∀ x, 0 ≤ x → |ρ x| ≤ C * ε ^ (n + 1) := by
    intro x hx
    have hres := comp_residual b hb y0 n ε x hε.ne'
    have hρeq : ρ x = ε ^ (n + 1) * ((-1 : ℝ) ^ n * iteratedDeriv (n + 1) b x) := hres
    rw [hρeq, abs_mul]
    have h1 : |ε ^ (n + 1)| = ε ^ (n + 1) := abs_of_nonneg (pow_nonneg hε.le _)
    rw [h1]
    have h2 : |(-1 : ℝ) ^ n * iteratedDeriv (n + 1) b x| = |iteratedDeriv (n + 1) b x| := by
      rw [abs_mul, abs_pow]
      norm_num
    rw [h2]
    have hstep := mul_le_mul_of_nonneg_left (hbound x hx) (pow_nonneg hε.le (n + 1))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hstep
  have hu0 : u 0 = 0 := by
    simp only [u, hy0, comp_initial b y0 n ε, sub_self]
  exact linear_remainder_bound hε hC hu heq hρ hu0
