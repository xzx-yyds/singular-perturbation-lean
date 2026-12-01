import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomLVVar
noncomputable def red (k f : ℝ → ℝ) (x : ℝ) : ℝ := f x / k x
noncomputable def layer (k0 u00 ε x : ℝ) : ℝ :=
  -u00 * Real.exp (-(Real.sqrt k0 / ε) * x)
noncomputable def uEps (k f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  red k f x + layer (k 0) (red k f 0) ε x
noncomputable def residual (k f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε ^ 2 * deriv (fun y => deriv (uEps k f ε) y) x
    - k x * uEps k f ε x + f x
theorem layer_zero (k0 u00 ε : ℝ) : layer k0 u00 ε 0 = -u00 := by
  simp [layer]
theorem layer_hasDerivAt (k0 u00 ε x : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (layer k0 u00 ε) (-(Real.sqrt k0 / ε) * layer k0 u00 ε x) x := by
  have hlin : HasDerivAt (fun y : ℝ => -(Real.sqrt k0 / ε) * y)
      (-(Real.sqrt k0 / ε)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(Real.sqrt k0 / ε))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(Real.sqrt k0 / ε) * y))
      (Real.exp (-(Real.sqrt k0 / ε) * x) * (-(Real.sqrt k0 / ε))) x :=
    hlin.exp
  have hfinal := hexp.const_mul (-u00)
  convert hfinal using 1
  · ext y
    simp [layer]
  · simp [layer]
    field_simp [hε]
theorem layer_hasDerivAt_deriv (k0 u00 ε x : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun y => deriv (layer k0 u00 ε) y)
      ((Real.sqrt k0 / ε) ^ 2 * layer k0 u00 ε x) x := by
  have hfun : (fun y : ℝ => deriv (layer k0 u00 ε) y)
      = fun y => -(Real.sqrt k0 / ε) * layer k0 u00 ε y := by
    funext y
    exact (layer_hasDerivAt k0 u00 ε y hε).deriv
  rw [hfun]
  have h := (layer_hasDerivAt k0 u00 ε x hε).const_mul (-(Real.sqrt k0 / ε))
  convert h using 1
  ring
theorem layer_abs_le (k0 u00 ε x : ℝ) :
    |layer k0 u00 ε x| ≤ |u00| * Real.exp (-(Real.sqrt k0 / ε) * x) := by
  rw [layer, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
theorem uEps_zero (k f : ℝ → ℝ) (ε : ℝ) : uEps k f ε 0 = 0 := by
  simp [uEps, layer]
theorem uEps_deriv (k f : ℝ → ℝ) (ε x : ℝ)
    (hε : ε ≠ 0)
    (hu0 : HasDerivAt (red k f) (deriv (red k f) x) x) :
    deriv (uEps k f ε) x =
      deriv (red k f) x
        + (-(Real.sqrt (k 0) / ε)) * layer (k 0) (red k f 0) ε x := by
  have hlayer := layer_hasDerivAt (k 0) (red k f 0) ε x hε
  have h := hu0.add hlayer
  have h' : HasDerivAt (uEps k f ε)
      (deriv (red k f) x
        + (-(Real.sqrt (k 0) / ε)) * layer (k 0) (red k f 0) ε x) x := by
    convert h using 1
    ext y
    simp [uEps]
  simpa using h'.deriv
theorem uEps_deriv2 (k f : ℝ → ℝ) (ε x : ℝ)
    (hε : ε ≠ 0)
    (hu0_d1 : ∀ y, HasDerivAt (red k f) (deriv (red k f) y) y)
    (hu0_d2 : HasDerivAt (fun y => deriv (red k f) y)
      (deriv (fun y => deriv (red k f) y) x) x) :
    deriv (fun y => deriv (uEps k f ε) y) x =
      deriv (fun y => deriv (red k f) y) x
        + (Real.sqrt (k 0) / ε) ^ 2 * layer (k 0) (red k f 0) ε x := by
  have hfun : (fun y => deriv (uEps k f ε) y)
      = fun y => deriv (red k f) y
          + (-(Real.sqrt (k 0) / ε)) * layer (k 0) (red k f 0) ε y := by
    funext y
    exact uEps_deriv k f ε y hε (hu0_d1 y)
  rw [hfun]
  have hlayer := layer_hasDerivAt (k 0) (red k f 0) ε x hε
  have h := hu0_d2.add (hlayer.const_mul (-(Real.sqrt (k 0) / ε)))
  have h' : HasDerivAt
      (fun y => deriv (red k f) y
        + (-(Real.sqrt (k 0) / ε)) * layer (k 0) (red k f 0) ε y)
      (deriv (fun y => deriv (red k f) y) x
        + (Real.sqrt (k 0) / ε) ^ 2 * layer (k 0) (red k f 0) ε x) x := by
    convert h using 1
    ring
  simpa using h'.deriv
theorem residual_eq (k f : ℝ → ℝ) (ε x : ℝ)
    (hk : k x ≠ 0) (hk0 : 0 < k 0) (hε : ε ≠ 0)
    (hu0_d1 : ∀ y, HasDerivAt (red k f) (deriv (red k f) y) y)
    (hu0_d2 : HasDerivAt (fun y => deriv (red k f) y)
      (deriv (fun y => deriv (red k f) y) x) x) :
    residual k f ε x =
      ε ^ 2 * deriv (fun y => deriv (red k f) y) x
        + (k 0 - k x) * layer (k 0) (red k f 0) ε x := by
  unfold residual
  rw [uEps_deriv2 k f ε x hε hu0_d1 hu0_d2]
  simp only [uEps]
  have hsq : ε ^ 2 * (Real.sqrt (k 0) / ε) ^ 2 = k 0 := by
    field_simp [hε]
    rw [Real.sq_sqrt (le_of_lt hk0)]
  have hux : k x * red k f x = f x := by
    simp [red]
    field_simp [hk]
  calc
    ε ^ 2 * (deriv (fun y => deriv (red k f) y) x
        + (Real.sqrt (k 0) / ε) ^ 2 * layer (k 0) (red k f 0) ε x)
        - k x * (red k f x + layer (k 0) (red k f 0) ε x) + f x
      = (ε ^ 2 * (Real.sqrt (k 0) / ε) ^ 2) * layer (k 0) (red k f 0) ε x
          + ε ^ 2 * deriv (fun y => deriv (red k f) y) x
          - k x * red k f x
          - k x * layer (k 0) (red k f 0) ε x + f x := by ring
    _ = k 0 * layer (k 0) (red k f 0) ε x
          + ε ^ 2 * deriv (fun y => deriv (red k f) y) x
          - f x - k x * layer (k 0) (red k f 0) ε x + f x := by
        rw [hsq, hux]
    _ = ε ^ 2 * deriv (fun y => deriv (red k f) y) x
          + (k 0 - k x) * layer (k 0) (red k f 0) ε x := by ring
theorem mul_exp_neg_bound (lam x : ℝ) (hlam : 0 < lam) :
    x * Real.exp (-(lam * x)) ≤ (1 / lam) * Real.exp (-1) := by
  have hy := Real.mul_exp_neg_le_exp_neg_one (lam * x)
  have hcoef : 0 ≤ 1 / lam := le_of_lt (one_div_pos.2 hlam)
  have h := mul_le_mul_of_nonneg_left hy hcoef
  have h' : (1 / lam) * ((lam * x) * Real.exp (-(lam * x)))
      = x * Real.exp (-(lam * x)) := by
    field_simp [ne_of_gt hlam]
  rwa [h'] at h
theorem residual_bound (k f : ℝ → ℝ) (ε M2 L : ℝ)
    (hk : ∀ x, 0 < k x) (hε : 0 < ε) (hL : 0 ≤ L)
    (hu0_d1 : ∀ y, HasDerivAt (red k f) (deriv (red k f) y) y)
    (hu0_d2 : ∀ y, HasDerivAt (fun z => deriv (red k f) z)
      (deriv (fun z => deriv (red k f) z) y) y)
    (hu0_bound : ∀ y, |deriv (fun z => deriv (red k f) z) y| ≤ M2)
    (hk_lip : ∀ x, 0 ≤ x → |k x - k 0| ≤ L * x) :
    ∀ x, 0 ≤ x → |residual k f ε x| ≤
      ε ^ 2 * M2
        + L * |red k f 0| * ((1 / (Real.sqrt (k 0) / ε)) * Real.exp (-1)) := by
  intro x hx
  have hk0pos : 0 < k 0 := hk 0
  have hlam : 0 < Real.sqrt (k 0) / ε := div_pos (Real.sqrt_pos.2 hk0pos) hε
  rw [residual_eq k f ε x (ne_of_gt (hk x)) hk0pos (ne_of_gt hε) hu0_d1 (hu0_d2 x)]
  have h1 : |ε ^ 2 * deriv (fun y => deriv (red k f) y) x| ≤ ε ^ 2 * M2 := by
    rw [abs_mul, abs_of_pos (pow_pos hε 2)]
    exact mul_le_mul_of_nonneg_left (hu0_bound x) (le_of_lt (pow_pos hε 2))
  have hkabs : |k 0 - k x| ≤ L * x := by
    simpa [abs_sub_comm] using hk_lip x hx
  have hl := layer_abs_le (k 0) (red k f 0) ε x
  have h2 : |(k 0 - k x) * layer (k 0) (red k f 0) ε x|
      ≤ (L * x) * (|red k f 0| * Real.exp (-(Real.sqrt (k 0) / ε) * x)) := by
    rw [abs_mul]
    exact mul_le_mul hkabs hl (abs_nonneg _) (mul_nonneg hL hx)
  have h3 : x * Real.exp (-(Real.sqrt (k 0) / ε) * x)
      ≤ (1 / (Real.sqrt (k 0) / ε)) * Real.exp (-1) := by
    have h := mul_exp_neg_bound (Real.sqrt (k 0) / ε) x hlam
    simpa [neg_mul] using h
  calc
    |ε ^ 2 * deriv (fun y => deriv (red k f) y) x
        + (k 0 - k x) * layer (k 0) (red k f 0) ε x|
      ≤ |ε ^ 2 * deriv (fun y => deriv (red k f) y) x|
          + |(k 0 - k x) * layer (k 0) (red k f 0) ε x| := abs_add_le _ _
    _ ≤ ε ^ 2 * M2
          + (L * x) * (|red k f 0| * Real.exp (-(Real.sqrt (k 0) / ε) * x)) :=
        add_le_add h1 h2
    _ = ε ^ 2 * M2
          + L * |red k f 0| * (x * Real.exp (-(Real.sqrt (k 0) / ε) * x)) := by ring
    _ ≤ ε ^ 2 * M2
          + L * |red k f 0| * ((1 / (Real.sqrt (k 0) / ε)) * Real.exp (-1)) := by
        have h4 : L * |red k f 0| * (x * Real.exp (-(Real.sqrt (k 0) / ε) * x))
            ≤ L * |red k f 0| * ((1 / (Real.sqrt (k 0) / ε)) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hL (abs_nonneg _))
        linarith
end DiplomLVVar
