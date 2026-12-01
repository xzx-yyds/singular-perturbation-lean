import SingularPerturbation.MathlibBridge

open Real MeasureTheory
open scoped Topology intervalIntegral
namespace DiplomP2s
noncomputable def Jm (lam : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in 0..x, Real.exp (-lam * s) * q s
noncomputable def Jp (lam : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in 0..x, Real.exp (lam * s) * q s
noncomputable def forced (lam : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (lam * x) * Jm lam q x - Real.exp (-lam * x) * Jp lam q x) / (2 * lam)
theorem Jm_hasDeriv (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (x : ℝ) :
    HasDerivAt (Jm lam q) (Real.exp (-lam * x) * q x) x := by
  have hcont : Continuous (fun s : ℝ => Real.exp (-lam * s) * q s) := by fun_prop
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-lam * s) * q s) volume 0 x :=
    hcont.intervalIntegrable 0 x
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => Real.exp (-lam * s) * q s)
      (𝓝 x) volume := hcont.stronglyMeasurableAtFilter volume (𝓝 x)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
theorem Jp_hasDeriv (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (x : ℝ) :
    HasDerivAt (Jp lam q) (Real.exp (lam * x) * q x) x := by
  have hcont : Continuous (fun s : ℝ => Real.exp (lam * s) * q s) := by fun_prop
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (lam * s) * q s) volume 0 x :=
    hcont.intervalIntegrable 0 x
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => Real.exp (lam * s) * q s)
      (𝓝 x) volume := hcont.stronglyMeasurableAtFilter volume (𝓝 x)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
theorem forced_deriv (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (forced lam q)
      ((Real.exp (lam * x) * Jm lam q x + Real.exp (-lam * x) * Jp lam q x) / 2) x := by
  have hE : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (Real.exp (lam * x) * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    simpa [mul_comm] using h.exp
  have hF : HasDerivAt (fun y : ℝ => Real.exp (-lam * y)) (Real.exp (-lam * x) * (-lam)) x := by
    have h := (hasDerivAt_id x).const_mul (-lam)
    simpa [mul_comm] using h.exp
  have h1 := hE.mul (Jm_hasDeriv lam q hq x)
  have h2 := hF.mul (Jp_hasDeriv lam q hq x)
  have h := (h1.sub h2).div_const (2 * lam)
  have hfun : forced lam q
      = fun y => (Real.exp (lam * y) * Jm lam q y - Real.exp (-lam * y) * Jp lam q y)
          / (2 * lam) := rfl
  rw [hfun]
  convert h using 1
  field_simp [hlam]
  ring
theorem forced_second (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (deriv (forced lam q))
      (q x + (lam / 2) * (Real.exp (lam * x) * Jm lam q x
        - Real.exp (-lam * x) * Jp lam q x)) x := by
  have hd : deriv (forced lam q)
      = fun y => (Real.exp (lam * y) * Jm lam q y
          + Real.exp (-lam * y) * Jp lam q y) / 2 := by
    funext y
    exact (forced_deriv lam q hq hlam y).deriv
  rw [hd]
  have hE : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (Real.exp (lam * x) * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    simpa [mul_comm] using h.exp
  have hF : HasDerivAt (fun y : ℝ => Real.exp (-lam * y)) (Real.exp (-lam * x) * (-lam)) x := by
    have h := (hasDerivAt_id x).const_mul (-lam)
    simpa [mul_comm] using h.exp
  have h1 := hE.mul (Jm_hasDeriv lam q hq x)
  have h2 := hF.mul (Jp_hasDeriv lam q hq x)
  have h := (h1.add h2).div_const 2
  convert h using 1
  have hEF : Real.exp (lam * x) * Real.exp (-(lam * x)) = 1 := by
    rw [← Real.exp_add]
    have hz : lam * x + -(lam * x) = 0 := by ring
    rw [hz, Real.exp_zero]
  field_simp
  have hmul : q x * 2 * (Real.exp (lam * x) * Real.exp (-(lam * x))) = q x * 2 := by
    rw [hEF]
    ring
  linarith [hmul]
theorem forced_eq (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : lam ≠ 0) (x : ℝ) :
    deriv (deriv (forced lam q)) x - lam ^ 2 * forced lam q x = q x := by
  have h2 := forced_second lam q hq hlam x
  rw [h2.deriv]
  unfold forced
  field_simp [hlam]
  ring
noncomputable def Acoef (lam : ℝ) (q : ℝ → ℝ) (u0 u1 : ℝ) : ℝ :=
  (u1 - u0 * Real.cosh lam - forced lam q 1) / Real.sinh lam
noncomputable def bvpSolC (lam : ℝ) (q : ℝ → ℝ) (u0 u1 : ℝ) (x : ℝ) : ℝ :=
  u0 * Real.cosh (lam * x) + Acoef lam q u0 u1 * Real.sinh (lam * x) + forced lam q x
theorem bvpSolC_zero (lam : ℝ) (q : ℝ → ℝ) (u0 u1 : ℝ) :
    bvpSolC lam q u0 u1 0 = u0 := by
  unfold bvpSolC forced
  simp [Jm, Jp, Acoef]
theorem bvpSolC_one (lam : ℝ) (q : ℝ → ℝ) (_hlam : lam ≠ 0) (hsh : Real.sinh lam ≠ 0)
    (u0 u1 : ℝ) :
    bvpSolC lam q u0 u1 1 = u1 := by
  unfold bvpSolC Acoef
  field_simp [hsh]
  ring
theorem bvpSolC_deriv (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : lam ≠ 0)
    (u0 u1 x : ℝ) :
    HasDerivAt (bvpSolC lam q u0 u1)
      (u0 * (Real.sinh (lam * x) * lam)
        + Acoef lam q u0 u1 * (Real.cosh (lam * x) * lam)
        + (Real.exp (lam * x) * Jm lam q x + Real.exp (-lam * x) * Jp lam q x) / 2) x := by
  have hc : HasDerivAt (fun y : ℝ => Real.cosh (lam * y)) (Real.sinh (lam * x) * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    have h2 := (Real.hasDerivAt_cosh (lam * x)).comp x h
    convert h2 using 1
    · ext y
      simp
    · ring
  have hs : HasDerivAt (fun y : ℝ => Real.sinh (lam * y)) (Real.cosh (lam * x) * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    have h2 := (Real.hasDerivAt_sinh (lam * x)).comp x h
    convert h2 using 1
    · ext y
      simp
    · ring
  have h := ((hc.const_mul u0).add (hs.const_mul (Acoef lam q u0 u1))).add
    (forced_deriv lam q hq hlam x)
  unfold bvpSolC
  convert h using 1
theorem bvpSolC_second (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : lam ≠ 0)
    (u0 u1 x : ℝ) :
    HasDerivAt (deriv (bvpSolC lam q u0 u1))
      (lam ^ 2 * bvpSolC lam q u0 u1 x + q x) x := by
  have hd : deriv (bvpSolC lam q u0 u1) = fun y =>
      u0 * (Real.sinh (lam * y) * lam)
        + Acoef lam q u0 u1 * (Real.cosh (lam * y) * lam)
        + (Real.exp (lam * y) * Jm lam q y + Real.exp (-lam * y) * Jp lam q y) / 2 := by
    funext y
    exact (bvpSolC_deriv lam q hq hlam u0 u1 y).deriv
  rw [hd]
  have hc : HasDerivAt (fun y : ℝ => Real.sinh (lam * y) * lam)
      (Real.cosh (lam * x) * lam * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    have h2 := (Real.hasDerivAt_sinh (lam * x)).comp x h
    have h3 := h2.mul_const lam
    convert h3 using 1
    · ext y
      simp
    · ring
  have hs : HasDerivAt (fun y : ℝ => Real.cosh (lam * y) * lam)
      (Real.sinh (lam * x) * lam * lam) x := by
    have h := (hasDerivAt_id x).const_mul lam
    have h2 := (Real.hasDerivAt_cosh (lam * x)).comp x h
    have h3 := h2.mul_const lam
    convert h3 using 1
    · ext y
      simp
    · ring
  have hdI : deriv (forced lam q)
      = fun y => (Real.exp (lam * y) * Jm lam q y
          + Real.exp (-lam * y) * Jp lam q y) / 2 := by
    funext y
    exact (forced_deriv lam q hq hlam y).deriv
  have hI := forced_second lam q hq hlam x
  rw [hdI] at hI
  have h := ((hc.const_mul u0).add (hs.const_mul (Acoef lam q u0 u1))).add hI
  convert h using 1
  unfold bvpSolC forced
  field_simp [hlam]
  ring
theorem linear_bvp_pos_exists (lam : ℝ) (q : ℝ → ℝ) (hq : Continuous q) (hlam : 0 < lam)
    (u0 u1 : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      (∀ x, HasDerivAt u (deriv u x) x) ∧
      (∀ x, HasDerivAt (deriv u) (lam ^ 2 * u x + q x) x) := by
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hsh : Real.sinh lam ≠ 0 := by
    have hpos : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam
    exact ne_of_gt hpos
  refine ⟨bvpSolC lam q u0 u1, bvpSolC_zero lam q u0 u1,
    bvpSolC_one lam q hlam0 hsh u0 u1, ?_, ?_⟩
  · intro x
    exact (bvpSolC_deriv lam q hq hlam0 u0 u1 x).differentiableAt.hasDerivAt
  · intro x
    exact bvpSolC_second lam q hq hlam0 u0 u1 x
end DiplomP2s
