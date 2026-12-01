import SingularPerturbation.MathlibBridge

open Set Real MeasureTheory Filter
open scoped Topology intervalIntegral
namespace DiplomP1
noncomputable def Q0 (A c ξ : ℝ) : ℝ := c * Real.exp (A * ξ)
lemma Q0_hasDerivAt (A c ξ : ℝ) :
    HasDerivAt (fun y : ℝ => Q0 A c y) (A * Q0 A c ξ) ξ := by
  have hlin : HasDerivAt (fun y : ℝ => A * y) A ξ := by
    simpa using (hasDerivAt_id ξ).const_mul A
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (A * y))
      (Real.exp (A * ξ) * A) ξ := hlin.exp
  have h := hexp.const_mul c
  simpa [Q0, mul_comm, mul_left_comm, mul_assoc] using h
lemma Q0_solves (A c ξ : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => Q0 A c z) y) ξ
      = A * deriv (fun z : ℝ => Q0 A c z) ξ := by
  have h1 : deriv (fun z : ℝ => Q0 A c z) = fun z => A * Q0 A c z := by
    funext z
    exact (Q0_hasDerivAt A c z).deriv
  rw [h1]
  have h2 : HasDerivAt (fun y : ℝ => A * Q0 A c y) (A * (A * Q0 A c ξ)) ξ :=
    (Q0_hasDerivAt A c ξ).const_mul A
  rw [h2.deriv]
lemma Q0_zero (A c : ℝ) : Q0 A c 0 = c := by
  simp [Q0]
lemma Q0_tendsto_atBot (A c : ℝ) (hA : 0 < A) :
    Tendsto (fun ξ : ℝ => Q0 A c ξ) atBot (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ => A * ξ) atBot atBot := by
    simpa using (tendsto_const_mul_atBot_of_pos (f := fun ξ : ℝ => ξ) hA).mpr tendsto_id
  have hcomp : Tendsto (fun ξ : ℝ => Real.exp (A * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul : Tendsto (fun ξ : ℝ => c * Real.exp (A * ξ)) atBot (𝓝 (c * 0)) :=
    (tendsto_const_nhds (x := c)).mul hcomp
  simpa [Q0, mul_zero] using hmul
lemma Q0_tendsto_atTop (A c : ℝ) (hA : A < 0) :
    Tendsto (fun ξ : ℝ => Q0 A c ξ) atTop (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ => A * ξ) atTop atBot := by
    simpa using (tendsto_const_mul_atBot_of_neg (f := fun ξ : ℝ => ξ) hA).mpr tendsto_id
  have hcomp : Tendsto (fun ξ : ℝ => Real.exp (A * ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul : Tendsto (fun ξ : ℝ => c * Real.exp (A * ξ)) atTop (𝓝 (c * 0)) :=
    (tendsto_const_nhds (x := c)).mul hcomp
  simpa [Q0, mul_zero] using hmul
lemma Q0_example_minus (c ξ : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => Q0 4 c z) y) ξ
      = 4 * deriv (fun z : ℝ => Q0 4 c z) ξ :=
  Q0_solves 4 c ξ
lemma Q0_example_plus (c ξ : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => Q0 (-50) c z) y) ξ
      = (-50) * deriv (fun z : ℝ => Q0 (-50) c z) ξ :=
  Q0_solves (-50) c ξ
noncomputable def H0const (Am Ap φm φp p : ℝ) : ℝ :=
  Ap * (p - φp) - Am * (p - φm)
noncomputable def p0const (Am Ap φm φp : ℝ) : ℝ :=
  (Am * φm - Ap * φp) / (Am - Ap)
lemma H0const_p0 (Am Ap φm φp : ℝ) (h : Am ≠ Ap) :
    H0const Am Ap φm φp (p0const Am Ap φm φp) = 0 := by
  unfold H0const p0const
  field_simp
  ring
lemma H0const_deriv (Am Ap φm φp p : ℝ) :
    deriv (fun q : ℝ => H0const Am Ap φm φp q) p = Ap - Am := by
  have hlin : HasDerivAt
      (fun q : ℝ => (Ap - Am) * q + (Am * φm - Ap * φp)) (Ap - Am) p := by
    have h1 : HasDerivAt (fun q : ℝ => (Ap - Am) * q) (Ap - Am) p := by
      simpa using (hasDerivAt_id p).const_mul (Ap - Am)
    simpa using h1.add_const (Am * φm - Ap * φp)
  rw [show (fun q : ℝ => H0const Am Ap φm φp q)
      = fun q : ℝ => (Ap - Am) * q + (Am * φm - Ap * φp) by
    funext q
    unfold H0const
    ring]
  exact hlin.deriv
lemma H0const_deriv_example (φm φp p : ℝ) :
    deriv (fun q : ℝ => H0const 4 (-50) φm φp q) p = -54 := by
  rw [H0const_deriv]
  norm_num
noncomputable def phiMctrl (uM : ℝ) : ℝ := uM * Real.exp (-1)
noncomputable def phiPctrl (uP : ℝ) : ℝ :=
  (uP - 4) * Real.exp (-(1 / 50)) + 4
noncomputable def p0ctrl (uM uP : ℝ) : ℝ :=
  (phiMctrl uM + 50 * phiPctrl uP) / 51
noncomputable def uPlusCtrl (uM p : ℝ) : ℝ :=
  (((51 * p - uM * Real.exp (-1)) / 50) - 4) * Real.exp (1 / 50) + 4
lemma uPlusCtrl_spec (uM p : ℝ) :
    p0ctrl uM (uPlusCtrl uM p) = p := by
  have hEF : Real.exp (1 / 50) * Real.exp (-(1 / 50)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  unfold p0ctrl phiMctrl phiPctrl uPlusCtrl
  have h4 : (((((51 * p - uM * Real.exp (-1)) / 50) - 4) * Real.exp (1 / 50) + 4) - 4)
      = (((51 * p - uM * Real.exp (-1)) / 50) - 4) * Real.exp (1 / 50) := by
    ring
  rw [h4]
  have h5 : ((((51 * p - uM * Real.exp (-1)) / 50) - 4) * Real.exp (1 / 50))
        * Real.exp (-(1 / 50))
      = ((51 * p - uM * Real.exp (-1)) / 50) - 4 := by
    rw [mul_assoc, hEF, mul_one]
  rw [h5]
  field_simp
  ring
end DiplomP1
