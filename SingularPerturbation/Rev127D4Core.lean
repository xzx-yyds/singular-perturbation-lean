import SingularPerturbation.Rev127D4Dev

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

noncomputable def theta (τ t : ℝ) : ℝ := 1 - Real.exp (-(t - τ))

theorem theta_self (τ : ℝ) : theta τ τ = 0 := by
  simp [theta]

theorem theta_pos {τ t : ℝ} (h : τ < t) : 0 < theta τ t := by
  have he : Real.exp (-(t - τ)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  unfold theta; linarith

theorem theta_nonneg {τ t : ℝ} (h : τ ≤ t) : 0 ≤ theta τ t := by
  have he : Real.exp (-(t - τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  unfold theta; linarith

theorem theta_le_one {τ t : ℝ} : theta τ t ≤ 1 := by
  have he : 0 < Real.exp (-(t - τ)) := Real.exp_pos _
  unfold theta; linarith

theorem theta_eq_zero_iff {τ t : ℝ} (h : τ ≤ t) : theta τ t = 0 ↔ t = τ := by
  constructor
  · intro h0
    rcases lt_or_eq_of_le h with hlt | heq
    · exact absurd h0 (ne_of_gt (theta_pos hlt))
    · exact heq.symm
  · rintro rfl; exact theta_self _

theorem hasDerivAt_theta (τ t : ℝ) :
    HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := by
  have hinner : HasDerivAt (fun s : ℝ => -(s - τ)) (-1) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - τ) 1 t := (hasDerivAt_id t).sub_const τ
    have he : (fun s : ℝ => -(s - τ)) = -(fun s : ℝ => s - τ) := rfl
    rw [he]
    exact h1.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s - τ)))
      (Real.exp (-(t - τ)) * (-1)) t := hinner.exp
  have h2 : HasDerivAt (fun s : ℝ => (1 : ℝ) - Real.exp (-(s - τ)))
      (0 - Real.exp (-(t - τ)) * (-1)) t :=
    (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub hexp
  have h3 : (0 : ℝ) - Real.exp (-(t - τ)) * (-1) = Real.exp (-(t - τ)) := by ring
  rw [h3] at h2
  exact h2

noncomputable def foldP (P : EquationData) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * (|x - P.x0 t| + κ)

noncomputable def foldR (P : EquationData) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * ((x - P.x0 t) + κ)

noncomputable def foldL (P : EquationData) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * ((P.x0 t - x) + κ)

theorem foldP_eq_foldR {P : EquationData} {τ κ x t : ℝ} (h : P.x0 t < x) :
    foldP P τ κ x t = foldR P τ κ x t := by
  unfold foldP foldR
  rw [abs_of_pos (by linarith : (0:ℝ) < x - P.x0 t)]

theorem foldP_eq_foldL {P : EquationData} {τ κ x t : ℝ} (h : x < P.x0 t) :
    foldP P τ κ x t = foldL P τ κ x t := by
  unfold foldP foldL
  rw [abs_of_neg (by linarith : x - P.x0 t < 0)]
  ring_nf

theorem foldP_nonneg {P : EquationData} {τ κ x t : ℝ}
    (hτ : τ ≤ t) (hκ : 0 ≤ κ) : 0 ≤ foldP P τ κ x t := by
  have h1 : (0:ℝ) ≤ |x - P.x0 t| + κ := by
    have := abs_nonneg (x - P.x0 t); linarith
  exact mul_nonneg (theta_nonneg hτ) h1

theorem foldP_pos_of_iface {P : EquationData} {τ κ t : ℝ}
    (hτ : τ < t) (hκ : 0 < κ) : 0 < foldP P τ κ (P.x0 t) t := by
  unfold foldP
  rw [sub_self, abs_zero]
  exact mul_pos (theta_pos hτ) (by linarith)

theorem foldP_zero_iff {P : EquationData} {τ κ x t : ℝ}
    (hτ : τ ≤ t) (hκ : 0 < κ) : foldP P τ κ x t = 0 ↔ t = τ := by
  unfold foldP
  rw [mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · exact (theta_eq_zero_iff hτ).mp h1
    · have : (0:ℝ) ≤ |x - P.x0 t| := abs_nonneg _
      linarith
  · rintro rfl; exact Or.inl (theta_self _)

theorem abs_foldP_le {P : EquationData} {τ κ x t : ℝ}
    (ht : τ ≤ t) (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hi1 : -1 < P.x0 t) (hi2 : P.x0 t < 1) (hκ : 0 ≤ κ) :
    |foldP P τ κ x t| ≤ 2 + κ := by
  have h1 : |x - P.x0 t| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : 0 ≤ |x - P.x0 t| + κ := by linarith [abs_nonneg (x - P.x0 t)]
  have h3 : foldP P τ κ x t ≤ 1 * (2 + κ) := by
    unfold foldP
    exact mul_le_mul theta_le_one (by linarith) h2 (by norm_num)
  have h4 : 0 ≤ foldP P τ κ x t := foldP_nonneg ht hκ
  rw [abs_of_nonneg h4]
  simpa using h3

theorem foldR_hasDerivAt_x {P : EquationData} {τ κ x t : ℝ} :
    HasDerivAt (fun y => foldR P τ κ y t) (theta τ t) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - P.x0 t) + κ) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const (P.x0 t)).const_add κ
  have h2 := h1.const_mul (theta τ t)
  simpa [foldR, mul_one] using h2

theorem foldR_hasDerivAt_t {P : EquationData} {τ κ x t : ℝ}
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) :
    HasDerivAt (fun s => foldR P τ κ x s)
      (Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x - P.x0 s) + κ) (-deriv P.x0 t) t := by
    have := hx0.const_sub x
    simpa [sub_eq_add_neg] using (this.const_add κ)
  have h2 : HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := hasDerivAt_theta τ t
  exact h2.mul h1

theorem foldL_hasDerivAt_x {P : EquationData} {τ κ x t : ℝ} :
    HasDerivAt (fun y => foldL P τ κ y t) (-theta τ t) x := by
  have h1 : HasDerivAt (fun y : ℝ => (P.x0 t - y) + κ) (-1) x := by
    have h3 : HasDerivAt (fun y : ℝ => -y + (κ + P.x0 t)) (-1) x := by
      have := (hasDerivAt_id x).neg
      simpa using this.const_add (κ + P.x0 t)
    have he : (fun y : ℝ => (P.x0 t - y) + κ) = (fun y : ℝ => -y + (κ + P.x0 t)) := by
      funext y; ring
    rw [he]; exact h3
  have h2 := h1.const_mul (theta τ t)
  simpa [foldL, mul_neg] using h2

theorem foldL_hasDerivAt_t {P : EquationData} {τ κ x t : ℝ}
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) :
    HasDerivAt (fun s => foldL P τ κ x s)
      (Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (P.x0 s - x) + κ) (deriv P.x0 t) t := by
    simpa using (hx0.sub_const x).const_add κ
  have h2 : HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := hasDerivAt_theta τ t
  exact h2.mul h1

theorem foldP_hasDerivWithinAt_Ioi (P : EquationData) (τ κ t : ℝ) :
    HasDerivWithinAt (fun x => foldP P τ κ x t) (theta τ t)
      (Ioi (P.x0 t)) (P.x0 t) := by
  have hbase : HasDerivAt (fun y => foldR P τ κ y t) (theta τ t) (P.x0 t) :=
    foldR_hasDerivAt_x
  have hpt : foldP P τ κ (P.x0 t) t = foldR P τ κ (P.x0 t) t := by
    unfold foldP foldR; rw [sub_self, abs_zero]
  exact hbase.hasDerivWithinAt.congr (fun y hy => foldP_eq_foldR hy) hpt

theorem foldP_hasDerivWithinAt_Iio (P : EquationData) (τ κ t : ℝ) :
    HasDerivWithinAt (fun x => foldP P τ κ x t) (-(theta τ t))
      (Iio (P.x0 t)) (P.x0 t) := by
  have hbase : HasDerivAt (fun y => foldL P τ κ y t) (-(theta τ t)) (P.x0 t) :=
    foldL_hasDerivAt_x
  have hpt : foldP P τ κ (P.x0 t) t = foldL P τ κ (P.x0 t) t := by
    unfold foldP foldL; rw [sub_self, abs_zero]
  exact hbase.hasDerivWithinAt.congr (fun y hy => foldP_eq_foldL hy) hpt

theorem interfaceJump_foldP (P : EquationData) (τ κ t : ℝ) :
    interfaceJump P (fun x t => foldP P τ κ x t) t = 2 * theta τ t := by
  have h1 : derivWithin (fun x => foldP P τ κ x t) (Ioi (P.x0 t)) (P.x0 t) = theta τ t :=
    (foldP_hasDerivWithinAt_Ioi P τ κ t).derivWithin (uniqueDiffWithinAt_Ioi _)
  have h2 : derivWithin (fun x => foldP P τ κ x t) (Iio (P.x0 t)) (P.x0 t) = -(theta τ t) :=
    (foldP_hasDerivWithinAt_Iio P τ κ t).derivWithin (uniqueDiffWithinAt_Iio _)
  unfold interfaceJump
  rw [h1, h2]; ring

theorem foldP_dx_of_lt {P : EquationData} {τ κ x t : ℝ} (h : P.x0 t < x) :
    dx (fun x t => foldP P τ κ x t) x t = theta τ t := by
  unfold dx
  have hρ : (0:ℝ) < x - P.x0 t := by linarith
  have heq : (fun y => foldP P τ κ y t) =ᶠ[𝓝 x] (fun y => foldR P τ κ y t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < x - P.x0 t := by simpa [Real.dist_eq] using hy
    have h2 : P.x0 t < y := by
      have := abs_lt.mp h1
      linarith [this.1]
    exact foldP_eq_foldR h2
  rw [heq.deriv_eq]
  exact foldR_hasDerivAt_x.deriv

theorem foldP_dx_of_gt {P : EquationData} {τ κ x t : ℝ} (h : x < P.x0 t) :
    dx (fun x t => foldP P τ κ x t) x t = -(theta τ t) := by
  unfold dx
  have hρ : (0:ℝ) < P.x0 t - x := by linarith
  have heq : (fun y => foldP P τ κ y t) =ᶠ[𝓝 x] (fun y => foldL P τ κ y t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < P.x0 t - x := by simpa [Real.dist_eq] using hy
    have h2 : y < P.x0 t := by
      have := abs_lt.mp h1
      linarith [this.2]
    exact foldP_eq_foldL h2
  rw [heq.deriv_eq]
  exact foldL_hasDerivAt_x.deriv

theorem foldP_dxx_of_ne {P : EquationData} {τ κ x t : ℝ} (h : x ≠ P.x0 t) :
    dxx (fun x t => foldP P τ κ x t) x t = 0 := by
  unfold dxx
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hρ : (0:ℝ) < P.x0 t - x := by linarith
    have heq : (fun y => dx (fun x t => foldP P τ κ x t) y t) =ᶠ[𝓝 x]
        (fun _ => -(theta τ t)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < P.x0 t - x := by simpa [Real.dist_eq] using hy
      have h2 : y < P.x0 t := by
        have := abs_lt.mp h1; linarith [this.2]
      exact foldP_dx_of_gt h2
    rw [heq.deriv_eq, deriv_const]
  · have hρ : (0:ℝ) < x - P.x0 t := by linarith
    have heq : (fun y => dx (fun x t => foldP P τ κ x t) y t) =ᶠ[𝓝 x]
        (fun _ => theta τ t) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < x - P.x0 t := by simpa [Real.dist_eq] using hy
      have h2 : P.x0 t < y := by
        have := abs_lt.mp h1; linarith [this.1]
      exact foldP_dx_of_lt h2
    rw [heq.deriv_eq, deriv_const]

theorem foldP_dt_of_lt {P : EquationData} {τ κ x t : ℝ} (hx0c : ContinuousAt P.x0 t)
    (hxd : HasDerivAt P.x0 (deriv P.x0 t) t) (h : P.x0 t < x) :
    dt (fun x t => foldP P τ κ x t) x t =
      Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t) := by
  unfold dt
  have hnb : {s : ℝ | P.x0 s < x} ∈ 𝓝 t :=
    hx0c.preimage_mem_nhds (Iio_mem_nhds h)
  have heq : (fun s => foldP P τ κ x s) =ᶠ[𝓝 t] (fun s => foldR P τ κ x s) := by
    filter_upwards [hnb] with s hs
    exact foldP_eq_foldR hs
  rw [heq.deriv_eq]
  exact (foldR_hasDerivAt_t hxd).deriv

theorem foldP_dt_of_gt {P : EquationData} {τ κ x t : ℝ} (hx0c : ContinuousAt P.x0 t)
    (hxd : HasDerivAt P.x0 (deriv P.x0 t) t) (h : x < P.x0 t) :
    dt (fun x t => foldP P τ κ x t) x t =
      Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t := by
  unfold dt
  have hnb : {s : ℝ | x < P.x0 s} ∈ 𝓝 t :=
    hx0c.preimage_mem_nhds (Ioi_mem_nhds h)
  have heq : (fun s => foldP P τ κ x s) =ᶠ[𝓝 t] (fun s => foldL P τ κ x s) := by
    filter_upwards [hnb] with s hs
    exact foldP_eq_foldL hs
  rw [heq.deriv_eq]
  exact (foldL_hasDerivAt_t hxd).deriv

theorem abs_dt_foldP_le {P : EquationData} {τ κ x t K : ℝ}
    (hκ : 0 ≤ κ) (hx0c : ContinuousAt P.x0 t) (hxd : HasDerivAt P.x0 (deriv P.x0 t) t)
    (hside : x < P.x0 t ∨ P.x0 t < x) (hKx : |deriv P.x0 t| ≤ K) (ht : τ ≤ t)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hi1 : -1 < P.x0 t) (hi2 : P.x0 t < 1) :
    |dt (fun x t => foldP P τ κ x t) x t| ≤ 2 + κ + K := by
  have hθ0 : 0 ≤ theta τ t := theta_nonneg ht
  have hθ1 : theta τ t ≤ 1 := theta_le_one
  have hexp1 : Real.exp (-(t - τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hexpnn : 0 ≤ Real.exp (-(t - τ)) := (Real.exp_pos _).le
  rcases hside with hlt | hgt
  · have hval : dt (fun x t => foldP P τ κ x t) x t =
        Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t :=
      foldP_dt_of_gt hx0c hxd hlt
    rw [hval]
    have hA : |(P.x0 t - x) + κ| ≤ 2 + κ := by
      have h2 : |P.x0 t - x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have h3 : 0 ≤ (P.x0 t - x) + κ := by linarith
      rw [abs_of_nonneg h3]; linarith
    calc |Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t|
        ≤ |Real.exp (-(t - τ)) * ((P.x0 t - x) + κ)| + |theta τ t * deriv P.x0 t| :=
          abs_add_le _ _
      _ ≤ 1 * (2 + κ) + 1 * K := by
          apply add_le_add
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp1 hA (abs_nonneg _) (by norm_num)
          · rw [abs_mul, abs_of_nonneg hθ0]
            exact mul_le_mul hθ1 hKx (abs_nonneg _) (by linarith)
      _ = 2 + κ + K := by ring
  · have hval : dt (fun x t => foldP P τ κ x t) x t =
        Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t) :=
      foldP_dt_of_lt hx0c hxd hgt
    rw [hval]
    have hA : |(x - P.x0 t) + κ| ≤ 2 + κ := by
      have h2 : |x - P.x0 t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have h3 : 0 ≤ (x - P.x0 t) + κ := by linarith
      rw [abs_of_nonneg h3]; linarith
    calc |Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t)|
        ≤ |Real.exp (-(t - τ)) * ((x - P.x0 t) + κ)| + |theta τ t * (-deriv P.x0 t)| :=
          abs_add_le _ _
      _ ≤ 1 * (2 + κ) + 1 * K := by
          apply add_le_add
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp1 hA (abs_nonneg _) (by norm_num)
          · rw [abs_mul, abs_neg, abs_of_nonneg hθ0]
            exact mul_le_mul hθ1 hKx (abs_nonneg _) (by linarith)
      _ = 2 + κ + K := by ring

theorem linearOp_foldP_ge {P : EquationData} {τ κ ε K M N : ℝ} {b c : Function2}
    (hε : 0 < ε) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {x t : ℝ} (hside : x < P.x0 t ∨ P.x0 t < x)
    (hx0c : ContinuousAt P.x0 t) (hxd : HasDerivAt P.x0 (deriv P.x0 t) t)
    (hb : |b x t| ≤ M) (hc : c x t ≤ N)
    (hKx : |deriv P.x0 t| ≤ K) (ht : τ ≤ t)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hi1 : -1 < P.x0 t) (hi2 : P.x0 t < 1) :
    -(ε * (2 + κ + K) + M + N * (2 + κ)) ≤
      linearOp ε b c (fun x t => foldP P τ κ x t) x t := by
  have hφ : |foldP P τ κ x t| ≤ 2 + κ := abs_foldP_le ht hx1 hx2 hi1 hi2 hκ
  have hφnn : 0 ≤ foldP P τ κ x t := foldP_nonneg ht hκ
  have hθ0 : 0 ≤ theta τ t := theta_nonneg ht
  have hD := abs_dt_foldP_le hκ hx0c hxd hside hKx ht hx1 hx2 hi1 hi2
  have hD' := abs_le.mp hD
  have hφ' : foldP P τ κ x t ≤ 2 + κ := by
    rwa [abs_of_nonneg hφnn] at hφ
  have hcφ : c x t * foldP P τ κ x t ≤ N * (2 + κ) := by
    have h1 : c x t * foldP P τ κ x t ≤ N * foldP P τ κ x t :=
      mul_le_mul_of_nonneg_right hc hφnn
    have h2 : N * foldP P τ κ x t ≤ N * (2 + κ) := mul_le_mul_of_nonneg_left hφ' hN
    linarith
  have hb1 : |b x t * theta τ t| ≤ M := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc |b x t| * theta τ t ≤ M * 1 := mul_le_mul hb theta_le_one hθ0 hM
      _ = M := by ring
  have hb1' := abs_le.mp hb1
  rcases hside with hlt | hgt
  · have hdx : dx (fun x t => foldP P τ κ x t) x t = -(theta τ t) := foldP_dx_of_gt hlt
    have hdxx : dxx (fun x t => foldP P τ κ x t) x t = 0 := foldP_dxx_of_ne (ne_of_lt hlt)
    have hdt : dt (fun x t => foldP P τ κ x t) x t =
        Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t :=
      foldP_dt_of_gt hx0c hxd hlt
    rw [hdt] at hD'
    unfold linearOp
    rw [hdxx, hdt, hdx]
    nlinarith [hD'.1, hD'.2, hb1'.1, hb1'.2, hε.le, hcφ]
  · have hdx : dx (fun x t => foldP P τ κ x t) x t = theta τ t := foldP_dx_of_lt hgt
    have hdxx : dxx (fun x t => foldP P τ κ x t) x t = 0 := foldP_dxx_of_ne (ne_of_gt hgt)
    have hdt : dt (fun x t => foldP P τ κ x t) x t =
        Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t) :=
      foldP_dt_of_lt hx0c hxd hgt
    rw [hdt] at hD'
    unfold linearOp
    rw [hdxx, hdt, hdx]
    nlinarith [hD'.1, hD'.2, hb1'.1, hb1'.2, hε.le, hcφ]

theorem continuousOn_foldP {P : EquationData} {τ κ : ℝ} (hx0 : Continuous P.x0) :
    ContinuousOn (fun p : ℝ × ℝ => foldP P τ κ p.1 p.2) (futureClosed τ) := by
  have hinner : Continuous (fun s : ℝ => -(s - τ)) :=
    (continuous_id.sub continuous_const).neg
  have hθ : Continuous (fun p : ℝ × ℝ => theta τ p.2) := by
    unfold theta
    exact continuous_const.sub (Real.continuous_exp.comp (hinner.comp continuous_snd))
  have h1 : Continuous (fun p : ℝ × ℝ => |p.1 - P.x0 p.2| + κ) :=
    ((continuous_fst.sub (hx0.comp continuous_snd)).abs).add continuous_const
  exact (hθ.mul h1).continuousOn

theorem dx_affine {u φ : Function2} {m δ y t : ℝ}
    (hu : DifferentiableAt ℝ (fun z => u z t) y)
    (hφ : DifferentiableAt ℝ (fun z => φ z t) y) :
    dx (fun x t => (u x t - m) - δ * φ x t) y t = dx u y t - δ * dx φ y t := by
  have hu' : HasDerivAt (fun z : ℝ => u z t) (dx u y t) y := hu.hasDerivAt
  have hφ' : HasDerivAt (fun z : ℝ => φ z t) (dx φ y t) y := hφ.hasDerivAt
  have hsum : HasDerivAt (fun z : ℝ => (u z t - m) - δ * φ z t) (dx u y t - δ * dx φ y t) y :=
    (hu'.sub_const m).sub (hφ'.const_mul δ)
  simp only [dx]
  exact hsum.deriv

theorem dxx_affine {u φ : Function2} {m δ y t : ℝ}
    (hu1 : ∀ z, HasDerivAt (fun w => u w t) (dx u z t) z)
    (hφ1 : ∀ z, HasDerivAt (fun w => φ w t) (dx φ z t) z)
    (hu2 : HasDerivAt (fun z => dx u z t) (dxx u y t) y)
    (hφ2 : HasDerivAt (fun z => dx φ z t) (dxx φ y t) y) :
    dxx (fun x t => (u x t - m) - δ * φ x t) y t = dxx u y t - δ * dxx φ y t := by
  have heq : (fun z => dx (fun x t => (u x t - m) - δ * φ x t) z t)
      = (fun z => dx u z t - δ * dx φ z t) := by
    funext z
    exact dx_affine (hu1 z).differentiableAt (hφ1 z).differentiableAt
  have hd : HasDerivAt (fun z => dx (fun x t => (u x t - m) - δ * φ x t) z t)
      (dxx u y t - δ * dxx φ y t) y := by
    rw [heq]
    exact hu2.sub (hφ2.const_mul δ)
  simp only [dxx]
  exact hd.deriv

theorem dt_affine {u φ : Function2} {m δ x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s => u x s) t)
    (hφ : DifferentiableAt ℝ (fun s => φ x s) t) :
    dt (fun x t => (u x t - m) - δ * φ x t) x t = dt u x t - δ * dt φ x t := by
  have hu' : HasDerivAt (fun s : ℝ => u x s) (dt u x t) t := hu.hasDerivAt
  have hφ' : HasDerivAt (fun s : ℝ => φ x s) (dt φ x t) t := hφ.hasDerivAt
  have hsum : HasDerivAt (fun s : ℝ => (u x s - m) - δ * φ x s) (dt u x t - δ * dt φ x t) t :=
    (hu'.sub_const m).sub (hφ'.const_mul δ)
  simp only [dt]
  exact hsum.deriv

theorem hasDerivAt_nonpos_of_right_min {g : ℝ → ℝ} {D S ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivAt g D S) (hmin : ∀ s, S - ρ < s → s ≤ S → g S ≤ g s) :
    D ≤ 0 := by
  have hslope : Tendsto (slope g S) (𝓝[≠] S) (𝓝 D) := hg.tendsto_slope
  have hsub : Iio S ⊆ {x : ℝ | x ≠ S} := fun x hx => ne_of_lt hx
  have hsl : Tendsto (slope g S) (𝓝[Iio S] S) (𝓝 D) :=
    hslope.mono_left (nhdsWithin_mono S hsub)
  refine isClosed_Iic.mem_of_tendsto hsl ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : S - ρ < S)),
    self_mem_nhdsWithin] with s h1 h2
  have hsS : s < S := h2
  have hge : 0 ≤ g s - g S := by linarith [hmin s h1 hsS.le]
  have hneg : s - S < 0 := by linarith
  simp only [slope_fun_def_field, mem_Iic]
  exact div_nonpos_of_nonneg_of_nonpos hge hneg.le

theorem foldP_hasDerivAt_of_gt {P : EquationData} {τ κ y t : ℝ} (h : P.x0 t < y) :
    HasDerivAt (fun z => foldP P τ κ z t) (theta τ t) y := by
  have hρ : (0:ℝ) < y - P.x0 t := by linarith
  have he : (fun z => foldP P τ κ z t) =ᶠ[𝓝 y] (fun z => foldR P τ κ z t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
    intro z hz
    have h1 : |z - y| < y - P.x0 t := by simpa [Real.dist_eq] using hz
    exact foldP_eq_foldR (by linarith [abs_lt.mp h1 |>.1])
  exact (foldR_hasDerivAt_x (τ := τ) (κ := κ) (t := t) (x := y)).congr_of_eventuallyEq he

theorem foldP_hasDerivAt_of_lt {P : EquationData} {τ κ y t : ℝ} (h : y < P.x0 t) :
    HasDerivAt (fun z => foldP P τ κ z t) (-(theta τ t)) y := by
  have hρ : (0:ℝ) < P.x0 t - y := by linarith
  have he : (fun z => foldP P τ κ z t) =ᶠ[𝓝 y] (fun z => foldL P τ κ z t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
    intro z hz
    have h1 : |z - y| < P.x0 t - y := by simpa [Real.dist_eq] using hz
    exact foldP_eq_foldL (by linarith [abs_lt.mp h1 |>.2])
  exact (foldL_hasDerivAt_x (τ := τ) (κ := κ) (t := t) (x := y)).congr_of_eventuallyEq he

theorem linearOp_pos_of_neg_interior_min' {ε : ℝ} {b c Θ : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → Θ p.1 p.2 ≤ Θ q.1 q.2)
    (hdx : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (hneg : Θ p.1 p.2 < 0) (hc : 0 < c p.1 p.2) :
    0 < linearOp ε b c Θ p.1 p.2 := by
  obtain ⟨hdx0, hdt0⟩ := section_deriv_eq_zero_of_le hη hmin
  have hdxval : dx Θ p.1 p.2 = 0 := hdx0 _ (hdx p.1 (by constructor <;> linarith))
  have hdtval : dt Θ p.1 p.2 = 0 := hdt0 _ hdt
  have hdxxnn : 0 ≤ dxx Θ p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη hdx hdxx
      (fun y hy => hmin (y, p.2) (by simpa [Real.dist_eq] using hy) (by simpa using hη))
  have h1 : 0 ≤ ε * dxx Θ p.1 p.2 := mul_nonneg hε.le hdxxnn
  have h2 : 0 < -(c p.1 p.2 * Θ p.1 p.2) := by nlinarith [hc, hneg]
  have : linearOp ε b c Θ p.1 p.2 = ε * dxx Θ p.1 p.2 + -(c p.1 p.2 * Θ p.1 p.2) := by
    simp only [linearOp, hdxval, hdtval]
    ring
  rw [this]
  linarith

theorem no_neg_min_interior {τ S ε γ η : ℝ} {b c Θ : Function2} {p : ℝ × ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hη : 0 < η)
    (hηx : η ≤ min (p.1 + 1) (1 - p.1)) (hηt : η ≤ min (p.2 - τ) (S - p.2))
    (hmin : IsMinOn (Function.uncurry Θ) (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p)
    (hneg : Θ p.1 p.2 < 0) (hc : γ ≤ c p.1 p.2)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hdx : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (heq : linearOp ε b c Θ p.1 p.2 ≤ 0) : False := by
  have hloc : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → Θ p.1 p.2 ≤ Θ q.1 q.2 := by
    intro q h1 h2
    have ha := abs_lt.mp h1
    have hb := abs_lt.mp h2
    have hx1 : min (p.1 + 1) (1 - p.1) ≤ p.1 + 1 := min_le_left _ _
    have hx2 : min (p.1 + 1) (1 - p.1) ≤ 1 - p.1 := min_le_right _ _
    have ht1 : min (p.2 - τ) (S - p.2) ≤ p.2 - τ := min_le_left _ _
    have ht2 : min (p.2 - τ) (S - p.2) ≤ S - p.2 := min_le_right _ _
    have hq1 : q.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1, hx1, hηx], by linarith [ha.2, hx2, hηx]⟩
    have hq2 : τ ≤ q.2 := by linarith [hb.1, ht1, hηt]
    have hq3 : q.2 ≤ S := by linarith [hb.2, ht2, hηt]
    exact hmin ⟨⟨hq1, hq2⟩, hq3⟩
  have hpos := linearOp_pos_of_neg_interior_min' (ε := ε) (b := b) (c := c) (Θ := Θ)
    hε hη hloc hdx hdxx hdt hneg (by linarith)
  exact absurd hpos (not_lt.mpr heq)

theorem no_neg_min_interface {P : EquationData} {τ S δ κ m : ℝ} {w : Function2} {t : ℝ}
    (hδ : 0 < δ) (hθ : 0 < theta τ t) (hbnd : -1 < P.x0 t ∧ P.x0 t < 1)
    (hτt : τ ≤ t) (htS : t ≤ S)
    (hmin : IsMinOn (Function.uncurry (fun x t => (w x t - m) - δ * foldP P τ κ x t))
      (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) (P.x0 t, t))
    (hjump : interfaceJump P w t ≤ 0)
    (htrL : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t)) (Iio (P.x0 t)) (P.x0 t))
    (htrR : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t)) (Ioi (P.x0 t)) (P.x0 t)) :
    False := by
  have hρ1 : 0 < P.x0 t + 1 := by linarith [hbnd.1]
  have hρ2 : 0 < 1 - P.x0 t := by linarith [hbnd.2]

  have hLval : HasDerivWithinAt (fun z => (w z t - m) - δ * foldP P τ κ z t)
      (derivWithin (fun z => w z t) (Iio (P.x0 t)) (P.x0 t) - δ * (-(theta τ t)))
      (Iio (P.x0 t)) (P.x0 t) :=
    (htrL.sub_const m).sub ((foldP_hasDerivWithinAt_Iio P τ κ t).const_mul δ)
  have hL := derivWithin_Iio_nonpos_of_le hρ1 hLval (fun y hy1 hy2 => by
    have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem : ((y, t) : ℝ × ℝ) ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨hy, hτt⟩, htS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this)

  have hRval : HasDerivWithinAt (fun z => (w z t - m) - δ * foldP P τ κ z t)
      (derivWithin (fun z => w z t) (Ioi (P.x0 t)) (P.x0 t) - δ * theta τ t)
      (Ioi (P.x0 t)) (P.x0 t) :=
    (htrR.sub_const m).sub ((foldP_hasDerivWithinAt_Ioi P τ κ t).const_mul δ)
  have hR := derivWithin_Ioi_nonneg_of_le hρ2 hRval (fun y hy1 hy2 => by
    have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem : ((y, t) : ℝ × ℝ) ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨hy, hτt⟩, htS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this)

  have hjumpΘ : interfaceJump P (fun x t => (w x t - m) - δ * foldP P τ κ x t) t
      = interfaceJump P w t - 2 * δ * theta τ t := by
    unfold interfaceJump
    have h1 : derivWithin (fun x => (w x t - m) - δ * foldP P τ κ x t) (Iio (P.x0 t)) (P.x0 t)
        = derivWithin (fun z => w z t) (Iio (P.x0 t)) (P.x0 t) - δ * (-(theta τ t)) :=
      (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
    have h2 : derivWithin (fun x => (w x t - m) - δ * foldP P τ κ x t) (Ioi (P.x0 t)) (P.x0 t)
        = derivWithin (fun z => w z t) (Ioi (P.x0 t)) (P.x0 t) - δ * theta τ t :=
      (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
    rw [h1, h2]; ring
  have hnonneg : 0 ≤ interfaceJump P (fun x t => (w x t - m) - δ * foldP P τ κ x t) t := by
    unfold interfaceJump
    have h1 : derivWithin (fun x => (w x t - m) - δ * foldP P τ κ x t) (Iio (P.x0 t)) (P.x0 t)
        = derivWithin (fun z => w z t) (Iio (P.x0 t)) (P.x0 t) - δ * (-(theta τ t)) :=
      (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
    have h2 : derivWithin (fun x => (w x t - m) - δ * foldP P τ κ x t) (Ioi (P.x0 t)) (P.x0 t)
        = derivWithin (fun z => w z t) (Ioi (P.x0 t)) (P.x0 t) - δ * theta τ t :=
      (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
    rw [h1, h2]
    linarith
  rw [hjumpΘ] at hnonneg
  have hstr : interfaceJump P w t - 2 * δ * theta τ t < 0 := by
    nlinarith [hjump, hδ, hθ]
  linarith

theorem no_neg_min_top {τ S ε γ : ℝ} {b c Θ : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hpS : p.2 = S) (hη : 0 < η)
    (hmin : IsMinOn (Function.uncurry Θ) (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p)
    (hp1 : -1 < p.1) (hp2 : p.1 < 1) (hpt : τ < p.2)
    (hneg : Θ p.1 p.2 < 0) (hc : γ ≤ c p.1 p.2)
    (hdxη : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hminx : ∀ y, |y - p.1| < η → Θ p.1 p.2 ≤ Θ y p.2)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (heq : linearOp ε b c Θ p.1 p.2 ≤ 0) : False := by
  have hdx0 : dx Θ p.1 p.2 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hdxη p.1 (by constructor <;> linarith))
    show ∀ᶠ y in 𝓝 p.1, Θ p.1 p.2 ≤ Θ y p.2
    rw [Metric.eventually_nhds_iff]
    exact ⟨η, hη, fun y hy => hminx y (by simpa [Real.dist_eq] using hy)⟩
  have hdxxnn : 0 ≤ dxx Θ p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη hdxη hdxx hminx
  have hdtle : dt Θ p.1 p.2 ≤ 0 := by
    have hρ' : 0 < p.2 - τ := by linarith
    refine hasDerivAt_nonpos_of_right_min (g := fun s => Θ p.1 s) (D := dt Θ p.1 p.2)
      (S := p.2) (ρ := p.2 - τ) hρ' hdt ?_
    intro s h1 h2
    have hsτ : τ ≤ s := by linarith
    have hsS : s ≤ S := by linarith
    have hsx1 : -1 ≤ p.1 := by linarith
    have hsx2 : p.1 ≤ 1 := by linarith
    have hmem : (p.1, s) ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨⟨hsx1, hsx2⟩, hsτ⟩, hsS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this
  have hval : linearOp ε b c Θ p.1 p.2 = ε * dxx Θ p.1 p.2 - ε * dt Θ p.1 p.2 -
      b p.1 p.2 * dx Θ p.1 p.2 - c p.1 p.2 * Θ p.1 p.2 := by
    unfold linearOp; ring
  have hpos : 0 < linearOp ε b c Θ p.1 p.2 := by
    rw [hval, hdx0]
    have h1 : 0 < -c p.1 p.2 * Θ p.1 p.2 := by nlinarith [hγ, hc, hneg]
    nlinarith [hε, hdxxnn, hdtle]
  linarith

end Rev126ReviewPlanD4
