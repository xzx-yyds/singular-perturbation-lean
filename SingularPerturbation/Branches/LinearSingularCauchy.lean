import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology intervalIntegral
namespace DiplomP2b
theorem localIsolated_of_deriv_neg {f : ℝ → ℝ} {y0 : ℝ}
    (hdiff : Differentiable ℝ f) (hf0 : f y0 = 0) (hderiv : deriv f y0 < 0)
    (hcont : ContinuousAt (deriv f) y0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - y0| < δ → f y = 0 → y = y0 := by
  have hhalf : deriv f y0 < deriv f y0 / 2 := by linarith
  have hnhds : Set.Iio (deriv f y0 / 2) ∈ 𝓝 (deriv f y0) := Iio_mem_nhds hhalf
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont hnhds)
  refine ⟨δ, hδpos, ?_⟩
  intro y hy hfy
  by_contra hne
  have hball : dist y y0 < δ := by
    rwa [Real.dist_eq]
  have hdy : deriv f y < deriv f y0 / 2 := hδ hball
  have hyabs : -(δ) < y - y0 ∧ y - y0 < δ := abs_lt.mp hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    have hcontOn : ContinuousOn f (Set.Icc y y0) := hdiff.continuous.continuousOn
    obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope f hlt hcontOn hdiff.differentiableOn
    have hcz : deriv f c = 0 := by
      rw [hcs, hfy, hf0]
      ring
    have hcball : dist c y0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [hc.1]; linarith [hc.2]]
    have hmem : deriv f c < deriv f y0 / 2 := hδ hcball
    rw [hcz] at hmem
    linarith
  ·
    have hcontOn : ContinuousOn f (Set.Icc y0 y) := hdiff.continuous.continuousOn
    obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope f hgt hcontOn hdiff.differentiableOn
    have hcz : deriv f c = 0 := by
      rw [hcs, hfy, hf0]
      ring
    have hcball : dist c y0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [hc.1]; linarith [hc.2, hyabs.2]]
    have hmem : deriv f c < deriv f y0 / 2 := hδ hcball
    rw [hcz] at hmem
    linarith
noncomputable def homSol (ε : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp ((1 / ε) * ∫ s in (0 : ℝ)..x, a s)
theorem homSol_zero (ε : ℝ) (a : ℝ → ℝ) : homSol ε a 0 = 1 := by
  simp [homSol]
theorem homSol_pos (ε : ℝ) (a : ℝ → ℝ) (x : ℝ) : 0 < homSol ε a x :=
  Real.exp_pos _
theorem hasDerivAt_integral (a : ℝ → ℝ) (ha : Continuous a) (x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, a s) (a x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable 0 x)
    (ha.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
    ha.continuousAt
theorem continuous_integral (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, a s) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact (hasDerivAt_integral a ha u).continuousAt
theorem continuous_homSol (ε : ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun x : ℝ => homSol ε a x) := by
  unfold homSol
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_integral a ha))
theorem homSol_solves (ε : ℝ) (a : ℝ → ℝ) (hε : ε ≠ 0) (ha : Continuous a) (x : ℝ) :
    ε * deriv (homSol ε a) x = a x * homSol ε a x := by
  have h1 : HasDerivAt (fun u : ℝ => (1 / ε) * ∫ s in (0 : ℝ)..u, a s)
      ((1 / ε) * a x) x :=
    (hasDerivAt_integral a ha x).const_mul (1 / ε)
  have h2 := h1.exp
  have hd : deriv (homSol ε a) x
      = Real.exp ((1 / ε) * ∫ s in (0 : ℝ)..x, a s) * ((1 / ε) * a x) := by
    rw [show homSol ε a = fun u : ℝ => Real.exp ((1 / ε) * ∫ s in (0 : ℝ)..u, a s) from rfl]
    exact h2.deriv
  rw [hd]
  unfold homSol
  field_simp [hε]
noncomputable def linSol (ε : ℝ) (a b : ℝ → ℝ) (y0 : ℝ) (x : ℝ) : ℝ :=
  homSol ε a x * (y0 + (1 / ε) * ∫ s in (0 : ℝ)..x, b s / homSol ε a s)
theorem linSol_init (ε : ℝ) (a b : ℝ → ℝ) (y0 : ℝ) :
    linSol ε a b y0 0 = y0 := by
  simp [linSol, homSol]
theorem linSol_solves (ε : ℝ) (a b : ℝ → ℝ) (y0 : ℝ)
    (hε : ε ≠ 0) (ha : Continuous a) (hb : Continuous b) (x : ℝ) :
    ε * deriv (linSol ε a b y0) x = a x * linSol ε a b y0 x + b x := by
  have hΦc : Continuous (fun s : ℝ => homSol ε a s) := continuous_homSol ε a ha
  have hGc : Continuous (fun s : ℝ => b s / homSol ε a s) :=
    hb.div hΦc (fun s => (homSol_pos ε a s).ne')

  have hGd : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, b s / homSol ε a s)
      (b x / homSol ε a x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hGc.intervalIntegrable 0 x)
      (hGc.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
      hGc.continuousAt
  have hlin : HasDerivAt
      (fun u : ℝ => y0 + (1 / ε) * ∫ s in (0 : ℝ)..u, b s / homSol ε a s)
      ((1 / ε) * (b x / homSol ε a x)) x :=
    (hGd.const_mul (1 / ε)).const_add y0

  have hΦd : HasDerivAt (fun u : ℝ => homSol ε a u) (a x * homSol ε a x / ε) x := by
    have h1 : HasDerivAt (fun u : ℝ => (1 / ε) * ∫ s in (0 : ℝ)..u, a s)
        ((1 / ε) * a x) x :=
      (hasDerivAt_integral a ha x).const_mul (1 / ε)
    have h2 := h1.exp
    have hval : Real.exp ((1 / ε) * ∫ s in (0 : ℝ)..x, a s) * ((1 / ε) * a x)
        = a x * homSol ε a x / ε := by
      unfold homSol
      ring
    rw [hval] at h2
    simpa [homSol] using h2
  have hprod := hΦd.mul hlin
  have hval : (a x * homSol ε a x / ε)
        * (y0 + (1 / ε) * ∫ s in (0 : ℝ)..x, b s / homSol ε a s)
      + homSol ε a x * ((1 / ε) * (b x / homSol ε a x))
      = (a x * linSol ε a b y0 x + b x) / ε := by
    unfold linSol
    field_simp [hε, (homSol_pos ε a x).ne']
  rw [hval] at hprod
  have hd : deriv (linSol ε a b y0) x = (a x * linSol ε a b y0 x + b x) / ε := by
    rw [show linSol ε a b y0 = fun u : ℝ =>
      homSol ε a u * (y0 + (1 / ε) * ∫ s in (0 : ℝ)..u, b s / homSol ε a s) from rfl]
    have hfun : ((fun u : ℝ => homSol ε a u) *
        fun u : ℝ => y0 + (1 / ε) * ∫ s in (0 : ℝ)..u, b s / homSol ε a s)
        = fun u : ℝ =>
          homSol ε a u * (y0 + (1 / ε) * ∫ s in (0 : ℝ)..u, b s / homSol ε a s) := by
      funext u
      rfl
    rw [hfun] at hprod
    exact hprod.deriv
  rw [hd]
  field_simp [hε]
noncomputable def constSol (ε κ : ℝ) (b : ℝ → ℝ) (y0 : ℝ) (x : ℝ) : ℝ :=
  linSol ε (fun _ => -κ) b y0 x
theorem constSol_init (ε κ : ℝ) (b : ℝ → ℝ) (y0 : ℝ) :
    constSol ε κ b y0 0 = y0 :=
  linSol_init ε _ b y0
theorem constSol_solves (ε κ : ℝ) (b : ℝ → ℝ) (y0 : ℝ)
    (hε : ε ≠ 0) (hb : Continuous b) (x : ℝ) :
    ε * deriv (constSol ε κ b y0) x = -κ * constSol ε κ b y0 x + b x :=
  linSol_solves ε (fun _ => -κ) b y0 hε continuous_const hb x
theorem homSol_const (ε κ y : ℝ) :
    homSol ε (fun _ : ℝ => -κ) y = Real.exp (-(κ * y) / ε) := by
  unfold homSol
  congr 1
  rw [intervalIntegral.integral_const]
  simp
  ring
theorem integral_exp_const {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≠ 0) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) = (ε / κ) * (Real.exp (κ * x / ε) - 1) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => (ε / κ) * Real.exp (κ * t / ε)) (Real.exp (κ * s / ε)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => κ * t / ε) (κ / ε) s := by
      simpa using ((hasDerivAt_id s).const_mul κ).div_const ε
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (κ * t / ε))
        (Real.exp (κ * s / ε) * (κ / ε)) s := h1.exp
    have h4 := h3.const_mul (ε / κ)
    have hval : ε / κ * (Real.exp (κ * s / ε) * (κ / ε)) = Real.exp (κ * s / ε) := by
      field_simp [hε, hκ]
    rw [hval] at h4
    exact h4
  have hcont : Continuous (fun s : ℝ => Real.exp (κ * s / ε)) :=
    Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => κ * s / ε)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
  simp
  ring
theorem integral_sub_exp_const {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≠ 0) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (κ * s / ε)
      = (ε / κ) ^ 2 * (Real.exp (κ * x / ε) - 1) - (ε / κ) * x := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => (ε / κ) * (x - t) * Real.exp (κ * t / ε)
          + (ε / κ) ^ 2 * Real.exp (κ * t / ε))
        ((x - s) * Real.exp (κ * s / ε)) s := by
    intro s _

    have hA : HasDerivAt (fun t : ℝ => (ε / κ) * (x - t)) (-(ε / κ)) s := by
      have hid : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
      have h1 : HasDerivAt (fun t : ℝ => x - t) (-1) s := by
        simpa using hid.const_sub x
      simpa using h1.const_mul (ε / κ)
    have h2 : HasDerivAt (fun t : ℝ => κ * t / ε) (κ / ε) s := by
      simpa using ((hasDerivAt_id s).const_mul κ).div_const ε
    have hB : HasDerivAt (fun t : ℝ => Real.exp (κ * t / ε))
        (Real.exp (κ * s / ε) * (κ / ε)) s := h2.exp
    have hp := hA.mul hB
    have hC : HasDerivAt (fun t : ℝ => (ε / κ) ^ 2 * Real.exp (κ * t / ε))
        ((ε / κ) ^ 2 * (Real.exp (κ * s / ε) * (κ / ε))) s := hB.const_mul _
    have hsum := hp.add hC
    have hfun : (((fun t : ℝ => (ε / κ) * (x - t)) * fun t : ℝ => Real.exp (κ * t / ε))
        + fun t : ℝ => (ε / κ) ^ 2 * Real.exp (κ * t / ε))
        = fun t : ℝ => (ε / κ) * (x - t) * Real.exp (κ * t / ε)
          + (ε / κ) ^ 2 * Real.exp (κ * t / ε) := by
      funext t
      rfl
    rw [hfun] at hsum
    have hval : (-(ε / κ)) * Real.exp (κ * s / ε)
          + (ε / κ) * (x - s) * (Real.exp (κ * s / ε) * (κ / ε))
          + (ε / κ) ^ 2 * (Real.exp (κ * s / ε) * (κ / ε))
        = (x - s) * Real.exp (κ * s / ε) := by
      field_simp [hε, hκ]
      ring
    rw [hval] at hsum
    exact hsum
  have hcont : Continuous (fun s : ℝ => (x - s) * Real.exp (κ * s / ε)) :=
    (continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => κ * s / ε))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
  have h0 : Real.exp (κ * 0 / ε) = 1 := by simp
  rw [h0]
  field_simp [hε, hκ]
  ring
theorem constSol_error_alg (E I y0 bx k e : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (hE : E ≠ 0) :
    E * (y0 + (1 / e) * (I + bx * (e / k * (E⁻¹ - 1)))) - bx / k
      = E * (y0 - bx / k) + E * ((1 / e) * I) := by
  field_simp
  ring
theorem constSol_error {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≠ 0)
    (b : ℝ → ℝ) (hb : Continuous b) (y0 x : ℝ) :
    constSol ε κ b y0 x - b x / κ
      = Real.exp (-(κ * x) / ε) * (y0 - b x / κ)
        + Real.exp (-(κ * x) / ε) *
            ((1 / ε) * ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x)) := by
  have hexp_inv : ∀ s : ℝ, Real.exp (κ * s / ε) = (Real.exp (-(κ * s) / ε))⁻¹ := by
    intro s
    have h := Real.exp_neg (x := -(κ * s) / ε)
    rw [show -(-(κ * s) / ε) = κ * s / ε by ring] at h
    exact h
  have hdiv : ∀ s : ℝ, b s / Real.exp (-(κ * s) / ε) = b s * Real.exp (κ * s / ε) := by
    intro s
    rw [div_eq_mul_inv, ← hexp_inv s]
  have hEcont : Continuous (fun s : ℝ => Real.exp (κ * s / ε)) :=
    Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => κ * s / ε)
  have hcont2 : Continuous (fun s : ℝ => Real.exp (κ * s / ε) * (b s - b x)) :=
    hEcont.mul (hb.sub continuous_const)
  have hsplit : (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * b s)
      = (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))
        + b x * (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε)) := by
    calc (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * b s)
        = (∫ s in (0 : ℝ)..x,
            (Real.exp (κ * s / ε) * (b s - b x) + b x * Real.exp (κ * s / ε))) :=
          intervalIntegral.integral_congr (fun s _ => by ring)
      _ = (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))
            + (∫ s in (0 : ℝ)..x, b x * Real.exp (κ * s / ε)) := by
          rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
            (f := fun s : ℝ => Real.exp (κ * s / ε) * (b s - b x))
            (g := fun s : ℝ => b x * Real.exp (κ * s / ε))
            (hcont2.intervalIntegrable 0 x)
            ((continuous_const.mul hEcont).intervalIntegrable 0 x)]
      _ = (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))
            + b x * (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε)) := by
          rw [intervalIntegral.integral_const_mul]
  unfold constSol linSol
  have hmix : ∀ s : ℝ, homSol ε (fun _ : ℝ => -κ) s = Real.exp (-(κ * s) / ε) :=
    fun s => homSol_const ε κ s
  simp only [hmix]
  have hIntEq : ∫ s in (0 : ℝ)..x, b s / Real.exp (-(κ * s) / ε)
      = ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * b s :=
    intervalIntegral.integral_congr (fun s _ => by rw [hdiv s]; ring)
  rw [hIntEq]
  rw [hsplit, integral_exp_const hε hκ x, hexp_inv x]
  exact constSol_error_alg (Real.exp (-(κ * x) / ε))
    (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x)) y0 (b x) κ ε
    hε hκ (Real.exp_pos _).ne'
theorem abs_integral_error_le {ε κ L : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hLip : ∀ s t : ℝ, |b s - b t| ≤ L * |s - t|) {x : ℝ} (hx : 0 ≤ x) :
    |∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x)|
      ≤ L * ((ε / κ) ^ 2 * (Real.exp (κ * x / ε) - 1) - (ε / κ) * x) := by
  have hexpcont : Continuous (fun s : ℝ => Real.exp (κ * s / ε)) :=
    Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => κ * s / ε)
  have hfcont : Continuous (fun s : ℝ => Real.exp (κ * s / ε) * (b s - b x)) :=
    hexpcont.mul (hb.sub continuous_const)
  have hgcont : Continuous (fun s : ℝ => Real.exp (κ * s / ε) * (L * (x - s))) :=
    hexpcont.mul (continuous_const.mul (continuous_const.sub continuous_id))
  calc |∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x)|
      ≤ ∫ s in (0 : ℝ)..x, |Real.exp (κ * s / ε) * (b s - b x)| := by
        have h := intervalIntegral.norm_integral_le_integral_norm
          (μ := MeasureTheory.volume)
          (f := fun s : ℝ => Real.exp (κ * s / ε) * (b s - b x)) hx
        simpa [Real.norm_eq_abs] using h
    _ ≤ ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (L * (x - s)) := by
        apply intervalIntegral.integral_mono_on hx
          (hfcont.abs.intervalIntegrable 0 x) (hgcont.intervalIntegrable 0 x)
        intro s hs
        have hsx : s ≤ x := hs.2
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 := hLip s x
        rw [abs_of_nonpos (by linarith : s - x ≤ 0)] at h1
        linarith
    _ = L * ((ε / κ) ^ 2 * (Real.exp (κ * x / ε) - 1) - (ε / κ) * x) := by
        have e1 : (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (L * (x - s)))
            = ∫ s in (0 : ℝ)..x, L * (Real.exp (κ * s / ε) * (x - s)) :=
          intervalIntegral.integral_congr (fun s _ => by ring)
        rw [e1, intervalIntegral.integral_const_mul]
        have e2 : (∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (x - s))
            = ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (κ * s / ε) :=
          intervalIntegral.integral_congr (fun s _ => by ring)
        rw [e2, integral_sub_exp_const hε.ne' hκ.ne']
theorem constSol_error_bound {ε κ L : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hLnn : 0 ≤ L)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hLip : ∀ s t : ℝ, |b s - b t| ≤ L * |s - t|) (y0 : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |constSol ε κ b y0 x - b x / κ|
      ≤ Real.exp (-(κ * x) / ε) * |y0 - b x / κ| + L * ε / κ ^ 2 := by
  rw [constSol_error hε.ne' hκ.ne' b hb y0 x]
  have hEpos : 0 < Real.exp (-(κ * x) / ε) := Real.exp_pos _
  set M : ℝ := (ε / κ) ^ 2 * (Real.exp (κ * x / ε) - 1) - (ε / κ) * x with hMdef
  have hI : |∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x)| ≤ L * M := by
    rw [hMdef]
    exact abs_integral_error_le hε hκ b hb hLip hx
  have h2 : |Real.exp (-(κ * x) / ε) *
        ((1 / ε) * ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))|
      ≤ Real.exp (-(κ * x) / ε) * ((1 / ε) * (L * M)) := by
    rw [abs_mul, abs_of_pos hEpos]
    apply mul_le_mul_of_nonneg_left _ hEpos.le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ε)]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have hMle : M ≤ (ε / κ) ^ 2 * Real.exp (κ * x / ε) := by
    rw [hMdef]
    have h1 : 0 ≤ ε / κ := by positivity
    have hx1 : 0 ≤ (ε / κ) * x := mul_nonneg h1 hx
    nlinarith [sq_nonneg (ε / κ)]
  have hEM : Real.exp (-(κ * x) / ε) * M ≤ (ε / κ) ^ 2 := by
    have h3 : Real.exp (-(κ * x) / ε) * Real.exp (κ * x / ε) = 1 := by
      rw [← Real.exp_add]
      have h4 : -(κ * x) / ε + κ * x / ε = 0 := by ring
      rw [h4, Real.exp_zero]
    calc Real.exp (-(κ * x) / ε) * M
        ≤ Real.exp (-(κ * x) / ε) * ((ε / κ) ^ 2 * Real.exp (κ * x / ε)) :=
          mul_le_mul_of_nonneg_left hMle hEpos.le
      _ = (ε / κ) ^ 2 := by
          have h5 : Real.exp (-(κ * x) / ε) * ((ε / κ) ^ 2 * Real.exp (κ * x / ε))
              = (ε / κ) ^ 2 * (Real.exp (-(κ * x) / ε) * Real.exp (κ * x / ε)) := by ring
          rw [h5, h3, mul_one]
  have hfinal : Real.exp (-(κ * x) / ε) * ((1 / ε) * (L * M)) ≤ L * ε / κ ^ 2 := by
    have h4 : Real.exp (-(κ * x) / ε) * ((1 / ε) * (L * M))
        = (1 / ε) * L * (Real.exp (-(κ * x) / ε) * M) := by ring
    rw [h4]
    calc (1 / ε) * L * (Real.exp (-(κ * x) / ε) * M)
        ≤ (1 / ε) * L * ((ε / κ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hEM
          positivity
      _ = L * ε / κ ^ 2 := by
          field_simp [hε.ne', hκ.ne']
  calc |Real.exp (-(κ * x) / ε) * (y0 - b x / κ)
        + Real.exp (-(κ * x) / ε) *
            ((1 / ε) * ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))|
      ≤ |Real.exp (-(κ * x) / ε) * (y0 - b x / κ)|
          + |Real.exp (-(κ * x) / ε) *
              ((1 / ε) * ∫ s in (0 : ℝ)..x, Real.exp (κ * s / ε) * (b s - b x))| :=
        abs_add_le _ _
    _ ≤ Real.exp (-(κ * x) / ε) * |y0 - b x / κ| + L * ε / κ ^ 2 := by
        rw [abs_mul, abs_of_pos hEpos]
        linarith [h2, hfinal]
theorem constSol_tendsto {κ L : ℝ} (hκ : 0 < κ) (hLnn : 0 ≤ L)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hLip : ∀ s t : ℝ, |b s - b t| ≤ L * |s - t|) (y0 : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => constSol ε κ b y0 x) (𝓝[>] (0 : ℝ)) (𝓝 (b x / κ)) := by
  have hx0 : 0 ≤ x := hx.le
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |constSol ε κ b y0 x - b x / κ|
        ≤ Real.exp (-(κ * x) / ε) * |y0 - b x / κ| + L * ε / κ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact constSol_error_bound hε hκ hLnn b hb hLip y0 hx0
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ => κ * x * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity : 0 < κ * x) hinv
  have hneg : Tendsto (fun ε : ℝ => -(κ * x) / ε) (𝓝[>] (0 : ℝ)) atBot := by
    have h : Tendsto (fun ε : ℝ => -(κ * x * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
      Filter.tendsto_neg_atBot_iff.mpr hmul
    simpa [div_eq_mul_inv] using h
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(κ * x) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hterm1 : Tendsto (fun ε : ℝ => Real.exp (-(κ * x) / ε) * |y0 - b x / κ|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hexp.mul (tendsto_const_nhds (x := |y0 - b x / κ|) (f := 𝓝[>] (0 : ℝ)))
    simpa using h
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun ε : ℝ => L * ε / κ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => L * ε) (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) := hid.const_mul L
    have h2 := h.div_const (κ ^ 2)
    simpa using h2
  have hupper : Tendsto (fun ε : ℝ =>
      Real.exp (-(κ * x) / ε) * |y0 - b x / κ| + L * ε / κ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hterm1.add hterm2
    simpa using h
  have hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ |constSol ε κ b y0 x - b x / κ| :=
    Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  have hzero : Tendsto (fun ε : ℝ => |constSol ε κ b y0 x - b x / κ|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' hnonneg hbd hupper
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hzero
theorem hasDerivAt_homSol {ε : ℝ} {a : ℝ → ℝ} (ha : Continuous a) (x : ℝ) :
    HasDerivAt (fun s : ℝ => homSol ε a s) (a x * homSol ε a x / ε) x := by
  have h1 : HasDerivAt (fun u : ℝ => (1 / ε) * ∫ s in (0 : ℝ)..u, a s)
      ((1 / ε) * a x) x :=
    (hasDerivAt_integral a ha x).const_mul (1 / ε)
  have h2 := h1.exp
  have hval : Real.exp ((1 / ε) * ∫ s in (0 : ℝ)..x, a s) * ((1 / ε) * a x)
      = a x * homSol ε a x / ε := by
    unfold homSol
    ring
  rw [hval] at h2
  simpa only [homSol] using h2
theorem integral_add_adjacent {a : ℝ → ℝ} (ha : Continuous a) {s x : ℝ} :
    ∫ t in (0 : ℝ)..x, a t = (∫ t in (0 : ℝ)..s, a t) + ∫ t in s..x, a t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (f := a)
    (ha.intervalIntegrable 0 s) (ha.intervalIntegrable s x)
  linarith
theorem homSol_ratio {ε : ℝ} {a : ℝ → ℝ} (ha : Continuous a) {s x : ℝ} :
    homSol ε a x / homSol ε a s = Real.exp ((1 / ε) * ∫ t in s..x, a t) := by
  unfold homSol
  rw [← Real.exp_sub]
  congr 1
  have h1 := integral_add_adjacent ha (s := s) (x := x)
  rw [h1]
  ring
theorem homSol_ratio_le {ε κ : ℝ} (hε : 0 < ε) {a : ℝ → ℝ} (ha : Continuous a)
    (hneg : ∀ t : ℝ, a t ≤ -κ) {s x : ℝ} (hsx : s ≤ x) :
    homSol ε a x / homSol ε a s ≤ Real.exp (-(κ * (x - s)) / ε) := by
  rw [homSol_ratio ha]
  apply Real.exp_le_exp.mpr
  have hInt : (∫ t in s..x, a t) ≤ ∫ _t in s..x, (-κ : ℝ) :=
    intervalIntegral.integral_mono_on hsx (ha.intervalIntegrable s x)
      (continuous_const.intervalIntegrable s x) (fun t _ => hneg t)
  rw [intervalIntegral.integral_const] at hInt
  simp only [smul_eq_mul] at hInt
  have h2 : (1 / ε) * (∫ t in s..x, a t) ≤ (1 / ε) * ((x - s) * -κ) :=
    mul_le_mul_of_nonneg_left hInt (by positivity)
  have h3 : (1 / ε) * ((x - s) * -κ) = -(κ * (x - s)) / ε := by
    field_simp [hε.ne']
  linarith [h2, h3]
def IsDegenerateSolution (a b φ : ℝ → ℝ) : Prop := ∀ x : ℝ, a x * φ x + b x = 0
theorem hasDerivAt_phi_div_homSol {ε : ℝ} (hε : ε ≠ 0) {a φ : ℝ → ℝ}
    (ha : Continuous a) (hφ : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => φ s / homSol ε a s)
      (deriv φ x / homSol ε a x - a x * φ x / (ε * homSol ε a x)) x := by
  have hΦd := hasDerivAt_homSol (ε := ε) ha x
  have hΦne : homSol ε a x ≠ 0 := (homSol_pos ε a x).ne'
  have h := (hφ x).hasDerivAt.div hΦd hΦne
  have hval : (deriv φ x * homSol ε a x - φ x * (a x * homSol ε a x / ε)) / homSol ε a x ^ 2
      = deriv φ x / homSol ε a x - a x * φ x / (ε * homSol ε a x) := by
    field_simp [hΦne]
  rw [hval] at h
  exact h
theorem degenerate_representation {ε : ℝ} (hε : ε ≠ 0) {a φ : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous φ) (hφ : Differentiable ℝ φ)
    (hdφ : Continuous (deriv φ)) (x : ℝ) :
    φ x = homSol ε a x * (φ 0 +
      ∫ s in (0 : ℝ)..x, (deriv φ s / homSol ε a s - a s * φ s / (ε * homSol ε a s))) := by
  have hΦc : Continuous (fun s : ℝ => homSol ε a s) := continuous_homSol ε a ha
  have hIc : Continuous (fun s : ℝ =>
      deriv φ s / homSol ε a s - a s * φ s / (ε * homSol ε a s)) :=
    (hdφ.div hΦc (fun s => (homSol_pos ε a s).ne')).sub
      ((ha.mul hb).div (continuous_const.mul hΦc)
        (fun s => mul_ne_zero hε (homSol_pos ε a s).ne'))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => φ t / homSol ε a t)
        (deriv φ s / homSol ε a s - a s * φ s / (ε * homSol ε a s)) s :=
    fun s _ => hasDerivAt_phi_div_homSol hε ha hφ s
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hIc.intervalIntegrable 0 x)
  rw [homSol_zero] at h

  have h' : φ x / homSol ε a x = φ 0 +
      ∫ s in (0 : ℝ)..x, (deriv φ s / homSol ε a s - a s * φ s / (ε * homSol ε a s)) := by
    linarith
  have hmul := congrArg (fun t : ℝ => homSol ε a x * t) h'
  have hleft : homSol ε a x * (φ x / homSol ε a x) = φ x := by
    field_simp [(homSol_pos ε a x).ne']
  rw [hleft] at hmul
  exact hmul
theorem linSol_error {ε : ℝ} (hε : ε ≠ 0) {a b φ : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hφb : Continuous φ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hdeg : IsDegenerateSolution a b φ) (y0 : ℝ) (x : ℝ) :
    linSol ε a b y0 x - φ x
      = homSol ε a x * (y0 - φ 0)
        - homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s) := by
  have hΦc : Continuous (fun s : ℝ => homSol ε a s) := continuous_homSol ε a ha
  have hΦne : ∀ s : ℝ, homSol ε a s ≠ 0 := fun s => (homSol_pos ε a s).ne'
  have hA : Continuous (fun s : ℝ => deriv φ s / homSol ε a s) :=
    hdφ.div hΦc hΦne
  have hB : Continuous (fun s : ℝ => b s / homSol ε a s) := hb.div hΦc hΦne
  have hC : Continuous (fun s : ℝ => a s * φ s / (ε * homSol ε a s)) :=
    (ha.mul hφb).div (continuous_const.mul hΦc)
      (fun s => mul_ne_zero hε (hΦne s))

  have hrepr := degenerate_representation hε ha hφb hφ hdφ x

  have hsub : (∫ s in (0 : ℝ)..x,
        (deriv φ s / homSol ε a s - a s * φ s / (ε * homSol ε a s)))
      = (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)
        - (∫ s in (0 : ℝ)..x, a s * φ s / (ε * homSol ε a s)) :=
    intervalIntegral.integral_sub (hA.intervalIntegrable 0 x) (hC.intervalIntegrable 0 x)

  have hzero : (1 / ε) * (∫ s in (0 : ℝ)..x, b s / homSol ε a s)
      + (∫ s in (0 : ℝ)..x, a s * φ s / (ε * homSol ε a s)) = 0 := by
    have e1 : (1 / ε) * (∫ s in (0 : ℝ)..x, b s / homSol ε a s)
        = ∫ s in (0 : ℝ)..x, (1 / ε) * (b s / homSol ε a s) :=
      (intervalIntegral.integral_const_mul (1 / ε) (fun s : ℝ => b s / homSol ε a s)).symm
    rw [e1, ← intervalIntegral.integral_add
      (μ := MeasureTheory.volume)
      (f := fun s : ℝ => (1 / ε) * (b s / homSol ε a s))
      (g := fun s : ℝ => a s * φ s / (ε * homSol ε a s))
      ((continuous_const.mul hB).intervalIntegrable 0 x) (hC.intervalIntegrable 0 x)]
    have hfun : (fun s : ℝ => (1 / ε) * (b s / homSol ε a s)
        + a s * φ s / (ε * homSol ε a s)) = fun _ : ℝ => (0 : ℝ) := by
      funext s
      have hs := hdeg s
      have hne := hΦne s
      field_simp [hε, hne]
      linarith
    rw [hfun]
    simp
  rw [hrepr, hsub]
  unfold linSol
  linear_combination (homSol ε a x) * hzero
theorem integral_exp_shift {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≠ 0) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.exp (-(κ * (x - s)) / ε)
      = (ε / κ) * (1 - Real.exp (-(κ * x) / ε)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => (ε / κ) * Real.exp (-(κ * (x - t)) / ε))
        (Real.exp (-(κ * (x - s)) / ε)) s := by
    intro s _
    have hfun : (fun t : ℝ => -(κ * (x - t)) / ε)
        = fun t => (κ / ε) * t - (κ * x) / ε := by
      funext t
      ring
    have h1 : HasDerivAt (fun t : ℝ => -(κ * (x - t)) / ε) (κ / ε) s := by
      rw [hfun]
      simpa using ((hasDerivAt_id s).const_mul (κ / ε)).sub_const ((κ * x) / ε)
    have h2 := h1.exp
    have h3 := h2.const_mul (ε / κ)
    have hval : ε / κ * (Real.exp (-(κ * (x - s)) / ε) * (κ / ε))
        = Real.exp (-(κ * (x - s)) / ε) := by
      field_simp
    rw [hval] at h3
    exact h3
  have hcont : Continuous (fun s : ℝ => Real.exp (-(κ * (x - s)) / ε)) :=
    Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => -(κ * (x - s)) / ε)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
  simp
  ring
theorem linSol_error_bound {ε κ M : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    {a b φ : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hφb : Continuous φ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hneg : ∀ t : ℝ, a t ≤ -κ) (hdeg : IsDegenerateSolution a b φ)
    (hM : ∀ t : ℝ, |deriv φ t| ≤ M) (y0 : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |linSol ε a b y0 x - φ x|
      ≤ Real.exp (-(κ * x) / ε) * |y0 - φ 0| + M * ε / κ := by
  rw [linSol_error hε.ne' ha hb hφb hφ hdφ hdeg y0 x]
  have hΦpos : 0 < homSol ε a x := homSol_pos ε a x
  have hΦc : Continuous (fun s : ℝ => homSol ε a s) := continuous_homSol ε a ha

  have hΦle : homSol ε a x ≤ Real.exp (-(κ * x) / ε) := by
    have h := homSol_ratio_le hε ha hneg (s := 0) (x := x) hx
    rw [homSol_zero] at h
    simpa using h

  have h1 : |homSol ε a x * (y0 - φ 0)| ≤ Real.exp (-(κ * x) / ε) * |y0 - φ 0| := by
    rw [abs_mul, abs_of_pos hΦpos]
    exact mul_le_mul_of_nonneg_right hΦle (abs_nonneg _)
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)

  have h2 : |homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)| ≤ M * ε / κ := by
    have hpull : homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)
        = ∫ s in (0 : ℝ)..x, homSol ε a x * (deriv φ s / homSol ε a s) :=
      (intervalIntegral.integral_const_mul (homSol ε a x)
        (fun s : ℝ => deriv φ s / homSol ε a s)).symm
    rw [hpull]
    have hf : Continuous (fun s : ℝ => homSol ε a x * (deriv φ s / homSol ε a s)) :=
      continuous_const.mul (hdφ.div hΦc (fun s => (homSol_pos ε a s).ne'))
    have hg : Continuous (fun s : ℝ => Real.exp (-(κ * (x - s)) / ε) * M) :=
      (Real.continuous_exp.comp
        (by fun_prop : Continuous fun s : ℝ => -(κ * (x - s)) / ε)).mul continuous_const
    have hA : |∫ s in (0 : ℝ)..x, homSol ε a x * (deriv φ s / homSol ε a s)|
        ≤ ∫ s in (0 : ℝ)..x, |homSol ε a x * (deriv φ s / homSol ε a s)| := by
      have h := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume)
        (f := fun s : ℝ => homSol ε a x * (deriv φ s / homSol ε a s)) hx
      simpa only [Real.norm_eq_abs, abs_div] using h
    have hB : (∫ s in (0 : ℝ)..x, |homSol ε a x * (deriv φ s / homSol ε a s)|)
        ≤ ∫ s in (0 : ℝ)..x, Real.exp (-(κ * (x - s)) / ε) * M := by
      apply intervalIntegral.integral_mono_on hx (hf.abs.intervalIntegrable 0 x)
        (hg.intervalIntegrable 0 x)
      intro s hs
      have hsx : s ≤ x := hs.2
      have hrat := homSol_ratio_le hε ha hneg (s := s) (x := x) hsx
      have heq : |homSol ε a x * (deriv φ s / homSol ε a s)|
          = (homSol ε a x / homSol ε a s) * |deriv φ s| := by
        rw [abs_mul, abs_div, abs_of_pos hΦpos, abs_of_pos (homSol_pos ε a s)]
        ring
      rw [heq]
      exact mul_le_mul hrat (hM s) (abs_nonneg _) (Real.exp_pos _).le
    have hC : (∫ s in (0 : ℝ)..x, Real.exp (-(κ * (x - s)) / ε) * M)
        = M * ∫ s in (0 : ℝ)..x, Real.exp (-(κ * (x - s)) / ε) := by
      rw [intervalIntegral.integral_mul_const, mul_comm]
    have hD : (∫ s in (0 : ℝ)..x, Real.exp (-(κ * (x - s)) / ε))
        = (ε / κ) * (1 - Real.exp (-(κ * x) / ε)) :=
      integral_exp_shift hε.ne' hκ.ne' x
    have hF : (ε / κ) * (1 - Real.exp (-(κ * x) / ε)) ≤ ε / κ := by
      have hle : 1 - Real.exp (-(κ * x) / ε) ≤ 1 := by
        have := Real.exp_pos (-(κ * x) / ε)
        linarith
      calc (ε / κ) * (1 - Real.exp (-(κ * x) / ε)) ≤ (ε / κ) * 1 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ε / κ := mul_one _
    have hG : M * ((ε / κ) * (1 - Real.exp (-(κ * x) / ε))) ≤ M * (ε / κ) :=
      mul_le_mul_of_nonneg_left hF hMnn
    have hH : M * (ε / κ) = M * ε / κ := by ring
    have hchain := le_trans hA hB
    rw [hC, hD] at hchain
    exact le_trans hchain (le_trans hG (le_of_eq hH))

  have htri : |homSol ε a x * (y0 - φ 0)
        - homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)|
      ≤ |homSol ε a x * (y0 - φ 0)|
        + |homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (homSol ε a x * (y0 - φ 0))
        (-(homSol ε a x * (∫ s in (0 : ℝ)..x, deriv φ s / homSol ε a s)))
  linarith [htri, h1, h2]
theorem linSol_tendsto {κ M : ℝ} (hκ : 0 < κ)
    {a b φ : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hφb : Continuous φ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hneg : ∀ t : ℝ, a t ≤ -κ) (hdeg : IsDegenerateSolution a b φ)
    (hM : ∀ t : ℝ, |deriv φ t| ≤ M) (y0 : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => linSol ε a b y0 x) (𝓝[>] (0 : ℝ)) (𝓝 (φ x)) := by
  have hx0 : 0 ≤ x := hx.le
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |linSol ε a b y0 x - φ x|
        ≤ Real.exp (-(κ * x) / ε) * |y0 - φ 0| + M * ε / κ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact linSol_error_bound hε hκ ha hb hφb hφ hdφ hneg hdeg hM y0 hx0
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ => κ * x * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity : 0 < κ * x) hinv
  have hneg' : Tendsto (fun ε : ℝ => -(κ * x) / ε) (𝓝[>] (0 : ℝ)) atBot := by
    have h : Tendsto (fun ε : ℝ => -(κ * x * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
      Filter.tendsto_neg_atBot_iff.mpr hmul
    simpa [div_eq_mul_inv] using h
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(κ * x) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg'
  have hterm1 : Tendsto (fun ε : ℝ => Real.exp (-(κ * x) / ε) * |y0 - φ 0|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hexp.mul (tendsto_const_nhds (x := |y0 - φ 0|) (f := 𝓝[>] (0 : ℝ)))
    simpa using h
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun ε : ℝ => M * ε / κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] (0 : ℝ)) (𝓝 (M * 0)) := hid.const_mul M
    have h2 := h.div_const κ
    simpa using h2
  have hupper : Tendsto (fun ε : ℝ =>
      Real.exp (-(κ * x) / ε) * |y0 - φ 0| + M * ε / κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hterm1.add hterm2
    simpa using h
  have hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ |linSol ε a b y0 x - φ x| :=
    Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  have hzero : Tendsto (fun ε : ℝ => |linSol ε a b y0 x - φ x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' hnonneg hbd hupper
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hzero
theorem constSol_tendstoUniformly {κ L B δ H : ℝ} (hκ : 0 < κ) (hLnn : 0 ≤ L)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hLip : ∀ s t : ℝ, |b s - b t| ≤ L * |s - t|)
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) H, |b x| ≤ B)
    (y0 : ℝ) (hδ : 0 < δ) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℝ) => constSol ε κ b y0 x)
      (fun x => b x / κ) (𝓝[>] (0 : ℝ)) (Set.Icc δ H) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he

  have hBd : Tendsto (fun ε : ℝ =>
      Real.exp (-(κ * δ) / ε) * (|y0| + B / κ) + L * ε / κ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun ε : ℝ => κ * δ * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos hκ hδ) hinv
    have hneg : Tendsto (fun ε : ℝ => -(κ * δ) / ε) (𝓝[>] (0 : ℝ)) atBot := by
      have h : Tendsto (fun ε : ℝ => -(κ * δ * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
        Filter.tendsto_neg_atBot_iff.mpr hmul
      simpa [div_eq_mul_inv] using h
    have hexp : Tendsto (fun ε : ℝ => Real.exp (-(κ * δ) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hterm1 : Tendsto (fun ε : ℝ => Real.exp (-(κ * δ) / ε) * (|y0| + B / κ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hexp.mul (tendsto_const_nhds (x := |y0| + B / κ) (f := 𝓝[>] (0 : ℝ)))
      simpa using h
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hterm2 : Tendsto (fun ε : ℝ => L * ε / κ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => L * ε) (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) := hid.const_mul L
      have h2 := h.div_const (κ ^ 2)
      simpa using h2
    have hsum := hterm1.add hterm2
    simpa using hsum
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-(κ * δ) / ε) * (|y0| + B / κ) + L * ε / κ ^ 2 < e :=
    hBd.eventually (Iio_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, hev] with ε hε hlt
  intro x hx
  have hx0 : 0 ≤ x := le_trans hδ.le hx.1
  have hpt : |constSol ε κ b y0 x - b x / κ|
      ≤ Real.exp (-(κ * δ) / ε) * (|y0| + B / κ) + L * ε / κ ^ 2 := by
    have h1 := constSol_error_bound hε hκ hLnn b hb hLip y0 hx0
    have hexp_le : Real.exp (-(κ * x) / ε) ≤ Real.exp (-(κ * δ) / ε) := by
      apply Real.exp_le_exp.mpr
      have hle : -(κ * x) ≤ -(κ * δ) := by nlinarith [hκ, hx.1]
      have hεpos : 0 < ε := hε
      have hinvnn : 0 ≤ 1 / ε := le_of_lt (one_div_pos.mpr hεpos)
      calc -(κ * x) / ε = -(κ * x) * (1 / ε) := by ring
        _ ≤ -(κ * δ) * (1 / ε) := mul_le_mul_of_nonneg_right hle hinvnn
        _ = -(κ * δ) / ε := by ring
    have hbnd : |y0 - b x / κ| ≤ |y0| + B / κ := by
      have hbx : |b x| ≤ B := hB x ⟨hx0, hx.2⟩
      have hbx' : |b x / κ| ≤ B / κ := by
        rw [abs_div, abs_of_pos hκ]
        exact div_le_div_of_nonneg_right hbx hκ.le
      calc |y0 - b x / κ| ≤ |y0| + |b x / κ| := by
            simpa [sub_eq_add_neg] using abs_add_le y0 (-(b x / κ))
        _ ≤ |y0| + B / κ := by linarith
    have h2 : Real.exp (-(κ * x) / ε) * |y0 - b x / κ|
        ≤ Real.exp (-(κ * δ) / ε) * (|y0| + B / κ) :=
      mul_le_mul hexp_le hbnd (abs_nonneg _) (Real.exp_pos _).le
    linarith [h1, h2]
  have hlt' : |constSol ε κ b y0 x - b x / κ| < e := lt_of_le_of_lt hpt hlt
  have hdist : dist (b x / κ) (constSol ε κ b y0 x) = |constSol ε κ b y0 x - b x / κ| := by
    rw [Real.dist_eq, abs_sub_comm]
  rw [hdist]
  exact hlt'
theorem linSol_tendstoUniformly {κ M δ H : ℝ} (hκ : 0 < κ)
    {a b φ : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hφb : Continuous φ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hneg : ∀ t : ℝ, a t ≤ -κ) (hdeg : IsDegenerateSolution a b φ)
    (hM : ∀ t : ℝ, |deriv φ t| ≤ M)
    (y0 : ℝ) (hδ : 0 < δ) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℝ) => linSol ε a b y0 x)
      φ (𝓝[>] (0 : ℝ)) (Set.Icc δ H) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have hBd : Tendsto (fun ε : ℝ =>
      Real.exp (-(κ * δ) / ε) * |y0 - φ 0| + M * ε / κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun ε : ℝ => κ * δ * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos hκ hδ) hinv
    have hneg' : Tendsto (fun ε : ℝ => -(κ * δ) / ε) (𝓝[>] (0 : ℝ)) atBot := by
      have h : Tendsto (fun ε : ℝ => -(κ * δ * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
        Filter.tendsto_neg_atBot_iff.mpr hmul
      simpa [div_eq_mul_inv] using h
    have hexp : Tendsto (fun ε : ℝ => Real.exp (-(κ * δ) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg'
    have hterm1 : Tendsto (fun ε : ℝ => Real.exp (-(κ * δ) / ε) * |y0 - φ 0|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hexp.mul (tendsto_const_nhds (x := |y0 - φ 0|) (f := 𝓝[>] (0 : ℝ)))
      simpa using h
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hterm2 : Tendsto (fun ε : ℝ => M * ε / κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] (0 : ℝ)) (𝓝 (M * 0)) := hid.const_mul M
      have h2 := h.div_const κ
      simpa using h2
    have hsum := hterm1.add hterm2
    simpa using hsum
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-(κ * δ) / ε) * |y0 - φ 0| + M * ε / κ < e :=
    hBd.eventually (Iio_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, hev] with ε hε hlt
  intro x hx
  have hx0 : 0 ≤ x := le_trans hδ.le hx.1
  have hpt : |linSol ε a b y0 x - φ x|
      ≤ Real.exp (-(κ * δ) / ε) * |y0 - φ 0| + M * ε / κ := by
    have h1 := linSol_error_bound hε hκ ha hb hφb hφ hdφ hneg hdeg hM y0 hx0
    have hexp_le : Real.exp (-(κ * x) / ε) ≤ Real.exp (-(κ * δ) / ε) := by
      apply Real.exp_le_exp.mpr
      have hle : -(κ * x) ≤ -(κ * δ) := by nlinarith [hκ, hx.1]
      have hεpos : 0 < ε := hε
      have hinvnn : 0 ≤ 1 / ε := le_of_lt (one_div_pos.mpr hεpos)
      calc -(κ * x) / ε = -(κ * x) * (1 / ε) := by ring
        _ ≤ -(κ * δ) * (1 / ε) := mul_le_mul_of_nonneg_right hle hinvnn
        _ = -(κ * δ) / ε := by ring
    have h2 : Real.exp (-(κ * x) / ε) * |y0 - φ 0|
        ≤ Real.exp (-(κ * δ) / ε) * |y0 - φ 0| :=
      mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    linarith [h1, h2]
  have hlt' : |linSol ε a b y0 x - φ x| < e := lt_of_le_of_lt hpt hlt
  have hdist : dist (φ x) (linSol ε a b y0 x) = |linSol ε a b y0 x - φ x| := by
    rw [Real.dist_eq, abs_sub_comm]
  rw [hdist]
  exact hlt'
end DiplomP2b
