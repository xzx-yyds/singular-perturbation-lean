import SingularPerturbation.FiniteZones
import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace SingPertToolbox
theorem pow_mul_exp_neg_mul_le (n : ℕ) (hn : 1 ≤ n) (lam rho : ℝ)
    (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    rho ^ n * Real.exp (-(lam * rho)) ≤ (n / (Real.exp 1 * lam)) ^ n := by
  rcases eq_or_lt_of_le hrho with h0 | hr
  · subst h0
    have hz : (0 : ℝ) ^ n = 0 := zero_pow (Nat.ne_of_gt hn)
    rw [hz, zero_mul]
    positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set t : ℝ := lam * rho with ht
    have htpos : 0 < t := mul_pos hlam hr
    have hkey : t ^ n * Real.exp (-t) ≤ (n / Real.exp 1) ^ n := by
      have hbase : (t / n) * Real.exp (-(t / n)) ≤ Real.exp (-1) :=
        Real.mul_exp_neg_le_exp_neg_one (t / n)
      have hnn : 0 ≤ (t / n) * Real.exp (-(t / n)) := by positivity
      have hp := pow_le_pow_left₀ hnn hbase n
      have hL : ((t / n) * Real.exp (-(t / n))) ^ n
          = (t ^ n * Real.exp (-t)) / n ^ n := by
        rw [mul_pow, div_pow, ← Real.exp_nat_mul]
        have hexp : (n : ℝ) * (-(t / n)) = -t := by field_simp
        rw [hexp]
        field_simp [pow_ne_zero n (ne_of_gt hnR)]
      have hR : (Real.exp (-1)) ^ n = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hL, hR] at hp
      have hposn : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnR n
      calc t ^ n * Real.exp (-t)
          = ((t ^ n * Real.exp (-t)) / n ^ n) * n ^ n := by field_simp
        _ ≤ Real.exp (-(n : ℝ)) * n ^ n :=
            mul_le_mul_of_nonneg_right hp (le_of_lt hposn)
        _ = (n / Real.exp 1) ^ n := by
            rw [div_pow, ← Real.exp_nat_mul]
            have hexp : (n : ℝ) * 1 = (n : ℝ) := by ring
            rw [hexp, div_eq_mul_inv, ← Real.exp_neg]
            ring
    have hscale : rho ^ n * Real.exp (-(lam * rho))
        = (t ^ n * Real.exp (-t)) / lam ^ n := by
      have hrho_eq : rho = t / lam := by
        rw [ht]
        field_simp
      rw [hrho_eq, div_pow]
      field_simp [ne_of_gt hlam, pow_ne_zero n (ne_of_gt hlam)]
    calc rho ^ n * Real.exp (-(lam * rho))
        = (t ^ n * Real.exp (-t)) / lam ^ n := hscale
      _ ≤ (n / Real.exp 1) ^ n / lam ^ n := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hkey
            (inv_nonneg.2 (le_of_lt (pow_pos hlam n)))
      _ = (n / (Real.exp 1 * lam)) ^ n := by
          rw [div_pow, div_pow, mul_pow]
          field_simp [pow_ne_zero n (ne_of_gt hlam),
            pow_ne_zero n (Real.exp_ne_zero 1)]
theorem pow_mul_exp_neg_le_of_ge (n : ℕ) (hn : 1 ≤ n) (lam R rho : ℝ)
    (hlam : 0 < lam) (hR : 0 ≤ R) (hRrho : R ≤ rho) :
    rho ^ n * Real.exp (-(lam * rho))
      ≤ (n / (Real.exp 1 * (lam / 2))) ^ n * Real.exp (-(lam * R / 2)) := by
  have hlam2 : 0 < lam / 2 := by linarith
  have hbase := pow_mul_exp_neg_mul_le n hn (lam / 2) rho hlam2 (le_trans hR hRrho)
  have hexp_le : Real.exp (-((lam / 2) * rho)) ≤ Real.exp (-((lam / 2) * R)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc rho ^ n * Real.exp (-(lam * rho))
      = (rho ^ n * Real.exp (-((lam / 2) * rho))) * Real.exp (-((lam / 2) * rho)) := by
        rw [show -(lam * rho) = -((lam / 2) * rho) + -((lam / 2) * rho) by ring,
          Real.exp_add]
        ring
    _ ≤ (n / (Real.exp 1 * (lam / 2))) ^ n * Real.exp (-((lam / 2) * R)) :=
        mul_le_mul hbase hexp_le (Real.exp_pos _).le (by positivity)
    _ = (n / (Real.exp 1 * (lam / 2))) ^ n * Real.exp (-(lam * R / 2)) := by
        have h : (lam / 2) * R = lam * R / 2 := by ring
        rw [h]
theorem pow_mul_exp_neg_mul_le_half (n : ℕ) (hn : 1 ≤ n) (lam rho : ℝ)
    (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    rho ^ n * Real.exp (-(lam * rho))
      ≤ (2 * (n : ℝ) / (Real.exp 1 * lam)) ^ n * Real.exp (-(lam * rho / 2)) := by
  have hhalf : 0 < lam / 2 := by positivity
  have h := pow_mul_exp_neg_mul_le n hn (lam / 2) rho hhalf hrho
  have hsplit : rho ^ n * Real.exp (-(lam * rho))
      = (rho ^ n * Real.exp (-(lam / 2 * rho))) * Real.exp (-(lam * rho / 2)) := by
    have hsum : -(lam / 2 * rho) + -(lam * rho / 2) = -(lam * rho) := by ring
    rw [mul_assoc, ← Real.exp_add, hsum]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc rho ^ n * Real.exp (-(lam / 2 * rho))
      ≤ (n / (Real.exp 1 * (lam / 2))) ^ n := h
    _ = (2 * (n : ℝ) / (Real.exp 1 * lam)) ^ n := by
        have hbase : (n : ℝ) / (Real.exp 1 * (lam / 2))
            = 2 * (n : ℝ) / (Real.exp 1 * lam) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
        rw [hbase]
theorem inv_pow_exp_le_pow (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam)
    (n N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (L / ε) ^ n * Real.exp (-(lam * L / ε)) ≤ L ^ n * ε ^ N := by
  have hc : 0 < lam * L := mul_pos hlam hL
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-((lam * L) / ε)) ≤ ε ^ (N + n) :=
    exp_neg_div_le_pow (lam * L) hc (N + n)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hsmall hpos
  have hε : 0 < ε := hpos
  have hLn : 0 ≤ L ^ n := pow_nonneg hL.le n
  have h1 : L ^ n * Real.exp (-((lam * L) / ε)) ≤ L ^ n * ε ^ (N + n) :=
    mul_le_mul_of_nonneg_left hsmall hLn
  have h2 : (L / ε) ^ n * Real.exp (-(lam * L / ε))
      = L ^ n * Real.exp (-((lam * L) / ε)) / ε ^ n := by
    rw [div_pow]
    rw [show -(lam * L / ε) = -((lam * L) / ε) by ring]
    field_simp
  rw [h2]
  have h3 : L ^ n * ε ^ (N + n) / ε ^ n = L ^ n * ε ^ N := by
    rw [pow_add]
    field_simp
  calc L ^ n * Real.exp (-((lam * L) / ε)) / ε ^ n
      ≤ L ^ n * ε ^ (N + n) / ε ^ n := by
        exact div_le_div_of_nonneg_right h1 (pow_nonneg hε.le n)
    _ = L ^ n * ε ^ N := h3
theorem exp_neg_le_exp_neg_half (lam rho : ℝ) (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    Real.exp (-(lam * rho)) ≤ Real.exp (-(lam * rho / 2)) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hlam.le hrho]
theorem abs_four_add_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b + c + d| ≤ |a + b| + |c + d| := by
    have h : a + b + c + d = (a + b) + (c + d) := by ring
    rw [h]
    exact abs_add_le _ _
  have h2 : |a + b| ≤ |a| + |b| := abs_add_le _ _
  have h3 : |c + d| ≤ |c| + |d| := abs_add_le _ _
  linarith
noncomputable def Leps2 (k2 : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  ε ^ 2 * deriv (fun r' => deriv (fun r'' => u r'' s) r') r - k2 r s * u r s
theorem Leps2_add' (k2 : ℝ → ℝ → ℝ) (ε r s : ℝ) (u w : ℝ → ℝ → ℝ)
    (hu1 : ∀ y, HasDerivAt (fun r' => u r' s) (deriv (fun r' => u r' s) y) y)
    (hu2 : ∀ y, HasDerivAt (fun y => deriv (fun r' => u r' s) y)
      (deriv (fun y => deriv (fun r' => u r' s) y) y) y)
    (hw1 : ∀ y, HasDerivAt (fun r' => w r' s) (deriv (fun r' => w r' s) y) y)
    (hw2 : ∀ y, HasDerivAt (fun y => deriv (fun r' => w r' s) y)
      (deriv (fun y => deriv (fun r' => w r' s) y) y) y) :
    Leps2 k2 ε (fun r' s' => u r' s' + w r' s') r s
      = Leps2 k2 ε u r s + Leps2 k2 ε w r s := by
  have hd1 : ∀ y, deriv (fun r'' => u r'' s + w r'' s) y
      = deriv (fun r'' => u r'' s) y + deriv (fun r'' => w r'' s) y := by
    intro y
    exact deriv_add (hu1 y).differentiableAt (hw1 y).differentiableAt
  have hd2 : deriv (fun y => deriv (fun r'' => u r'' s + w r'' s) y) r
      = deriv (fun y => deriv (fun r'' => u r'' s) y) r
        + deriv (fun y => deriv (fun r'' => w r'' s) y) r := by
    have hfun : (fun y => deriv (fun r'' => u r'' s + w r'' s) y)
        = fun y => deriv (fun r'' => u r'' s) y + deriv (fun r'' => w r'' s) y :=
      funext hd1
    rw [hfun]
    exact deriv_add (hu2 r).differentiableAt (hw2 r).differentiableAt
  unfold Leps2
  rw [hd2]
  ring
theorem Leps2_const_mul' (k2 : ℝ → ℝ → ℝ) (ε r s c : ℝ) (u : ℝ → ℝ → ℝ)
    (hu1 : ∀ y, HasDerivAt (fun r' => u r' s) (deriv (fun r' => u r' s) y) y)
    (hu2 : ∀ y, HasDerivAt (fun y => deriv (fun r' => u r' s) y)
      (deriv (fun y => deriv (fun r' => u r' s) y) y) y) :
    Leps2 k2 ε (fun r' s' => c * u r' s') r s = c * Leps2 k2 ε u r s := by
  have hd1 : ∀ y, deriv (fun r'' => c * u r'' s) y = c * deriv (fun r'' => u r'' s) y := by
    intro y
    exact deriv_const_mul c (hu1 y).differentiableAt
  have hd2 : deriv (fun y => deriv (fun r'' => c * u r'' s) y) r
      = c * deriv (fun y => deriv (fun r'' => u r'' s) y) r := by
    have hfun : (fun y => deriv (fun r'' => c * u r'' s) y)
        = fun y => c * deriv (fun r'' => u r'' s) y := funext hd1
    rw [hfun]
    exact deriv_const_mul c (hu2 r).differentiableAt
  unfold Leps2
  rw [hd2]
  ring
theorem deriv2_nonneg_of_isLocalMin_local {v g g' : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin v x₀)
    (hv : ∀ᶠ x in 𝓝 x₀, HasDerivAt v (g x) x)
    (hg : HasDerivAt g (g' x₀) x₀)
    (hneg : g' x₀ < 0) : False := by
  rw [Metric.eventually_nhds_iff] at hv
  rcases hv with ⟨r, hr, hrprop⟩
  have hx₀r : dist x₀ x₀ < r := by simp [hr]
  have hg0 : g x₀ = 0 := hmin.hasDerivAt_eq_zero (hrprop hx₀r)
  have hmin' : ∀ᶠ y in 𝓝 x₀, v x₀ ≤ v y := hmin
  rw [Metric.eventually_nhds_iff] at hmin'
  rcases hmin' with ⟨η, hη, hηprop⟩
  have hlim := hg.tendsto_slope
  have hev : ∀ᶠ y in 𝓝[≠] x₀, slope g x₀ y < 0 := by
    have h := hlim.eventually (Iio_mem_nhds hneg)
    simpa using h
  rw [eventually_nhdsWithin_iff] at hev
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδprop⟩
  set d := min (min δ η) r / 2 with hd
  have hdpos : 0 < d := by
    have : 0 < min (min δ η) r := lt_min (lt_min hδ hη) hr
    positivity
  have hdδ : d < δ := by
    have : min (min δ η) r ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    simp [hd]
    linarith
  have hdη : d < η := by
    have : min (min δ η) r ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
    simp [hd]
    linarith
  have hdr : d < r := by
    have : min (min δ η) r ≤ r := min_le_right _ _
    simp [hd]
    linarith
  set y := x₀ + d with hy
  have hypos : x₀ < y := by simp [hy]; linarith
  have hneg_right : ∀ z, x₀ < z → z < y → g z < 0 := by
    intro z hz1 hz2
    have hdist : dist z x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hzne : z ≠ x₀ := by linarith
    have hsl := hδprop hdist hzne
    have hslope : slope g x₀ z = g z / (z - x₀) := by
      simp [slope, hg0, div_eq_inv_mul]
    rw [hslope] at hsl
    have hzpos : 0 < z - x₀ := by linarith
    by_contra h
    push Not at h
    have hquot : 0 ≤ g z / (z - x₀) := div_nonneg h hzpos.le
    linarith
  have hvcont : ContinuousOn v (Set.Icc x₀ y) := by
    intro z hz
    have hzr : dist z x₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2, hypos, hdr]
    exact (hrprop hzr).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn v (Set.Icc x₀ y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ y)
    · exact hvcont
    · intro z hz
      have hz' : x₀ < z ∧ z < y := by simpa using hz
      have hzr : dist z x₀ < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz'.1])]
        linarith [hz'.2, hypos, hdr]
      have hzd : deriv v z = g z := (hrprop hzr).deriv
      rw [hzd]
      exact hneg_right z hz'.1 hz'.2
  have hlt : v y < v x₀ :=
    hanti (left_mem_Icc.mpr (le_of_lt hypos)) (right_mem_Icc.mpr (le_of_lt hypos)) hypos
  have hdistη : dist y x₀ < η := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hdpos])]
    simp [hy]
    linarith
  have hle := hηprop hdistη
  linarith
theorem Leps2_add_const (k2 : ℝ → ℝ → ℝ) (ε M r s : ℝ) (v : ℝ → ℝ) :
    Leps2 k2 ε (fun r' _ => v r' + M) r s
      = Leps2 k2 ε (fun r' _ => v r') r s - k2 r s * M := by
  have h1 : (fun y => deriv (fun r'' => v r'' + M) y) = fun y => deriv v y := by
    funext y
    exact deriv_add_const (f := v) (x := y) M
  unfold Leps2
  rw [h1]
  ring
theorem Leps2_const_sub (k2 : ℝ → ℝ → ℝ) (ε M r s : ℝ) (v : ℝ → ℝ) :
    Leps2 k2 ε (fun r' _ => M - v r') r s
      = -(k2 r s * M) - Leps2 k2 ε (fun r' _ => v r') r s := by
  have h1 : (fun y => deriv (fun r'' => M - v r'') y) = fun y => -deriv v y := by
    funext y
    exact deriv_const_sub (f := v) (x := y) M
  have h2 : deriv (fun y => -deriv v y) r = -deriv (deriv v) r := by
    simp
  unfold Leps2
  rw [h1, h2]
  ring
theorem lv_max_principle (k2 : ℝ → ℝ → ℝ) (s L ε : ℝ) (z : ℝ → ℝ)
    (hL : 0 ≤ L) (_hε : 0 < ε)
    (hk : ∀ r, 0 ≤ r → r ≤ L → 0 < k2 r s)
    (hz1 : ∀ y, HasDerivAt z (deriv z y) y)
    (hz2 : ∀ y, HasDerivAt (deriv z) (deriv (deriv z) y) y)
    (hineq : ∀ r, 0 ≤ r → r ≤ L → ε ^ 2 * deriv (deriv z) r - k2 r s * z r ≤ 0)
    (h0 : 0 ≤ z 0) (hLz : 0 ≤ z L) :
    ∀ r, 0 ≤ r → r ≤ L → 0 ≤ z r := by
  intro r hr hrL
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn z (Set.Icc 0 L) :=
    fun y _ => (hz1 y).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp [hL]⟩ hcont
  have hx₀neg : z x₀ < 0 := lt_of_le_of_lt (hmin ⟨hr, hrL⟩) hneg
  have hx0pos : 0 < x₀ := by
    rcases lt_or_eq_of_le hx₀.1 with h | h
    · exact h
    · exfalso
      rw [← h] at hx₀neg
      linarith [h0]
  have hx0lt : x₀ < L := by
    rcases lt_or_eq_of_le hx₀.2 with h | h
    · exact h
    · exfalso
      rw [h] at hx₀neg
      linarith [hLz]
  have hloc : IsLocalMin z x₀ := hmin.isLocalMin (Icc_mem_nhds hx0pos hx0lt)
  have hdd : 0 ≤ deriv (deriv z) x₀ := by
    by_contra h
    push Not at h
    exact deriv2_nonneg_of_isLocalMin_local hloc (Filter.Eventually.of_forall hz1) (hz2 x₀) h
  have hin := hineq x₀ hx₀.1 hx₀.2
  have hkpos : 0 < k2 x₀ s := hk x₀ hx₀.1 hx₀.2
  have hterm : 0 ≤ ε ^ 2 * deriv (deriv z) x₀ := mul_nonneg (sq_nonneg ε) hdd
  have hzpos : 0 < -(k2 x₀ s * z x₀) := by nlinarith
  linarith
noncomputable def LVComparisonPrincipleSmooth (k2 : ℝ → ℝ → ℝ) (s L C : ℝ) : Prop :=
  0 < C ∧ ∀ (ε G : ℝ), 0 < ε → ∀ (v g : ℝ → ℝ),
    (∀ y, HasDerivAt v (deriv v y) y) →
    (∀ y, HasDerivAt (deriv v) (deriv (deriv v) y) y) →
    (∀ r, 0 ≤ r → r ≤ L → Leps2 k2 ε (fun r' _ => v r') r s = g r) →
    (∀ r, 0 ≤ r → r ≤ L → |g r| ≤ G) →
    ∀ r, 0 ≤ r → r ≤ L → |v r| ≤ C * (G + |v 0| + |v L|)
theorem lvComparisonPrincipleSmooth_holds (k2 : ℝ → ℝ → ℝ) (s L kmin : ℝ)
    (hL : 0 ≤ L) (hkmin : 0 < kmin)
    (hk : ∀ r, 0 ≤ r → r ≤ L → kmin ≤ k2 r s) :
    LVComparisonPrincipleSmooth k2 s L (max 1 (1 / kmin)) := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ε G hε v g hv1 hv2 heq hg r hr hrL
  set C : ℝ := max 1 (1 / kmin) with hCdef
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hCk : (1 / kmin) ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  set M : ℝ := C * (G + |v 0| + |v L|) with hMdef
  have hS0 : 0 ≤ |v 0| + |v L| := by positivity
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hg 0 le_rfl hL)
  have hMnn : 0 ≤ M := by rw [hMdef]; positivity
  have hsum : G + |v 0| + |v L| = G + (|v 0| + |v L|) := by ring
  have hMG : G ≤ M := by
    rw [hMdef, hsum]
    have h1 : G ≤ C * G := by nlinarith
    have h2 : C * G ≤ C * (G + (|v 0| + |v L|)) := by
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      linarith
    linarith
  have hMv0 : |v 0| ≤ M := by
    rw [hMdef, hsum]
    have h2 : C * |v 0| ≤ C * (G + (|v 0| + |v L|)) := by
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      linarith [hG0, abs_nonneg (v L)]
    have h1 : |v 0| ≤ C * |v 0| := by nlinarith [abs_nonneg (v 0)]
    linarith
  have hMvL : |v L| ≤ M := by
    rw [hMdef, hsum]
    have h2 : C * |v L| ≤ C * (G + (|v 0| + |v L|)) := by
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      linarith [hG0, abs_nonneg (v 0)]
    have h1 : |v L| ≤ C * |v L| := by nlinarith [abs_nonneg (v L)]
    linarith
  have hkM : ∀ x, 0 ≤ x → x ≤ L → G ≤ k2 x s * M := by
    intro x hx0 hxL0
    have h1 : G / kmin ≤ M := by
      rw [hMdef, hsum]
      have hGk : G / kmin = (1 / kmin) * G := by field_simp
      rw [hGk]
      have h3 : (1 / kmin) * G ≤ (1 / kmin) * (G + (|v 0| + |v L|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have h4 : (1 / kmin) * (G + (|v 0| + |v L|))
          ≤ C * (G + (|v 0| + |v L|)) :=
        mul_le_mul_of_nonneg_right hCk (by positivity)
      linarith
    have h6 : G ≤ kmin * M := by
      have h7 := mul_le_mul_of_nonneg_left h1 hkmin.le
      rwa [mul_div_cancel₀ G (ne_of_gt hkmin)] at h7
    have h8 : kmin * M ≤ k2 x s * M := mul_le_mul_of_nonneg_right (hk x hx0 hxL0) hMnn
    linarith

  have hlow : -M ≤ v r := by
    have hz1' : ∀ y, HasDerivAt (fun x => v x + M) (deriv (fun x => v x + M) y) y := by
      intro y
      rw [deriv_add_const (f := v) (x := y) M]
      exact (hv1 y).add_const M
    have hfun : deriv (fun x => v x + M) = deriv v :=
      funext fun y => deriv_add_const (f := v) (x := y) M
    have hz2' : ∀ y, HasDerivAt (deriv (fun x => v x + M))
        (deriv (deriv (fun x => v x + M)) y) y := by
      intro y
      rw [hfun]
      exact hv2 y
    have hineq' : ∀ x, 0 ≤ x → x ≤ L →
        ε ^ 2 * deriv (deriv (fun x => v x + M)) x - k2 x s * (v x + M) ≤ 0 := by
      intro x hx0 hxL0
      have h1 : ε ^ 2 * deriv (deriv (fun x => v x + M)) x - k2 x s * (v x + M)
          = Leps2 k2 ε (fun r' _ => v r' + M) x s := rfl
      rw [h1, Leps2_add_const]
      have h2 : Leps2 k2 ε (fun r' _ => v r') x s = g x := heq x hx0 hxL0
      rw [h2]
      have h3 : g x ≤ G := (abs_le.mp (hg x hx0 hxL0)).2
      have h4 := hkM x hx0 hxL0
      linarith
    have hz := lv_max_principle k2 s L ε (fun x => v x + M) hL hε
      (fun x hx0 hxL0 => lt_of_lt_of_le hkmin (hk x hx0 hxL0))
      hz1' hz2' hineq'
      (by have := abs_le.mp (hMv0); linarith)
      (by have := abs_le.mp (hMvL); linarith)
    have := hz r hr hrL
    linarith

  have hup : v r ≤ M := by
    have hz1' : ∀ y, HasDerivAt (fun x => M - v x) (deriv (fun x => M - v x) y) y := by
      intro y
      have hd : deriv (fun x => M - v x) y = -deriv v y := deriv_const_sub (f := v) (x := y) M
      rw [hd]
      exact (hv1 y).const_sub M
    have hfun : deriv (fun x => M - v x) = fun y => -deriv v y :=
      funext fun y => deriv_const_sub (f := v) (x := y) M
    have hz2' : ∀ y, HasDerivAt (deriv (fun x => M - v x))
        (deriv (deriv (fun x => M - v x)) y) y := by
      intro y
      rw [hfun]
      have hd : deriv (fun x => -deriv v x) y = -deriv (deriv v) y := by
        simp
      rw [hd]
      exact (hv2 y).neg
    have hineq' : ∀ x, 0 ≤ x → x ≤ L →
        ε ^ 2 * deriv (deriv (fun x => M - v x)) x - k2 x s * (M - v x) ≤ 0 := by
      intro x hx0 hxL0
      have h1 : ε ^ 2 * deriv (deriv (fun x => M - v x)) x - k2 x s * (M - v x)
          = Leps2 k2 ε (fun r' _ => M - v r') x s := rfl
      rw [h1, Leps2_const_sub]
      have h2 : Leps2 k2 ε (fun r' _ => v r') x s = g x := heq x hx0 hxL0
      rw [h2]
      have h3 : -G ≤ g x := (abs_le.mp (hg x hx0 hxL0)).1
      have h4 := hkM x hx0 hxL0
      linarith
    have hz := lv_max_principle k2 s L ε (fun x => M - v x) hL hε
      (fun x hx0 hxL0 => lt_of_lt_of_le hkmin (hk x hx0 hxL0))
      hz1' hz2' hineq'
      (by have := abs_le.mp (hMv0); linarith)
      (by have := abs_le.mp (hMvL); linarith)
    have := hz r hr hrL
    linarith
  rw [abs_le]
  exact ⟨by linarith, hup⟩
theorem comp_div_hasDerivAt (P : ℝ → ℝ) (P' _ρ ε x : ℝ)
    (hP : HasDerivAt P P' (x / ε)) (_hε : ε ≠ 0) :
    HasDerivAt (fun x => P (x / ε)) (P' * (1 / ε)) x := by
  have hx : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) x := by
    simpa using (hasDerivAt_id x).div_const ε
  simpa [Function.comp_def, mul_comm] using hP.comp x hx
theorem comp_div_hasDerivAt_deriv (P : ℝ → ℝ) (P'' _ρ ε x : ℝ)
    (hP_all : ∀ ρ, HasDerivAt P (deriv P ρ) ρ)
    (hP2 : HasDerivAt (fun y => deriv P y) P'' (x / ε))
    (hε : ε ≠ 0) :
    HasDerivAt (fun y => deriv (fun z => P (z / ε)) y) (P'' * (1 / ε) ^ 2) x := by
  have hfun : (fun y => deriv (fun z => P (z / ε)) y)
      = fun y => (1 / ε) * deriv P (y / ε) := by
    funext y
    have h := comp_div_hasDerivAt P (deriv P (y / ε)) (y / ε) ε y (hP_all (y / ε)) hε
    simpa [mul_comm] using h.deriv
  rw [hfun]
  have h := (comp_div_hasDerivAt (fun y => deriv P y) P'' (x / ε) ε x hP2 hε).const_mul (1 / ε)
  convert h using 1
  ring
theorem comp_div_deriv2 (P : ℝ → ℝ) (P'' _ρ ε x : ℝ)
    (hP_all : ∀ ρ, HasDerivAt P (deriv P ρ) ρ)
    (hP2 : HasDerivAt (fun y => deriv P y) P'' (x / ε))
    (hε : ε ≠ 0) :
    deriv (fun y => deriv (fun z => P (z / ε)) y) x = P'' * (1 / ε) ^ 2 :=
  (comp_div_hasDerivAt_deriv P P'' _ρ ε x hP_all hP2 hε).deriv
theorem mul_comp_div_hasDerivAt (ψ P : ℝ → ℝ) (r ε : ℝ)
    (hψ : HasDerivAt ψ (deriv ψ r) r)
    (hP : HasDerivAt P (deriv P (r / ε)) (r / ε)) (hε : ε ≠ 0) :
    HasDerivAt (fun y => ψ y * P (y / ε))
      (deriv ψ r * P (r / ε) + ψ r * (deriv P (r / ε) * (1 / ε))) r := by
  have hc := comp_div_hasDerivAt P (deriv P (r / ε)) (r / ε) ε r hP hε
  have h := hψ.mul hc
  convert h using 1
theorem mul_comp_div_hasDerivAt_deriv (ψ P : ℝ → ℝ) (r ε : ℝ)
    (hψ1 : ∀ y, HasDerivAt ψ (deriv ψ y) y)
    (hψ2 : HasDerivAt (fun y => deriv ψ y) (deriv (fun y => deriv ψ y) r) r)
    (hP_all : ∀ ρ, HasDerivAt P (deriv P ρ) ρ)
    (hP2 : HasDerivAt (fun y => deriv P y) (deriv (fun y => deriv P y) (r / ε)) (r / ε))
    (hε : ε ≠ 0) :
    HasDerivAt (fun y => deriv (fun z => ψ z * P (z / ε)) y)
      (deriv (fun y => deriv ψ y) r * P (r / ε)
        + 2 * deriv ψ r * (deriv P (r / ε) * (1 / ε))
        + ψ r * (deriv (fun y => deriv P y) (r / ε) * (1 / ε) ^ 2)) r := by
  have hA : HasDerivAt (fun y => deriv ψ y * P (y / ε))
      (deriv (fun y => deriv ψ y) r * P (r / ε)
        + deriv ψ r * (deriv P (r / ε) * (1 / ε))) r := by
    have h := (hψ2).mul (comp_div_hasDerivAt P (deriv P (r / ε)) (r / ε) ε r
      (hP_all (r / ε)) hε)
    convert h using 1
  have hB : HasDerivAt (fun y => ψ y * (deriv P (y / ε) * (1 / ε)))
      (deriv ψ r * (deriv P (r / ε) * (1 / ε))
        + ψ r * (deriv (fun y => deriv P y) (r / ε) * (1 / ε) ^ 2)) r := by
    have hc0 := comp_div_hasDerivAt (fun y => deriv P y)
      (deriv (fun y => deriv P y) (r / ε)) (r / ε) ε r hP2 hε
    have hc := hc0.const_mul (1 / ε)
    have h := (hψ1 r).mul hc
    convert h using 1
    · funext y
      simp only [Pi.mul_apply]
      ring
    · ring
  have hfun : (fun y => deriv (fun z => ψ z * P (z / ε)) y)
      = (fun y => deriv ψ y * P (y / ε))
          + fun y => ψ y * (deriv P (y / ε) * (1 / ε)) := by
    funext y
    exact (mul_comp_div_hasDerivAt ψ P y ε (hψ1 y) (hP_all (y / ε)) hε).deriv
  rw [hfun]
  have h := hA.add hB
  convert h using 1
  ring
theorem mul_comp_div_deriv2 (ψ P : ℝ → ℝ) (r ε : ℝ)
    (hψ1 : ∀ y, HasDerivAt ψ (deriv ψ y) y)
    (hψ2 : HasDerivAt (fun y => deriv ψ y) (deriv (fun y => deriv ψ y) r) r)
    (hP_all : ∀ ρ, HasDerivAt P (deriv P ρ) ρ)
    (hP2 : HasDerivAt (fun y => deriv P y) (deriv (fun y => deriv P y) (r / ε)) (r / ε))
    (hε : ε ≠ 0) :
    deriv (fun y => deriv (fun z => ψ z * P (z / ε)) y) r =
      deriv (fun y => deriv ψ y) r * P (r / ε)
        + 2 * deriv ψ r * (deriv P (r / ε) * (1 / ε))
        + ψ r * (deriv (fun y => deriv P y) (r / ε) * (1 / ε) ^ 2) :=
  (mul_comp_div_hasDerivAt_deriv ψ P r ε hψ1 hψ2 hP_all hP2 hε).deriv
noncomputable def expLayerR (lam ε r : ℝ) : ℝ :=
  Real.exp (-(lam * (r / ε)))
theorem expLayerR_hasDerivAt (lam ε r : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (expLayerR lam ε) (-(lam / ε) * expLayerR lam ε r) r := by
  have hu : HasDerivAt (fun y : ℝ => -(lam * (y / ε))) (-(lam) * (1 / ε)) r := by
    have h1 : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) r := by
      simpa using (hasDerivAt_id r).div_const ε
    simpa [neg_mul] using h1.const_mul (-(lam))
  have h := hu.exp
  have h' : HasDerivAt (fun y => Real.exp (-(lam * (y / ε))))
      (Real.exp (-(lam * (r / ε))) * (-(lam) * (1 / ε))) r := h
  have hval : Real.exp (-(lam * (r / ε))) * (-(lam) * (1 / ε))
      = -(lam / ε) * Real.exp (-(lam * (r / ε))) := by
    field_simp
  rw [hval] at h'
  exact h'
theorem expLayerR_deriv (lam ε r : ℝ) (hε : ε ≠ 0) :
    deriv (expLayerR lam ε) r = -(lam / ε) * expLayerR lam ε r :=
  (expLayerR_hasDerivAt lam ε r hε).deriv
theorem expLayerR_hasDerivAt_deriv (lam ε r : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun y => deriv (expLayerR lam ε) y)
      ((lam / ε) ^ 2 * expLayerR lam ε r) r := by
  have hfun : (fun y => deriv (expLayerR lam ε) y)
      = fun y => -(lam / ε) * expLayerR lam ε y := by
    funext y
    exact expLayerR_deriv lam ε y hε
  rw [hfun]
  have h := (expLayerR_hasDerivAt lam ε r hε).const_mul (-(lam / ε))
  have h' : HasDerivAt (fun y => -(lam / ε) * expLayerR lam ε y)
      ((-(lam / ε)) * (-(lam / ε) * expLayerR lam ε r)) r := h
  have hval : (-(lam / ε)) * (-(lam / ε) * expLayerR lam ε r)
      = (lam / ε) ^ 2 * expLayerR lam ε r := by ring
  rw [hval] at h'
  exact h'
theorem expneg_hasDerivAt (lam ρ : ℝ) :
    HasDerivAt (fun y => Real.exp (-(lam * y))) (-(lam) * Real.exp (-(lam * ρ))) ρ := by
  have hlin : HasDerivAt (fun y : ℝ => -(lam * y)) (-(lam)) ρ := by
    simpa [neg_mul] using (hasDerivAt_id ρ).const_mul (-(lam))
  have h := hlin.exp
  convert h using 1
  ring
theorem expneg_hasDerivAt_deriv (lam ρ : ℝ) :
    HasDerivAt (fun y => deriv (fun z => Real.exp (-(lam * z))) y)
      (lam ^ 2 * Real.exp (-(lam * ρ))) ρ := by
  have hfun : (fun y => deriv (fun z => Real.exp (-(lam * z))) y)
      = fun y => -(lam) * Real.exp (-(lam * y)) := by
    funext y
    exact (expneg_hasDerivAt lam y).deriv
  rw [hfun]
  have h := (expneg_hasDerivAt lam ρ).const_mul (-(lam))
  convert h using 1
  ring
theorem deriv2_const_mul (c : ℝ) (f : ℝ → ℝ) (ρ : ℝ)
    (hf : ∀ y, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fun y => deriv f y) ρ) :
    deriv (fun y => deriv (fun z => c * f z) y) ρ = c * deriv (fun y => deriv f y) ρ := by
  have h1 : (fun y => deriv (fun z => c * f z) y) = fun y => c * deriv f y := by
    funext y
    exact deriv_const_mul c (hf y)
  rw [h1]
  exact deriv_const_mul c hf'
theorem Leps2_expLayerR (k2 : ℝ → ℝ → ℝ) (c s ε r : ℝ) (hk : 0 < k2 0 s)
    (hε : ε ≠ 0) :
    Leps2 k2 ε (fun r' _ => c * expLayerR (Real.sqrt (k2 0 s)) ε r') r s
      = c * (k2 0 s - k2 r s) * expLayerR (Real.sqrt (k2 0 s)) ε r := by
  have hsq : (Real.sqrt (k2 0 s)) ^ 2 = k2 0 s := Real.sq_sqrt (le_of_lt hk)
  have hf : ∀ y, DifferentiableAt ℝ (expLayerR (Real.sqrt (k2 0 s)) ε) y :=
    fun y => (expLayerR_hasDerivAt _ _ y hε).differentiableAt
  have hf' : DifferentiableAt ℝ
      (fun y => deriv (expLayerR (Real.sqrt (k2 0 s)) ε) y) r :=
    (expLayerR_hasDerivAt_deriv _ _ r hε).differentiableAt
  have hc2 : deriv (fun y => deriv (fun z => c * expLayerR (Real.sqrt (k2 0 s)) ε z) y) r
      = c * ((Real.sqrt (k2 0 s) / ε) ^ 2
          * expLayerR (Real.sqrt (k2 0 s)) ε r) := by
    rw [deriv2_const_mul c _ r hf hf']
    rw [(expLayerR_hasDerivAt_deriv _ _ r hε).deriv]
  unfold Leps2
  rw [hc2]
  have e1 : ε ^ 2 * (c * ((Real.sqrt (k2 0 s) / ε) ^ 2
        * expLayerR (Real.sqrt (k2 0 s)) ε r))
      = c * ((Real.sqrt (k2 0 s)) ^ 2 * expLayerR (Real.sqrt (k2 0 s)) ε r) := by
    field_simp
  rw [e1, hsq]
  ring
noncomputable def lvCutoff (δ r : ℝ) : ℝ :=
  Real.smoothTransition ((δ - r) / (δ / 2))
theorem lvCutoff_one (δ r : ℝ) (hδ : 0 < δ) (hr : r ≤ δ / 2) :
    lvCutoff δ r = 1 := by
  have h2 : 0 < δ / 2 := by linarith
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ h2]
  linarith
theorem lvCutoff_zero (δ r : ℝ) (hδ : 0 < δ) (hr : δ ≤ r) :
    lvCutoff δ r = 0 := by
  have h2 : 0 < δ / 2 := by linarith
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h2)
theorem lvCutoff_range (δ r : ℝ) : 0 ≤ lvCutoff δ r ∧ lvCutoff δ r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem lvCutoff_deriv_zero_in (δ r : ℝ) (hδ : 0 < δ) (hr : r < δ / 2) :
    deriv (lvCutoff δ) r = 0 := by
  have h2 : 0 < δ / 2 := by linarith
  have harg : 1 < (δ - r) / (δ / 2) := by
    rw [lt_div_iff₀ h2]
    linarith
  have hcont : ContinuousAt (fun y : ℝ => (δ - y) / (δ / 2)) r := by fun_prop
  have hev : ∀ᶠ y in 𝓝 r, 1 ≤ (δ - y) / (δ / 2) :=
    hcont.eventually (eventually_ge_nhds harg)
  have heq : (fun y => lvCutoff δ y) =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [hev] with y hy
    exact Real.smoothTransition.one_of_one_le hy
  rw [heq.deriv_eq]
  simp
theorem lvCutoff_deriv_zero_out (δ r : ℝ) (hδ : 0 < δ) (hr : δ < r) :
    deriv (lvCutoff δ) r = 0 := by
  have h2 : 0 < δ / 2 := by linarith
  have harg : (δ - r) / (δ / 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h2
  have hcont : ContinuousAt (fun y : ℝ => (δ - y) / (δ / 2)) r := by fun_prop
  have hev : ∀ᶠ y in 𝓝 r, (δ - y) / (δ / 2) ≤ 0 :=
    hcont.eventually (eventually_le_nhds harg)
  have heq : (fun y => lvCutoff δ y) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy
  rw [heq.deriv_eq]
  simp
theorem lvCutoff_deriv2_zero_in (δ r : ℝ) (hδ : 0 < δ) (hr : r < δ / 2) :
    deriv (fun y => deriv (lvCutoff δ) y) r = 0 := by
  have h2 : 0 < δ / 2 := by linarith
  have harg : 1 < (δ - r) / (δ / 2) := by
    rw [lt_div_iff₀ h2]
    linarith
  have hcont : ContinuousAt (fun y : ℝ => (δ - y) / (δ / 2)) r := by fun_prop
  have hev : ∀ᶠ y in 𝓝 r, 1 < (δ - y) / (δ / 2) :=
    hcont.eventually (eventually_gt_nhds harg)
  have heq : (fun y => deriv (lvCutoff δ) y) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    exact lvCutoff_deriv_zero_in δ y hδ (by
      rw [lt_div_iff₀ h2] at hy
      linarith)
  rw [heq.deriv_eq]
  simp
theorem lvCutoff_deriv2_zero_out (δ r : ℝ) (hδ : 0 < δ) (hr : δ < r) :
    deriv (fun y => deriv (lvCutoff δ) y) r = 0 := by
  have h2 : 0 < δ / 2 := by linarith
  have harg : (δ - r) / (δ / 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h2
  have hcont : ContinuousAt (fun y : ℝ => (δ - y) / (δ / 2)) r := by fun_prop
  have hev : ∀ᶠ y in 𝓝 r, (δ - y) / (δ / 2) < 0 :=
    hcont.eventually (eventually_lt_nhds harg)
  have heq : (fun y => deriv (lvCutoff δ) y) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    exact lvCutoff_deriv_zero_out δ y hδ (by
      have hneg : δ - y < 0 := by
        by_contra h
        push Not at h
        have hnonneg : 0 ≤ (δ - y) / (δ / 2) := div_nonneg h (le_of_lt h2)
        linarith
      linarith)
  rw [heq.deriv_eq]
  simp
theorem lvCutoff_contDiff (δ : ℝ) (n : ℕ∞) :
    ContDiff ℝ (↑n) (lvCutoff δ) := by
  unfold lvCutoff
  have hlin : ContDiff ℝ (↑n) (fun r : ℝ => (δ - r) / (δ / 2)) :=
    (contDiff_const.sub contDiff_id).div_const (δ / 2)
  exact (Real.smoothTransition.contDiff (n := n)).comp hlin
theorem lvCutoff_deriv_bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |deriv (lvCutoff δ) x| ≤ A := by
  have hcont : Continuous (deriv (lvCutoff δ)) := by
    have h : ContDiff ℝ (1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ 1
    exact h.continuous_deriv le_rfl
  have hK : IsCompact (Set.Icc (δ / 2) δ) := isCompact_Icc
  have hne : (Set.Icc (δ / 2) δ).Nonempty := ⟨δ / 2, le_rfl, by linarith⟩
  obtain ⟨x0, _hx0, hmax⟩ := hK.exists_isMaxOn hne (hcont.abs.continuousOn)
  refine ⟨|deriv (lvCutoff δ) x0|, abs_nonneg _, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (δ / 2) δ
  · exact hmax hx
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [lvCutoff_deriv_zero_in δ x hδ hx, abs_zero]
      exact abs_nonneg _
    · rw [lvCutoff_deriv_zero_out δ x hδ hx, abs_zero]
      exact abs_nonneg _
theorem lvCutoff_deriv2_bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv (fun y => deriv (lvCutoff δ) y) x| ≤ B := by
  have hcont : Continuous (deriv (fun y => deriv (lvCutoff δ) y)) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ ((1 : ℕ∞) + 1)
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (lvCutoff δ)) := by
      simpa using h2.deriv'
    exact h1.continuous_deriv le_rfl
  have hK : IsCompact (Set.Icc (δ / 2) δ) := isCompact_Icc
  have hne : (Set.Icc (δ / 2) δ).Nonempty := ⟨δ / 2, le_rfl, by linarith⟩
  obtain ⟨x0, _hx0, hmax⟩ := hK.exists_isMaxOn hne (hcont.abs.continuousOn)
  refine ⟨|deriv (fun y => deriv (lvCutoff δ) y) x0|, abs_nonneg _, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (δ / 2) δ
  · exact hmax hx
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [lvCutoff_deriv2_zero_in δ x hδ hx, abs_zero]
      exact abs_nonneg _
    · rw [lvCutoff_deriv2_zero_out δ x hδ hx, abs_zero]
      exact abs_nonneg _
theorem lvCutoff_deriv_zero_at_in (δ : ℝ) (hδ : 0 < δ) :
    deriv (lvCutoff δ) (δ / 2) = 0 := by
  have hcont : ContinuousAt (deriv (lvCutoff δ)) (δ / 2) := by
    have h : ContDiff ℝ (1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ 1
    exact (h.continuous_deriv le_rfl).continuousAt
  have heq : (deriv (lvCutoff δ)) =ᶠ[𝓝[<] (δ / 2)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lvCutoff_deriv_zero_in δ y hδ hy
  have h1 : Tendsto (deriv (lvCutoff δ)) (𝓝[<] (δ / 2))
      (𝓝 (deriv (lvCutoff δ) (δ / 2))) := hcont.continuousWithinAt
  have h2 : Tendsto (deriv (lvCutoff δ)) (𝓝[<] (δ / 2)) (𝓝 0) := by
    rw [tendsto_congr' heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2
theorem lvCutoff_deriv_zero_at_out (δ : ℝ) (hδ : 0 < δ) :
    deriv (lvCutoff δ) δ = 0 := by
  have hcont : ContinuousAt (deriv (lvCutoff δ)) δ := by
    have h : ContDiff ℝ (1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ 1
    exact (h.continuous_deriv le_rfl).continuousAt
  have heq : (deriv (lvCutoff δ)) =ᶠ[𝓝[>] δ] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lvCutoff_deriv_zero_out δ y hδ hy
  have h1 : Tendsto (deriv (lvCutoff δ)) (𝓝[>] δ)
      (𝓝 (deriv (lvCutoff δ) δ)) := hcont.continuousWithinAt
  have h2 : Tendsto (deriv (lvCutoff δ)) (𝓝[>] δ) (𝓝 0) := by
    rw [tendsto_congr' heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2
theorem lvCutoff_deriv2_zero_at_in (δ : ℝ) (hδ : 0 < δ) :
    deriv (fun y => deriv (lvCutoff δ) y) (δ / 2) = 0 := by
  have hcont : ContinuousAt (deriv (fun y => deriv (lvCutoff δ) y)) (δ / 2) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ ((1 : ℕ∞) + 1)
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (lvCutoff δ)) := by
      simpa using h2.deriv'
    exact (h1.continuous_deriv le_rfl).continuousAt
  have heq : (fun y => deriv (fun z => deriv (lvCutoff δ) z) y)
      =ᶠ[𝓝[<] (δ / 2)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lvCutoff_deriv2_zero_in δ y hδ hy
  have h1 : Tendsto (fun y => deriv (fun z => deriv (lvCutoff δ) z) y) (𝓝[<] (δ / 2))
      (𝓝 (deriv (fun y => deriv (lvCutoff δ) y) (δ / 2))) := hcont.continuousWithinAt
  have h2 : Tendsto (fun y => deriv (fun z => deriv (lvCutoff δ) z) y) (𝓝[<] (δ / 2)) (𝓝 0) := by
    rw [tendsto_congr' heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2
theorem lvCutoff_deriv2_zero_at_out (δ : ℝ) (hδ : 0 < δ) :
    deriv (fun y => deriv (lvCutoff δ) y) δ = 0 := by
  have hcont : ContinuousAt (deriv (fun y => deriv (lvCutoff δ) y)) δ := by
    have h2 : ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) (lvCutoff δ) := by
      simpa using lvCutoff_contDiff δ ((1 : ℕ∞) + 1)
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (lvCutoff δ)) := by
      simpa using h2.deriv'
    exact (h1.continuous_deriv le_rfl).continuousAt
  have heq : (fun y => deriv (fun z => deriv (lvCutoff δ) z) y)
      =ᶠ[𝓝[>] δ] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lvCutoff_deriv2_zero_out δ y hδ hy
  have h1 : Tendsto (fun y => deriv (fun z => deriv (lvCutoff δ) z) y) (𝓝[>] δ)
      (𝓝 (deriv (fun y => deriv (lvCutoff δ) y) δ)) := hcont.continuousWithinAt
  have h2 : Tendsto (fun y => deriv (fun z => deriv (lvCutoff δ) z) y) (𝓝[>] δ) (𝓝 0) := by
    rw [tendsto_congr' heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2
theorem lvCutoff_deriv_zero_le_in (δ r : ℝ) (hδ : 0 < δ) (hr : r ≤ δ / 2) :
    deriv (lvCutoff δ) r = 0 := by
  rcases lt_or_eq_of_le hr with h | h
  · exact lvCutoff_deriv_zero_in δ r hδ h
  · subst h
    exact lvCutoff_deriv_zero_at_in δ hδ
theorem lvCutoff_deriv_zero_le_out (δ r : ℝ) (hδ : 0 < δ) (hr : δ ≤ r) :
    deriv (lvCutoff δ) r = 0 := by
  rcases lt_or_eq_of_le hr with h | h
  · exact lvCutoff_deriv_zero_out δ r hδ h
  · subst h
    exact lvCutoff_deriv_zero_at_out δ hδ
theorem lvCutoff_deriv2_zero_le_in (δ r : ℝ) (hδ : 0 < δ) (hr : r ≤ δ / 2) :
    deriv (fun y => deriv (lvCutoff δ) y) r = 0 := by
  rcases lt_or_eq_of_le hr with h | h
  · exact lvCutoff_deriv2_zero_in δ r hδ h
  · subst h
    exact lvCutoff_deriv2_zero_at_in δ hδ
theorem lvCutoff_deriv2_zero_le_out (δ r : ℝ) (hδ : 0 < δ) (hr : δ ≤ r) :
    deriv (fun y => deriv (lvCutoff δ) y) r = 0 := by
  rcases lt_or_eq_of_le hr with h | h
  · exact lvCutoff_deriv2_zero_out δ r hδ h
  · subst h
    exact lvCutoff_deriv2_zero_at_out δ hδ
open scoped Topology
theorem eq_solution_of_hasDerivAt (y : ℝ → ℝ) (μ : ℝ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) :
    ∀ t, y t = y 0 * Real.exp (-(μ * t)) := by
  set g : ℝ → ℝ := fun t => y t * Real.exp (μ * t) with hg
  have hgderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt y (-(μ * y t)) t := hy t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    have h := h1.mul h2
    convert h using 1
    ring
  have hconst : ∀ a b, g a = g b :=
    is_const_of_deriv_eq_zero (fun t => (hgderiv t).differentiableAt)
      (fun t => (hgderiv t).deriv)
  intro t
  have h := hconst t 0
  have hg0 : g 0 = y 0 := by
    simp [hg]
  have hgt : y t * Real.exp (μ * t) = y 0 := by
    rw [← hg0]
    exact h
  have hne : Real.exp (μ * t) ≠ 0 := Real.exp_ne_zero _
  have ht : y t = y 0 / Real.exp (μ * t) := by
    rw [eq_div_iff hne]
    exact hgt
  rw [ht, Real.exp_neg]
  ring
theorem exp_decay_bound (y : ℝ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) {t : ℝ} (ht : 0 ≤ t) :
    |y t| ≤ |y 0| := by
  rw [eq_solution_of_hasDerivAt y μ hy t, abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-(μ * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc |y 0| * Real.exp (-(μ * t)) ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
    _ = |y 0| := mul_one _
theorem lyapunov_stable (μ : ℝ) (hμ : 0 < μ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (y : ℝ → ℝ), |y 0| < δ →
      (∀ t, HasDerivAt y (-(μ * y t)) t) → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy0 hy t ht
  exact lt_of_le_of_lt (exp_decay_bound y μ hμ hy ht) hy0
theorem asymptotic_stable_of_mu_pos (y : ℝ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) :
    Tendsto y atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -(μ * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / μ)] with t ht
    have h1 : -b ≤ t * μ := (div_le_iff₀ hμ).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hfun : y = fun t => y 0 * Real.exp (-(μ * t)) := by
    funext t
    exact eq_solution_of_hasDerivAt y μ hy t
  rw [hfun]
  simpa using hexp.const_mul (y 0)
theorem hasDerivAt_sq (y : ℝ → ℝ) (y' : ℝ → ℝ) (t : ℝ)
    (hy : HasDerivAt y (y' t) t) :
    HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := by
  have := hy.pow 2
  convert this using 1
  ring
theorem gronwall_decay (E : ℝ → ℝ) (μ : ℝ) (_hμ : 0 < μ)
    (hEderiv : ∀ t, HasDerivAt E (deriv E t) t)
    (hineq : ∀ t, 0 ≤ t → deriv E t ≤ -μ * E t) :
    ∀ t, 0 ≤ t → E t ≤ E 0 * Real.exp (-(μ * t)) := by
  set F : ℝ → ℝ := fun t => E t * Real.exp (μ * t) with hF
  have hFderiv : ∀ t, HasDerivAt F (deriv E t * Real.exp (μ * t) + E t * (μ * Real.exp (μ * t))) t := by
    intro t
    have h1 : HasDerivAt E (deriv E t) t := hEderiv t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    exact h1.mul h2
  have hFmono : ∀ t, 0 ≤ t → F t ≤ F 0 := by
    intro t ht
    have hanti : AntitoneOn F (Set.Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      · intro u _
        exact (hFderiv u).continuousAt.continuousWithinAt
      · intro u _
        exact (hFderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu0 : 0 ≤ u := le_of_lt hu
        have := hFderiv u
        rw [this.deriv]
        have hneg : deriv E u + μ * E u ≤ 0 := by
          have := hineq u hu0
          linarith
        have hexp : 0 < Real.exp (μ * u) := Real.exp_pos _
        nlinarith [hneg, hexp]
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    exact h
  intro t ht
  have h := hFmono t ht
  have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
  have h2 : E t ≤ E 0 / Real.exp (μ * t) := by
    rw [le_div_iff₀ hexp]
    have h' : F t ≤ F 0 := h
    simp only [hF] at h'
    simpa using h'
  calc E t ≤ E 0 / Real.exp (μ * t) := h2
    _ = E 0 * Real.exp (-(μ * t)) := by
        rw [Real.exp_neg]
        field_simp
theorem linearization_ineq (y g : ℝ → ℝ) (y' : ℝ → ℝ) (μ C : ℝ)
    (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hsmall : ∀ t, |y t| ≤ μ / (2 * C))
    (t : ℝ) :
    deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
  have hderiv : HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := hasDerivAt_sq y y' t (hy t)
  rw [hderiv.deriv]
  rw [hode t]
  have hgu : |g (y t)| ≤ C * (y t) ^ 2 := hg (y t)
  have hyu : |y t| ≤ μ / (2 * C) := hsmall t
  have hkey : |2 * y t * g (y t)| ≤ μ * (y t) ^ 2 := by
    rw [abs_mul]
    have h2 : |2 * y t| = 2 * |y t| := by
      rw [abs_mul]
      norm_num
    rw [h2]
    have h1 : 0 ≤ |y t| := abs_nonneg _
    calc 2 * |y t| * |g (y t)| ≤ 2 * |y t| * (C * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hgu (by positivity)
      _ = 2 * C * (|y t| * (y t) ^ 2) := by ring
      _ ≤ 2 * C * ((μ / (2 * C)) * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hyu (sq_nonneg _)
      _ = μ * (y t) ^ 2 := by
          field_simp
  have h2 : 2 * y t * g (y t) ≤ μ * (y t) ^ 2 :=
    le_trans (le_abs_self _) hkey
  nlinarith [h2]
theorem a1_exp_decay (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
  have hineq : ∀ t, 0 ≤ t → deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
    intro t _
    have h := linearization_ineq y g y' μ C hμ hC hy hode hg hbdd t
    have hderiv : deriv (fun s => (y s) ^ 2) t = 2 * y t * y' t :=
      (hasDerivAt_sq y y' t (hy t)).deriv
    simpa [hderiv] using h
  have hEderiv : ∀ t, HasDerivAt (fun s => (y s) ^ 2) (deriv (fun s => (y s) ^ 2) t) t := by
    intro t
    exact (hasDerivAt_sq y y' t (hy t)).differentiableAt.hasDerivAt
  intro t ht
  have hdec := gronwall_decay (fun s => (y s) ^ 2) μ hμ hEderiv hineq t ht
  have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := by
    have hsq : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
    have hsq0 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
    rw [hsq, hsq0]
    simpa using hdec
  have hexp_sq : (Real.exp (-(μ / 2 * t))) ^ 2 = Real.exp (-(μ * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : (|y t|) ^ 2 ≤ (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
    calc (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := h1
      _ = (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
          rw [mul_pow, hexp_sq]
  have h3 : |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
    have h4 := sq_le_sq.mp h2
    have h5 : |(|y 0| * Real.exp (-(μ / 2 * t)))| = |y 0| * Real.exp (-(μ / 2 * t)) := by
      rw [abs_of_nonneg]
      positivity
    rw [abs_abs, h5] at h4
    exact h4
  exact h3
theorem a1_lyapunov_stable (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    ∀ ε > 0, |y 0| < ε → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε hy0 t ht
  have hdec := a1_exp_decay y g y' μ C hμ hC hy hode hg hbdd t ht
  have hexp : Real.exp (-(μ / 2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hμ, ht]
  calc |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := hdec
    _ ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = |y 0| := mul_one _
    _ < ε := hy0
theorem a1_tendsto_zero (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    Tendsto y atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -(μ / 2 * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / (μ / 2))] with t ht
    have h1 : -b ≤ t * (μ / 2) := (div_le_iff₀ (by linarith : (0:ℝ) < μ / 2)).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ / 2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hbound : ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) :=
    a1_exp_decay y g y' μ C hμ hC hy hode hg hbdd
  rw [tendsto_zero_iff_abs_tendsto_zero y]
  have hlim : Tendsto (fun t : ℝ => |y 0| * Real.exp (-(μ / 2 * t))) atTop (𝓝 0) := by
    have := hexp.const_mul (|y 0|)
    simpa using this
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with t
    show b < |y t|
    have := abs_nonneg (y t)
    linarith
  · intro b hb
    have hsmall : ∀ᶠ t : ℝ in atTop, |y 0| * Real.exp (-(μ / 2 * t)) < b :=
      hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < b from hb))
    filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t hsmall_t ht0
    show |y t| < b
    exact lt_of_le_of_lt (hbound t ht0) hsmall_t
theorem gronwall_decay_on (E : ℝ → ℝ) (μ T : ℝ) (hT : 0 ≤ T) (_hμ : 0 < μ)
    (hcont : ContinuousOn E (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (deriv E t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 T, deriv E t ≤ -μ * E t) :
    ∀ t, 0 ≤ t → t ≤ T → E t ≤ E 0 * Real.exp (-(μ * t)) := by
  set F : ℝ → ℝ := fun t => E t * Real.exp (μ * t) with hF
  have hFcont : ContinuousOn F (Set.Icc 0 T) := by
    have hexpcont : Continuous fun t : ℝ => Real.exp (μ * t) :=
      Real.continuous_exp.comp (continuous_id.const_mul μ)
    exact hcont.mul hexpcont.continuousOn
  have hFderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (deriv E t * Real.exp (μ * t)
      + E t * (μ * Real.exp (μ * t))) t := by
    intro t ht
    have h1 : HasDerivAt E (deriv E t) t := hderiv t ht
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    exact h1.mul h2
  have hanti : AntitoneOn F (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) T)
    · exact hFcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hFderiv t ht).deriv]
      have hneg : deriv E t + μ * E t ≤ 0 := by
        have := hineq t ht
        linarith
      have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
      nlinarith [hneg, hexp]
  intro t ht0 htT
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h : F t ≤ F 0 := hanti h0mem htmem ht0
  have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
  have h2 : E t * Real.exp (μ * t) ≤ E 0 := by
    simpa [hF] using h
  have h3 : E t = (E t * Real.exp (μ * t)) / Real.exp (μ * t) := by
    field_simp
  calc E t = (E t * Real.exp (μ * t)) / Real.exp (μ * t) := h3
    _ ≤ E 0 / Real.exp (μ * t) := by gcongr
    _ = E 0 * Real.exp (-(μ * t)) := by
        rw [Real.exp_neg]
        field_simp
theorem linearization_ineq_at (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2) {t : ℝ} (hyu : |y t| ≤ μ / (2 * C)) :
    deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
  have hderiv : HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := hasDerivAt_sq y y' t (hy t)
  rw [hderiv.deriv]
  rw [hode t]
  have hgu : |g (y t)| ≤ C * (y t) ^ 2 := hg (y t)
  have hkey : |2 * y t * g (y t)| ≤ μ * (y t) ^ 2 := by
    rw [abs_mul]
    have h2 : |2 * y t| = 2 * |y t| := by
      rw [abs_mul]
      norm_num
    rw [h2]
    have h1 : 0 ≤ |y t| := abs_nonneg _
    calc 2 * |y t| * |g (y t)| ≤ 2 * |y t| * (C * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hgu (by positivity)
      _ = 2 * C * (|y t| * (y t) ^ 2) := by ring
      _ ≤ 2 * C * ((μ / (2 * C)) * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hyu (sq_nonneg _)
      _ = μ * (y t) ^ 2 := by
          field_simp
  have h2 : 2 * y t * g (y t) ≤ μ * (y t) ^ 2 := le_trans (le_abs_self _) hkey
  nlinarith [h2]
theorem a1_global_bound (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| < μ / (2 * C) := by
  set θ : ℝ := μ / (2 * C) with hθ
  set S : Set ℝ := {t | 0 ≤ t ∧ ∀ s, 0 ≤ s → s ≤ t → |y s| < θ} with hS
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    intro s hs0 hsle
    have hs : s = 0 := le_antisymm hsle hs0
    subst hs
    exact hy0
  have hSdown : ∀ ⦃t s : ℝ⦄, t ∈ S → 0 ≤ s → s ≤ t → s ∈ S := by
    intro t s ht hs0 hst
    refine ⟨hs0, ?_⟩
    intro u hu0 hus
    exact ht.2 u hu0 (le_trans hus hst)
  have hycont : Continuous y := Differentiable.continuous (fun t => (hy t).differentiableAt)
  rcases Classical.em (BddAbove S) with hbdd | hunbdd
  · set T : ℝ := sSup S with hT
    have hTge : 0 ≤ T := by
      rw [hT]
      exact le_csSup hbdd hS0
    have hmemT : ∀ t, 0 ≤ t → t < T → t ∈ S := by
      intro t ht0 htT
      have hne : S.Nonempty := ⟨0, hS0⟩
      have htS : t < sSup S := by
        rw [← hT]
        exact htT
      obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hne htS
      exact hSdown hsS ht0 (le_of_lt hts)
    have hbound : ∀ t, 0 ≤ t → t ≤ T → |y t| ≤ |y 0| := by
      intro t ht0 htT
      have hcont : ContinuousOn (fun s => (y s) ^ 2) (Set.Icc 0 T) :=
        (hycont.pow 2).continuousOn
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun u => (y u) ^ 2) (deriv (fun u => (y u) ^ 2) s) s := by
        intro s _
        exact ((hasDerivAt_sq y y' s (hy s)).differentiableAt).hasDerivAt
      have hineq : ∀ s ∈ Set.Ioo (0 : ℝ) T,
          deriv (fun u => (y u) ^ 2) s ≤ -μ * (fun u => (y u) ^ 2) s := by
        intro s hs
        have hsS : s ∈ S := hmemT s (le_of_lt hs.1) hs.2
        exact linearization_ineq_at y g y' μ C hμ hC hy hode hg (le_of_lt (hsS.2 s (le_of_lt hs.1) le_rfl))
      have hdec := gronwall_decay_on (fun s => (y s) ^ 2) μ T hTge hμ hcont hderiv hineq t ht0 htT
      have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 := by
        have h2 : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
        have h3 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
        rw [h2, h3]
        have hexp_le : Real.exp (-(μ * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
        calc (y t) ^ 2 ≤ (y 0) ^ 2 * Real.exp (-(μ * t)) := hdec
          _ ≤ (y 0) ^ 2 * 1 := by
              apply mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
          _ = (y 0) ^ 2 := mul_one _
      calc |y t| = Real.sqrt ((|y t|) ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt ((|y 0|) ^ 2) := Real.sqrt_le_sqrt h1
        _ = |y 0| := Real.sqrt_sq (abs_nonneg _)
    have hlimT : |y T| ≤ |y 0| := by
      rcases eq_or_lt_of_le hTge with hT0 | hTpos
      · rw [hT0]
      · have hge : ∀ᶠ t in 𝓝[<] T, 0 ≤ t :=
          (eventually_ge_nhds (show (0 : ℝ) < T from hTpos)).filter_mono nhdsWithin_le_nhds
        have hev : ∀ᶠ t in 𝓝[<] T, |y t| ≤ |y 0| := by
          filter_upwards [self_mem_nhdsWithin, hge] with t htT' ht0
          exact hbound t ht0 (le_of_lt htT')
        have habs : Tendsto (fun t => |y t|) (𝓝[<] T) (𝓝 (|y T|)) :=
          ((hy T).continuousAt.abs).tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto habs hev
    have htheta : |y T| < θ := lt_of_le_of_lt hlimT hy0
    have hcontabs : ContinuousAt (fun s => |y s|) T := ((hy T).continuousAt).abs
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.mp hcontabs (θ - |y T|) (by linarith)
    have hmem : T + ε / 2 ∈ S := by
      refine ⟨by linarith, ?_⟩
      intro s hs0 hsle
      rcases le_total s T with hsT | hsT
      · rcases lt_or_eq_of_le hsT with hlt | heq
        · have hsS : s ∈ S := hmemT s hs0 hlt
          exact hsS.2 s hs0 le_rfl
        · rw [heq]
          exact htheta
      · rcases eq_or_lt_of_le hsT with heq | hlt
        · rw [← heq]
          exact htheta
        · have hdist : dist s T < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith
          have hd := hball hdist
          rw [Real.dist_eq] at hd
          have h2 := abs_lt.mp hd
          linarith [h2.2]
    have hupper : T + ε / 2 ≤ sSup S := le_csSup hbdd hmem
    rw [← hT] at hupper
    linarith
  · intro t ht0
    obtain ⟨s, hsS, hts⟩ := not_bddAbove_iff.mp hunbdd t
    have htS : t ∈ S := hSdown hsS ht0 (le_of_lt hts)
    exact htS.2 t ht0 le_rfl
theorem a1_exp_decay_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
  have hbdd : ∀ t, 0 ≤ t → |y t| ≤ μ / (2 * C) :=
    fun t ht => le_of_lt (a1_global_bound y g y' μ C hμ hC hy hode hg hy0 t ht)
  have hineq : ∀ t, 0 ≤ t → deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
    intro t ht
    exact linearization_ineq_at y g y' μ C hμ hC hy hode hg (hbdd t ht)
  have hEderiv : ∀ t, HasDerivAt (fun s => (y s) ^ 2) (deriv (fun s => (y s) ^ 2) t) t := by
    intro t
    exact (hasDerivAt_sq y y' t (hy t)).differentiableAt.hasDerivAt
  intro t ht
  have hdec := gronwall_decay (fun s => (y s) ^ 2) μ hμ hEderiv hineq t ht
  have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := by
    have hsq : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
    have hsq0 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
    rw [hsq, hsq0]
    simpa using hdec
  have hexp_sq : (Real.exp (-(μ / 2 * t))) ^ 2 = Real.exp (-(μ * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : (|y t|) ^ 2 ≤ (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
    calc (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := h1
      _ = (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
          rw [mul_pow, hexp_sq]
  have h4 := sq_le_sq.mp h2
  have h5 : |(|y 0| * Real.exp (-(μ / 2 * t)))| = |y 0| * Real.exp (-(μ / 2 * t)) := by
    rw [abs_of_nonneg]
    positivity
  rw [abs_abs, h5] at h4
  exact h4
theorem a1_stable_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ ε > 0, |y 0| < ε → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε hyε t ht
  have hdec := a1_exp_decay_uncond y g y' μ C hμ hC hy hode hg hy0 t ht
  have hexp : Real.exp (-(μ / 2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hμ, ht]
  calc |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := hdec
    _ ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = |y 0| := mul_one _
    _ < ε := hyε
theorem a1_tendsto_zero_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    Tendsto y atTop (𝓝 0) := by
  have hbound : ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) :=
    a1_exp_decay_uncond y g y' μ C hμ hC hy hode hg hy0
  have hneg : Tendsto (fun t : ℝ => -(μ / 2 * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / (μ / 2))] with t ht
    have h1 : -b ≤ t * (μ / 2) := (div_le_iff₀ (by linarith : (0:ℝ) < μ / 2)).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ / 2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  rw [tendsto_zero_iff_abs_tendsto_zero y]
  have hlim : Tendsto (fun t : ℝ => |y 0| * Real.exp (-(μ / 2 * t))) atTop (𝓝 0) := by
    have := hexp.const_mul (|y 0|)
    simpa using this
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with t
    show b < |y t|
    have := abs_nonneg (y t)
    linarith
  · intro b hb
    have hsmall : ∀ᶠ t : ℝ in atTop, |y 0| * Real.exp (-(μ / 2 * t)) < b :=
      hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < b from hb))
    filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t hsmall_t ht0
    show |y t| < b
    exact lt_of_le_of_lt (hbound t ht0) hsmall_t
theorem hasDerivAt_quad (μ φ y : ℝ) :
    HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) ((μ / 2) * (y - φ)) y := by
  have hd : DifferentiableAt ℝ (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) y := by
    fun_prop
  refine (hd.hasDerivAt).congr_deriv ?_
  have h1 : deriv (fun u : ℝ => (u - φ) ^ 2) y = 2 * (y - φ) := by
    rw [deriv_fun_pow (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s - φ) y)]
    norm_num
  have h2 : deriv (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) y
      = (μ / 4) * deriv (fun u : ℝ => (u - φ) ^ 2) y :=
    deriv_const_mul (μ / 4) (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => (u - φ) ^ 2) y)
  rw [h2, h1]
  ring
theorem deriv_half_bound (g : ℝ → ℝ) (a μ : ℝ) (hμ : 0 < μ)
    (hg : HasDerivAt g μ a)
    (hgc : ContinuousAt (fun u => deriv g u) a) :
    ∃ δ > 0, ∀ u, |u - a| ≤ δ → μ / 2 ≤ deriv g u := by
  have hga : deriv g a = μ := hg.deriv
  have hε : 0 < μ / 2 := by linarith
  rw [Metric.continuousAt_iff] at hgc
  obtain ⟨δ, hδ, hball⟩ := hgc (μ / 2) hε
  refine ⟨δ / 2, by positivity, ?_⟩
  intro u hu
  have hu' : |u - a| < δ := lt_of_le_of_lt hu (by linarith)
  have hd : dist (deriv g u) (deriv g a) < μ / 2 := by
    apply hball
    rw [Real.dist_eq]
    exact hu'
  rw [Real.dist_eq, hga] at hd
  have h2 := abs_lt.mp hd
  linarith [h2.1]
theorem slope_lower_right (g : ℝ → ℝ) (a μ δ : ℝ)
    (hgc : ContinuousOn g (Set.Icc a (a + δ)))
    (hgd : ∀ u ∈ Set.Ioo a (a + δ), DifferentiableAt ℝ g u)
    (hslope : ∀ u, a ≤ u → u ≤ a + δ → μ / 2 ≤ deriv g u) :
    ∀ v, a ≤ v → v ≤ a + δ → (μ / 2) * (v - a) ≤ g v - g a := by
  intro v hv1 hv2
  rcases lt_or_eq_of_le hv1 with hlt | heq
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt
      (hgc.mono (Set.Icc_subset_Icc le_rfl hv2))
      (fun u hu => (hgd u ⟨hu.1, lt_of_lt_of_le hu.2 hv2⟩).differentiableWithinAt)
    have hc_slope : μ / 2 ≤ deriv g c :=
      hslope c (le_of_lt hc_mem.1) (by linarith [hc_mem.2, hv2])
    have hden : 0 < v - a := by linarith
    rw [hc_eq] at hc_slope
    rw [le_div_iff₀ hden] at hc_slope
    linarith
  · subst heq
    simp
theorem slope_upper_left (g : ℝ → ℝ) (a μ δ : ℝ)
    (hgc : ContinuousOn g (Set.Icc (a - δ) a))
    (hgd : ∀ u ∈ Set.Ioo (a - δ) a, DifferentiableAt ℝ g u)
    (hslope : ∀ u, a - δ ≤ u → u ≤ a → μ / 2 ≤ deriv g u) :
    ∀ v, a - δ ≤ v → v ≤ a → g v - g a ≤ (μ / 2) * (v - a) := by
  intro v hv1 hv2
  rcases lt_or_eq_of_le hv2 with hlt | heq
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt
      (hgc.mono (Set.Icc_subset_Icc hv1 le_rfl))
      (fun u hu => (hgd u ⟨by linarith [hv1, hu.1], hu.2⟩).differentiableWithinAt)
    have hc_slope : μ / 2 ≤ deriv g c :=
      hslope c (by linarith [hc_mem.1, hv1]) (le_of_lt hc_mem.2)
    have hden : 0 < a - v := by linarith
    rw [hc_eq] at hc_slope
    rw [le_div_iff₀ hden] at hc_slope
    linarith
  · subst heq
    simp
theorem abs_three_le (A B C : ℝ) : |A + B + C| ≤ |A| + |B| + |C| := by
  have h1 : |A + B + C| ≤ |A + B| + |C| := abs_add_le _ _
  have h2 : |A + B| ≤ |A| + |B| := abs_add_le _ _
  linarith
theorem abs_four_le (A B C D : ℝ) : |A + B + C + D| ≤ |A| + |B| + |C| + |D| := by
  have h1 : |A + B + C + D| ≤ |A + B + C| + |D| := abs_add_le _ _
  have h2 : |A + B + C| ≤ |A| + |B| + |C| := abs_three_le _ _ _
  linarith
theorem exp_decay_sqrt (ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∀ t, Real.sqrt ε ≤ t → Real.exp (-(t / ε)) ≤ Real.sqrt ε := by
  intro t ht
  have hsp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsp_sq : Real.sqrt ε * Real.sqrt ε = ε := by
    simpa [pow_two] using Real.sq_sqrt hε.le
  have hu_pos : 0 < 1 / Real.sqrt ε := by positivity
  have hlog_u : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
    have h := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_sqrt : Real.log (Real.sqrt ε) = -Real.log (1 / Real.sqrt ε) := by
    have h1 : Real.log (1 / Real.sqrt ε) = -Real.log (Real.sqrt ε) := by
      rw [one_div, Real.log_inv]
    linarith
  have h1 : -(1 / Real.sqrt ε) ≤ Real.log (Real.sqrt ε) := by
    rw [hlog_sqrt]
    linarith
  have h2 : 1 / Real.sqrt ε ≤ t / ε := by
    have h3 : Real.sqrt ε / ε ≤ t / ε := div_le_div_of_nonneg_right ht hε.le
    have h4 : 1 / Real.sqrt ε = Real.sqrt ε / ε := by
      rw [eq_div_iff (ne_of_gt hε)]
      rw [div_mul_eq_mul_div, one_mul]
      rw [div_eq_iff (ne_of_gt hsp)]
      rw [hsp_sq]
    rw [h4]
    exact h3
  have h3 : -(t / ε) ≤ Real.log (Real.sqrt ε) := by linarith
  calc Real.exp (-(t / ε)) ≤ Real.exp (Real.log (Real.sqrt ε)) := Real.exp_le_exp.mpr h3
    _ = Real.sqrt ε := Real.exp_log hsp
end SingPertToolbox
namespace DiplomP2d
open Set
noncomputable def ut (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s => u s x) t
noncomputable def uxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y => deriv (fun z => u t z) y) x
def IsSol (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ x, ut u t x - uxx u t x = 2 * Real.sqrt (u t x)
def IsSolNeumann (u : ℝ → ℝ → ℝ) : Prop :=
  IsSol u ∧ (∀ x, u 0 x = 0) ∧ (∀ t, 0 ≤ t → deriv (fun x => u t x) 0 = 0)
theorem zero_isSol : IsSol (fun _ _ => (0 : ℝ)) := by
  intro t ht x
  unfold ut uxx
  simp
theorem zero_isSolNeumann : IsSolNeumann (fun _ _ => (0 : ℝ)) := by
  refine ⟨zero_isSol, ?_, ?_⟩
  · intro x
    rfl
  · intro t ht
    simp
theorem square_ut (t x : ℝ) : ut (fun t _ => t ^ 2) t x = 2 * t := by
  unfold ut
  have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow (𝕜 := ℝ) 2 t
  rw [h.deriv]
  ring
theorem square_uxx (t x : ℝ) : uxx (fun t _ => t ^ 2) t x = 0 := by
  unfold uxx
  have h1 : (fun y : ℝ => deriv (fun z : ℝ => (fun t _ => t ^ 2) t z) y) = fun _ => (0 : ℝ) := by
    funext y
    show deriv (fun z : ℝ => (fun t _ => t ^ 2) t z) y = 0
    rw [show (fun z : ℝ => (fun t _ => t ^ 2) t z) = fun _ => t ^ 2 from rfl]
    exact deriv_const y (t ^ 2)
  rw [h1]
  exact deriv_const x 0
theorem square_isSol : IsSol (fun t _ => t ^ 2) := by
  intro t ht x
  rw [square_ut, square_uxx]
  have hsqrt : Real.sqrt (t ^ 2) = t := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  rw [hsqrt]
  ring
theorem square_isSolNeumann : IsSolNeumann (fun t _ => t ^ 2) := by
  refine ⟨square_isSol, ?_, ?_⟩
  · intro x
    simp
  · intro t ht
    simp
theorem distinct_solutions :
    (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) ≠ fun (t : ℝ) (_ : ℝ) => t ^ 2 := by
  intro h
  have hval := congrFun (congrFun h 1) 0
  norm_num at hval
theorem nonunique_counterexample :
    ∃ u₁ u₂ : ℝ → ℝ → ℝ, IsSolNeumann u₁ ∧ IsSolNeumann u₂ ∧ u₁ ≠ u₂ :=
  ⟨(fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)), (fun (t : ℝ) (_ : ℝ) => t ^ 2),
    zero_isSolNeumann, square_isSolNeumann, distinct_solutions⟩
theorem sqrt_not_lipschitz :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |Real.sqrt u - Real.sqrt v| ≤ L * |u - v| := by
  rintro ⟨L, hL, hlip⟩
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set inv : ℝ := (n : ℝ)⁻¹ with hinvdef
  have hinv : 0 < inv := by
    rw [hinvdef]
    positivity
  have h := hlip (inv ^ 2) 0 (by positivity) le_rfl
  have hsqrt : Real.sqrt (inv ^ 2) = inv := Real.sqrt_sq (le_of_lt hinv)
  rw [hsqrt, Real.sqrt_zero, sub_zero, sub_zero, abs_of_nonneg (le_of_lt hinv),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ inv ^ 2)] at h
  rw [hinvdef] at h
  have hmul : (n : ℝ)⁻¹ * (n : ℝ)^2 ≤ L * ((n : ℝ)⁻¹)^2 * (n : ℝ)^2 :=
    mul_le_mul_of_nonneg_right h (by positivity)
  have h1 : (n : ℝ)⁻¹ * (n : ℝ)^2 = (n : ℝ) := by field_simp
  rw [h1] at hmul
  have h2 : ((n : ℝ)⁻¹)^2 * (n : ℝ)^2 = 1 := by field_simp
  have h3 : L * ((n : ℝ)⁻¹)^2 * (n : ℝ)^2 = L := by
    rw [mul_assoc, h2, mul_one]
  rw [h3] at hmul
  linarith
end DiplomP2d
namespace DiplomP2e
open Finset
structure ZoneProfile where
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  center : ℝ
  profile : ℝ → ℝ
noncomputable def ZoneProfile.eval (Z : ZoneProfile) (x : ℝ) : ℝ :=
  Z.profile ((x - Z.center) / Z.scale)
structure MultiZone (n : ℕ) where
  zone : Fin n → ZoneProfile
noncomputable def MultiZone.eval {n : ℕ} (M : MultiZone n) (x : ℝ) : ℝ :=
  ∑ i, (M.zone i).eval x
theorem MultiZone.eval_eq_sum {n : ℕ} (M : MultiZone n) (x : ℝ) :
    M.eval x = ∑ i, ((M.zone i).profile ((x - (M.zone i).center) / (M.zone i).scale)) :=
  rfl
theorem MultiZone.eval_zero {n : ℕ} (M : MultiZone n)
    (h : ∀ i, (M.zone i).profile = fun _ => 0) : ∀ x, M.eval x = 0 := by
  intro x
  simp [MultiZone.eval, ZoneProfile.eval, h]
theorem MultiZone.eval_single {n : ℕ} (M : MultiZone n) (i₀ : Fin n)
    (h : ∀ i, i ≠ i₀ → (M.zone i).profile = fun _ => 0) (x : ℝ) :
    M.eval x = (M.zone i₀).eval x := by
  unfold MultiZone.eval
  refine Finset.sum_eq_single i₀ ?_ ?_
  · intro i _ hi
    simp [ZoneProfile.eval, h i hi]
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot
def GlueAt (m : ℕ) (Z₁ Z₂ : ZoneProfile) (x₀ : ℝ) : Prop :=
  ∀ k ≤ m, iteratedDeriv k (fun x => Z₁.eval x) x₀ = iteratedDeriv k (fun x => Z₂.eval x) x₀
theorem glue_refl (m : ℕ) (Z : ZoneProfile) (x₀ : ℝ) : GlueAt m Z Z x₀ := by
  intro k _
  rfl
theorem glue_symm {m : ℕ} {Z₁ Z₂ : ZoneProfile} {x₀ : ℝ}
    (h : GlueAt m Z₁ Z₂ x₀) : GlueAt m Z₂ Z₁ x₀ := by
  intro k hk
  exact (h k hk).symm
theorem glue_trans {m : ℕ} {Z₁ Z₂ Z₃ : ZoneProfile} {x₀ : ℝ}
    (h₁ : GlueAt m Z₁ Z₂ x₀) (h₂ : GlueAt m Z₂ Z₃ x₀) : GlueAt m Z₁ Z₃ x₀ := by
  intro k hk
  exact (h₁ k hk).trans (h₂ k hk)
theorem glue_chain {m : ℕ} {Z : ℕ → ZoneProfile} {x₀ : ℝ} {N : ℕ}
    (h : ∀ i < N, GlueAt m (Z i) (Z (i + 1)) x₀) :
    ∀ i j, i ≤ j → j ≤ N → GlueAt m (Z i) (Z j) x₀ := by
  intro i j hij hjN
  induction j with
  | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hij
      subst hi0
      exact glue_refl m (Z 0) x₀
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with hEq | hLt
      · subst hEq
        exact glue_refl m (Z (j + 1)) x₀
      · have hprev : i ≤ j := Nat.le_of_lt_succ hLt
        exact glue_trans (ih hprev (Nat.le_of_succ_le hjN)) (h j (Nat.lt_of_succ_le hjN))
end DiplomP2e
namespace DiplomP2f
open Filter
open scoped Topology
noncomputable def modelPi2 (k c p0 : ℝ) (τ : ℝ) : ℝ :=
  c / k + (p0 - c / k) * Real.exp (-k * τ)
theorem modelPi2_zero (k c p0 : ℝ) : modelPi2 k c p0 0 = p0 := by
  unfold modelPi2
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring
theorem modelPi2_ode (k c p0 : ℝ) (hk : k ≠ 0) (τ : ℝ) :
    deriv (modelPi2 k c p0) τ = -k * modelPi2 k c p0 τ + c := by
  unfold modelPi2
  have hexp : deriv (fun s : ℝ => Real.exp (-k * s)) τ = -k * Real.exp (-k * τ) := by
    rw [deriv_exp (by fun_prop)]
    rw [show deriv (fun s : ℝ => -k * s) τ = -k from by
      rw [show (fun s : ℝ => -k * s) = fun s : ℝ => (-k) * id s from rfl]
      rw [deriv_const_mul (c := -k) (d := id) (x := τ) (by fun_prop)]
      simp]
    ring
  rw [show (fun τ : ℝ => c / k + (p0 - c / k) * Real.exp (-k * τ))
      = (fun _ => c / k) + fun s : ℝ => (p0 - c / k) * Real.exp (-k * s) from rfl]
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const]
  rw [deriv_const_mul (c := p0 - c / k) (d := fun s : ℝ => Real.exp (-k * s)) (x := τ)
    (by fun_prop)]
  rw [hexp]
  field_simp [hk]
  ring
theorem modelPi2_homog_form (k c p0 : ℝ) (τ : ℝ) :
    modelPi2 k c p0 τ - c / k = (p0 - c / k) * Real.exp (-k * τ) := by
  unfold modelPi2
  ring
theorem modelPi2_bound (k c p0 : ℝ) (hk : 0 < k) (τ : ℝ) (hτ : 0 ≤ τ) :
    |modelPi2 k c p0 τ - c / k| ≤ |p0 - c / k| := by
  rw [modelPi2_homog_form]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-k * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [abs_nonneg (p0 - c / k)]
theorem modelPi2_tendsto (k c p0 : ℝ) (hk : 0 < k) :
    Tendsto (modelPi2 k c p0) atTop (𝓝 (c / k)) := by
  have hk' : Tendsto (fun τ : ℝ => k * τ) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id
  have hexp : Tendsto (fun τ : ℝ => Real.exp (-k * τ)) atTop (𝓝 0) := by
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hk'
    simpa [Function.comp_def, neg_mul, mul_comm] using hcomp
  have h2 : Tendsto (fun τ : ℝ => (p0 - c / k) * Real.exp (-k * τ)) atTop
      (𝓝 ((p0 - c / k) * 0)) := hexp.const_mul (p0 - c / k)
  have h3 : Tendsto (fun τ : ℝ => c / k + (p0 - c / k) * Real.exp (-k * τ)) atTop
      (𝓝 (c / k + (p0 - c / k) * 0)) := tendsto_const_nhds.add h2
  have hfun : modelPi2 k c p0 = fun τ : ℝ => c / k + (p0 - c / k) * Real.exp (-k * τ) := rfl
  rw [hfun]
  simpa using h3
theorem layer_difference (a g₁ g₂ P₁ P₂ : ℝ → ℝ)
    (hP₁ : Differentiable ℝ P₁) (hP₂ : Differentiable ℝ P₂)
    (h₁ : ∀ τ, deriv P₁ τ = a τ * P₁ τ + g₁ τ)
    (h₂ : ∀ τ, deriv P₂ τ = a τ * P₂ τ + g₂ τ) :
    ∀ τ, deriv (fun s => P₁ s - P₂ s) τ = a τ * (P₁ τ - P₂ τ) + (g₁ τ - g₂ τ) := by
  intro τ
  rw [show (fun s : ℝ => P₁ s - P₂ s) = P₁ - P₂ from rfl]
  rw [deriv_sub hP₁.differentiableAt hP₂.differentiableAt]
  rw [h₁ τ, h₂ τ]
  ring
theorem layer_difference_homog (a g P₁ P₂ : ℝ → ℝ)
    (hP₁ : Differentiable ℝ P₁) (hP₂ : Differentiable ℝ P₂)
    (h₁ : ∀ τ, deriv P₁ τ = a τ * P₁ τ + g τ)
    (h₂ : ∀ τ, deriv P₂ τ = a τ * P₂ τ + g τ) :
    ∀ τ, deriv (fun s => P₁ s - P₂ s) τ = a τ * (P₁ τ - P₂ τ) := by
  intro τ
  have h := layer_difference a g g P₁ P₂ hP₁ hP₂ h₁ h₂ τ
  simpa using h
end DiplomP2f
namespace DiplomP2g
open Filter Set
open scoped Topology
def contactDomain (ε : ℝ) : Set ℝ := Icc (-ε) ε
noncomputable def interfaceCoupling (ε α : ℝ) : ℝ := ε ^ α
theorem coupling_tendsto_zero (α : ℝ) (hα : 0 < α) :
    Tendsto (fun ε : ℝ => interfaceCoupling ε α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h_inv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have h_pos : Tendsto (fun u : ℝ => u ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hcomp := h_pos.comp h_inv
  have hinv : Tendsto (fun ε : ℝ => ((ε⁻¹) ^ α)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hcomp.inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold interfaceCoupling
  rw [Real.inv_rpow (le_of_lt hε)]
  simp
theorem coupling_ratio (ε α : ℝ) (hε : 0 < ε) :
    interfaceCoupling ε α / ε = interfaceCoupling ε (α - 1) := by
  unfold interfaceCoupling
  rw [Real.rpow_sub hε α 1, Real.rpow_one]
theorem regime_weak (α : ℝ) (hα : 1 < α) :
    Tendsto (fun ε : ℝ => interfaceCoupling ε α / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : 0 < α - 1 := by linarith
  have hlim : Tendsto (fun ε : ℝ => interfaceCoupling ε (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    coupling_tendsto_zero (α - 1) hpos
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (coupling_ratio ε α hε).symm
theorem regime_critical (ε : ℝ) (hε : ε ≠ 0) :
    interfaceCoupling ε 1 / ε = 1 := by
  unfold interfaceCoupling
  rw [Real.rpow_one]
  exact div_self hε
theorem regime_strong (α : ℝ) (hα : α < 1) :
    Tendsto (fun ε : ℝ => interfaceCoupling ε α / ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hpos : 0 < 1 - α := by linarith
  have h_inv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have h_pos : Tendsto (fun u : ℝ => u ^ (1 - α)) atTop atTop := tendsto_rpow_atTop hpos
  have hcomp := h_pos.comp h_inv
  have hre : ∀ ε : ℝ, 0 < ε → (ε⁻¹) ^ (1 - α) = interfaceCoupling ε α / ε := by
    intro ε hε
    rw [Real.inv_rpow (le_of_lt hε)]
    rw [← Real.rpow_neg (le_of_lt hε) (1 - α)]
    rw [show -(1 - α) = α - 1 by ring]
    exact (coupling_ratio ε α hε).symm
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply]
  exact hre ε hε
structure ContactModel where

  ε : ℝ

  α : ℝ

  g : ℝ → ℝ

  u : ℝ → ℝ → ℝ

  fluxJump : ∀ t, 0 < t →
    derivWithin (fun x => u t x) (Iio 0) 0 - derivWithin (fun x => u t x) (Ioi 0) 0
      = interfaceCoupling ε α * g (u t 0)
noncomputable def ContactModel.leftFlux (M : ContactModel) (t : ℝ) : ℝ :=
  derivWithin (fun x => M.u t x) (Iio 0) 0
noncomputable def ContactModel.rightFlux (M : ContactModel) (t : ℝ) : ℝ :=
  derivWithin (fun x => M.u t x) (Ioi 0) 0
theorem ContactModel.flux_jump (M : ContactModel) (t : ℝ) (ht : 0 < t) :
    M.leftFlux t - M.rightFlux t = interfaceCoupling M.ε M.α * M.g (M.u t 0) :=
  M.fluxJump t ht
theorem regime_classification :
    (∀ α : ℝ, 1 < α →
        Tendsto (fun ε : ℝ => interfaceCoupling ε α / ε) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ ε : ℝ, ε ≠ 0 → interfaceCoupling ε 1 / ε = 1) ∧
    (∀ α : ℝ, α < 1 →
        Tendsto (fun ε : ℝ => interfaceCoupling ε α / ε) (𝓝[>] (0 : ℝ)) atTop) :=
  ⟨regime_weak, regime_critical, regime_strong⟩
end DiplomP2g
namespace DiplomP2h
open Set
structure StepStructure where

  phi1 : ℝ

  phi2 : ℝ

  phi3 : ℝ

  h12 : phi1 < phi2

  h23 : phi2 < phi3

  Fy : ℝ → ℝ

  Fy1_pos : 0 < Fy phi1

  Fy2_neg : Fy phi2 < 0

  Fy3_pos : 0 < Fy phi3
theorem StepStructure.phi_distinct (S : StepStructure) :
    S.phi1 ≠ S.phi2 ∧ S.phi2 ≠ S.phi3 ∧ S.phi1 ≠ S.phi3 :=
  ⟨ne_of_lt S.h12, ne_of_lt S.h23, ne_of_lt (lt_trans S.h12 S.h23)⟩
theorem StepStructure.saddle_center_signs (S : StepStructure) :
    0 < S.Fy S.phi1 ∧ S.Fy S.phi2 < 0 ∧ 0 < S.Fy S.phi3 :=
  ⟨S.Fy1_pos, S.Fy2_neg, S.Fy3_pos⟩
def transitionEquation (zminus zplus : ℝ → ℝ) (t : ℝ) : Prop :=
  zminus t = zplus t
theorem transition_exists (zminus zplus : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn (fun t => zminus t - zplus t) (Icc a b))
    (ha : zminus a - zplus a ≤ 0) (hb : 0 ≤ zminus b - zplus b) :
    ∃ t ∈ Icc a b, transitionEquation zminus zplus t := by
  have hmem : (0 : ℝ) ∈ Icc (zminus a - zplus a) (zminus b - zplus b) := ⟨ha, hb⟩
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc hab hcont hmem
  exact ⟨t, ht, sub_eq_zero.mp hval⟩
theorem transition_unique_of_injective (zminus zplus : ℝ → ℝ)
    (hinj : Function.Injective (fun t => zminus t - zplus t)) {t₁ t₂ : ℝ}
    (h₁ : transitionEquation zminus zplus t₁) (h₂ : transitionEquation zminus zplus t₂) :
    t₁ = t₂ := by
  apply hinj
  unfold transitionEquation at h₁ h₂
  show zminus t₁ - zplus t₁ = zminus t₂ - zplus t₂
  rw [h₁, h₂]
  simp
theorem transition_shift_first_order (Gt Gmu : ℝ) (hGt : Gt ≠ 0) :
    Gt * (-(Gmu / Gt)) + Gmu = 0 := by
  field_simp [hGt]
  ring
theorem cell_condition_equiv (zminus zplus : ℝ → ℝ) (t : ℝ) :
    transitionEquation zminus zplus t
      ↔ (fun s => zminus s - zplus s) t = 0 := by
  unfold transitionEquation
  constructor
  · intro h
    show zminus t - zplus t = 0
    rw [h]
    ring
  · intro h
    show zminus t = zplus t
    exact sub_eq_zero.mp h
theorem example_transition :
    transitionEquation (fun t => t) (fun t => 1 - t) (1 / 2) := by
  unfold transitionEquation
  norm_num
theorem example_transition_unique (t : ℝ)
    (h : transitionEquation (fun t => t) (fun t => 1 - t) t) : t = 1 / 2 := by
  unfold transitionEquation at h
  simp only at h
  linarith
end DiplomP2h
namespace DiplomP2i
open Filter
open scoped Topology
theorem pdSolution_zero (ε lam f0 y0 : ℝ) : pdSolution ε lam f0 y0 0 = y0 := by
  unfold pdSolution
  simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring
theorem pdSolution_ode (ε lam f0 y0 : ℝ) (hε : ε ≠ 0) (hlam : lam ≠ 0) (t : ℝ) :
    ε * deriv (pdSolution ε lam f0 y0) t = -lam * pdSolution ε lam f0 y0 t + f0 := by
  have hlin : HasDerivAt (fun s : ℝ => -(lam * s) / ε) (-(lam) / ε) t := by
    have h1 : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 : HasDerivAt (fun s : ℝ => -(lam * s)) (-lam) t := h1.neg
    exact h2.div_const ε
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s) / ε))
      (Real.exp (-(lam * t) / ε) * (-(lam) / ε)) t := hlin.exp
  unfold pdSolution
  have hfun : (fun t : ℝ => f0 / lam + (y0 - f0 / lam) * Real.exp (-(lam * t) / ε))
      = (fun _ => f0 / lam) + fun s : ℝ => (y0 - f0 / lam) * Real.exp (-(lam * s) / ε) := rfl
  rw [hfun, deriv_add (by fun_prop) (by fun_prop), deriv_const]
  rw [deriv_const_mul (c := y0 - f0 / lam) (d := fun s : ℝ => Real.exp (-(lam * s) / ε))
    (x := t) (by fun_prop)]
  rw [hexp.deriv]
  field_simp [hε, hlam]
  ring
theorem pdSolution_homog (ε lam y0 t : ℝ) :
    pdSolution ε lam 0 y0 t = y0 * Real.exp (-(lam * t) / ε) := by
  unfold pdSolution
  ring
theorem pdSolution_bound (ε lam f0 y0 : ℝ) (hlam : 0 < lam) (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) :
    |pdSolution ε lam f0 y0 t - f0 / lam| ≤ |y0 - f0 / lam| := by
  have hform : pdSolution ε lam f0 y0 t - f0 / lam
      = (y0 - f0 / lam) * Real.exp (-(lam * t) / ε) := by
    unfold pdSolution
    ring
  rw [hform, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(lam * t) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h2 : 0 ≤ lam * t / ε := by positivity
    have h3 : -(lam * t) / ε = -(lam * t / ε) := by ring
    rw [h3]
    linarith
  nlinarith [abs_nonneg (y0 - f0 / lam)]
theorem pdSolution_tendsto (ε lam f0 y0 : ℝ) (hlam : 0 < lam) (hε : 0 < ε) :
    Tendsto (fun t => pdSolution ε lam f0 y0 t) atTop (𝓝 (f0 / lam)) := by
  have hc : 0 < lam / ε := by positivity
  have hlin : Tendsto (fun t : ℝ => lam * t / ε) atTop atTop := by
    have := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t) / ε)) atTop (𝓝 0) := by
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa [Function.comp_def, neg_div] using hcomp
  have h2 : Tendsto (fun t : ℝ => (y0 - f0 / lam) * Real.exp (-(lam * t) / ε)) atTop
      (𝓝 ((y0 - f0 / lam) * 0)) := hexp.const_mul (y0 - f0 / lam)
  have h3 : Tendsto (fun t : ℝ => f0 / lam + (y0 - f0 / lam) * Real.exp (-(lam * t) / ε))
      atTop (𝓝 (f0 / lam + (y0 - f0 / lam) * 0)) := tendsto_const_nhds.add h2
  have hfun : pdSolution ε lam f0 y0
      = fun t : ℝ => f0 / lam + (y0 - f0 / lam) * Real.exp (-(lam * t) / ε) := rfl
  rw [hfun]
  simpa using h3
theorem pdSolution_layer_exit (lam f0 y0 δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |pdSolution ε lam f0 y0 δ - f0 / lam| ≤ |y0 - f0 / lam| * ε ^ N := by
  have hc : 0 < lam * δ := mul_pos hlam hδ
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-(lam * δ / ε)) ≤ ε ^ N := SingPertToolbox.exp_neg_div_le_pow (lam * δ) hc N
  filter_upwards [hev] with ε hε
  have hform : pdSolution ε lam f0 y0 δ - f0 / lam
      = (y0 - f0 / lam) * Real.exp (-(lam * δ) / ε) := by
    unfold pdSolution
    ring
  rw [hform, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(lam * δ) / ε) ≤ ε ^ N := by
    simpa [neg_div] using hε
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
end DiplomP2i
namespace DiplomP2j
open Filter
open scoped Topology
noncomputable def fshift (h F1 mu : ℝ) : ℝ := Real.sqrt (mu * F1 / h)
theorem fshift_sq (h F1 mu : ℝ) (hh : 0 < h) (hmu : 0 ≤ mu) (hF : 0 ≤ F1) :
    (fshift h F1 mu) ^ 2 = mu * F1 / h := by
  unfold fshift
  exact Real.sq_sqrt (div_nonneg (mul_nonneg hmu hF) (le_of_lt hh))
theorem fshift_factor (h F1 mu : ℝ) (hmu : 0 ≤ mu) :
    fshift h F1 mu = Real.sqrt mu * Real.sqrt (F1 / h) := by
  unfold fshift
  rw [show mu * F1 / h = mu * (F1 / h) by ring]
  rw [Real.sqrt_mul hmu]
theorem doubleRoot_solves (h F1 mu : ℝ) (hh : 0 < h) (hmu : 0 ≤ mu) (hF : 0 ≤ F1) :
    -h * (fshift h F1 mu) ^ 2 + mu * F1 = 0 := by
  rw [fshift_sq h F1 mu hh hmu hF]
  field_simp [hh.ne']
  ring
theorem fshift_tendsto_zero (h F1 : ℝ) :
    Tendsto (fun mu : ℝ => fshift h F1 mu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun mu : ℝ => mu) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlin : Tendsto (fun mu : ℝ => mu * (F1 / h)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * (F1 / h))) :=
    hid.mul tendsto_const_nhds
  have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hlin
  have hfun : (fun mu : ℝ => fshift h F1 mu) = fun mu : ℝ => Real.sqrt (mu * (F1 / h)) := by
    funext mu
    unfold fshift
    rw [show mu * F1 / h = mu * (F1 / h) by ring]
  rw [hfun]
  simpa [Function.comp_def] using hcomp
theorem fshift_rate (h F1 mu : ℝ) (hmu : 0 ≤ mu) :
    |fshift h F1 mu| = Real.sqrt mu * Real.sqrt (F1 / h) := by
  rw [fshift_factor h F1 mu hmu]
  exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
theorem fshift_fractional_order (h F1 : ℝ) (hh : 0 < h) (hF : 0 < F1) :
    Tendsto (fun mu : ℝ => fshift h F1 mu / mu) (𝓝[>] (0 : ℝ)) atTop := by
  have hsqrt_cont : Tendsto (fun mu : ℝ => Real.sqrt mu) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun mu : ℝ => mu) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hid)
  have hsqrtGT : Tendsto (fun mu : ℝ => Real.sqrt mu) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsqrt_cont, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with mu hmu
    exact Real.sqrt_pos.mpr hmu
  have hinv : Tendsto (fun mu : ℝ => (Real.sqrt mu)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrtGT
  have hc : 0 < Real.sqrt (F1 / h) := Real.sqrt_pos.mpr (by positivity)
  have hmain : Tendsto (fun mu : ℝ => Real.sqrt (F1 / h) * (Real.sqrt mu)⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := Tendsto.const_mul_atTop hc hinv
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with mu hmu
  unfold fshift
  rw [show mu * F1 / h = mu * (F1 / h) by ring, Real.sqrt_mul (le_of_lt hmu)]
  have hsq : Real.sqrt mu * Real.sqrt mu = mu := Real.mul_self_sqrt (le_of_lt hmu)
  rw [show Real.sqrt mu * Real.sqrt (F1 / h) / mu
      = Real.sqrt (F1 / h) * (Real.sqrt mu)⁻¹ from by
    have hne : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
    rw [← hsq]
    field_simp
    rw [Real.sqrt_sq (Real.sqrt_nonneg mu)]]
theorem no_quadratic_bound (h F1 : ℝ) (hh : 0 < h) (hF : 0 < F1) :
    ¬ ∃ C : ℝ, ∀ᶠ mu in 𝓝[>] (0 : ℝ), |fshift h F1 mu| ≤ C * mu := by
  rintro ⟨C, hC⟩
  have hlim := fshift_fractional_order h F1 hh hF
  have hev : ∀ᶠ mu in 𝓝[>] (0 : ℝ), C < fshift h F1 mu / mu :=
    hlim.eventually (eventually_gt_atTop C)
  have hall : ∀ᶠ mu in 𝓝[>] (0 : ℝ),
      C < fshift h F1 mu / mu ∧ |fshift h F1 mu| ≤ C * mu ∧ (0 : ℝ) < mu :=
    hev.and (hC.and self_mem_nhdsWithin)
  obtain ⟨mu, hgt, hle, hmu'⟩ := hall.exists
  have hpos : 0 < fshift h F1 mu := by
    unfold fshift
    exact Real.sqrt_pos.mpr (by positivity)
  rw [lt_div_iff₀ hmu'] at hgt
  rw [abs_of_pos hpos] at hle
  linarith
noncomputable def posRoot (h F1 phi mu : ℝ) : ℝ := phi + fshift h F1 mu
theorem posRoot_gt (h F1 phi mu : ℝ) (hh : 0 < h) (hF : 0 < F1) (hmu : 0 < mu) :
    phi < posRoot h F1 phi mu := by
  unfold posRoot
  have : 0 < fshift h F1 mu := by
    unfold fshift
    exact Real.sqrt_pos.mpr (by positivity)
  linarith
theorem posRoot_tendsto (h F1 phi : ℝ) :
    Tendsto (fun mu : ℝ => posRoot h F1 phi mu) (𝓝[>] (0 : ℝ)) (𝓝 phi) := by
  have hlim := fshift_tendsto_zero h F1
  have hfun : (fun mu : ℝ => posRoot h F1 phi mu) = fun mu : ℝ => phi + fshift h F1 mu := rfl
  rw [hfun]
  simpa using (tendsto_const_nhds.add hlim)
end DiplomP2j
namespace DiplomP2k
open Filter
open scoped Topology
noncomputable def multiRootShift (h F1 α ε : ℝ) : ℝ := Real.sqrt (ε ^ α * F1 / h)
theorem multiRootShift_eq_fshift (h F1 α ε : ℝ) :
    multiRootShift h F1 α ε = DiplomP2j.fshift h F1 (ε ^ α) :=
  rfl
theorem multiRootShift_solves (h F1 α ε : ℝ) (hh : 0 < h) (hF : 0 ≤ F1) (hε : 0 ≤ ε) :
    -h * (multiRootShift h F1 α ε) ^ 2 + ε ^ α * F1 = 0 := by
  have hshift : (multiRootShift h F1 α ε) ^ 2 = ε ^ α * F1 / h := by
    unfold multiRootShift
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (Real.rpow_nonneg hε _) hF) (le_of_lt hh))
  rw [hshift]
  field_simp [hh.ne']
  ring
theorem multiRootShift_rpow (h F1 α ε : ℝ) (hε : 0 < ε) :
    multiRootShift h F1 α ε = ε ^ (α / 2) * Real.sqrt (F1 / h) := by
  unfold multiRootShift
  have hεα : 0 ≤ ε ^ α := Real.rpow_nonneg (le_of_lt hε) α
  rw [show ε ^ α * F1 / h = ε ^ α * (F1 / h) by ring]
  rw [Real.sqrt_mul hεα]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (le_of_lt hε) α (1 / 2)]
  rw [show α * (1 / 2) = α / 2 by ring]
theorem multiRootShift_inner (h F1 α ε : ℝ) (hh : 0 < h) (hF : 0 ≤ F1) (hε : 0 < ε) :
    (multiRootShift h F1 α ε / ε ^ (α / 2)) ^ 2 = F1 / h := by
  have hεα : 0 < ε ^ (α / 2) := Real.rpow_pos_of_pos hε _
  rw [multiRootShift_rpow h F1 α ε hε]
  field_simp [hεα.ne']
  rw [Real.sq_sqrt (div_nonneg hF (le_of_lt hh))]
  field_simp [hh.ne']
theorem multiRootShift_tendsto (h F1 α : ℝ) (hα : 0 < α) :
    Tendsto (fun ε : ℝ => multiRootShift h F1 α ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : 0 < α / 2 := by linarith
  have heps : Tendsto (fun ε : ℝ => ε ^ (α / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    DiplomP2g.coupling_tendsto_zero (α / 2) hc
  have hprod : Tendsto (fun ε : ℝ => ε ^ (α / 2) * Real.sqrt (F1 / h)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using heps.mul tendsto_const_nhds
  have hfun : (fun ε : ℝ => multiRootShift h F1 α ε)
      =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ => ε ^ (α / 2) * Real.sqrt (F1 / h) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact multiRootShift_rpow h F1 α ε hε
  exact hprod.congr' hfun.symm
theorem multiRootShift_order_one (h F1 ε : ℝ) (hε : 0 < ε) :
    multiRootShift h F1 1 ε / Real.sqrt ε = Real.sqrt (F1 / h) := by
  rw [multiRootShift_rpow h F1 1 ε hε]
  have hεr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpow : (ε : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt ε := (Real.sqrt_eq_rpow ε).symm
  rw [show (1 : ℝ) / 2 = (1 : ℝ) / 2 from rfl, hpow]
  field_simp [hεr.ne']
end DiplomP2k
namespace DiplomP2l
open Filter Topology
open scoped Topology
variable {n : ℕ}
end DiplomP2l
namespace DiplomP2m
open Filter Topology
open scoped Topology
def IsPeriodic (T : ℝ) (u : ℝ → ℝ) : Prop := ∀ t, u (t + T) = u t
theorem isPeriodic_zero (u : ℝ → ℝ) : IsPeriodic 0 u := by
  intro t
  simp
theorem IsPeriodic.mono {T : ℝ} {u : ℝ → ℝ} (h : IsPeriodic T u) :
    ∀ n : ℕ, IsPeriodic ((n : ℝ) * T) u := by
  intro n
  induction n with
  | zero =>
      intro t
      simp
  | succ k ih =>
      intro t
      have hcast : (((k + 1 : ℕ)) : ℝ) * T = (k : ℝ) * T + T := by
        rw [Nat.cast_succ]
        ring
      rw [hcast, ← add_assoc]
      rw [h (t + (k : ℝ) * T)]
      exact ih t
def IsPeriodicVec {n : ℕ} (T : ℝ) (u : ℝ → DiplomP2l.Vec n) : Prop := ∀ t, u (t + T) = u t
noncomputable def layerMixture {n : ℕ} (D : DiplomP2l.VecTikhonovData n)
    (phi : ℝ → DiplomP2l.Vec n) (z0 : DiplomP2l.Vec n) (ε : ℝ) (t : ℝ) : DiplomP2l.Vec n :=
  phi t + D.layer z0 (t / ε)
theorem periodic_compat {n : ℕ} (D : DiplomP2l.VecTikhonovData n)
    (phi : ℝ → DiplomP2l.Vec n) (z0 : DiplomP2l.Vec n) (T ε : ℝ)
    (hphi : IsPeriodicVec T phi)
    (hu : IsPeriodicVec T (layerMixture D phi z0 ε)) :
    D.layer z0 (T / ε) = D.layer z0 0 := by
  have h0 := hu 0
  have hp := hphi 0
  unfold layerMixture at h0
  simp only [zero_add, zero_div] at h0 hp
  rw [hp] at h0
  exact add_left_cancel h0
theorem periodic_initial_layer_small {n : ℕ} (D : DiplomP2l.VecTikhonovData n)
    (phi : ℝ → DiplomP2l.Vec n) (z0 : DiplomP2l.Vec n) (T : ℝ) (hT : 0 < T) (N : ℕ)
    (hphi : IsPeriodicVec T phi)
    (hu : ∀ ε : ℝ, IsPeriodicVec T (layerMixture D phi z0 ε)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖D.layer z0 0‖ ≤ D.C * ‖z0‖ * ε ^ N := by
  have hpow := DiplomP2l.layer_rescaled_pow D z0 T hT N
  filter_upwards [hpow, self_mem_nhdsWithin] with ε hε hmem
  have hεpos : 0 < ε := hmem
  have hcompat := periodic_compat D phi z0 T ε hphi (hu ε)
  rw [← hcompat]
  exact hε
structure AttractionRegion (phi alpha beta : ℝ) where
  lt_left : alpha < phi
  lt_right : phi < beta
  attracts : ∀ u₀ ∈ Set.Ioo alpha beta, ∃ U : ℝ → ℝ, U 0 = u₀ ∧ Tendsto U atTop (𝓝 phi)
theorem AttractionRegion.root_mem {phi alpha beta : ℝ} (R : AttractionRegion phi alpha beta) :
    phi ∈ Set.Ioo alpha beta :=
  ⟨R.lt_left, R.lt_right⟩
theorem AttractionRegion.mono {phi alpha beta alpha' beta' : ℝ}
    (R : AttractionRegion phi alpha beta) (hα : alpha ≤ alpha') (hβ : beta' ≤ beta)
    (hαφ : alpha' < phi) (hφβ : phi < beta') :
    AttractionRegion phi alpha' beta' := by
  refine ⟨hαφ, hφβ, ?_⟩
  intro u₀ hu
  exact R.attracts u₀ ⟨lt_of_le_of_lt hα hu.1, lt_of_lt_of_le hu.2 hβ⟩
structure FlowData (phi : ℝ) where

  flow : ℝ → ℝ → ℝ

  init : ∀ u₀, flow u₀ 0 = u₀

  attracts : ∀ u₀, Tendsto (fun t => flow u₀ t) atTop (𝓝 phi)
theorem AttractionRegion.of_flow {phi alpha beta : ℝ} (F : FlowData phi)
    (hα : alpha < phi) (hβ : phi < beta) : AttractionRegion phi alpha beta where
  lt_left := hα
  lt_right := hβ
  attracts := fun u₀ _ => ⟨fun t => F.flow u₀ t, F.init u₀, F.attracts u₀⟩
theorem FlowData.eventually_close (F : FlowData phi) (u₀ : ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in atTop, |F.flow u₀ t - phi| < η := by
  have hmem : Metric.ball phi η ∈ 𝓝 phi := Metric.ball_mem_nhds phi hη
  have h := (F.attracts u₀).eventually hmem
  filter_upwards [h] with t ht
  rwa [Real.dist_eq] at ht
theorem AttractionRegion.exists_mem {phi alpha beta : ℝ} (R : AttractionRegion phi alpha beta) :
    ∃ u₀, u₀ ∈ Set.Ioo alpha beta :=
  ⟨phi, R.root_mem⟩
end DiplomP2m
namespace DiplomP2n
open Filter Topology MeasureTheory
open scoped Topology Interval
noncomputable def energyFun (V : ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (deriv y x) ^ 2 + V (y x)
theorem energy_deriv_zero (A V y : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (-(A z)) z)
    (hy : ∀ x, HasDerivAt (fun x => deriv y x) (A (y x)) x)
    (hyd : Differentiable ℝ y) (x : ℝ) :
    deriv (energyFun V y) x = 0 := by

  have hA : HasDerivAt (fun x : ℝ => (1 / 2) * (deriv y x) ^ 2)
      (deriv y x * A (y x)) x := by
    have h := ((hy x).pow 2).const_mul (1 / 2)
    convert h using 1
    ring

  have hB : HasDerivAt (fun x : ℝ => V (y x)) (-(A (y x)) * deriv y x) x := by
    have h := (hV (y x)).comp x (hyd.differentiableAt.hasDerivAt)
    convert h using 1
    rfl
  have hsum := hA.add hB
  have hfun : energyFun V y
      = (fun x : ℝ => (1 / 2) * (deriv y x) ^ 2) + fun x => V (y x) := rfl
  rw [hfun, hsum.deriv]
  ring
theorem energy_conserved (A V y : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (-(A z)) z)
    (hy : ∀ x, HasDerivAt (fun x => deriv y x) (A (y x)) x)
    (hyd : Differentiable ℝ y) (hdE : Differentiable ℝ (energyFun V y))
    (x₁ x₂ : ℝ) : energyFun V y x₁ = energyFun V y x₂ :=
  is_const_of_deriv_eq_zero hdE (fun x => energy_deriv_zero A V y hV hy hyd x) x₁ x₂
noncomputable def phaseIntegral (A : ℝ → ℝ) (y0 y : ℝ) : ℝ := ∫ s in y0..y, A s
theorem phaseIntegral_eq (A V : ℝ → ℝ) (hV : ∀ z, HasDerivAt V (-(A z)) z)
    (y0 y : ℝ) (hInt : IntervalIntegrable A volume y0 y) :
    phaseIntegral A y0 y = V y0 - V y := by
  have hderiv : ∀ z ∈ Set.uIcc y0 y, HasDerivAt V (-(A z)) z := fun z _ => hV z
  have hcomp : IntervalIntegrable (fun z => -(A z)) volume y0 y := hInt.neg
  have h1 : ∫ s in y0..y, (fun z => -(A z)) s = V y - V y0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcomp
  have h2 : ∫ s in y0..y, (fun z => -(A z)) s = -∫ s in y0..y, A s := by
    rw [intervalIntegral.integral_neg]
  unfold phaseIntegral
  linarith
theorem infinite_solution_formula (A V y : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (-(A z)) z)
    (hy : ∀ x, HasDerivAt (fun x => deriv y x) (A (y x)) x)
    (hyd : Differentiable ℝ y) (hdE : Differentiable ℝ (energyFun V y))
    (hInt : ∀ a b, IntervalIntegrable A volume a b) (x x0 : ℝ) :
    (1 / 2) * (deriv y x) ^ 2 = phaseIntegral A (y x0) (y x) + (1 / 2) * (deriv y x0) ^ 2 := by
  have hcon := energy_conserved A V y hV hy hyd hdE x x0
  unfold energyFun at hcon
  have hpt := phaseIntegral_eq A V hV (y x0) (y x) (hInt (y x0) (y x))
  linarith
theorem layers_product_small (κ C : ℝ) (hκ : 0 < κ) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      C * Real.exp (-κ * (t / ε)) * (C * Real.exp (-κ * ((1 - t) / ε))) ≤ C ^ 2 * ε ^ N := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(κ / ε)) ≤ ε ^ N :=
    SingPertToolbox.exp_neg_div_le_pow κ hκ N
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hmem
  intro t ht
  have hεpos : 0 < ε := hmem
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hprod : Real.exp (-κ * (t / ε)) * Real.exp (-κ * ((1 - t) / ε))
      = Real.exp (-(κ / ε)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc C * Real.exp (-κ * (t / ε)) * (C * Real.exp (-κ * ((1 - t) / ε)))
      = C ^ 2 * (Real.exp (-κ * (t / ε)) * Real.exp (-κ * ((1 - t) / ε))) := by ring
    _ = C ^ 2 * Real.exp (-(κ / ε)) := by rw [hprod]
    _ ≤ C ^ 2 * ε ^ N := by
        apply mul_le_mul_of_nonneg_left hε (by positivity)
end DiplomP2n
namespace DiplomP2o
open Filter Topology
open scoped Topology
theorem critical_eigenvalue_tendsto (lam1 : ℝ → ℝ) (C : ℝ)
    (h : ∀ ε, 0 < ε → |lam1 ε| ≤ C * Real.sqrt ε) :
    Tendsto lam1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsqrt : Tendsto (fun ε : ℝ => C * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hcont := Real.continuous_sqrt.continuousAt.tendsto.comp hid
    have := hcont.const_mul C
    simpa [Function.comp_def] using this
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < η :=
    hsqrt.eventually (eventually_lt_nhds hη)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hsmall hmem
  have hε : 0 < ε := hmem
  have hb := h ε hε
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hb hsmall
theorem critical_lambda_sq_bound (lam1 : ℝ) (C ε : ℝ) (hε : 0 ≤ ε)
    (h : |lam1| ≤ C * Real.sqrt ε) : |lam1| ^ 2 ≤ C ^ 2 * ε := by
  have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε
  have h1 : |lam1| ^ 2 ≤ (C * Real.sqrt ε) ^ 2 := by
    apply pow_le_pow_left₀ (abs_nonneg _) h
  calc |lam1| ^ 2 ≤ (C * Real.sqrt ε) ^ 2 := h1
    _ = C ^ 2 * ε := by rw [mul_pow, hsq]
theorem critical_det_bound (lam1 lam2 C ε : ℝ) (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h : |lam1| ≤ C * Real.sqrt ε) :
    |lam1 * lam2| ≤ C * (|lam1 + lam2| + C) * Real.sqrt ε := by
  have hsqrt1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hsqrt0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε

  have htr : |lam2| ≤ |lam1 + lam2| + |lam1| := by
    calc |lam2| = |(lam1 + lam2) - lam1| := by ring_nf
      _ ≤ |lam1 + lam2| + |lam1| := abs_sub _ _
  have hlam2 : |lam2| ≤ |lam1 + lam2| + C := by
    nlinarith [htr, h, hsqrt1, hC]
  have hprod : |lam1 * lam2| ≤ (C * Real.sqrt ε) * (|lam1 + lam2| + C) := by
    rw [abs_mul]
    exact mul_le_mul h hlam2 (abs_nonneg _) (by positivity)
  have hfin : (C * Real.sqrt ε) * (|lam1 + lam2| + C)
      ≤ C * (|lam1 + lam2| + C) * Real.sqrt ε := by
    have hnon : 0 ≤ |lam1 + lam2| + C := by positivity
    nlinarith [hnon, hC, hsqrt0]
  linarith [hprod, hfin]
noncomputable def disc (a b c d : ℝ) : ℝ := (a - d) ^ 2 + 4 * b * c
noncomputable def eig1 (a b c d : ℝ) : ℝ := ((a + d) + Real.sqrt (disc a b c d)) / 2
noncomputable def eig2 (a b c d : ℝ) : ℝ := ((a + d) - Real.sqrt (disc a b c d)) / 2
theorem eig_sum (a b c d : ℝ) : eig1 a b c d + eig2 a b c d = a + d := by
  unfold eig1 eig2
  ring
theorem eig_prod (a b c d : ℝ) (hD : 0 ≤ disc a b c d) :
    eig1 a b c d * eig2 a b c d = a * d - b * c := by
  have hsq : (Real.sqrt (disc a b c d)) ^ 2 = disc a b c d := Real.sq_sqrt hD
  unfold eig1 eig2 disc at *
  nlinarith [hsq]
theorem charPoly_eig1_zero (a b c d : ℝ) (hD : 0 ≤ disc a b c d) :
    (eig1 a b c d) ^ 2 - (a + d) * eig1 a b c d + (a * d - b * c) = 0 := by
  have hsum := eig_sum a b c d
  have hprod := eig_prod a b c d hD
  rw [← hsum, ← hprod]
  ring
theorem charPoly_eig2_zero (a b c d : ℝ) (hD : 0 ≤ disc a b c d) :
    (eig2 a b c d) ^ 2 - (a + d) * eig2 a b c d + (a * d - b * c) = 0 := by
  have hsum := eig_sum a b c d
  have hprod := eig_prod a b c d hD
  rw [← hsum, ← hprod]
  ring
variable {R : Type*} [Ring R]
theorem proj_compl (P : R) (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
theorem proj_mul_compl (P : R) (hP : P * P = P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP, sub_self]
theorem proj_compl_mul (P : R) (hP : P * P = P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP, sub_self]
theorem proj_add_compl (P : R) : P + (1 - P) = 1 :=
  add_sub_cancel P 1
theorem proj_decomp (P x : R) : P * x + (1 - P) * x = x := by
  rw [← add_mul, proj_add_compl P, one_mul]
theorem proj_decomp_apply (P x : R) (hP : P * P = P) : P * (P * x) = P * x := by
  rw [← mul_assoc, hP]
theorem compl_apply_zero (P x : R) (hP : P * P = P) : P * ((1 - P) * x) = 0 := by
  rw [← mul_assoc, proj_mul_compl P hP, zero_mul]
end DiplomP2o
namespace DiplomP2p
open Filter Topology
open scoped Topology
noncomputable def pdLayerDev (ε lam f u t : ℝ) : ℝ :=
  (u - f / lam) * Real.exp (-(lam * t) / ε)
theorem pdSolution_sub_limit (ε lam f u t : ℝ) :
    DiplomP2i.pdSolution ε lam f u t - f / lam = pdLayerDev ε lam f u t := by
  unfold DiplomP2i.pdSolution pdLayerDev
  ring
theorem pdLayerDev_small (lam f u t : ℝ) (hlam : 0 < lam) (ht : 0 < t) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |pdLayerDev ε lam f u t| ≤ |u - f / lam| * ε ^ N := by
  have hc : 0 < lam * t := mul_pos hlam ht
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(lam * t / ε)) ≤ ε ^ N :=
    SingPertToolbox.exp_neg_div_le_pow (lam * t) hc N
  filter_upwards [hev] with ε hε
  unfold pdLayerDev
  have harg : -(lam * t) / ε = -(lam * t / ε) := by ring
  rw [harg, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hε (abs_nonneg _)
noncomputable def twoZoneComposite (ε lam1 f1 u1 lam2 f2 u2 t : ℝ) : ℝ :=
  DiplomP2i.pdSolution ε lam1 f1 u1 t + DiplomP2i.pdSolution ε lam2 f2 u2 t
theorem pdSolution_continuous (ε lam f u : ℝ) :
    Continuous (DiplomP2i.pdSolution ε lam f u) := by
  unfold DiplomP2i.pdSolution
  fun_prop
theorem twoZone_limit (lam1 f1 u1 lam2 f2 u2 t : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (ht : 0 < t) :
    Tendsto (fun ε => twoZoneComposite ε lam1 f1 u1 lam2 f2 u2 t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f1 / lam1 + f2 / lam2)) := by
  have h1 : Tendsto (fun ε : ℝ => Real.exp (-(lam1 * t) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := exp_neg_div_tendsto_zero (lam1 * t) (mul_pos hlam1 ht)
    simpa [neg_div] using this
  have h2 : Tendsto (fun ε : ℝ => Real.exp (-(lam2 * t) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := exp_neg_div_tendsto_zero (lam2 * t) (mul_pos hlam2 ht)
    simpa [neg_div] using this
  have hdev1 : Tendsto (fun ε : ℝ => (u1 - f1 / lam1) * Real.exp (-(lam1 * t) / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 ((u1 - f1 / lam1) * 0)) := h1.const_mul (u1 - f1 / lam1)
  have hdev2 : Tendsto (fun ε : ℝ => (u2 - f2 / lam2) * Real.exp (-(lam2 * t) / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 ((u2 - f2 / lam2) * 0)) := h2.const_mul (u2 - f2 / lam2)
  have hc1 : Tendsto (fun ε : ℝ => DiplomP2i.pdSolution ε lam1 f1 u1 t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f1 / lam1)) := by
    have hfun : (fun ε : ℝ => DiplomP2i.pdSolution ε lam1 f1 u1 t)
        = fun ε : ℝ => f1 / lam1 + (u1 - f1 / lam1) * Real.exp (-(lam1 * t) / ε) := by
      funext ε
      unfold DiplomP2i.pdSolution
      ring
    rw [hfun]
    simpa using (tendsto_const_nhds.add hdev1)
  have hc2 : Tendsto (fun ε : ℝ => DiplomP2i.pdSolution ε lam2 f2 u2 t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f2 / lam2)) := by
    have hfun : (fun ε : ℝ => DiplomP2i.pdSolution ε lam2 f2 u2 t)
        = fun ε : ℝ => f2 / lam2 + (u2 - f2 / lam2) * Real.exp (-(lam2 * t) / ε) := by
      funext ε
      unfold DiplomP2i.pdSolution
      ring
    rw [hfun]
    simpa using (tendsto_const_nhds.add hdev2)
  have hsum := hc1.add hc2
  have hfun : (fun ε => twoZoneComposite ε lam1 f1 u1 lam2 f2 u2 t)
      = fun ε => DiplomP2i.pdSolution ε lam1 f1 u1 t
          + DiplomP2i.pdSolution ε lam2 f2 u2 t := rfl
  rw [hfun]
  simpa using hsum
theorem twoZone_deviation_small (lam1 f1 u1 lam2 f2 u2 t : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (ht : 0 < t) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |twoZoneComposite ε lam1 f1 u1 lam2 f2 u2 t - (f1 / lam1 + f2 / lam2)|
        ≤ (|u1 - f1 / lam1| + |u2 - f2 / lam2|) * ε ^ N := by
  have h1 := pdLayerDev_small lam1 f1 u1 t hlam1 ht N
  have h2 := pdLayerDev_small lam2 f2 u2 t hlam2 ht N
  filter_upwards [h1, h2] with ε hε1 hε2
  have hsplit : twoZoneComposite ε lam1 f1 u1 lam2 f2 u2 t - (f1 / lam1 + f2 / lam2)
      = pdLayerDev ε lam1 f1 u1 t + pdLayerDev ε lam2 f2 u2 t := by
    unfold twoZoneComposite pdLayerDev DiplomP2i.pdSolution
    ring
  rw [hsplit]
  calc |pdLayerDev ε lam1 f1 u1 t + pdLayerDev ε lam2 f2 u2 t|
      ≤ |pdLayerDev ε lam1 f1 u1 t| + |pdLayerDev ε lam2 f2 u2 t| := abs_add_le _ _
    _ ≤ |u1 - f1 / lam1| * ε ^ N + |u2 - f2 / lam2| * ε ^ N := by linarith
    _ = (|u1 - f1 / lam1| + |u2 - f2 / lam2|) * ε ^ N := by ring
theorem twoZone_transition_exists (ε lam1 f1 u1 lam2 f2 u2 a b : ℝ) (hab : a ≤ b)
    (ha : DiplomP2i.pdSolution ε lam1 f1 u1 a - DiplomP2i.pdSolution ε lam2 f2 u2 a ≤ 0)
    (hb : 0 ≤ DiplomP2i.pdSolution ε lam1 f1 u1 b - DiplomP2i.pdSolution ε lam2 f2 u2 b) :
    ∃ t ∈ Set.Icc a b,
      DiplomP2i.pdSolution ε lam1 f1 u1 t = DiplomP2i.pdSolution ε lam2 f2 u2 t := by
  have hcont : ContinuousOn
      (fun t => DiplomP2i.pdSolution ε lam1 f1 u1 t - DiplomP2i.pdSolution ε lam2 f2 u2 t)
      (Set.Icc a b) :=
    ((pdSolution_continuous ε lam1 f1 u1).continuousOn).sub
      ((pdSolution_continuous ε lam2 f2 u2).continuousOn)
  exact DiplomP2h.transition_exists _ _ a b hab hcont ha hb
end DiplomP2p
namespace DiplomP2q
open Filter Topology
open scoped Topology
def IsPeriodicInT (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop := ∀ t x, u (t + T) x = u t x
theorem isPeriodicInT_const (T : ℝ) (g : ℝ → ℝ) :
    IsPeriodicInT T (fun _ x => g x) := by
  intro t x
  rfl
theorem IsPeriodicInT.add {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsPeriodicInT T u) (hv : IsPeriodicInT T v) :
    IsPeriodicInT T (fun t x => u t x + v t x) := by
  intro t x
  simp only [hu t x, hv t x]
noncomputable def multiZoneComposite (m : ℕ) (phi : ℝ → ℝ → ℝ) (Z : DiplomP2e.MultiZone m)
    (t x : ℝ) : ℝ :=
  phi t x + Z.eval x
theorem multiZoneComposite_periodic (m : ℕ) (phi : ℝ → ℝ → ℝ) (Z : DiplomP2e.MultiZone m)
    (T : ℝ) (hphi : IsPeriodicInT T phi) :
    IsPeriodicInT T (multiZoneComposite m phi Z) := by
  intro t x
  unfold multiZoneComposite
  rw [hphi t x]
structure PeriodicMultiZoneProblem (m : ℕ) where

  T : ℝ
  T_pos : 0 < T

  phi : ℝ → ℝ → ℝ

  phi_periodic : IsPeriodicInT T phi

  Z : DiplomP2e.MultiZone m

  u : ℝ → ℝ → ℝ → ℝ

  C : ℝ
  C_nonneg : 0 ≤ C

  converges : ∀ δ ∈ Set.Ioo (0 : ℝ) T, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ t ∈ Set.Icc δ T, ∀ x : ℝ,
      |u ε t x - multiZoneComposite m phi Z t x| ≤ C * ε
theorem PeriodicMultiZoneProblem.composite_periodic {m : ℕ} (P : PeriodicMultiZoneProblem m) :
    IsPeriodicInT P.T (multiZoneComposite m P.phi P.Z) :=
  multiZoneComposite_periodic m P.phi P.Z P.T P.phi_periodic
theorem PeriodicMultiZoneProblem.eq_sum {m : ℕ} (P : PeriodicMultiZoneProblem m)
    (t x : ℝ) :
    multiZoneComposite m P.phi P.Z t x
      = P.phi t x + ∑ i, ((P.Z.zone i).profile ((x - (P.Z.zone i).center)
          / (P.Z.zone i).scale)) := by
  unfold multiZoneComposite
  rw [DiplomP2e.MultiZone.eval_eq_sum]
theorem PeriodicMultiZoneProblem.eventually_approx {m : ℕ} (P : PeriodicMultiZoneProblem m)
    (t0 : ℝ) (ht0 : 0 < t0) (ht0T : t0 < P.T) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |P.u ε t0 x - multiZoneComposite m P.phi P.Z t0 x| ≤ P.C * ε := by
  have hδ : t0 / 2 ∈ Set.Ioo (0 : ℝ) P.T := by
    constructor
    · linarith
    · linarith
  have hev := P.converges (t0 / 2) hδ
  filter_upwards [hev] with ε hε
  exact hε t0 ⟨by linarith, le_of_lt ht0T⟩ x
theorem PeriodicMultiZoneProblem.approx_tendsto {m : ℕ} (P : PeriodicMultiZoneProblem m)
    (t0 : ℝ) (ht0 : 0 < t0) (ht0T : t0 < P.T) (x : ℝ) :
    Tendsto (fun ε => P.u ε t0 x) (𝓝[>] (0 : ℝ))
      (𝓝 (multiZoneComposite m P.phi P.Z t0 x)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.C * ε < η := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmul : Tendsto (fun ε : ℝ => P.C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := hid.const_mul P.C
      simpa using this
    exact hmul.eventually (eventually_lt_nhds hη)
  filter_upwards [P.eventually_approx t0 ht0 ht0T x, hbound] with ε happ hsmall
  rw [Real.dist_eq]
  exact lt_of_le_of_lt happ hsmall
end DiplomP2q
namespace DiplomP2r
open Filter Topology
open scoped Topology
noncomputable def discontinuousDiffusion (a1 a2 x0 : ℝ) (x : ℝ) : ℝ :=
  if x < x0 then a1 else a2
theorem discontinuousDiffusion_left (a1 a2 x0 x : ℝ) (h : x < x0) :
    discontinuousDiffusion a1 a2 x0 x = a1 := by
  unfold discontinuousDiffusion
  simp [h]
theorem discontinuousDiffusion_right (a1 a2 x0 x : ℝ) (h : ¬ x < x0) :
    discontinuousDiffusion a1 a2 x0 x = a2 := by
  unfold discontinuousDiffusion
  simp [h]
theorem discontinuousDiffusion_const_of_eq (a x0 : ℝ) :
    discontinuousDiffusion a a x0 = fun _ => a := by
  funext x
  unfold discontinuousDiffusion
  by_cases h : x < x0 <;> simp [h]
noncomputable def fluxJump (u : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  derivWithin u (Set.Iio x0) x0 - derivWithin u (Set.Ioi x0) x0
theorem fluxJump_zero_iff (u : ℝ → ℝ) (x0 : ℝ) :
    fluxJump u x0 = 0 ↔ derivWithin u (Set.Iio x0) x0 = derivWithin u (Set.Ioi x0) x0 := by
  unfold fluxJump
  rw [sub_eq_zero]
noncomputable def weightedFlux (a1 a2 : ℝ) (u : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  a1 * derivWithin u (Set.Iio x0) x0 - a2 * derivWithin u (Set.Ioi x0) x0
theorem weightedFlux_tendsto_zero (Phi : ℝ → ℝ) (g α : ℝ) (hα : 0 < α)
    (h : ∀ ε, Phi ε = DiplomP2g.interfaceCoupling ε α * g) :
    Tendsto Phi (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcouple : Tendsto (fun ε : ℝ => DiplomP2g.interfaceCoupling ε α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    DiplomP2g.coupling_tendsto_zero α hα
  have hprod : Tendsto (fun ε : ℝ => DiplomP2g.interfaceCoupling ε α * g)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 * g)) := hcouple.mul tendsto_const_nhds
  have hfun : Phi = fun ε : ℝ => DiplomP2g.interfaceCoupling ε α * g := funext h
  rw [hfun]
  simpa using hprod
structure DiscontinuousMedium where

  x0 : ℝ

  aL : ℝ

  aR : ℝ

  cL : ℝ

  cR : ℝ

  f : ℝ → ℝ → ℝ
def DiscontinuousMedium.IsContinuous (M : DiscontinuousMedium) : Prop :=
  M.aL = M.aR ∧ M.cL = M.cR
theorem DiscontinuousMedium.diffusion_const (M : DiscontinuousMedium)
    (h : M.IsContinuous) :
    discontinuousDiffusion M.aL M.aR M.x0 = fun _ => M.aL := by
  obtain ⟨ha, _⟩ := h
  rw [ha]
  exact discontinuousDiffusion_const_of_eq M.aR M.x0
end DiplomP2r
namespace DiplomP2s
open Filter Topology
open scoped Topology
theorem pdComposite_deviation_small (m : ℕ) (lam f u : Fin m → ℝ) (t : ℝ)
    (hlam : ∀ i, 0 < lam i) (ht : 0 < t) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |pdComposite m ε lam f u t - ∑ i : Fin m, f i / lam i|
        ≤ (∑ i : Fin m, |u i - f i / lam i|) * ε ^ N := by
  have hzones : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin m,
      |DiplomP2p.pdLayerDev ε (lam i) (f i) (u i) t| ≤ |u i - f i / lam i| * ε ^ N := by
    rw [Filter.eventually_all]
    intro i
    exact DiplomP2p.pdLayerDev_small (lam i) (f i) (u i) t (hlam i) ht N
  filter_upwards [hzones] with ε hε
  have hsplit : pdComposite m ε lam f u t - ∑ i : Fin m, f i / lam i
      = ∑ i : Fin m, DiplomP2p.pdLayerDev ε (lam i) (f i) (u i) t := by
    unfold pdComposite DiplomP2p.pdLayerDev DiplomP2i.pdSolution
    rw [← Finset.sum_sub_distrib]
    congr 1
    funext i
    ring
  rw [hsplit]
  calc |∑ i : Fin m, DiplomP2p.pdLayerDev ε (lam i) (f i) (u i) t|
      ≤ ∑ i : Fin m, |DiplomP2p.pdLayerDev ε (lam i) (f i) (u i) t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, |u i - f i / lam i| * ε ^ N := Finset.sum_le_sum (fun i _ => hε i)
    _ = (∑ i : Fin m, |u i - f i / lam i|) * ε ^ N := by rw [Finset.sum_mul]
structure PdStepMultiZone (m : ℕ) where

  step : DiplomP2h.StepStructure

  lam : Fin m → ℝ
  lam_pos : ∀ i, 0 < lam i

  f : Fin m → ℝ

  u : Fin m → ℝ

  t : ℝ
  t_pos : 0 < t
theorem PdStepMultiZone.limit {m : ℕ} (P : PdStepMultiZone m) :
    Tendsto (fun ε => pdComposite m ε P.lam P.f P.u P.t) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Fin m, P.f i / P.lam i)) :=
  pdComposite_limit m P.lam P.f P.u P.t P.lam_pos P.t_pos
theorem PdStepMultiZone.deviation_small {m : ℕ} (P : PdStepMultiZone m) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |pdComposite m ε P.lam P.f P.u P.t - ∑ i : Fin m, P.f i / P.lam i|
        ≤ (∑ i : Fin m, |P.u i - P.f i / P.lam i|) * ε ^ N :=
  pdComposite_deviation_small m P.lam P.f P.u P.t P.lam_pos P.t_pos N
theorem pdTransition_between (ε lam1 f1 u1 lam2 f2 u2 a b : ℝ) (hab : a ≤ b)
    (ha : DiplomP2i.pdSolution ε lam1 f1 u1 a - DiplomP2i.pdSolution ε lam2 f2 u2 a ≤ 0)
    (hb : 0 ≤ DiplomP2i.pdSolution ε lam1 f1 u1 b - DiplomP2i.pdSolution ε lam2 f2 u2 b) :
    ∃ t ∈ Set.Icc a b,
      DiplomP2i.pdSolution ε lam1 f1 u1 t = DiplomP2i.pdSolution ε lam2 f2 u2 t :=
  DiplomP2p.twoZone_transition_exists ε lam1 f1 u1 lam2 f2 u2 a b hab ha hb
end DiplomP2s
namespace DiplomP2t
open Filter Topology
open scoped Topology
noncomputable def spikeProfile (A x0 ε x : ℝ) : ℝ :=
  A * Real.exp (-((x - x0) ^ 2) / ε)
theorem spikeProfile_center (A x0 ε : ℝ) : spikeProfile A x0 ε x0 = A := by
  unfold spikeProfile
  rw [sub_self, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
theorem spikeProfile_nonneg (A x0 ε x : ℝ) (hA : 0 ≤ A) : 0 ≤ spikeProfile A x0 ε x := by
  unfold spikeProfile
  exact mul_nonneg hA (Real.exp_pos _).le
theorem spikeProfile_le_amp (A x0 ε x : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    spikeProfile A x0 ε x ≤ A := by
  unfold spikeProfile
  have hsq : 0 ≤ (x - x0) ^ 2 := sq_nonneg _
  have hnon : 0 ≤ (x - x0) ^ 2 / ε := div_nonneg hsq hε.le
  have hexp : Real.exp (-((x - x0) ^ 2) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    linarith
  calc A * Real.exp (-((x - x0) ^ 2) / ε) ≤ A * 1 := mul_le_mul_of_nonneg_left hexp hA
    _ = A := mul_one A
theorem spikeProfile_symm (A x0 ε z : ℝ) :
    spikeProfile A x0 ε (x0 + z) = spikeProfile A x0 ε (x0 - z) := by
  unfold spikeProfile
  ring_nf
theorem spikeProfile_halfwidth (A x0 ε : ℝ) (hε : 0 < ε) :
    spikeProfile A x0 ε (x0 + Real.sqrt ε) = A * Real.exp (-1) := by
  unfold spikeProfile
  have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
  have harg : -((x0 + Real.sqrt ε - x0) ^ 2) / ε = -1 := by
    rw [show x0 + Real.sqrt ε - x0 = Real.sqrt ε by ring, hsq]
    field_simp [hε.ne']
  rw [harg]
theorem spikeProfile_outside_small (A x0 δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, δ ≤ |x - x0| →
      |spikeProfile A x0 ε x| ≤ A * ε ^ N := by
  have hc : 0 < δ ^ 2 := pow_pos hδ 2
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(δ ^ 2 / ε)) ≤ ε ^ N :=
    SingPertToolbox.exp_neg_div_le_pow (δ ^ 2) hc N
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hmem
  intro x hx
  have hεpos : 0 < ε := hmem
  have hsq : δ ^ 2 ≤ (x - x0) ^ 2 := by
    have h1 : δ ^ 2 ≤ |x - x0| ^ 2 := pow_le_pow_left₀ hδ.le hx 2
    rwa [sq_abs] at h1
  have hmono : Real.exp (-((x - x0) ^ 2) / ε) ≤ Real.exp (-(δ ^ 2 / ε)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : δ ^ 2 / ε ≤ (x - x0) ^ 2 / ε := div_le_div_of_nonneg_right hsq hεpos.le
    rw [neg_div]
    exact neg_le_neg hdiv
  unfold spikeProfile
  rw [abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
  calc A * Real.exp (-((x - x0) ^ 2) / ε)
      ≤ A * Real.exp (-(δ ^ 2 / ε)) := by
        exact mul_le_mul_of_nonneg_left hmono hA
    _ ≤ A * ε ^ N := by
        exact mul_le_mul_of_nonneg_left hε hA
theorem spikeProfile_collapse (A x0 x : ℝ) (hx : x ≠ x0) :
    Tendsto (fun ε => spikeProfile A x0 ε x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hne : x - x0 ≠ 0 := sub_ne_zero.mpr hx
  have hsq : 0 < (x - x0) ^ 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  have hlim := DiplomP2p.exp_neg_div_tendsto_zero ((x - x0) ^ 2) hsq
  have hprod := hlim.const_mul A
  have hfun : (fun ε : ℝ => spikeProfile A x0 ε x)
      = fun ε : ℝ => A * Real.exp (-((x - x0) ^ 2 / ε)) := by
    funext ε
    unfold spikeProfile
    rw [neg_div]
  rw [hfun]
  simpa [neg_div] using hprod
structure SpikeLayer where

  A : ℝ
  A_nonneg : 0 ≤ A

  x0 : ℝ
theorem SpikeLayer.peak (L : SpikeLayer) (ε : ℝ) : spikeProfile L.A L.x0 ε L.x0 = L.A :=
  spikeProfile_center L.A L.x0 ε
theorem SpikeLayer.bounded (L : SpikeLayer) (ε x : ℝ) (hε : 0 < ε) :
    spikeProfile L.A L.x0 ε x ≤ L.A :=
  spikeProfile_le_amp L.A L.x0 ε x L.A_nonneg hε
theorem SpikeLayer.halfwidth (L : SpikeLayer) (ε : ℝ) (hε : 0 < ε) :
    spikeProfile L.A L.x0 ε (L.x0 + Real.sqrt ε) = L.A * Real.exp (-1) :=
  spikeProfile_halfwidth L.A L.x0 ε hε
end DiplomP2t
namespace DiplomP2u
open Filter Topology
open scoped Topology
structure AtmosphericDiffusion where

  L : ℝ
  L_pos : 0 < L

  a : ℝ → ℝ

  f : ℝ → ℝ
def IsPeriodicWeakSolution (P : AtmosphericDiffusion) (u : ℝ → ℝ) : Prop :=
  (∀ x, u (x + P.L) = u x) ∧ (∀ x, deriv (fun y => P.a y * deriv u y) x = P.f x)
theorem atmospheric_constant_solution (P : AtmosphericDiffusion) (c : ℝ)
    (hf : ∀ x, P.f x = 0) :
    IsPeriodicWeakSolution P (fun _ => c) := by
  refine ⟨fun x => rfl, fun x => ?_⟩
  simp [hf x]
noncomputable def frontProfile (u1 ξ : ℝ) : ℝ := u1 / (1 + Real.exp ξ)
theorem frontProfile_atBot (u1 : ℝ) :
    Tendsto (fun ξ => frontProfile u1 ξ) atBot (𝓝 u1) := by
  have hexp : Tendsto (fun ξ : ℝ => Real.exp ξ) atBot (𝓝 0) := Real.tendsto_exp_atBot
  have hden : Tendsto (fun ξ : ℝ => 1 + Real.exp ξ) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hdiv : Tendsto (fun ξ : ℝ => u1 / (1 + Real.exp ξ)) atBot (𝓝 (u1 / (1 + 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa [frontProfile] using hdiv
theorem frontProfile_atTop (u1 : ℝ) :
    Tendsto (fun ξ => frontProfile u1 ξ) atTop (𝓝 0) := by
  have hexp : Tendsto (fun ξ : ℝ => Real.exp ξ) atTop atTop := Real.tendsto_exp_atTop
  have hden : Tendsto (fun ξ : ℝ => 1 + Real.exp ξ) atTop atTop :=
    tendsto_const_nhds.add_atTop hexp
  have hdiv : Tendsto (fun ξ : ℝ => u1 / (1 + Real.exp ξ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa [frontProfile] using hdiv
noncomputable def travelingWave (c : ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ := U (x - c * t)
theorem travelingWave_shift (c : ℝ) (U : ℝ → ℝ) (t x h : ℝ) :
    travelingWave c U (t + h) (x + c * h) = travelingWave c U t x := by
  unfold travelingWave
  rw [show x + c * h - c * (t + h) = x - c * t by ring]
noncomputable def heatDecay (k y0 t : ℝ) : ℝ := y0 * Real.exp (-k * t)
theorem heatDecay_initial (k y0 : ℝ) : heatDecay k y0 0 = y0 := by
  unfold heatDecay
  simp
theorem heatDecay_inverse (k y01 y02 T : ℝ)
    (h : heatDecay k y01 T = heatDecay k y02 T) : y01 = y02 := by
  unfold heatDecay at h
  have hexp : Real.exp (-k * T) ≠ 0 := (Real.exp_pos _).ne'
  exact mul_right_cancel₀ hexp h
theorem twoPhase_flux_conserved (a dm dp : ℝ) (ha : a ≠ 0)
    (h : a * dm - a * dp = 0) : dm = dp :=
  (DiplomP2r.weightedFlux_zero_iff a dm dp ha).mp h
noncomputable def activator (ε κ a t : ℝ) : ℝ := a * Real.exp (-(κ * t) / ε)
noncomputable def inhibitor (_ε t : ℝ) : ℝ := t
theorem activator_decays (κ a t : ℝ) (hκ : 0 < κ) (ht : 0 < t) :
    Tendsto (fun ε => activator ε κ a t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => Real.exp (-(κ * t) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := DiplomP2p.exp_neg_div_tendsto_zero (κ * t) (mul_pos hκ ht)
    simpa [neg_div] using this
  have h2 := h1.const_mul a
  have hfun : (fun ε => activator ε κ a t)
      = fun ε : ℝ => a * Real.exp (-(κ * t) / ε) := rfl
  rw [hfun]
  simpa [mul_comm] using h2
theorem inhibitor_independent (t : ℝ) : ∀ ε, inhibitor ε t = t := fun _ => rfl
noncomputable def innerLayer (Q : ℝ → ℝ) (x0 ε x : ℝ) : ℝ := Q ((x - x0) / ε)
theorem innerLayer_gradient_amplified (Q : ℝ → ℝ) (x0 ε x : ℝ)
    (hQ : Differentiable ℝ Q) :
    deriv (fun x => innerLayer Q x0 ε x) x = deriv Q ((x - x0) / ε) / ε := by
  have hsub : deriv (fun x : ℝ => x - x0) x = 1 := by
    simp
  have hinner : deriv (fun x : ℝ => (x - x0) / ε) x = 1 / ε := by
    rw [deriv_div_const, hsub]
  have hd : DifferentiableAt ℝ (fun x : ℝ => (x - x0) / ε) x := by
    fun_prop
  rw [show (fun x : ℝ => innerLayer Q x0 ε x) = Q ∘ fun x => (x - x0) / ε from rfl]
  rw [deriv_comp x hQ.differentiableAt hd, hinner]
  ring
end DiplomP2u
