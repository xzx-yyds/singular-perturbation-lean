import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomP2n
theorem deriv2_nonneg_of_isLocalMin {v g g' : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin v x₀)
    (hv : ∀ x, HasDerivAt v (g x) x)
    (hg : HasDerivAt g (g' x₀) x₀)
    (hneg : g' x₀ < 0) : False := by
  have hg0 : g x₀ = 0 := hmin.hasDerivAt_eq_zero (hv x₀)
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
  set d := min δ η / 2 with hd
  have hdpos : 0 < d := by
    have : 0 < min δ η := lt_min hδ hη
    positivity
  have hdδ : d < δ := by
    have : min δ η ≤ δ := min_le_left _ _
    simp [hd]
    linarith
  have hdη : d < η := by
    have : min δ η ≤ η := min_le_right _ _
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
    have hnum : g z < 0 := by
      by_contra h
      push Not at h
      have hquot : 0 ≤ g z / (z - x₀) := div_nonneg h hzpos.le
      linarith
    exact hnum
  have hvcont : Continuous v := by
    have : Differentiable ℝ v := fun x => (hv x).differentiableAt
    exact this.continuous
  have hanti : StrictAntiOn v (Set.Icc x₀ y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ y)
    · exact hvcont.continuousOn
    · intro z hz
      have hz' : x₀ < z ∧ z < y := by simpa using hz
      have hzd : deriv v z = g z := (hv z).deriv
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
theorem strict_maximum_principle_nonneg {w w' w'' c : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ∀ x, 0 ≤ c x)
    (hw : ∀ x, HasDerivAt w (w' x) x)
    (hw2 : ∀ x, HasDerivAt w' (w'' x) x)
    (hineq : ∀ x ∈ Set.Ioo a b, w'' x - c x * w x < 0)
    (ha : 0 ≤ w a) (hb : 0 ≤ w b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ w x := by
  by_contra h
  push Not at h
  obtain ⟨x1, hx1mem, hx1neg⟩ := h
  have hcont : ContinuousOn w (Set.Icc a b) := by
    have : Continuous w := by
      have : Differentiable ℝ w := fun x => (hw x).differentiableAt
      exact this.continuous
    exact this.continuousOn
  obtain ⟨x₀, hx₀mem, hx₀min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x1, hx1mem⟩ hcont
  have hmin_neg : w x₀ < 0 := lt_of_le_of_lt (hx₀min hx1mem) hx1neg
  have hx₀_int : x₀ ∈ Set.Ioo a b := by
    rcases hx₀mem with ⟨h1, h2⟩
    constructor
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · linarith [ha]
      · exact hlt
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · linarith [hb]
      · exact hlt
  have hloc : IsLocalMin w x₀ :=
    hx₀min.isLocalMin (Icc_mem_nhds_iff.mpr hx₀_int)
  have hnonneg : 0 ≤ w'' x₀ := by
    by_contra hnn
    push Not at hnn
    exact deriv2_nonneg_of_isLocalMin hloc hw (hw2 x₀) hnn
  have hineq₀ := hineq x₀ hx₀_int
  have hprod : c x₀ * w x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc x₀) hmin_neg.le
  linarith
theorem maximum_principle_nonneg {w w' w'' c : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ∀ x, 0 ≤ c x)
    (hw : ∀ x, HasDerivAt w (w' x) x)
    (hw2 : ∀ x, HasDerivAt w' (w'' x) x)
    (hineq : ∀ x ∈ Set.Ioo a b, w'' x - c x * w x ≤ 0)
    (ha : 0 ≤ w a) (hb : 0 ≤ w b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ w x := by
  let phi : ℝ → ℝ := fun x => (x - a) * (b - x)
  let phi' : ℝ → ℝ := fun x => a + b - 2 * x
  let phi'' : ℝ → ℝ := fun _ => -2
  have hphi : ∀ x, HasDerivAt phi (phi' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun y : ℝ => b - y) (-1) x := by
      have h0 := (hasDerivAt_const (x := x) (c := b)).sub (hasDerivAt_id x)
      convert h0 using 1
      · ext y
        rfl
      · ring
    have h := h1.mul h2
    convert h using 1
    simp [phi']
    ring
  have hphi' : ∀ x, HasDerivAt phi' (phi'' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h := (hasDerivAt_const (x := x) (c := a + b)).sub h1
    convert h using 1
    simp [phi'']
  have hphi_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ phi x := by
    intro x hx
    have h1 : 0 ≤ x - a := by linarith [hx.1]
    have h2 : 0 ≤ b - x := by linarith [hx.2]
    simpa [phi] using mul_nonneg h1 h2
  have hphi_le : ∀ x ∈ Set.Icc a b, phi x ≤ ((b - a) / 2) ^ 2 := by
    intro x hx
    have heq : phi x = ((b - a) / 2) ^ 2 - (x - (a + b) / 2) ^ 2 := by
      simp [phi]
      ring
    rw [heq]
    nlinarith [sq_nonneg (x - (a + b) / 2)]
  have hM : 0 < ((b - a) / 2) ^ 2 := by
    have : 0 < (b - a) / 2 := by linarith
    positivity
  have hveps : ∀ ε > 0, ∀ x ∈ Set.Icc a b, 0 ≤ w x + ε * phi x := by
    intro ε hε x hx
    apply strict_maximum_principle_nonneg (w := fun y => w y + ε * phi y)
      (w' := fun y => w' y + ε * phi' y) (w'' := fun y => w'' y + ε * phi'' y)
      (c := c) hab hc
    · intro y
      exact (hw y).add ((hphi y).const_mul ε)
    · intro y
      exact (hw2 y).add ((hphi' y).const_mul ε)
    · intro y hy
      have h1 := hineq y hy
      have h2 : phi'' y - c y * phi y ≤ -2 := by
        have h3 : 0 ≤ c y * phi y := mul_nonneg (hc y) (hphi_nonneg y hy)
        simp [phi'']
        linarith
      have hsplit : (w'' y + ε * phi'' y) - c y * (w y + ε * phi y)
          = (w'' y - c y * w y) + ε * (phi'' y - c y * phi y) := by ring
      rw [hsplit]
      nlinarith [h1, h2, hε]
    · have hza : phi a = 0 := by simp [phi]
      simp only [hza, mul_zero, add_zero]
      exact ha
    · have hzb : phi b = 0 := by simp [phi]
      simp only [hzb, mul_zero, add_zero]
      exact hb
    · exact hx
  intro x hx
  have hlim : ∀ δ > 0, 0 ≤ w x + δ := by
    intro δ hδ
    have hε : 0 < δ / ((b - a) / 2) ^ 2 := by positivity
    have h := hveps (δ / ((b - a) / 2) ^ 2) hε x hx
    have hle := hphi_le x hx
    have hmul : (δ / ((b - a) / 2) ^ 2) * phi x ≤ δ := by
      have h1 : (δ / ((b - a) / 2) ^ 2) * phi x
          ≤ (δ / ((b - a) / 2) ^ 2) * ((b - a) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : (δ / ((b - a) / 2) ^ 2) * ((b - a) / 2) ^ 2 = δ := by
        field_simp [hM.ne']
      linarith
    linarith
  exact le_of_forall_pos_le_add hlim
end DiplomP2n
