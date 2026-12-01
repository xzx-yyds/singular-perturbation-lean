import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomP2k
theorem gronwall_lower {w : ℝ → ℝ} {L : ℝ}
    (hw : Differentiable ℝ w)
    (hineq : ∀ t, 0 ≤ t → -L * w t ≤ deriv w t)
    (h0 : 0 ≤ w 0) :
    ∀ t, 0 ≤ t → 0 ≤ w t := by
  set z : ℝ → ℝ := fun t => Real.exp (L * t) * w t with hz
  have hzderiv : ∀ t, HasDerivAt z (Real.exp (L * t) * (L * w t + deriv w t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (L * s)) (Real.exp (L * t) * L) t := by
      have hlin : HasDerivAt (fun s : ℝ => L * s) L t := by
        convert (hasDerivAt_id t).const_mul L using 1 <;> simp
      convert hlin.exp using 1
    have hw' : HasDerivAt w (deriv w t) t := (hw t).hasDerivAt
    have h := hexp.mul hw'
    convert h using 1
    ring
  have hzdiff : Differentiable ℝ z := fun t => (hzderiv t).differentiableAt
  have hzmono : MonotoneOn z (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hzdiff.continuous.continuousOn
    · exact hzdiff.differentiableOn
    · intro t ht
      rw [(hzderiv t).deriv]
      have ht' : 0 < t := by simpa using ht
      have h1 := hineq t ht'.le
      have hexp : 0 < Real.exp (L * t) := Real.exp_pos _
      nlinarith [h1, hexp]
  intro t ht
  have hle := hzmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hz0 : z 0 = w 0 := by simp [hz]
  have hle' : w 0 ≤ Real.exp (L * t) * w t := by simpa [hz, hz0] using hle
  have hexp : 0 < Real.exp (L * t) := Real.exp_pos _
  have hdiv : w 0 / Real.exp (L * t) ≤ w t := by
    rw [div_le_iff₀ hexp]
    linarith [hle']
  have hnonneg : 0 ≤ w 0 / Real.exp (L * t) := div_nonneg h0 hexp.le
  linarith
theorem lower_upper_ordered
    (f : ℝ → ℝ → ℝ) (α β : ℝ → ℝ) (L : ℝ)
    (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β)
    (hαineq : ∀ t, 0 ≤ t → deriv α t ≤ f (α t) t)
    (hβineq : ∀ t, 0 ≤ t → f (β t) t ≤ deriv β t)
    (hone : ∀ t u1 u2, -L * (u1 - u2) ≤ f u1 t - f u2 t)
    (hinit : α 0 ≤ β 0) :
    ∀ t, 0 ≤ t → α t ≤ β t := by
  have hw : Differentiable ℝ (fun t => β t - α t) := hβ.sub hα
  have hineq : ∀ t, 0 ≤ t → -L * (β t - α t) ≤ deriv (fun t => β t - α t) t := by
    intro t ht
    have hd : deriv (fun s => β s - α s) t = deriv β t - deriv α t := by
      change deriv (β - α) t = deriv β t - deriv α t
      exact deriv_sub (hβ t) (hα t)
    rw [hd]
    have h1 : -L * (β t - α t) ≤ f (β t) t - f (α t) t := hone t (β t) (α t)
    linarith [hαineq t ht, hβineq t ht]
  have h0 : 0 ≤ β 0 - α 0 := by linarith
  have h := gronwall_lower hw hineq h0
  intro t ht
  have := h t ht
  linarith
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
theorem strict_maximum_principle {w w' w'' c : ℝ → ℝ} {a b c₀ : ℝ}
    (hab : a < b) (hc0 : 0 < c₀) (hc : ∀ x, c₀ ≤ c x)
    (hw : ∀ x, HasDerivAt w (w' x) x)
    (hw2 : ∀ x, HasDerivAt w' (w'' x) x)
    (hineq : ∀ x ∈ Set.Ioo a b, w'' x - c x * w x ≤ 0)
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
  have hcpos : 0 < c x₀ := lt_of_lt_of_le hc0 (hc x₀)
  have hprod : c x₀ * w x₀ < 0 := mul_neg_of_pos_of_neg hcpos hmin_neg
  have : w'' x₀ < 0 := by linarith
  linarith
theorem solution_between_lower_upper
    (f : ℝ → ℝ → ℝ) (u α β : ℝ → ℝ) (L a b : ℝ)
    (hab : a < b) (hL : 0 < L)
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (hu2 : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hα : ∀ x, HasDerivAt α (deriv α x) x)
    (hα2 : ∀ x, HasDerivAt (deriv α) (deriv (deriv α) x) x)
    (hβ : ∀ x, HasDerivAt β (deriv β x) x)
    (hβ2 : ∀ x, HasDerivAt (deriv β) (deriv (deriv β) x) x)
    (hu_eq : ∀ x ∈ Set.Ioo a b, deriv (deriv u) x = f (u x) x)
    (hα_eq : ∀ x ∈ Set.Ioo a b, f (α x) x ≤ deriv (deriv α) x)
    (hβ_eq : ∀ x ∈ Set.Ioo a b, deriv (deriv β) x ≤ f (β x) x)
    (hone : ∀ x u1 u2, f u1 x - f u2 x ≤ L * (u1 - u2))
    (hαa : α a ≤ u a) (hαb : α b ≤ u b)
    (hβa : u a ≤ β a) (hβb : u b ≤ β b) :
    ∀ x ∈ Set.Icc a b, α x ≤ u x ∧ u x ≤ β x := by

  let w1 : ℝ → ℝ := fun y => u y - α y
  let w1' : ℝ → ℝ := fun y => deriv u y - deriv α y
  let w1'' : ℝ → ℝ := fun y => deriv (deriv u) y - deriv (deriv α) y
  have hw1 : ∀ x, HasDerivAt w1 (w1' x) x := by
    intro x
    have h := (hu x).sub (hα x)
    convert h using 1
  have hw1' : ∀ x, HasDerivAt w1' (w1'' x) x := by
    intro x
    have h := (hu2 x).sub (hα2 x)
    convert h using 1
  have hleft : ∀ x ∈ Set.Icc a b, 0 ≤ w1 x := by
    apply strict_maximum_principle (c := fun _ => L) (c₀ := L) hab hL (fun x => le_rfl)
    · exact hw1
    · exact hw1'
    · intro x hx
      have h1 : w1'' x = deriv (deriv u) x - deriv (deriv α) x := rfl
      rw [h1, hu_eq x hx]
      have hineq2 := hone x (u x) (α x)
      linarith [hα_eq x hx, hineq2]
    · linarith [hαa]
    · linarith [hαb]

  let w2 : ℝ → ℝ := fun y => β y - u y
  let w2' : ℝ → ℝ := fun y => deriv β y - deriv u y
  let w2'' : ℝ → ℝ := fun y => deriv (deriv β) y - deriv (deriv u) y
  have hw2 : ∀ x, HasDerivAt w2 (w2' x) x := by
    intro x
    have h := (hβ x).sub (hu x)
    convert h using 1
  have hw2' : ∀ x, HasDerivAt w2' (w2'' x) x := by
    intro x
    have h := (hβ2 x).sub (hu2 x)
    convert h using 1
  have hright : ∀ x ∈ Set.Icc a b, 0 ≤ w2 x := by
    apply strict_maximum_principle (c := fun _ => L) (c₀ := L) hab hL (fun x => le_rfl)
    · exact hw2
    · exact hw2'
    · intro x hx
      have h1 : w2'' x = deriv (deriv β) x - deriv (deriv u) x := rfl
      rw [h1, hu_eq x hx]
      have hineq2 := hone x (β x) (u x)
      linarith [hβ_eq x hx, hineq2]
    · linarith [hβa]
    · linarith [hβb]
  intro x hx
  constructor
  · have := hleft x hx
    simpa [w1] using this
  · have := hright x hx
    simpa [w2] using this
end DiplomP2k
