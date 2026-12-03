/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge

/-! 标量 Dirichlet 解算子及非负性比较。 -/

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral

namespace DiplomP2q

noncomputable def bvpSol (q : ℝ → ℝ) (u0 u1 : ℝ) (x : ℝ) : ℝ :=
  u0 + (u1 - u0) * x + x * (∫ s in 0..x, q s)
    - (∫ s in 0..x, s * q s)
    - x * (∫ s in 0..1, (1 - s) * q s)

theorem bvpSol_zero (q : ℝ → ℝ) (u0 u1 : ℝ) :
    bvpSol q u0 u1 0 = u0 := by
  unfold bvpSol
  simp

theorem bvpSol_one (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ) :
    bvpSol q u0 u1 1 = u1 := by
  have hint1 : IntervalIntegrable q volume 0 1 := hq.intervalIntegrable (μ := volume) 0 1
  have hint2 : IntervalIntegrable (fun s => s * q s) volume 0 1 :=
    (continuous_id.mul hq).intervalIntegrable (μ := volume) 0 1
  have hint3 : IntervalIntegrable (fun s => (1 - s) * q s) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hq).intervalIntegrable (μ := volume) 0 1
  have hzero : ∀ s : ℝ, q s - s * q s - (1 - s) * q s = 0 := by
    intro s
    ring
  have hsub : (∫ s in 0..1, q s) - (∫ s in 0..1, s * q s)
      - (∫ s in 0..1, (1 - s) * q s) = 0 := by
    rw [← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_sub (hint1.sub hint2) hint3]
    simp [hzero]
  unfold bvpSol
  simp only [one_mul, mul_one]
  linarith [hsub]

theorem bvpSol_deriv (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 x : ℝ) :
    HasDerivAt (bvpSol q u0 u1)
      ((u1 - u0) + (∫ s in 0..x, q s) - (∫ s in 0..1, (1 - s) * q s)) x := by
  have hA : HasDerivAt (fun y : ℝ => ∫ s in 0..y, q s) (q x) x := by
    have hint : IntervalIntegrable q volume 0 x := hq.intervalIntegrable (μ := volume) 0 x
    have hmeas : StronglyMeasurableAtFilter q (𝓝 x) volume :=
      hq.stronglyMeasurableAtFilter volume (𝓝 x)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hq.continuousAt
  have hB : HasDerivAt (fun y : ℝ => ∫ s in 0..y, s * q s) (x * q x) x := by
    have hcont : Continuous (fun s : ℝ => s * q s) := continuous_id.mul hq
    have hint : IntervalIntegrable (fun s : ℝ => s * q s) volume 0 x :=
      hcont.intervalIntegrable (μ := volume) 0 x
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => s * q s) (𝓝 x) volume :=
      hcont.stronglyMeasurableAtFilter volume (𝓝 x)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
  have hlin : HasDerivAt (fun y : ℝ => u0 + (u1 - u0) * y) (u1 - u0) x := by
    have h := (hasDerivAt_id x).const_mul (u1 - u0)
    have h' := h.const_add u0
    convert h' using 1
    · ext y
      simp
    · ring
  have hprod : HasDerivAt (fun y : ℝ => y * (∫ s in 0..y, q s))
      (1 * (∫ s in 0..x, q s) + x * q x) x :=
    (hasDerivAt_id x).mul hA
  have hconst : HasDerivAt (fun y : ℝ => y * (∫ s in 0..1, (1 - s) * q s))
      (∫ s in 0..1, (1 - s) * q s) x := by
    simpa using (hasDerivAt_id x).mul_const (∫ s in 0..1, (1 - s) * q s)
  have h := ((hlin.add hprod).sub hB).sub hconst
  have hfun : bvpSol q u0 u1
      = fun y => (u0 + (u1 - u0) * y + y * (∫ s in 0..y, q s))
          - (∫ s in 0..y, s * q s) - y * (∫ s in 0..1, (1 - s) * q s) := rfl
  rw [hfun]
  convert h using 1
  ring

theorem bvpSol_second (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 x : ℝ) :
    HasDerivAt (deriv (bvpSol q u0 u1)) (q x) x := by
  have hd : deriv (bvpSol q u0 u1)
      = fun y => (u1 - u0) + (∫ s in 0..y, q s)
          - (∫ s in 0..1, (1 - s) * q s) := by
    funext y
    exact (bvpSol_deriv q hq u0 u1 y).deriv
  rw [hd]
  have hA : HasDerivAt (fun y : ℝ => ∫ s in 0..y, q s) (q x) x := by
    have hint : IntervalIntegrable q volume 0 x := hq.intervalIntegrable (μ := volume) 0 x
    have hmeas : StronglyMeasurableAtFilter q (𝓝 x) volume :=
      hq.stronglyMeasurableAtFilter volume (𝓝 x)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hq.continuousAt
  have h := ((hasDerivAt_const (x := x) (c := u1 - u0)).add hA).sub_const
    (∫ s in 0..1, (1 - s) * q s)
  convert h using 1
  ring

theorem linear_bvp_exists (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      (∀ x, HasDerivAt u (deriv u x) x) ∧
      (∀ x, HasDerivAt (deriv u) (q x) x) := by
  refine ⟨bvpSol q u0 u1, bvpSol_zero q u0 u1, bvpSol_one q hq u0 u1, ?_, ?_⟩
  · intro x
    exact (bvpSol_deriv q hq u0 u1 x).differentiableAt.hasDerivAt
  · intro x
    exact bvpSol_second q hq u0 u1 x

end DiplomP2q

namespace DiplomP2t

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

theorem linear_bvp_antitone
    (c q1 q2 u1 u2 : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ∀ x, 0 ≤ c x)
    (hu1 : ∀ x, HasDerivAt u1 (deriv u1 x) x)
    (hu1' : ∀ x, HasDerivAt (deriv u1) (deriv (deriv u1) x) x)
    (hu2 : ∀ x, HasDerivAt u2 (deriv u2 x) x)
    (hu2' : ∀ x, HasDerivAt (deriv u2) (deriv (deriv u2) x) x)
    (heq1 : ∀ x ∈ Set.Ioo a b, deriv (deriv u1) x - c x * u1 x = q1 x)
    (heq2 : ∀ x ∈ Set.Ioo a b, deriv (deriv u2) x - c x * u2 x = q2 x)
    (hq : ∀ x, q1 x ≤ q2 x)
    (hbd : u1 a = u2 a ∧ u1 b = u2 b) :
    ∀ x ∈ Set.Icc a b, u2 x ≤ u1 x := by
  let v : ℝ → ℝ := fun x => u1 x - u2 x
  let v' : ℝ → ℝ := fun x => deriv u1 x - deriv u2 x
  let v'' : ℝ → ℝ := fun x => deriv (deriv u1) x - deriv (deriv u2) x
  have hv : ∀ x, HasDerivAt v (v' x) x := by
    intro x
    have h := (hu1 x).sub (hu2 x)
    convert h using 1
  have hv' : ∀ x, HasDerivAt v' (v'' x) x := by
    intro x
    have h := (hu1' x).sub (hu2' x)
    convert h using 1
  have hineq : ∀ x ∈ Set.Ioo a b, v'' x - c x * v x ≤ 0 := by
    intro x hx
    have h1 := heq1 x hx
    have h2 := heq2 x hx
    have hq' := hq x
    simp only [v, v'']
    linarith
  have hva : 0 ≤ v a := by
    simp only [v]
    linarith [hbd.1]
  have hvb : 0 ≤ v b := by
    simp only [v]
    linarith [hbd.2]
  have hvnonneg := maximum_principle_nonneg (w := v) (w' := v') (w'' := v'')
    (c := c) hab hc hv hv' hineq hva hvb
  intro x hx
  have h := hvnonneg x hx
  simp only [v] at h
  linarith

theorem linear_bvp_unique
    (c q u1 u2 : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ∀ x, 0 ≤ c x)
    (hu1 : ∀ x, HasDerivAt u1 (deriv u1 x) x)
    (hu1' : ∀ x, HasDerivAt (deriv u1) (deriv (deriv u1) x) x)
    (hu2 : ∀ x, HasDerivAt u2 (deriv u2 x) x)
    (hu2' : ∀ x, HasDerivAt (deriv u2) (deriv (deriv u2) x) x)
    (heq1 : ∀ x ∈ Set.Ioo a b, deriv (deriv u1) x - c x * u1 x = q x)
    (heq2 : ∀ x ∈ Set.Ioo a b, deriv (deriv u2) x - c x * u2 x = q x)
    (hbd : u1 a = u2 a ∧ u1 b = u2 b) :
    ∀ x ∈ Set.Icc a b, u1 x = u2 x := by
  have h1 := linear_bvp_antitone c q q u1 u2 hab hc hu1 hu1' hu2 hu2' heq1 heq2
    (fun x => le_rfl) hbd
  have h2 := linear_bvp_antitone c q q u2 u1 hab hc hu2 hu2' hu1 hu1' heq2 heq1
    (fun x => le_rfl) ⟨hbd.1.symm, hbd.2.symm⟩
  intro x hx
  have h12 := h1 x hx
  have h21 := h2 x hx
  linarith

end DiplomP2t

namespace DiplomP2iter

def src (q : ℝ → ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun x => q (u x)

noncomputable def Tbvp (q : ℝ → ℝ) (u0 u1 : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => DiplomP2q.bvpSol (src q u) u0 u1 x

theorem bvpSol_continuous (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ) :
    Continuous (DiplomP2q.bvpSol q u0 u1) :=
  continuous_iff_continuousAt.mpr fun x =>
    (DiplomP2q.bvpSol_deriv q hq u0 u1 x).continuousAt

theorem Tbvp_continuous (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ)
    (u : ℝ → ℝ) (hu : Continuous u) :
    Continuous (Tbvp q u0 u1 u) := by
  unfold Tbvp
  exact bvpSol_continuous (src q u) (hq.comp hu) u0 u1

end DiplomP2iter

namespace DiplomP2sec

theorem bvpSol_one_on (q : ℝ → ℝ) (hq : ContinuousOn q (Set.Icc (0:ℝ) 1))
    (u0 u1 : ℝ) :
    DiplomP2q.bvpSol q u0 u1 1 = u1 := by
  have hu : Set.uIcc (0:ℝ) 1 = Set.Icc (0:ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hqu : ContinuousOn q (Set.uIcc (0:ℝ) 1) := hu.symm ▸ hq
  have hint1 : IntervalIntegrable q volume 0 1 := hqu.intervalIntegrable (μ := volume)
  have hint2 : IntervalIntegrable (fun s => s * q s) volume 0 1 :=
    ((continuous_id.continuousOn (s := Set.uIcc (0:ℝ) 1)).mul hqu).intervalIntegrable (μ := volume)
  have hint3 : IntervalIntegrable (fun s => (1 - s) * q s) volume 0 1 :=
    (((continuous_const.sub continuous_id).continuousOn (s := Set.uIcc (0:ℝ) 1)).mul hqu).intervalIntegrable (μ := volume)
  have hzero : ∀ s : ℝ, q s - s * q s - (1 - s) * q s = 0 := fun s => by ring
  have hsub : (∫ s in 0..1, q s) - (∫ s in 0..1, s * q s)
      - (∫ s in 0..1, (1 - s) * q s) = 0 := by
    rw [← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_sub (hint1.sub hint2) hint3]
    simp [hzero]
  unfold DiplomP2q.bvpSol
  simp only [one_mul, mul_one]
  linarith [hsub]

theorem bvpSol_deriv_on (q : ℝ → ℝ) (hq : ContinuousOn q (Set.Icc (0:ℝ) 1))
    (u0 u1 : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (DiplomP2q.bvpSol q u0 u1)
      ((u1 - u0) + (∫ s in 0..x, q s) - (∫ s in 0..1, (1 - s) * q s)) x := by
  have hqIoo : ContinuousOn q (Set.Ioo (0:ℝ) 1) :=
    hq.mono (fun y hy => ⟨hy.1.le, hy.2.le⟩)
  have hqx : ContinuousAt q x := hq.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmeas : StronglyMeasurableAtFilter q (𝓝 x) volume :=
    hqIoo.stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hqx' : ContinuousOn q (Set.uIcc (0:ℝ) x) := by
    rw [Set.uIcc_of_le hx.1.le]
    exact hq.mono (fun y hy => ⟨hy.1, le_trans hy.2 hx.2.le⟩)
  have hintA : IntervalIntegrable q volume 0 x := hqx'.intervalIntegrable (μ := volume)
  have hA : HasDerivAt (fun y : ℝ => ∫ s in 0..y, q s) (q x) x :=
    intervalIntegral.integral_hasDerivAt_right hintA hmeas hqx
  have hsqIoo : ContinuousOn (fun s : ℝ => s * q s) (Set.Ioo (0:ℝ) 1) :=
    (continuous_id.continuousOn (s := Set.Ioo (0:ℝ) 1)).mul hqIoo
  have hsq : ContinuousOn (fun s : ℝ => s * q s) (Set.uIcc (0:ℝ) x) :=
    (continuous_id.continuousOn (s := Set.uIcc (0:ℝ) x)).mul hqx'
  have hintB : IntervalIntegrable (fun s : ℝ => s * q s) volume 0 x :=
    hsq.intervalIntegrable (μ := volume)
  have hmeasB : StronglyMeasurableAtFilter (fun s : ℝ => s * q s) (𝓝 x) volume :=
    hsqIoo.stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hsqx : ContinuousAt (fun s : ℝ => s * q s) x :=
    (continuous_id.continuousAt (x := x)).mul hqx
  have hB : HasDerivAt (fun y : ℝ => ∫ s in 0..y, s * q s) (x * q x) x :=
    intervalIntegral.integral_hasDerivAt_right hintB hmeasB hsqx
  have hlin : HasDerivAt (fun y : ℝ => u0 + (u1 - u0) * y) (u1 - u0) x := by
    have h := (hasDerivAt_id x).const_mul (u1 - u0)
    have h' := h.const_add u0
    convert h' using 1
    · ext y
      simp
    · ring
  have hprod : HasDerivAt (fun y : ℝ => y * (∫ s in 0..y, q s))
      (1 * (∫ s in 0..x, q s) + x * q x) x :=
    (hasDerivAt_id x).mul hA
  have hconst : HasDerivAt (fun y : ℝ => y * (∫ s in 0..1, (1 - s) * q s))
      (∫ s in 0..1, (1 - s) * q s) x := by
    simpa using (hasDerivAt_id x).mul_const (∫ s in 0..1, (1 - s) * q s)
  have h := ((hlin.add hprod).sub hB).sub hconst
  have hfun : DiplomP2q.bvpSol q u0 u1
      = fun y => (u0 + (u1 - u0) * y + y * (∫ s in 0..y, q s))
          - (∫ s in 0..y, s * q s) - y * (∫ s in 0..1, (1 - s) * q s) := rfl
  rw [hfun]
  convert h using 1
  ring

theorem bvpSol_second_on (q : ℝ → ℝ) (hq : ContinuousOn q (Set.Icc (0:ℝ) 1))
    (u0 u1 : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (DiplomP2q.bvpSol q u0 u1)) (q x) x := by
  have hqIoo : ContinuousOn q (Set.Ioo (0:ℝ) 1) :=
    hq.mono (fun y hy => ⟨hy.1.le, hy.2.le⟩)
  have hqx : ContinuousAt q x := hq.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmeas : StronglyMeasurableAtFilter q (𝓝 x) volume :=
    hqIoo.stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hqx' : ContinuousOn q (Set.uIcc (0:ℝ) x) := by
    rw [Set.uIcc_of_le hx.1.le]
    exact hq.mono (fun y hy => ⟨hy.1, le_trans hy.2 hx.2.le⟩)
  have hintA : IntervalIntegrable q volume 0 x := hqx'.intervalIntegrable (μ := volume)
  have hA : HasDerivAt (fun y : ℝ => ∫ s in 0..y, q s) (q x) x :=
    intervalIntegral.integral_hasDerivAt_right hintA hmeas hqx
  have hder : HasDerivAt (fun y : ℝ =>
      (u1 - u0) + (∫ s in 0..y, q s) - (∫ s in 0..1, (1 - s) * q s)) (q x) x := by
    have h := ((hasDerivAt_const (x := x) (c := u1 - u0)).add hA).sub_const
      (∫ s in 0..1, (1 - s) * q s)
    convert h using 1
    ring
  have hev : (fun y => deriv (DiplomP2q.bvpSol q u0 u1) y)
      =ᶠ[𝓝 x] (fun y => (u1 - u0) + (∫ s in 0..y, q s)
        - (∫ s in 0..1, (1 - s) * q s)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (bvpSol_deriv_on q hq u0 u1 y hy).deriv
  exact hder.congr_of_eventuallyEq hev

end DiplomP2sec
