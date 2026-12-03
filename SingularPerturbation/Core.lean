/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Physical
namespace SingPertCore
open Set Filter
open scoped Topology NNReal

theorem exp_neg_div_le_pow_main (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-(c / ε)) ≤ ε ^ N := by
  have hlim : Tendsto (fun x : ℝ => x ^ (N : ℝ) * Real.exp ((-c) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N c hc
  have hinv : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / ε) ^ (N : ℝ) * Real.exp ((-c) * (1 / ε)) ≤ 1 :=
    (hlim.comp hinv).eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hpos
  have hεpos : 0 < ε := hpos
  have hε' : (1 / ε) ^ N * Real.exp (-(c / ε)) ≤ 1 := by
    simpa [Real.rpow_natCast, neg_mul, one_div, mul_inv, div_eq_mul_inv] using hε
  calc Real.exp (-(c / ε))
      = ε ^ N * ((1 / ε) ^ N * Real.exp (-(c / ε))) := by
        rw [one_div, inv_pow]
        field_simp [pow_ne_zero N hεpos.ne']
    _ ≤ ε ^ N * 1 := mul_le_mul_of_nonneg_left hε' (pow_nonneg hεpos.le N)
    _ = ε ^ N := mul_one _

theorem inv_pow_exp_away_le_pow (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (k N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, d ≤ |x| →
      (1 / ε) ^ k * Real.exp (-(c * |x| / ε)) ≤ ε ^ N := by
  filter_upwards [exp_neg_div_le_pow_main (c * d) (mul_pos hc hd) (N + k),
    self_mem_nhdsWithin] with ε hsmall hpos
  intro x hx
  have hε : 0 < ε := hpos
  have hexp : Real.exp (-(c * |x| / ε)) ≤ Real.exp (-(c * d / ε)) :=
    Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) hε.le))
  have h1 : Real.exp (-(c * |x| / ε)) ≤ ε ^ (N + k) := hexp.trans hsmall
  calc (1 / ε) ^ k * Real.exp (-(c * |x| / ε))
      ≤ (1 / ε) ^ k * ε ^ (N + k) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε ^ N := by
        rw [pow_add, one_div, inv_pow]
        field_simp [pow_ne_zero k hε.ne']

theorem exp_envelope_away_uniform (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, d ≤ |x| →
      Real.exp (-(c * |x| / ε)) ≤ ε ^ N := by
  simpa using inv_pow_exp_away_le_pow c d hc hd 0 N

def BufferedStateRangeOn (P : DiplomPhysical.EquationData) (δ : ℝ)
    (U : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, U p.1 p.2 ∈ Icc (P.stateLo + δ) (P.stateHi - δ)

theorem stateRangeOn_of_buffered_perturbation {P : DiplomPhysical.EquationData} {δ : ℝ}
    {U u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hbuf : BufferedStateRangeOn P δ U S)
    (herr : ∀ p ∈ S, |u p.1 p.2 - U p.1 p.2| ≤ δ) :
    DiplomPhysical.StateRangeOn P u S := by
  intro p hp
  have hU := hbuf p hp
  have hd := abs_le.mp (herr p hp)
  exact ⟨by linarith [hU.1, hd.1], by linarith [hU.2, hd.2]⟩

theorem eventually_stateRangeOn_of_buffered_pow {P : DiplomPhysical.EquationData}
    {δ C : ℝ} {k : ℕ} {U u : ℝ → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hbuf : ∀ ε > 0, BufferedStateRangeOn P δ (U ε) S)
    (herr : ∀ ε > 0, ∀ p ∈ S, |u ε p.1 p.2 - U ε p.1 p.2| ≤ C * ε ^ k) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), DiplomPhysical.StateRangeOn P (u ε) S := by
  let η : ℝ := min 1 (δ / (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := lt_min zero_lt_one (div_pos hδ hC1)
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  apply stateRangeOn_of_buffered_perturbation (hbuf ε hε.1)
  intro p hp
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hεd : ε < δ / (C + 1) := hε.2.trans_le (min_le_right _ _)
  have hpow : ε ^ k ≤ ε := by
    simpa using pow_le_pow_of_le_one hε.1.le hε1 hk
  have hmul : ε * (C + 1) ≤ δ := (le_div_iff₀ hC1).mp hεd.le
  calc |u ε p.1 p.2 - U ε p.1 p.2|
      ≤ C * ε ^ k := herr ε hε.1 p hp
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ ε * (C + 1) := by nlinarith [hε.1]
    _ ≤ δ := hmul

noncomputable def jumpKillerProfile (γ ξ : ℝ) : ℝ :=
  ξ * Real.exp (-γ * ξ)

theorem jumpKillerProfile_zero (γ : ℝ) : jumpKillerProfile γ 0 = 0 := by
  simp [jumpKillerProfile]

theorem jumpKillerProfile_hasDerivAt (γ ξ : ℝ) :
    HasDerivAt (jumpKillerProfile γ) ((1 - γ * ξ) * Real.exp (-γ * ξ)) ξ := by
  change HasDerivAt (fun z => id z * Real.exp (-γ * id z)) _ ξ
  convert (hasDerivAt_id ξ).mul (((hasDerivAt_id ξ).const_mul (-γ)).exp) using 1
  simp only [id_eq]
  ring

theorem jumpKillerProfile_deriv_zero (γ : ℝ) :
    HasDerivAt (jumpKillerProfile γ) 1 0 := by
  simpa using jumpKillerProfile_hasDerivAt γ 0

theorem jumpKillerProfile_second_deriv (γ ξ : ℝ) :
    HasDerivAt (fun z => (1 - γ * z) * Real.exp (-γ * z))
      ((γ ^ 2 * ξ - 2 * γ) * Real.exp (-γ * ξ)) ξ := by
  have h1 := ((hasDerivAt_id ξ).const_mul γ).const_sub (1 : ℝ)
  have h2 := ((hasDerivAt_id ξ).const_mul (-γ)).exp
  change HasDerivAt (fun z => (1 - γ * id z) * Real.exp (-γ * id z)) _ ξ
  convert h1.mul h2 using 1
  simp only [id_eq]
  ring

theorem jumpKillerProfile_decay {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 ≤ ξ) :
    |jumpKillerProfile γ ξ| ≤ (2 / γ) * Real.exp (-(γ / 2) * ξ) := by
  unfold jumpKillerProfile
  rw [abs_of_nonneg (mul_nonneg hξ (Real.exp_pos _).le)]
  have hexp : (γ / 2) * ξ ≤ Real.exp ((γ / 2) * ξ) := by
    linarith [Real.add_one_le_exp ((γ / 2) * ξ)]
  have hlin : ξ ≤ (2 / γ) * Real.exp ((γ / 2) * ξ) := by
    calc ξ = (2 / γ) * ((γ / 2) * ξ) := by field_simp [hγ.ne']
      _ ≤ (2 / γ) * Real.exp ((γ / 2) * ξ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  calc ξ * Real.exp (-γ * ξ)
      ≤ ((2 / γ) * Real.exp ((γ / 2) * ξ)) * Real.exp (-γ * ξ) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = (2 / γ) * Real.exp (-(γ / 2) * ξ) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem nonlinear_advection_margin_dominates {M σ : ℕ} (hσ : σ < M)
    {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C * ε ^ (2 * M - σ) ≤ (c₀ / 2) * ε ^ M ∧
      (c₀ / 2) * ε ^ M ≤ c₀ * ε ^ M - C * ε ^ (2 * M - σ) := by
  let d : ℕ := M - σ
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hσ)
  have hexp : 2 * M - σ = M + d := by omega
  let η : ℝ := min 1 ((c₀ / 2) / (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := lt_min zero_lt_one (div_pos (half_pos hc₀) hC1)
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hεc : ε < (c₀ / 2) / (C + 1) := hε.2.trans_le (min_le_right _ _)
  have hpow : ε ^ d ≤ ε := by
    simpa using pow_le_pow_of_le_one hε.1.le hε1 hd
  have hmul : ε * (C + 1) ≤ c₀ / 2 := (le_div_iff₀ hC1).mp hεc.le
  have hquad : C * ε ^ (2 * M - σ) ≤ (c₀ / 2) * ε ^ M := by
    rw [hexp, pow_add]
    calc C * (ε ^ M * ε ^ d)
        = (C * ε ^ d) * ε ^ M := by ring
      _ ≤ (C * ε) * ε ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (pow_nonneg hε.1.le M)
      _ ≤ (ε * (C + 1)) * ε ^ M :=
          mul_le_mul_of_nonneg_right (by nlinarith [hε.1]) (pow_nonneg hε.1.le M)
      _ ≤ (c₀ / 2) * ε ^ M :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hε.1.le M)
  exact ⟨hquad, by linarith⟩

theorem periodMap_fixed_iff_periodic {X : Type*} (T : ℝ≥0) (U : ℝ≥0 → X → X)
    (h0 : ∀ x, U 0 x = x) (restart : ∀ t x, U (t + T) x = U t (U T x)) (x : X) :
    Function.IsFixedPt (U T) x ↔ Function.Periodic (fun t => U t x) T := by
  constructor
  · intro hx t
    exact (restart t x).trans (congrArg (U t) hx)
  · intro h
    change U T x = x
    simpa [h0] using h 0

theorem periodMap_existsUnique_of_contraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (T : ℝ≥0) (U : ℝ≥0 → X → X)
    (h0 : ∀ x, U 0 x = x) (restart : ∀ t x, U (t + T) x = U t (U T x))
    {K : ℝ≥0} (hc : ContractingWith K (U T)) :
    ∃! x, Function.Periodic (fun t => U t x) T := by
  refine ⟨hc.fixedPoint (U T),
    (periodMap_fixed_iff_periodic T U h0 restart _).mp hc.fixedPoint_isFixedPt, ?_⟩
  intro y hy
  exact hc.fixedPoint_unique ((periodMap_fixed_iff_periodic T U h0 restart y).mpr hy)

theorem periodMap_unique_in_set_of_exp_decay {X : Type*} [MetricSpace X] {S : Set X}
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (U : ℝ≥0 → X → X) {C lam : ℝ} (hlam : 0 < lam)
    (h0 : ∀ z ∈ S, U 0 z = z)
    (hdecay : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ,
      dist (U ((n : ℝ≥0) * T) x) (U ((n : ℝ≥0) * T) y) ≤
        C * Real.exp (-lam * (n : ℝ) * (T : ℝ)) * dist x y)
    {x y : X} (hxS : x ∈ S) (hyS : y ∈ S)
    (hxP : Function.Periodic (fun t => U t x) T)
    (hyP : Function.Periodic (fun t => U t y) T) :
    x = y := by
  have iter_eq : ∀ {z : X}, z ∈ S → Function.Periodic (fun t => U t z) T →
      ∀ n : ℕ, U ((n : ℝ≥0) * T) z = z := by
    intro z hzS hzP n
    induction n with
    | zero => simpa using h0 z hzS
    | succ n ih =>
        have hstep : ((n + 1 : ℕ) : ℝ≥0) * T = (n : ℝ≥0) * T + T := by
          push_cast
          ring
        have hper : U ((n : ℝ≥0) * T + T) z = U ((n : ℝ≥0) * T) z := hzP ((n : ℝ≥0) * T)
        rw [hstep, hper, ih]
  have hbound : ∀ n : ℕ,
      dist x y ≤ (C * dist x y) * Real.exp (-(lam * (T : ℝ)) * (n : ℝ)) := by
    intro n
    have h := hdecay x hxS y hyS n
    rw [iter_eq hxS hxP n, iter_eq hyS hyP n] at h
    calc dist x y
        ≤ C * Real.exp (-lam * (n : ℝ) * (T : ℝ)) * dist x y := h
      _ = (C * dist x y) * Real.exp (-(lam * (T : ℝ)) * (n : ℝ)) := by
          have hexp : -lam * (n : ℝ) * (T : ℝ) = -(lam * (T : ℝ)) * (n : ℝ) := by ring
          rw [hexp]
          ring
  have hrate : 0 < lam * (T : ℝ) := mul_pos hlam hT
  have htend : Tendsto (fun n : ℕ =>
      (C * dist x y) * Real.exp (-(lam * (T : ℝ)) * (n : ℝ))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(lam * (T : ℝ)) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hrate)).mpr tendsto_natCast_atTop_atTop)
    simpa using hexp0.const_mul (C * dist x y)
  exact dist_le_zero.mp (ge_of_tendsto' htend hbound)

noncomputable def dampedRDAMode (ε b μ L x t : ℝ) : ℝ :=
  Real.exp ((b / ε) * (x - L)) * Real.exp ((-μ) * t)

theorem dampedRDAMode_dx (ε b μ L x t : ℝ) :
    deriv (fun z => dampedRDAMode ε b μ L z t) x = (b / ε) * dampedRDAMode ε b μ L x t := by
  have h := ((((hasDerivAt_id x).sub_const L).const_mul (b / ε)).exp.mul_const
    (Real.exp ((-μ) * t))).deriv
  simpa [dampedRDAMode, mul_assoc, mul_comm, mul_left_comm] using h

theorem dampedRDAMode_dt (ε b μ L x t : ℝ) :
    deriv (fun s => dampedRDAMode ε b μ L x s) t = (-μ) * dampedRDAMode ε b μ L x t := by
  have h := ((((hasDerivAt_id t).const_mul (-μ)).exp).const_mul
    (Real.exp ((b / ε) * (x - L)))).deriv
  simpa [dampedRDAMode, mul_assoc, mul_comm, mul_left_comm] using h

theorem dampedRDAMode_pde (ε b μ L x t : ℝ) (he : 0 < ε) :
    deriv (fun s => dampedRDAMode ε b μ L x s) t =
      ε * deriv (fun y => deriv (fun z => dampedRDAMode ε b μ L z t) y) x -
      b * deriv (fun z => dampedRDAMode ε b μ L z t) x - μ * dampedRDAMode ε b μ L x t := by
  simp only [dampedRDAMode_dx, dampedRDAMode_dt]
  have hy : DifferentiableAt ℝ (fun y => dampedRDAMode ε b μ L y t) x := by
    unfold dampedRDAMode
    fun_prop
  rw [deriv_const_mul _ hy, dampedRDAMode_dx]
  field_simp [ne_of_gt he]
  ring

theorem dampedRDAMode_right_trace (ε b μ L t : ℝ) :
    dampedRDAMode ε b μ L L t = Real.exp ((-μ) * t) := by
  simp [dampedRDAMode]

theorem dampedRDAMode_away_bound (b μ L d : ℝ) (hb : 0 < b) (hμ : 0 ≤ μ) (hd : 0 < d) (N : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x t : ℝ, x ≤ L - d → 0 ≤ t →
      |dampedRDAMode ε b μ L x t| ≤ ε ^ N := by
  filter_upwards [exp_envelope_away_uniform b d hb hd N] with ε h
  intro x t hx ht
  have hx' : 0 ≤ L - x := by linarith
  have he := h (L - x) (by rw [abs_of_nonneg hx']; linarith)
  rw [abs_of_nonneg hx'] at he
  have hh : b / ε * (x - L) = -(b * (L - x) / ε) := by ring
  unfold dampedRDAMode
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), hh]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) ht))).trans he

noncomputable def affineReducedObserve (αL αR wR uRef left right : ℝ) : ℝ :=
  (left * Real.exp (-αL) + wR * ((right - uRef) * Real.exp (-αR) + uRef)) / (1 + wR)

noncomputable def affineReducedControl (αL αR wR uRef left target : ℝ) : ℝ :=
  (((1 + wR) * target - left * Real.exp (-αL)) / wR - uRef) * Real.exp αR + uRef

theorem affineReducedObserve_control {αL αR wR uRef : ℝ}
    (hwR : wR ≠ 0) (hsum : 1 + wR ≠ 0) (left target : ℝ) :
    affineReducedObserve αL αR wR uRef left
      (affineReducedControl αL αR wR uRef left target) = target := by
  unfold affineReducedObserve affineReducedControl
  rw [Real.exp_neg αR]
  field_simp [hwR, hsum]
  ring

theorem affineReducedControl_observe {αL αR wR uRef : ℝ}
    (hwR : wR ≠ 0) (hsum : 1 + wR ≠ 0) (left right : ℝ) :
    affineReducedControl αL αR wR uRef left
      (affineReducedObserve αL αR wR uRef left right) = right := by
  unfold affineReducedObserve affineReducedControl
  rw [Real.exp_neg αR]
  field_simp [hwR, hsum]
  ring

theorem affineReducedObserve_eq_iff {αL αR wR uRef : ℝ}
    (hwR : wR ≠ 0) (hsum : 1 + wR ≠ 0) (left right target : ℝ) :
    affineReducedObserve αL αR wR uRef left right = target ↔
      right = affineReducedControl αL αR wR uRef left target := by
  constructor
  · rintro rfl
    exact (affineReducedControl_observe hwR hsum left right).symm
  · rintro rfl
    exact affineReducedObserve_control hwR hsum left target

noncomputable def diplomaObserve (left right : ℝ) : ℝ :=
  affineReducedObserve 1 (1 / 50) 50 4 left right

noncomputable def diplomaControl (left target : ℝ) : ℝ :=
  affineReducedControl 1 (1 / 50) 50 4 left target

theorem diplomaObserve_eq_iff (left right target : ℝ) :
    diplomaObserve left right = target ↔ right = diplomaControl left target :=
  affineReducedObserve_eq_iff (by norm_num) (by norm_num) left right target

noncomputable def extendPeriodicReal {X : Type*} (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (g : ℝ≥0 → X) (t : ℝ) : X :=
  g ⟨Int.fract (t / (T : ℝ)) * (T : ℝ), mul_nonneg (Int.fract_nonneg _) hT.le⟩

theorem extendPeriodicReal_periodic {X : Type*} (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (g : ℝ≥0 → X) :
    Function.Periodic (extendPeriodicReal T hT g) (T : ℝ) := by
  intro t
  unfold extendPeriodicReal
  have hshift : (t + (T : ℝ)) / (T : ℝ) = t / (T : ℝ) + 1 := by
    field_simp [hT.ne']
  simp [hshift, Int.fract_add_one]

theorem extendPeriodicReal_coe {X : Type*} (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (g : ℝ≥0 → X) (hg : Function.Periodic g T) (t : ℝ≥0) :
    extendPeriodicReal T hT g (t : ℝ) = g t := by
  unfold extendPeriodicReal
  have iter_add : ∀ (r : ℝ≥0) (n : ℕ), g (r + (n : ℝ≥0) * T) = g r := by
    intro r n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep : r + ((n + 1 : ℕ) : ℝ≥0) * T = (r + (n : ℝ≥0) * T) + T := by
          push_cast
          ring
        rw [hstep, hg _, ih]
  let n : ℕ := (⌊(t : ℝ) / (T : ℝ)⌋).toNat
  have hq : 0 ≤ (t : ℝ) / (T : ℝ) := div_nonneg t.2 hT.le
  have hfloor : (⌊(t : ℝ) / (T : ℝ)⌋ : ℝ) = (n : ℝ) := by
    dsimp [n]
    exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq)).symm
  let r : ℝ≥0 := ⟨Int.fract ((t : ℝ) / (T : ℝ)) * (T : ℝ),
    mul_nonneg (Int.fract_nonneg _) hT.le⟩
  have hfr : Int.fract ((t : ℝ) / (T : ℝ)) + (n : ℝ) = (t : ℝ) / (T : ℝ) := by
    rw [← hfloor]
    exact Int.fract_add_floor _
  have hdecomp : t = r + (n : ℝ≥0) * T := by
    ext
    push_cast [r]
    calc (t : ℝ) = (Int.fract ((t : ℝ) / (T : ℝ)) + (n : ℝ)) * (T : ℝ) := by
          rw [hfr]
          field_simp [hT.ne']
      _ = Int.fract ((t : ℝ) / (T : ℝ)) * (T : ℝ) + (n : ℝ) * (T : ℝ) := by ring
  calc g r = g (r + (n : ℝ≥0) * T) := (iter_add r n).symm
    _ = g t := congrArg g hdecomp.symm

def dirichletZeroEnds (a b : ℝ) (hab : a ≤ b) : Set C(Icc a b, ℝ) :=
  {f | f ⟨a, le_rfl, hab⟩ = 0 ∧ f ⟨b, hab, le_rfl⟩ = 0}

theorem isClosed_dirichletZeroEnds (a b : ℝ) (hab : a ≤ b) :
    IsClosed (dirichletZeroEnds a b hab) :=
  IsClosed.inter
    (isClosed_eq (continuous_eval_const (⟨a, le_rfl, hab⟩ : Icc a b)) continuous_const)
    (isClosed_eq (continuous_eval_const (⟨b, hab, le_rfl⟩ : Icc a b)) continuous_const)

theorem completeSpace_dirichletZeroEnds (a b : ℝ) (hab : a ≤ b) :
    CompleteSpace (dirichletZeroEnds a b hab) :=
  (isClosed_dirichletZeroEnds a b hab).completeSpace_coe

theorem nonempty_dirichletZeroEnds (a b : ℝ) (hab : a ≤ b) :
    Nonempty (dirichletZeroEnds a b hab) :=
  ⟨⟨0, rfl, rfl⟩⟩

end SingPertCore
