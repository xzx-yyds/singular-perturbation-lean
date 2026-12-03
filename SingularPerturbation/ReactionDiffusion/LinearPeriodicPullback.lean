/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.LinearPeriodicDefs
import SingularPerturbation.ReactionDiffusion.LinearComparison
import SingularPerturbation.Rev129D2Unique

/-! Affine space-time pullback and the independent M1 uniqueness bridge. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularPerturbation.ReactionDiffusion SingularPerturbation.ReactionDiffusion.Comparison
open scoped Topology Interval ContDiff Classical Pointwise

namespace SingularPerturbation.ReactionDiffusion.LinearPeriodic

-- The unit-strip solver is an implementation detail of the affine pullback.
open DiplomPhysical (EquationData PhysicalGeometry closedStrip openStrip leftOpen rightOpen)

lemma openStrip_subsetOn (a b : ℝ) : openStripOn a b ⊆ stripOn a b := by
  rintro p ⟨⟨ha, hb⟩, -⟩
  exact ⟨⟨ha.le, hb.le⟩, mem_univ _⟩

lemma general_dx_sub {u v : Function2} {S : Set (ℝ × ℝ)}
    (hu : GeneralSpatialClassOn u S) (hv : GeneralSpatialClassOn v S) :
    ∀ p ∈ S, dx (fun x t => u x t - v x t) p.1 p.2 = dx u p.1 p.2 - dx v p.1 p.2 := by
  intro p hp
  exact ((hu.has_dx p hp).sub (hv.has_dx p hp)).deriv

lemma generalSpatial_sub {u v : Function2} {S : Set (ℝ × ℝ)}
    (hu : GeneralSpatialClassOn u S) (hv : GeneralSpatialClassOn v S) :
    GeneralSpatialClassOn (fun x t => u x t - v x t) S where
  continuous := hu.continuous.sub hv.continuous
  has_dx := fun p hp => ((hu.has_dx p hp).sub (hv.has_dx p hp)).congr_deriv
    (general_dx_sub hu hv p hp).symm
  continuous_dx := (hu.continuous_dx.sub hv.continuous_dx).congr fun p hp => by
    exact general_dx_sub hu hv p hp

lemma general_dt_sub {u v : Function2} {S : Set (ℝ × ℝ)}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S) :
    ∀ p ∈ S, dt (fun x t => u x t - v x t) p.1 p.2 = dt u p.1 p.2 - dt v p.1 p.2 := by
  intro p hp
  exact ((hu.has_dt p hp).sub (hv.has_dt p hp)).deriv

lemma general_dxx_sub {u v : Function2} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S) :
    ∀ p ∈ S, dxx (fun x t => u x t - v x t) p.1 p.2 = dxx u p.1 p.2 - dxx v p.1 p.2 := by
  intro p hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS p hp
  have hdx : ∀ᶠ x in 𝓝 p.1,
      dx (fun y t => u y t - v y t) x p.2 = dx u x p.2 - dx v x p.2 := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ) by constructor <;> linarith)] with x hx
    have hq : (x, p.2) ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |x - p.1| < ρ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      simpa using max_lt h1 hρ
    exact general_dx_sub hu.toGeneralSpatialClassOn hv.toGeneralSpatialClassOn (x, p.2) (hball hq)
  exact (((hu.has_dxx p hp).sub (hv.has_dxx p hp)).congr_of_eventuallyEq hdx).deriv

lemma generalParabolic_sub {u v : Function2} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S) :
    GeneralParabolicClassOn (fun x t => u x t - v x t) S where
  toGeneralSpatialClassOn := generalSpatial_sub hu.toGeneralSpatialClassOn hv.toGeneralSpatialClassOn
  has_dxx := fun p hp => by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS p hp
    have hdx : ∀ᶠ x in 𝓝 p.1,
        dx (fun y t => u y t - v y t) x p.2 = dx u x p.2 - dx v x p.2 := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ) by constructor <;> linarith)] with x hx
      have hq : (x, p.2) ∈ Metric.ball p ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |x - p.1| < ρ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
        simpa using max_lt h1 hρ
      exact general_dx_sub hu.toGeneralSpatialClassOn hv.toGeneralSpatialClassOn (x, p.2) (hball hq)
    exact (((hu.has_dxx p hp).sub (hv.has_dxx p hp)).congr_of_eventuallyEq hdx).congr_deriv
      (general_dxx_sub hS hu hv p hp).symm
  has_dt := fun p hp => ((hu.has_dt p hp).sub (hv.has_dt p hp)).congr_deriv
    (general_dt_sub hu hv p hp).symm
  continuous_dxx := (hu.continuous_dxx.sub hv.continuous_dxx).congr fun p hp =>
    general_dxx_sub hS hu hv p hp
  continuous_dt := (hu.continuous_dt.sub hv.continuous_dt).congr fun p hp =>
    general_dt_sub hu hv p hp

lemma generalSpatial_traces {g : GeneralIntervalGeom} {u : Function2}
    (hu : GeneralSpatialClassOn u (openStripOn g.a g.b)) : FutureTracesOn g.x0 univ u := by
  have hd : ∀ t, HasDerivAt (fun x => u x t) (dx u (g.x0 t) t) (g.x0 t) := fun t =>
    hu.has_dx (g.x0 t, t) ⟨g.inside t, mem_univ _⟩
  constructor
  · intro t _
    have h := (hd t).hasDerivWithinAt (s := Iio (g.x0 t))
    exact h.congr_deriv ((h.derivWithin (uniqueDiffWithinAt_Iio (g.x0 t))).symm)
  · intro t _
    have h := (hd t).hasDerivWithinAt (s := Ioi (g.x0 t))
    exact h.congr_deriv ((h.derivWithin (uniqueDiffWithinAt_Ioi (g.x0 t))).symm)

lemma periodicClass_of_general {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {u : Function2}
    (hu : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u) : PeriodicClassOn g u where
  continuous := hu.continuous
  parabolic_m := hu.parabolic_m
  parabolic_p := hu.parabolic_p
  traces := generalSpatial_traces hu.spatial
  periodic := hu.periodic

lemma general_interfaceJump_eq_zero {g : GeneralIntervalGeom} {u : Function2}
    (hu : GeneralSpatialClassOn u (openStripOn g.a g.b)) (t : ℝ) :
    interfaceJumpOn g.x0 u t = 0 := by
  have hd := hu.has_dx (g.x0 t, t) ⟨g.inside t, mem_univ _⟩
  have hl := hd.hasDerivWithinAt (s := Iio (g.x0 t))
  have hr := hd.hasDerivWithinAt (s := Ioi (g.x0 t))
  rw [interfaceJumpOn, hl.derivWithin (uniqueDiffWithinAt_Iio (g.x0 t)),
    hr.derivWithin (uniqueDiffWithinAt_Ioi (g.x0 t)), sub_self]

lemma general_negativeJump {g : GeneralIntervalGeom} {u : Function2}
    (hu : GeneralSpatialClassOn u (openStripOn g.a g.b)) : NegativeJumpOn g.x0 u univ := by
  intro t _ _
  rw [general_interfaceJump_eq_zero hu t]

lemma generalLinPeriodic_sub {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {u v : Function2}
    (hu : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u)
    (hv : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb v) :
    GeneralLinPeriodic g ν μ bm bp (fun _ _ => 0) (fun _ _ => 0) lam
      (fun _ => 0) (fun _ => 0) (fun x t => u x t - v x t) where
  continuous := hu.continuous.sub hv.continuous
  periodic := fun x hx t => by rw [hu.periodic x hx t, hv.periodic x hx t]
  spatial := generalSpatial_sub hu.spatial hv.spatial
  parabolic_m := generalParabolic_sub (isOpen_leftOpenOn g.cont) hu.parabolic_m hv.parabolic_m
  parabolic_p := generalParabolic_sub (isOpen_rightOpenOn g.cont) hu.parabolic_p hv.parabolic_p
  equation_m := fun p hp => by
    rw [general_dt_sub hu.parabolic_m hv.parabolic_m p hp,
      general_dxx_sub (isOpen_leftOpenOn g.cont) hu.parabolic_m hv.parabolic_m p hp,
      general_dx_sub hu.spatial hv.spatial p ⟨⟨hp.1, hp.2.trans (g.inside p.2).2⟩, mem_univ _⟩]
    have h1 := hu.equation_m p hp
    have h2 := hv.equation_m p hp
    ring_nf at h1 h2 ⊢
    linear_combination h1 - h2
  equation_p := fun p hp => by
    rw [general_dt_sub hu.parabolic_p hv.parabolic_p p hp,
      general_dxx_sub (isOpen_rightOpenOn g.cont) hu.parabolic_p hv.parabolic_p p hp,
      general_dx_sub hu.spatial hv.spatial p ⟨⟨(g.inside p.2).1.trans hp.1, hp.2⟩, mem_univ _⟩]
    have h1 := hu.equation_p p hp
    have h2 := hv.equation_p p hp
    ring_nf at h1 h2 ⊢
    linear_combination h1 - h2
  boundary_m := fun t => by rw [hu.boundary_m t, hv.boundary_m t, sub_self]
  boundary_p := fun t => by rw [hu.boundary_p t, hv.boundary_p t, sub_self]

/-- Closed-strip uniqueness follows directly from the frozen general M1 comparison theorem. -/
theorem linearPeriodic_eqOn {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {u v : Function2}
    (hx0 : ContDiff ℝ 1 g.x0) (hν : 0 < ν) (hμ : 0 < μ) (hlam : 0 < lam)
    (hdrift : PeriodicDriftBoundOn g bm bp)
    (hu : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u)
    (hv : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb v) :
    Set.EqOn (Function.uncurry u) (Function.uncurry v) (stripOn g.a g.b) := by
  let w : Function2 := fun x t => u x t - v x t
  have hw : GeneralLinPeriodic g ν μ bm bp (fun _ _ => 0) (fun _ _ => 0) lam
      (fun _ => 0) (fun _ => 0) w := generalLinPeriodic_sub hu hv
  have hpos : PositiveZeroOrderOn g (fun _ _ => lam) (fun _ _ => lam) :=
    ⟨lam, hlam, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  have hnonneg : ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2 := by
    apply SingularPerturbation.ReactionDiffusion.Comparison.periodic_damped_on g ν μ bm bp (fun _ _ => lam) (fun _ _ => lam) w
      hx0 hν hμ (periodicClass_of_general hw) hdrift hpos (general_negativeJump hw.spatial)
    · intro t
      rw [hw.boundary_m t, hw.boundary_p t]
      exact ⟨le_rfl, le_rfl⟩
    · intro p hp
      have heq := hw.equation_m p hp
      dsimp [generalLinearOp]
      linarith
    · intro p hp
      have heq := hw.equation_p p hp
      dsimp [generalLinearOp]
      linarith
  have hnonpos : ∀ p ∈ stripOn g.a g.b, w p.1 p.2 ≤ 0 := by
    have hrev := generalLinPeriodic_sub hv hu
    have hnonneg' : ∀ p ∈ stripOn g.a g.b, 0 ≤ v p.1 p.2 - u p.1 p.2 := by
      apply SingularPerturbation.ReactionDiffusion.Comparison.periodic_damped_on g ν μ bm bp (fun _ _ => lam) (fun _ _ => lam)
        (fun x t => v x t - u x t) hx0 hν hμ (periodicClass_of_general hrev) hdrift hpos
        (general_negativeJump hrev.spatial)
      · intro t
        rw [hrev.boundary_m t, hrev.boundary_p t]
        exact ⟨le_rfl, le_rfl⟩
      · intro p hp
        have heq := hrev.equation_m p hp
        dsimp [generalLinearOp]
        linarith
      · intro p hp
        have heq := hrev.equation_p p hp
        dsimp [generalLinearOp]
        linarith
    intro p hp
    have := hnonneg' p hp
    dsimp [w]
    linarith
  intro p hp
  have h1 := hnonneg p hp
  have h2 := hnonpos p hp
  dsimp [w] at h1 h2
  change u p.1 p.2 = v p.1 p.2
  linarith

/-! ### Affine normalization of the data -/

noncomputable def timeScale (g : GeneralIntervalGeom) (ν μ : ℝ) : ℝ :=
  ν * (unitScale g.a g.b) ^ 2 / μ

private noncomputable def unitEquationData (g : GeneralIntervalGeom) (ν μ : ℝ)
    (ga gb : ℝ → ℝ) : EquationData where
  Am := fun _ _ _ _ => 0
  Ap := fun _ _ _ _ => 0
  fm := fun _ _ _ _ => 0
  fp := fun _ _ _ _ => 0
  x0 := fun τ => toUnitInterval g.a g.b (g.x0 (τ / timeScale g ν μ))
  um := fun τ => ga (τ / timeScale g ν μ)
  up := fun τ => gb (τ / timeScale g ν μ)
  T := timeScale g ν μ * g.T
  stateLo := 0
  stateHi := 0

/-- Drift with its full time scale; the second parameter is the physical time coefficient. -/
noncomputable def unitDriftOn (g : GeneralIntervalGeom) (ν μ : ℝ) (b : Function2) : Function2 :=
  fun y τ => (ν * unitScale g.a g.b)⁻¹ * b (fromUnitInterval g.a g.b y) (τ / timeScale g ν μ)

noncomputable def unitSourceOn (g : GeneralIntervalGeom) (ν μ : ℝ) (h : Function2) : Function2 :=
  fun y τ => (ν * unitScale g.a g.b ^ 2)⁻¹ * h (fromUnitInterval g.a g.b y) (τ / timeScale g ν μ)

noncomputable def pulledSolution (g : GeneralIntervalGeom) (ν μ : ℝ) (v : Function2) : Function2 :=
  fun x t => v (toUnitInterval g.a g.b x) (timeScale g ν μ * t)

lemma unitScale_pos (g : GeneralIntervalGeom) : 0 < unitScale g.a g.b := by
  exact div_pos (by norm_num) (sub_pos.mpr g.hab)

lemma timeScale_pos (g : GeneralIntervalGeom) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < timeScale g ν μ := by
  exact div_pos (mul_pos hν (sq_pos_of_pos (unitScale_pos g))) hμ

lemma contDiff_toUnit {n : ℕ∞ω} (a b : ℝ) (hab : a < b) :
    ContDiff ℝ n (toUnitInterval a b) := by
  have hnz : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  unfold toUnitInterval
  fun_prop (disch := exact hnz)

lemma contDiff_fromUnit {n : ℕ∞ω} (a b : ℝ) : ContDiff ℝ n (fromUnitInterval a b) := by
  unfold fromUnitInterval
  fun_prop

lemma contDiff_div_const_time {n : ℕ∞ω} (α : ℝ) (hα : α ≠ 0) :
    ContDiff ℝ n (fun t : ℝ => t / α) := by
  have hnz : α ≠ 0 := hα
  fun_prop (disch := exact hnz)

private lemma unit_side_m_iff (g : GeneralIntervalGeom) (ν μ : ℝ) (p : ℝ × ℝ) :
    p ∈ leftOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 ↔
      (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ) ∈ leftOpenOn g.a g.x0 := by
  have h := (unit_side_transport g.hab g.x0
    (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)).2.2.1
  change (p.1, p.2 / timeScale g ν μ) ∈
    leftOpenOn (-1) (toUnitInterval g.a g.b ∘ g.x0) ↔ _
  simpa only [toUnit_fromUnit g.hab] using h

private lemma unit_side_p_iff (g : GeneralIntervalGeom) (ν μ : ℝ) (p : ℝ × ℝ) :
    p ∈ rightOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 ↔
      (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ) ∈ rightOpenOn g.b g.x0 := by
  have h := (unit_side_transport g.hab g.x0
    (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)).2.2.2.1
  change (p.1, p.2 / timeScale g ν μ) ∈
    rightOpenOn 1 (toUnitInterval g.a g.b ∘ g.x0) ↔ _
  simpa only [toUnit_fromUnit g.hab] using h

private lemma physical_side_m_iff (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (p : ℝ × ℝ) :
    (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2) ∈
        leftOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 ↔
      p ∈ leftOpenOn g.a g.x0 := by
  rw [unit_side_m_iff]
  have hα : timeScale g ν μ ≠ 0 := (timeScale_pos g hν hμ).ne'
  rw [fromUnit_toUnit g.hab]
  field_simp

private lemma physical_side_p_iff (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (p : ℝ × ℝ) :
    (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2) ∈
        rightOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 ↔
      p ∈ rightOpenOn g.b g.x0 := by
  rw [unit_side_p_iff]
  have hα : timeScale g ν μ ≠ 0 := (timeScale_pos g hν hμ).ne'
  rw [fromUnit_toUnit g.hab]
  field_simp

lemma quasiMeasurePreserving_fromUnit {a b : ℝ} (hab : a < b) :
    QuasiMeasurePreserving (fromUnitInterval a b) volume volume := by
  have hc : (b - a) / 2 ≠ 0 := by positivity
  have hscale : QuasiMeasurePreserving (fun y : ℝ => (b - a) / 2 * y) volume volume := by
    convert (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc) using 1
  have h := (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
    (hscale.comp (measurePreserving_add_right volume 1).quasiMeasurePreserving)
  convert h using 1
  funext y
  simp only [Function.comp_apply, fromUnitInterval]
  ring

lemma quasiMeasurePreserving_div_time {α : ℝ} (hα : α ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ => t / α) volume volume := by
  convert (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (inv_ne_zero hα)) using 1
  funext t
  simp only [smul_eq_mul]
  ring

lemma quasiMeasurePreserving_unitInverse (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) :
    QuasiMeasurePreserving
      (fun p : ℝ × ℝ => (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ))
      volume volume := by
  have h := (quasiMeasurePreserving_fromUnit g.hab).prodMap
    (quasiMeasurePreserving_div_time (timeScale_pos g hν hμ).ne')
  exact h

private lemma unitInverse_maps_strip (g : GeneralIntervalGeom) (ν μ : ℝ) :
    MapsTo (fun p : ℝ × ℝ => (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ))
      closedStrip (stripOn g.a g.b) := by
  rintro p ⟨hp, -⟩
  exact ⟨fromUnit_mapsTo g.hab hp, mem_univ _⟩

private lemma unitEquation_geometry (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (ga gb : ℝ → ℝ) :
    PhysicalGeometry (unitEquationData g ν μ ga gb) where
  period_pos := mul_pos (timeScale_pos g hν hμ) g.hT
  interface_continuous := by
    exact (contDiff_toUnit (n := 1) g.a g.b g.hab).continuous.comp
      (g.cont.comp (contDiff_div_const_time (n := 1) _ (timeScale_pos g hν hμ).ne').continuous)
  interface_periodic := fun τ => by
    have hα := (timeScale_pos g hν hμ).ne'
    change toUnitInterval g.a g.b (g.x0 ((τ + timeScale g ν μ * g.T) / timeScale g ν μ)) = _
    rw [show (τ + timeScale g ν μ * g.T) / timeScale g ν μ = τ / timeScale g ν μ + g.T by
      field_simp]
    rw [g.per (τ / timeScale g ν μ)]
    rfl
  interface_inside := fun τ => by
    obtain ⟨hl, hr⟩ := toUnit_endpoints g.hab
    exact ⟨by rw [← hl]; exact toUnit_strictMono g.hab (g.inside _).1,
      by rw [← hr]; exact toUnit_strictMono g.hab (g.inside _).2⟩
  state_order := le_rfl

private lemma unitEquation_x0_c1 {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr) (hν : 0 < ν) (hμ : 0 < μ) :
    ContDiff ℝ 1 (unitEquationData g ν μ ga gb).x0 := by
  exact (contDiff_toUnit g.a g.b g.hab).comp
    (hdata.x0_c1.comp (contDiff_div_const_time _ (timeScale_pos g hν hμ).ne'))

lemma unitTime_add_period (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (τ : ℝ) :
    (τ + (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).T) / timeScale g ν μ =
      τ / timeScale g ν μ + g.T := by
  have hα := (timeScale_pos g hν hμ).ne'
  change (τ + timeScale g ν μ * g.T) / timeScale g ν μ = _
  field_simp

private lemma unitDriftOn_periodic {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr) (hν : 0 < ν) (hμ : 0 < μ) :
    (∀ p ∈ leftOpen (unitEquationData g ν μ ga gb).x0,
      unitDriftOn g ν μ bm p.1 (p.2 + (unitEquationData g ν μ ga gb).T) =
        unitDriftOn g ν μ bm p.1 p.2) ∧
    (∀ p ∈ rightOpen (unitEquationData g ν μ ga gb).x0,
      unitDriftOn g ν μ bp p.1 (p.2 + (unitEquationData g ν μ ga gb).T) =
        unitDriftOn g ν μ bp p.1 p.2) := by
  constructor
  · intro p hp
    have hp' := (unit_side_m_iff g ν μ p).mp hp
    simp only [unitDriftOn]
    have ht : (p.2 + (unitEquationData g ν μ ga gb).T) / timeScale g ν μ =
        p.2 / timeScale g ν μ + g.T := unitTime_add_period g hν hμ p.2
    rw [ht, hdata.bm_periodic _ hp']
  · intro p hp
    have hp' := (unit_side_p_iff g ν μ p).mp hp
    simp only [unitDriftOn]
    have ht : (p.2 + (unitEquationData g ν μ ga gb).T) / timeScale g ν μ =
        p.2 / timeScale g ν μ + g.T := unitTime_add_period g hν hμ p.2
    rw [ht, hdata.bp_periodic _ hp']

private lemma unitSourceOn_periodic {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr) (hν : 0 < ν) (hμ : 0 < μ) :
    (∀ p ∈ leftOpen (unitEquationData g ν μ ga gb).x0,
      unitSourceOn g ν μ hm p.1 (p.2 + (unitEquationData g ν μ ga gb).T) =
        unitSourceOn g ν μ hm p.1 p.2) ∧
    (∀ p ∈ rightOpen (unitEquationData g ν μ ga gb).x0,
      unitSourceOn g ν μ hp p.1 (p.2 + (unitEquationData g ν μ ga gb).T) =
        unitSourceOn g ν μ hp p.1 p.2) := by
  constructor
  · intro p hp
    have hp' := (unit_side_m_iff g ν μ p).mp hp
    simp only [unitSourceOn]
    have ht : (p.2 + (unitEquationData g ν μ ga gb).T) / timeScale g ν μ =
        p.2 / timeScale g ν μ + g.T := unitTime_add_period g hν hμ p.2
    rw [ht, hdata.hm_periodic _ hp']
  · intro p hp
    have hp' := (unit_side_p_iff g ν μ p).mp hp
    simp only [unitSourceOn]
    have ht : (p.2 + (unitEquationData g ν μ ga gb).T) / timeScale g ν μ =
        p.2 / timeScale g ν μ + g.T := unitTime_add_period g hν hμ p.2
    rw [ht, hdata.hp_periodic _ hp']

private lemma unit_combinedSideOn (g : GeneralIntervalGeom) (ν μ : ℝ) (fm fp : Function2)
    (c : ℝ) (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.combinedSide (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0
        (fun y τ => c * fm (fromUnitInterval g.a g.b y) (τ / timeScale g ν μ))
        (fun y τ => c * fp (fromUnitInterval g.a g.b y) (τ / timeScale g ν μ)) p.1 p.2 =
      c * combinedSideOn g fm fp (fromUnitInterval g.a g.b p.1) (p.2 / timeScale g ν μ) := by
  by_cases hm : (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ) ∈ leftOpenOn g.a g.x0
  · have hu := (unit_side_m_iff g ν μ p).mpr hm
    simp [Rev129PeriodicTransmission.combinedSide, combinedSideOn, hu, hm]
  · have hmul : p ∉ leftOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 :=
      fun h => hm ((unit_side_m_iff g ν μ p).mp h)
    by_cases hp : (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ) ∈ rightOpenOn g.b g.x0
    · have hu := (unit_side_p_iff g ν μ p).mpr hp
      simp [Rev129PeriodicTransmission.combinedSide, combinedSideOn, hmul, hu, hm, hp]
    · have hpur : p ∉ rightOpen (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0 :=
        fun h => hp ((unit_side_p_iff g ν μ p).mp h)
      simp [Rev129PeriodicTransmission.combinedSide, combinedSideOn, hmul, hpur, hm, hp]

private lemma unit_combinedDrift (g : GeneralIntervalGeom) (ν μ : ℝ) (bm bp : Function2)
    (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.combinedSide (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0
        (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp) p.1 p.2 =
      (ν * unitScale g.a g.b)⁻¹ * combinedSideOn g bm bp
        (fromUnitInterval g.a g.b p.1) (p.2 / timeScale g ν μ) := by
  exact unit_combinedSideOn g ν μ bm bp _ p

private lemma unit_combinedSource (g : GeneralIntervalGeom) (ν μ : ℝ) (hm hp : Function2)
    (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.combinedSide (unitEquationData g ν μ (fun _ => 0) (fun _ => 0)).x0
        (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp) p.1 p.2 =
      (ν * unitScale g.a g.b ^ 2)⁻¹ * combinedSideOn g hm hp
        (fromUnitInterval g.a g.b p.1) (p.2 / timeScale g ν μ) := by
  exact unit_combinedSideOn g ν μ hm hp _ p

private lemma unitLinMeasData {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr) (hν : 0 < ν) (hμ : 0 < μ) :
    Rev129PeriodicTransmission.LinMeasData (unitEquationData g ν μ ga gb)
      (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
      (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
      (Bdr / (ν * unitScale g.a g.b)) := by
  have hs := unitScale_pos g
  have hα := timeScale_pos g hν hμ
  have hq := (quasiMeasurePreserving_unitInverse g hν hμ).restrict (unitInverse_maps_strip g ν μ)
  refine
    { geometry := unitEquation_geometry g hν hμ ga gb
      x0_c1 := unitEquation_x0_c1 hdata hν hμ
      um_c2 := ?_
      up_c2 := ?_
      um_periodic := ?_
      up_periodic := ?_
      bm_periodic := (unitDriftOn_periodic hdata hν hμ).1
      bp_periodic := (unitDriftOn_periodic hdata hν hμ).2
      hm_periodic := (unitSourceOn_periodic hdata hν hμ).1
      hp_periodic := (unitSourceOn_periodic hdata hν hμ).2
      b_meas := ?_
      h_meas := ?_
      Bdr_nonneg := div_nonneg hdata.Bdr_nonneg (mul_pos hν hs).le
      bm_bound := ?_
      bp_bound := ?_
      h_bound := ?_ }
  · exact hdata.ga_c2.comp (contDiff_div_const_time _ hα.ne')
  · exact hdata.gb_c2.comp (contDiff_div_const_time _ hα.ne')
  · intro τ
    change ga ((τ + timeScale g ν μ * g.T) / timeScale g ν μ) = ga (τ / timeScale g ν μ)
    rw [show (τ + timeScale g ν μ * g.T) / timeScale g ν μ = τ / timeScale g ν μ + g.T by
      field_simp]
    exact hdata.ga_periodic _
  · intro τ
    change gb ((τ + timeScale g ν μ * g.T) / timeScale g ν μ) = gb (τ / timeScale g ν μ)
    rw [show (τ + timeScale g ν μ * g.T) / timeScale g ν μ = τ / timeScale g ν μ + g.T by
      field_simp]
    exact hdata.gb_periodic _
  · have hmeas := hdata.b_meas.comp_quasiMeasurePreserving hq
    have hscaled := hmeas.const_mul (ν * unitScale g.a g.b)⁻¹
    have heq : Function.uncurry (Rev129PeriodicTransmission.combinedSide
        (unitEquationData g ν μ ga gb).x0 (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)) =
        (fun p => (ν * unitScale g.a g.b)⁻¹ *
          (Function.uncurry (combinedSideOn g bm bp) ∘
            fun p : ℝ × ℝ => (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)) p) := by
      funext p
      exact unit_combinedDrift g ν μ bm bp p
    rw [heq]
    exact hscaled
  · have hmeas := hdata.h_meas.comp_quasiMeasurePreserving hq
    have hscaled := hmeas.const_mul (ν * unitScale g.a g.b ^ 2)⁻¹
    have heq : Function.uncurry (Rev129PeriodicTransmission.combinedSide
        (unitEquationData g ν μ ga gb).x0 (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)) =
        (fun p => (ν * unitScale g.a g.b ^ 2)⁻¹ *
          (Function.uncurry (combinedSideOn g hm hp) ∘
            fun p : ℝ × ℝ => (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)) p) := by
      funext p
      exact unit_combinedSource g ν μ hm hp p
    rw [heq]
    exact hscaled
  · intro p hp
    have hp' := (unit_side_m_iff g ν μ p).mp hp
    rw [unitDriftOn, abs_mul, abs_inv, abs_of_pos (mul_pos hν hs), div_eq_mul_inv]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right (hdata.bm_bound _ hp') (inv_nonneg.mpr (mul_pos hν hs).le)
  · intro p hp
    have hp' := (unit_side_p_iff g ν μ p).mp hp
    rw [unitDriftOn, abs_mul, abs_inv, abs_of_pos (mul_pos hν hs), div_eq_mul_inv]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right (hdata.bp_bound _ hp') (inv_nonneg.mpr (mul_pos hν hs).le)
  · obtain ⟨Mh, hMh, hm, hp⟩ := hdata.h_bound
    refine ⟨Mh / (ν * unitScale g.a g.b ^ 2),
      div_nonneg hMh (mul_pos hν (sq_pos_of_pos hs)).le, ?_, ?_⟩
    · intro p hp'
      have hp'' := (unit_side_m_iff g ν μ p).mp hp'
      rw [unitSourceOn, abs_mul, abs_inv, abs_of_pos (mul_pos hν (sq_pos_of_pos hs)), div_eq_mul_inv]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right (hm _ hp'')
          (inv_nonneg.mpr (mul_pos hν (sq_pos_of_pos hs)).le)
    · intro p hp'
      have hp'' := (unit_side_p_iff g ν μ p).mp hp'
      rw [unitSourceOn, abs_mul, abs_inv, abs_of_pos (mul_pos hν (sq_pos_of_pos hs)), div_eq_mul_inv]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right (hp _ hp'')
          (inv_nonneg.mpr (mul_pos hν (sq_pos_of_pos hs)).le)

/-! ### Parabolic Hölder transport -/

lemma unitScale_inv_eq {a b : ℝ} : (unitScale a b)⁻¹ = (b - a) / 2 := by
  rw [unitScale, inv_div]

lemma abs_fromUnit_sub (a b p q : ℝ) (hab : a < b) :
    |fromUnitInterval a b p - fromUnitInterval a b q| =
      (unitScale a b)⁻¹ * |p - q| := by
  have hpos : 0 < (b - a) / 2 := by positivity
  rw [show fromUnitInterval a b p - fromUnitInterval a b q = (b - a) / 2 * (p - q) by
    simp only [fromUnitInterval]; ring,
    abs_mul, abs_of_pos hpos, ← unitScale_inv_eq]

lemma sqrt_div_time_sub {α p q : ℝ} (hα : 0 < α) :
    Real.sqrt |p / α - q / α| = Real.sqrt α⁻¹ * Real.sqrt |p - q| := by
  rw [show p / α - q / α = α⁻¹ * (p - q) by ring, abs_mul,
    abs_of_pos (inv_pos.mpr hα), Real.sqrt_mul (inv_nonneg.mpr hα.le)]

private lemma parabolicDist_pullback_le (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (p q : ℝ × ℝ) :
    parabolicDistOn
      (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)
      (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ) ≤
    max (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹) *
      Rev129PeriodicTransmission.parabolicDist p q := by
  rw [parabolicDistOn, Rev129PeriodicTransmission.parabolicDist,
    abs_fromUnit_sub _ _ _ _ g.hab, sqrt_div_time_sub (timeScale_pos g hν hμ)]
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_left (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹)) (abs_nonneg (p.1 - q.1))
  have h2 := mul_le_mul_of_nonneg_right
    (le_max_right (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹))
    (Real.sqrt_nonneg |p.2 - q.2|)
  calc
    (unitScale g.a g.b)⁻¹ * |p.1 - q.1| + Real.sqrt (timeScale g ν μ)⁻¹ * Real.sqrt |p.2 - q.2|
        ≤ max (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹) * |p.1 - q.1| +
          max (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹) * Real.sqrt |p.2 - q.2| :=
      add_le_add h1 h2
    _ = _ := by ring

private lemma holder_scaled_on_rectangle (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) {f : Function2} (c η : ℝ)
    {y₁ y₂ τ₁ τ₂ : ℝ}
    (hf : ParabolicHolderOn f η
      (Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ)))
    (hη : 0 ≤ η) :
    Rev129PeriodicTransmission.ParabolicHolderOn
      (fun y τ => c * f (fromUnitInterval g.a g.b y) (τ / timeScale g ν μ)) η
      (Icc y₁ y₂ ×ˢ Icc τ₁ τ₂) := by
  obtain ⟨L, hL, hf⟩ := hf
  let C := max (unitScale g.a g.b)⁻¹ (Real.sqrt (timeScale g ν μ)⁻¹)
  have hC : 0 ≤ C := le_trans (inv_nonneg.mpr (unitScale_pos g).le) (le_max_left _ _)
  have hd0 : ∀ p q : ℝ × ℝ, 0 ≤ Rev129PeriodicTransmission.parabolicDist p q := fun p q => by
    dsimp [Rev129PeriodicTransmission.parabolicDist]
    positivity
  refine ⟨|c| * (L * C ^ η), by positivity, ?_⟩
  intro p hp q hq
  have hpF : (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ) ∈
      Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ) := by
    refine ⟨⟨(fromUnit_strictMono g.hab).monotone hp.1.1,
      (fromUnit_strictMono g.hab).monotone hp.1.2⟩,
      ⟨div_le_div_of_nonneg_right hp.2.1 (timeScale_pos g hν hμ).le,
        div_le_div_of_nonneg_right hp.2.2 (timeScale_pos g hν hμ).le⟩⟩
  have hqF : (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ) ∈
      Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ) := by
    refine ⟨⟨(fromUnit_strictMono g.hab).monotone hq.1.1,
      (fromUnit_strictMono g.hab).monotone hq.1.2⟩,
      ⟨div_le_div_of_nonneg_right hq.2.1 (timeScale_pos g hν hμ).le,
        div_le_div_of_nonneg_right hq.2.2 (timeScale_pos g hν hμ).le⟩⟩
  have hdist := parabolicDist_pullback_le g hν hμ p q
  change parabolicDistOn _ _ ≤ C * Rev129PeriodicTransmission.parabolicDist p q at hdist
  have hpow := Real.rpow_le_rpow (by
      dsimp [parabolicDistOn]; positivity) hdist hη
  calc
    |c * f (fromUnitInterval g.a g.b p.1) (p.2 / timeScale g ν μ) -
        c * f (fromUnitInterval g.a g.b q.1) (q.2 / timeScale g ν μ)| =
        |c| * |f (fromUnitInterval g.a g.b p.1) (p.2 / timeScale g ν μ) -
          f (fromUnitInterval g.a g.b q.1) (q.2 / timeScale g ν μ)| := by
      rw [← mul_sub, abs_mul]
    _ ≤ |c| * (L * (parabolicDistOn
        (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)
        (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ)) ^ η) :=
      mul_le_mul_of_nonneg_left (hf _ hpF _ hqF) (abs_nonneg c)
    _ ≤ |c| * (L * (C * Rev129PeriodicTransmission.parabolicDist p q) ^ η) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hL) (abs_nonneg c)
    _ = |c| * (L * C ^ η) * (Rev129PeriodicTransmission.parabolicDist p q) ^ η := by
      rw [Real.mul_rpow hC (hd0 p q)]
      ring

private lemma unitLinData {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr) (hν : 0 < ν) (hμ : 0 < μ) :
    Rev129PeriodicTransmission.LinData (unitEquationData g ν μ ga gb)
      (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
      (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
      (Bdr / (ν * unitScale g.a g.b)) := by
  refine ⟨unitLinMeasData hdata hν hμ, ?_⟩
  obtain ⟨η, hη, hlocal⟩ := hdata.local_holder
  refine ⟨η, hη, ?_⟩
  intro y₁ y₂ τ₁ τ₂ hy hτ
  have hrectLeft : Icc y₁ y₂ ×ˢ Icc τ₁ τ₂ ⊆ leftOpen (unitEquationData g ν μ ga gb).x0 →
      Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ) ⊆ leftOpenOn g.a g.x0 := by
    intro hsub r hr
    let q : ℝ × ℝ := (toUnitInterval g.a g.b r.1, timeScale g ν μ * r.2)
    have hcancel : ∀ t : ℝ, timeScale g ν μ * (t / timeScale g ν μ) = t := fun t => by
      field_simp [(timeScale_pos g hν hμ).ne']
    have hq : q ∈ Icc y₁ y₂ ×ˢ Icc τ₁ τ₂ := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := (toUnit_strictMono g.hab).monotone hr.1.1
        simpa only [toUnit_fromUnit g.hab, q] using this
      · have := (toUnit_strictMono g.hab).monotone hr.1.2
        simpa only [toUnit_fromUnit g.hab, q] using this
      · have := mul_le_mul_of_nonneg_left hr.2.1 (timeScale_pos g hν hμ).le
        simpa only [hcancel, q] using this
      · have := mul_le_mul_of_nonneg_left hr.2.2 (timeScale_pos g hν hμ).le
        simpa only [hcancel, q] using this
    have hqside' := (unit_side_m_iff g ν μ q).mp (hsub hq)
    have hqr : (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ) = r := by
      apply Prod.ext
      · exact fromUnit_toUnit g.hab r.1
      · dsimp [q]
        field_simp [(timeScale_pos g hν hμ).ne']
    exact hqr ▸ hqside'
  constructor
  · intro hsub
    have hleft : Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ) ⊆ leftOpenOn g.a g.x0 :=
      hrectLeft hsub
    obtain ⟨hb, hh⟩ := (hlocal _ _ _ _
      ((fromUnit_strictMono g.hab).monotone hy)
      (div_le_div_of_nonneg_right hτ (timeScale_pos g hν hμ).le)).1 hleft
    exact ⟨holder_scaled_on_rectangle g hν hμ _ _ hb hη.1.le,
      holder_scaled_on_rectangle g hν hμ _ _ hh hη.1.le⟩
  · intro hsub
    have hright : Icc (fromUnitInterval g.a g.b y₁) (fromUnitInterval g.a g.b y₂) ×ˢ
        Icc (τ₁ / timeScale g ν μ) (τ₂ / timeScale g ν μ) ⊆ rightOpenOn g.b g.x0 := by
      intro r hr
      let q : ℝ × ℝ := (toUnitInterval g.a g.b r.1, timeScale g ν μ * r.2)
      have hcancel : ∀ t : ℝ, timeScale g ν μ * (t / timeScale g ν μ) = t := fun t => by
        field_simp [(timeScale_pos g hν hμ).ne']
      have hq : q ∈ Icc y₁ y₂ ×ˢ Icc τ₁ τ₂ := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have := (toUnit_strictMono g.hab).monotone hr.1.1
          simpa only [toUnit_fromUnit g.hab, q] using this
        · have := (toUnit_strictMono g.hab).monotone hr.1.2
          simpa only [toUnit_fromUnit g.hab, q] using this
        · have := mul_le_mul_of_nonneg_left hr.2.1 (timeScale_pos g hν hμ).le
          simpa only [hcancel, q] using this
        · have := mul_le_mul_of_nonneg_left hr.2.2 (timeScale_pos g hν hμ).le
          simpa only [hcancel, q] using this
      have hqside := hsub hq
      have hqside' := (unit_side_p_iff g ν μ q).mp hqside
      have hqr : (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ) = r := by
        apply Prod.ext
        · exact fromUnit_toUnit g.hab r.1
        · dsimp [q]
          field_simp [(timeScale_pos g hν hμ).ne']
      exact hqr ▸ hqside'
    obtain ⟨hb, hh⟩ := (hlocal _ _ _ _
      ((fromUnit_strictMono g.hab).monotone hy)
      (div_le_div_of_nonneg_right hτ (timeScale_pos g hν hμ).le)).2 hright
    exact ⟨holder_scaled_on_rectangle g hν hμ _ _ hb hη.1.le,
      holder_scaled_on_rectangle g hν hμ _ _ hh hη.1.le⟩

/-! ### Regularity and equations of the pulled-back solution -/

lemma continuous_unitForward (g : GeneralIntervalGeom) (ν μ : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) := by
  exact ((contDiff_toUnit (n := 1) g.a g.b g.hab).continuous.comp continuous_fst).prodMk
    (continuous_const.mul continuous_snd)

private lemma unitForward_maps_open (g : GeneralIntervalGeom) (ν μ : ℝ) :
    MapsTo (fun p : ℝ × ℝ => (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2))
      (openStripOn g.a g.b) openStrip := by
  intro p hp
  obtain ⟨hl, hr⟩ := toUnit_endpoints g.hab
  exact ⟨⟨by rw [← hl]; exact toUnit_strictMono g.hab hp.1.1,
    by rw [← hr]; exact toUnit_strictMono g.hab hp.1.2⟩, mem_univ _⟩

private lemma unitForward_maps_strip (g : GeneralIntervalGeom) (ν μ : ℝ) :
    MapsTo (fun p : ℝ × ℝ => (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2))
      (stripOn g.a g.b) closedStrip := by
  intro p hp
  exact ⟨toUnit_mapsTo g.hab hp.1, mem_univ _⟩

private lemma pulledSolution_dx {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      bm bp hm hp lam v) :
    ∀ p ∈ openStripOn g.a g.b,
      dx (pulledSolution g ν μ v) p.1 p.2 = unitScale g.a g.b *
        dx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
  intro p hp
  have hd := (hv.spatial.has_dx _ (unitForward_maps_open g ν μ hp)).comp p.1
    (hasDerivAt_toUnitInterval g.a g.b p.1)
  exact (hd.deriv).trans (mul_comm _ _)

private lemma pulledSolution_spatial {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      bm bp hm hp lam v) :
    GeneralSpatialClassOn (pulledSolution g ν μ v) (openStripOn g.a g.b) where
  continuous := hv.continuous.comp (continuous_unitForward g ν μ).continuousOn
    ((unitForward_maps_strip g ν μ).mono (openStrip_subsetOn g.a g.b) (Subset.refl _))
  has_dx := fun p hp => by
    have hd := (hv.spatial.has_dx _ (unitForward_maps_open g ν μ hp)).comp p.1
      (hasDerivAt_toUnitInterval g.a g.b p.1)
    exact hd.congr_deriv (by rw [pulledSolution_dx hv p hp]; exact mul_comm _ _)
  continuous_dx := by
    have hc0 := hv.spatial.continuous_dx.comp (continuous_unitForward g ν μ).continuousOn
      (unitForward_maps_open g ν μ)
    have hc := (continuousOn_const (c := unitScale g.a g.b)).mul hc0
    apply ContinuousOn.congr hc
    intro p hp
    change dx (pulledSolution g ν μ v) p.1 p.2 = unitScale g.a g.b *
      dx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)
    exact pulledSolution_dx hv p hp

private lemma pulledSolution_dt_of {g : GeneralIntervalGeom} {ν μ : ℝ}
    {v : Function2} {S T : Set (ℝ × ℝ)}
    (hvS : DiplomPhysical.ParabolicC21On v S)
    (hmap : MapsTo (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) T S) :
    ∀ p ∈ T, dt (pulledSolution g ν μ v) p.1 p.2 = timeScale g ν μ *
      dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
  intro p hp
  have ht : HasDerivAt (fun t : ℝ => timeScale g ν μ * t) (timeScale g ν μ) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (timeScale g ν μ)
  have hd := (hvS.has_dt _ (hmap hp)).comp p.2 ht
  exact (hd.deriv).trans (mul_comm _ _)

private lemma pulledSolution_dxx_of {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    {S T : Set (ℝ × ℝ)}
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      bm bp hm hp lam v)
    (hvS : DiplomPhysical.ParabolicC21On v S) (hT : IsOpen T) (hTsub : T ⊆ openStripOn g.a g.b)
    (hmap : MapsTo (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) T S) :
    ∀ p ∈ T, dxx (pulledSolution g ν μ v) p.1 p.2 = unitScale g.a g.b ^ 2 *
      dxx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
  intro p hp
  have hdx : ∀ᶠ x in 𝓝 p.1,
      dx (pulledSolution g ν μ v) x p.2 = unitScale g.a g.b *
        dx v (toUnitInterval g.a g.b x) (timeScale g ν μ * p.2) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt (hT.mem_nhds hp)] with z hz
    exact pulledSolution_dx hv (z, p.2) (hTsub hz)
  have hd := ((hvS.has_dxx _ (hmap hp)).comp p.1
    (hasDerivAt_toUnitInterval g.a g.b p.1)).const_mul (unitScale g.a g.b)
  have heq := (hd.congr_of_eventuallyEq hdx).deriv
  change deriv (fun x => dx (pulledSolution g ν μ v) x p.2) p.1 = _
  rw [heq]
  simp only [DiplomPhysical.dxx, DiplomPhysical.dx, dxx, dx]
  ring

private lemma pulledSolution_parabolic_of {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    {S T : Set (ℝ × ℝ)}
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      bm bp hm hp lam v)
    (hvS : DiplomPhysical.ParabolicC21On v S) (hT : IsOpen T) (hTsub : T ⊆ openStripOn g.a g.b)
    (hmap : MapsTo (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) T S) :
    GeneralParabolicClassOn (pulledSolution g ν μ v) T where
  toGeneralSpatialClassOn :=
    { continuous := (pulledSolution_spatial hv).continuous.mono hTsub
      has_dx := fun p hp => (pulledSolution_spatial hv).has_dx p (hTsub hp)
      continuous_dx := (pulledSolution_spatial hv).continuous_dx.mono hTsub }
  has_dxx := fun p hp => by
    have hdx : ∀ᶠ x in 𝓝 p.1,
        dx (pulledSolution g ν μ v) x p.2 = unitScale g.a g.b *
          dx v (toUnitInterval g.a g.b x) (timeScale g ν μ * p.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt (hT.mem_nhds hp)] with z hz
      exact pulledSolution_dx hv (z, p.2) (hTsub hz)
    have hd := ((hvS.has_dxx _ (hmap hp)).comp p.1
      (hasDerivAt_toUnitInterval g.a g.b p.1)).const_mul (unitScale g.a g.b)
    exact (hd.congr_of_eventuallyEq hdx).congr_deriv (by
      rw [pulledSolution_dxx_of hv hvS hT hTsub hmap p hp]
      simp only [DiplomPhysical.dxx, DiplomPhysical.dx, dxx, dx]
      ring)
  has_dt := fun p hp => by
    have ht : HasDerivAt (fun t : ℝ => timeScale g ν μ * t) (timeScale g ν μ) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (timeScale g ν μ)
    exact ((hvS.has_dt _ (hmap hp)).comp p.2 ht).congr_deriv (by
      rw [pulledSolution_dt_of hvS hmap p hp]
      exact mul_comm _ _)
  continuous_dxx := by
    have hc0 := hvS.continuous_dxx.comp (continuous_unitForward g ν μ).continuousOn hmap
    have hc := (continuousOn_const (c := unitScale g.a g.b ^ 2)).mul hc0
    apply ContinuousOn.congr hc
    intro p hp
    change dxx (pulledSolution g ν μ v) p.1 p.2 = unitScale g.a g.b ^ 2 *
      dxx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)
    exact pulledSolution_dxx_of hv hvS hT hTsub hmap p hp
  continuous_dt := by
    have hc0 := hvS.continuous_dt.comp (continuous_unitForward g ν μ).continuousOn hmap
    have hc := (continuousOn_const (c := timeScale g ν μ)).mul hc0
    apply ContinuousOn.congr hc
    intro p hp
    change dt (pulledSolution g ν μ v) p.1 p.2 = timeScale g ν μ *
      dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)
    exact pulledSolution_dt_of hvS hmap p hp

private lemma physical_left_maps (g : GeneralIntervalGeom) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (ga gb : ℝ → ℝ) :
    MapsTo (fun p : ℝ × ℝ => (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2))
      (leftOpenOn g.a g.x0) (leftOpen (unitEquationData g ν μ ga gb).x0) := by
  intro p hp
  exact (physical_side_m_iff g hν hμ p).mpr hp

private lemma physical_right_maps (g : GeneralIntervalGeom) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (ga gb : ℝ → ℝ) :
    MapsTo (fun p : ℝ × ℝ => (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2))
      (rightOpenOn g.b g.x0) (rightOpen (unitEquationData g ν μ ga gb).x0) := by
  intro p hp
  exact (physical_side_p_iff g hν hμ p).mpr hp

lemma leftOpenOn_subset_openStrip (g : GeneralIntervalGeom) :
    leftOpenOn g.a g.x0 ⊆ openStripOn g.a g.b := by
  intro p hp
  exact ⟨⟨hp.1, hp.2.trans (g.inside p.2).2⟩, mem_univ _⟩

lemma rightOpenOn_subset_openStrip (g : GeneralIntervalGeom) :
    rightOpenOn g.b g.x0 ⊆ openStripOn g.a g.b := by
  intro p hp
  exact ⟨⟨(g.inside p.2).1.trans hp.1, hp.2⟩, mem_univ _⟩

private lemma pulledSolution_periodic {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hplus : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    (hν : 0 < ν) (hμ : 0 < μ)
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      bm bp hm hplus lam v) :
    GeneralLinPeriodic g ν μ
      (fun x t => ν * unitScale g.a g.b * bm (toUnitInterval g.a g.b x) (timeScale g ν μ * t))
      (fun x t => ν * unitScale g.a g.b * bp (toUnitInterval g.a g.b x) (timeScale g ν μ * t))
      (fun x t => ν * unitScale g.a g.b ^ 2 * hm (toUnitInterval g.a g.b x) (timeScale g ν μ * t))
      (fun x t => ν * unitScale g.a g.b ^ 2 * hplus (toUnitInterval g.a g.b x) (timeScale g ν μ * t))
      (ν * unitScale g.a g.b ^ 2 * lam) ga gb (pulledSolution g ν μ v) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) (stripOn g.a g.b) closedStrip :=
    unitForward_maps_strip g ν μ
  refine
    { continuous := hv.continuous.comp (continuous_unitForward g ν μ).continuousOn hmaps
      periodic := ?_
      spatial := pulledSolution_spatial hv
      parabolic_m := ?_
      parabolic_p := ?_
      equation_m := ?_
      equation_p := ?_
      boundary_m := ?_
      boundary_p := ?_ }
  · intro x hx t
    change v (toUnitInterval g.a g.b x) (timeScale g ν μ * (t + g.T)) = _
    rw [show timeScale g ν μ * (t + g.T) = timeScale g ν μ * t +
      (unitEquationData g ν μ ga gb).T by dsimp [unitEquationData]; ring]
    exact hv.periodic _ (toUnit_mapsTo g.hab hx) _
  · exact pulledSolution_parabolic_of hv hv.parabolic_m (isOpen_leftOpenOn g.cont)
      (leftOpenOn_subset_openStrip g) (physical_left_maps g hν hμ ga gb)
  · exact pulledSolution_parabolic_of hv hv.parabolic_p (isOpen_rightOpenOn g.cont)
      (rightOpenOn_subset_openStrip g) (physical_right_maps g hν hμ ga gb)
  · intro p hp
    have hq := physical_left_maps g hν hμ ga gb hp
    have heq := hv.equation_m _ hq
    rw [pulledSolution_dt_of hv.parabolic_m (physical_left_maps g hν hμ ga gb) p hp,
      pulledSolution_dxx_of hv hv.parabolic_m (isOpen_leftOpenOn g.cont)
        (leftOpenOn_subset_openStrip g) (physical_left_maps g hν hμ ga gb) p hp,
      pulledSolution_dx hv p (leftOpenOn_subset_openStrip g hp)]
    change μ * (timeScale g ν μ * dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) -
      ν * (unitScale g.a g.b ^ 2 * dxx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) +
      ν * unitScale g.a g.b * bm (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) *
        (unitScale g.a g.b * dx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) +
      ν * unitScale g.a g.b ^ 2 * lam * v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      ν * unitScale g.a g.b ^ 2 * hm (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)
    have hα : μ * timeScale g ν μ = ν * unitScale g.a g.b ^ 2 := by
      dsimp [timeScale]
      field_simp [hμ.ne']
    have htime : μ * (timeScale g ν μ * dt v (toUnitInterval g.a g.b p.1)
        (timeScale g ν μ * p.2)) = ν * unitScale g.a g.b ^ 2 *
        dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
      rw [← mul_assoc, hα]
    rw [htime]
    simp only [DiplomPhysical.dt, DiplomPhysical.dxx, DiplomPhysical.dx, dt, dxx, dx] at heq ⊢
    linear_combination (ν * unitScale g.a g.b ^ 2) * heq
  · intro p hp
    have hq := physical_right_maps g hν hμ ga gb hp
    have heq := hv.equation_p _ hq
    rw [pulledSolution_dt_of hv.parabolic_p (physical_right_maps g hν hμ ga gb) p hp,
      pulledSolution_dxx_of hv hv.parabolic_p (isOpen_rightOpenOn g.cont)
        (rightOpenOn_subset_openStrip g) (physical_right_maps g hν hμ ga gb) p hp,
      pulledSolution_dx hv p (rightOpenOn_subset_openStrip g hp)]
    change μ * (timeScale g ν μ * dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) -
      ν * (unitScale g.a g.b ^ 2 * dxx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) +
      ν * unitScale g.a g.b * bp (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) *
        (unitScale g.a g.b * dx v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) +
      ν * unitScale g.a g.b ^ 2 * lam * v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      ν * unitScale g.a g.b ^ 2 * hplus (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)
    have hα : μ * timeScale g ν μ = ν * unitScale g.a g.b ^ 2 := by
      dsimp [timeScale]
      field_simp [hμ.ne']
    have htime : μ * (timeScale g ν μ * dt v (toUnitInterval g.a g.b p.1)
        (timeScale g ν μ * p.2)) = ν * unitScale g.a g.b ^ 2 *
        dt v (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
      rw [← mul_assoc, hα]
    rw [htime]
    simp only [DiplomPhysical.dt, DiplomPhysical.dxx, DiplomPhysical.dx, dt, dxx, dx] at heq ⊢
    linear_combination (ν * unitScale g.a g.b ^ 2) * heq
  · intro t
    change v (toUnitInterval g.a g.b g.a) (timeScale g ν μ * t) = ga t
    rw [(toUnit_endpoints g.hab).1]
    have ht : timeScale g ν μ * t / timeScale g ν μ = t := by
      field_simp [(timeScale_pos g hν hμ).ne']
    exact (hv.boundary_m _).trans (by change ga (timeScale g ν μ * t / timeScale g ν μ) = ga t; rw [ht])
  · intro t
    change v (toUnitInterval g.a g.b g.b) (timeScale g ν μ * t) = gb t
    rw [(toUnit_endpoints g.hab).2]
    have ht : timeScale g ν μ * t / timeScale g ν μ = t := by
      field_simp [(timeScale_pos g hν hμ).ne']
    exact (hv.boundary_p _).trans (by change gb (timeScale g ν μ * t / timeScale g ν μ) = gb t; rw [ht])

private lemma pulledSolution_periodic_original {g : GeneralIntervalGeom} {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {v : Function2}
    (hν : 0 < ν) (hμ : 0 < μ)
    (hv : Rev129PeriodicTransmission.LinPeriodic (unitEquationData g ν μ ga gb)
      (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
      (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
      (lam / (ν * unitScale g.a g.b ^ 2)) v) :
    GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb (pulledSolution g ν μ v) := by
  have hs := unitScale_pos g
  have hα := timeScale_pos g hν hμ
  have htime : ∀ t : ℝ, timeScale g ν μ * t / timeScale g ν μ = t := fun t => by
    field_simp [hα.ne']
  have hB : ∀ b : Function2, (fun x t => ν * unitScale g.a g.b *
      unitDriftOn g ν μ b (toUnitInterval g.a g.b x) (timeScale g ν μ * t)) = b := by
    intro b
    funext x t
    dsimp [unitDriftOn]
    rw [fromUnit_toUnit g.hab, htime]
    field_simp [(mul_pos hν hs).ne']
  have hH : ∀ h : Function2, (fun x t => ν * unitScale g.a g.b ^ 2 *
      unitSourceOn g ν μ h (toUnitInterval g.a g.b x) (timeScale g ν μ * t)) = h := by
    intro h
    funext x t
    dsimp [unitSourceOn]
    rw [fromUnit_toUnit g.hab, htime]
    field_simp [(mul_pos hν (sq_pos_of_pos hs)).ne']
  have hlam : ν * unitScale g.a g.b ^ 2 * (lam / (ν * unitScale g.a g.b ^ 2)) = lam := by
    field_simp [(mul_pos hν (sq_pos_of_pos hs)).ne']
  have h := pulledSolution_periodic hν hμ hv
  rw [hB bm, hB bp, hH hm, hH hp, hlam] at h
  exact h

lemma scaled_sqrt (g : GeneralIntervalGeom) {ν μ lam : ℝ}
    (hν : 0 < ν) (_hμ : 0 < μ) (hlam : 0 < lam) :
    Real.sqrt (lam / (ν * unitScale g.a g.b ^ 2)) =
      Real.sqrt (ν * lam) / (ν * unitScale g.a g.b) := by
  rw [show lam / (ν * unitScale g.a g.b ^ 2) =
    (ν * lam) / (ν * unitScale g.a g.b) ^ 2 by
      field_simp [hν.ne', (unitScale_pos g).ne'],
    Real.sqrt_div (mul_nonneg hν.le hlam.le), Real.sqrt_sq (mul_pos hν (unitScale_pos g)).le]

lemma scaled_threshold_iff (g : GeneralIntervalGeom) {ν μ lam Bdr : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hlam : 0 < lam) :
    2 * (Bdr / (ν * unitScale g.a g.b)) ≤
        Real.sqrt (lam / (ν * unitScale g.a g.b ^ 2)) ↔
      2 * Bdr ≤ Real.sqrt (ν * lam) := by
  rw [scaled_sqrt g hν hμ hlam, ← mul_div_assoc, div_le_div_iff_of_pos_right
    (mul_pos hν (unitScale_pos g))]

private lemma unitInverse_maps_open (g : GeneralIntervalGeom) {ν μ : ℝ}
    (_hν : 0 < ν) (_hμ : 0 < μ) :
    MapsTo (fun p : ℝ × ℝ => (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ))
      openStrip (openStripOn g.a g.b) := by
  intro p hp
  obtain ⟨hl, hr⟩ := fromUnit_endpoints g.hab
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · have hlt := fromUnit_strictMono g.hab hp.1.1
    rw [hl] at hlt
    exact hlt
  · have hlt := fromUnit_strictMono g.hab hp.1.2
    rw [hr] at hlt
    exact hlt

private lemma stripSupNormOn_affine (g : GeneralIntervalGeom) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) {f fu : Function2} {c : ℝ}
    (hc : 0 ≤ c) (S T : Set (ℝ × ℝ))
    (hforward : MapsTo (fun p : ℝ × ℝ =>
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)) S T)
    (hinverse : MapsTo (fun p : ℝ × ℝ =>
      (fromUnitInterval g.a g.b p.1, p.2 / timeScale g ν μ)) T S)
    (hpoint : ∀ p ∈ S, f p.1 p.2 = c * fu (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)) :
    stripSupNormOn f S = c * Rev129PeriodicTransmission.stripSupNorm fu T := by
  have hα := (timeScale_pos g hν hμ).ne'
  have himage : (fun p : ℝ × ℝ => |f p.1 p.2|) '' S =
      c • ((fun p : ℝ × ℝ => |fu p.1 p.2|) '' T) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨|fu (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)|, ?_, ?_⟩
      · exact ⟨_, hforward hp, rfl⟩
      · change c * |fu (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2)| = |f p.1 p.2|
        rw [hpoint p hp, abs_mul, abs_of_nonneg hc]
    · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
      let p : ℝ × ℝ := (fromUnitInterval g.a g.b q.1, q.2 / timeScale g ν μ)
      have hp : p ∈ S := hinverse hq
      have ht : timeScale g ν μ * (q.2 / timeScale g ν μ) = q.2 := by field_simp
      refine ⟨p, hp, ?_⟩
      change |f p.1 p.2| = c * |fu q.1 q.2|
      rw [hpoint p hp, show toUnitInterval g.a g.b p.1 = q.1 by exact toUnit_fromUnit g.hab q.1,
        ht, abs_mul, abs_of_nonneg hc]
  unfold stripSupNormOn Rev129PeriodicTransmission.stripSupNorm
  rw [himage, Real.sSup_smul_of_nonneg hc]
  rfl

private lemma unit_affineLift (g : GeneralIntervalGeom) (ν μ : ℝ) (ga gb : ℝ → ℝ)
    (hα0 : timeScale g ν μ ≠ 0) (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.affineLift (unitEquationData g ν μ ga gb)
        (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      affineLiftOn g ga gb p.1 p.2 := by
  have ht : timeScale g ν μ * p.2 / timeScale g ν μ = p.2 := by field_simp
  simp only [Rev129PeriodicTransmission.affineLift, affineLiftOn, unitEquationData, ht]
  dsimp [toUnitInterval]
  field_simp [sub_ne_zero.mpr g.hab.ne', sub_ne_zero.mpr g.hab.ne]
  ring

private lemma unit_affineLiftDx (g : GeneralIntervalGeom) (ν μ : ℝ) (ga gb : ℝ → ℝ)
    (hα0 : timeScale g ν μ ≠ 0) (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.affineLiftDx (unitEquationData g ν μ ga gb)
        (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      (unitScale g.a g.b)⁻¹ * affineLiftDxOn g ga gb p.1 p.2 := by
  have ht : timeScale g ν μ * p.2 / timeScale g ν μ = p.2 := by field_simp
  simp only [Rev129PeriodicTransmission.affineLiftDx, affineLiftDxOn, unitEquationData, ht,
    unitScale_inv_eq]
  field_simp [sub_ne_zero.mpr g.hab.ne']

lemma deriv_unit_boundary {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {α τ : ℝ} :
    deriv (fun σ => f (σ / α)) τ = α⁻¹ * deriv f (τ / α) := by
  have hdf : HasDerivAt f (deriv f (τ / α)) (τ / α) :=
    (hf.differentiable (by norm_num) _).hasDerivAt
  have ht : HasDerivAt (fun σ : ℝ => σ / α) (1 / α) τ := (hasDerivAt_id τ).div_const α
  exact ((hdf.comp τ ht).deriv).trans (by ring)

private lemma unit_affineLiftDt (g : GeneralIntervalGeom) (ν μ : ℝ)
    {ga gb : ℝ → ℝ} (hga : ContDiff ℝ 2 ga) (hgb : ContDiff ℝ 2 gb) (p : ℝ × ℝ) :
    Rev129PeriodicTransmission.affineLiftDt (unitEquationData g ν μ ga gb)
        (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      (timeScale g ν μ)⁻¹ * affineLiftDtOn g ga gb p.1 p.2 := by
  by_cases hα0 : timeScale g ν μ = 0
  · simp [Rev129PeriodicTransmission.affineLiftDt, affineLiftDtOn, unitEquationData, hα0]
  · have ht : timeScale g ν μ * p.2 / timeScale g ν μ = p.2 := by field_simp
    simp only [Rev129PeriodicTransmission.affineLiftDt, affineLiftDtOn, unitEquationData,
      deriv_unit_boundary hga, deriv_unit_boundary hgb, ht]
    dsimp [toUnitInterval]
    field_simp [sub_ne_zero.mpr g.hab.ne']
    ring

private lemma affineRHS_pullback (g : GeneralIntervalGeom) {ν μ lam : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hga : ContDiff ℝ 2 ga) (hgb : ContDiff ℝ 2 gb)
    (p : ℝ × ℝ) :
    affineLiftRHSOn g ν μ bm bp hm hp ga gb lam p.1 p.2 =
      ν * unitScale g.a g.b ^ 2 *
        Rev129PeriodicTransmission.affineLiftRHS (unitEquationData g ν μ ga gb)
          (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
          (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
          (lam / (ν * unitScale g.a g.b ^ 2))
          (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
  have hs := unitScale_pos g
  have hα := timeScale_pos g hν hμ
  have ht : timeScale g ν μ * p.2 / timeScale g ν μ = p.2 := by field_simp
  have hb : Rev129PeriodicTransmission.combinedSide (unitEquationData g ν μ ga gb).x0
      (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
      (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      (ν * unitScale g.a g.b)⁻¹ * combinedSideOn g bm bp p.1 p.2 := by
    exact (unit_combinedDrift g ν μ bm bp
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)).trans (by rw [fromUnit_toUnit g.hab, ht])
  have hh : Rev129PeriodicTransmission.combinedSide (unitEquationData g ν μ ga gb).x0
      (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
      (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) =
      (ν * unitScale g.a g.b ^ 2)⁻¹ * combinedSideOn g hm hp p.1 p.2 := by
    exact (unit_combinedSource g ν μ hm hp
      (toUnitInterval g.a g.b p.1, timeScale g ν μ * p.2)).trans (by rw [fromUnit_toUnit g.hab, ht])
  rw [Rev129PeriodicTransmission.affineLiftRHS, hb, hh,
    unit_affineLift g ν μ ga gb hα.ne', unit_affineLiftDx g ν μ ga gb hα.ne',
    unit_affineLiftDt g ν μ hga hgb]
  dsimp [affineLiftRHSOn]
  field_simp [hν.ne', hμ.ne', hs.ne', hα.ne']
  dsimp [timeScale]
  field_simp [hμ.ne']

/-! ### Existence, exact gradient estimate, and uniqueness -/

theorem existsUnique_linearPeriodic {g : GeneralIntervalGeom} {ν μ : ℝ}
    {bm bp hm hp : Function2} {ga gb : ℝ → ℝ} {Bdr lam : ℝ}
    (hdata : GeneralLinData g bm bp hm hp ga gb Bdr)
    (hν : 0 < ν) (hμ : 0 < μ) (hlam : 0 < lam)
    (hthreshold : 2 * Bdr ≤ Real.sqrt (ν * lam)) :
    ∃ u : Function2,
      GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u ∧
      GeneralGradEstimate g ν μ bm bp hm hp ga gb Bdr lam u ∧
      ∀ w : Function2, GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb w →
        Set.EqOn (Function.uncurry w) (Function.uncurry u) (stripOn g.a g.b) := by
  have hs := unitScale_pos g
  have hα := timeScale_pos g hν hμ
  have hunit := unitLinData hdata hν hμ
  have hlamu : 0 < lam / (ν * unitScale g.a g.b ^ 2) :=
    div_pos hlam (mul_pos hν (sq_pos_of_pos hs))
  have hthu : 2 * (Bdr / (ν * unitScale g.a g.b)) ≤
      Real.sqrt (lam / (ν * unitScale g.a g.b ^ 2)) :=
    (scaled_threshold_iff g hν hμ hlam).mpr hthreshold
  obtain ⟨v, hv, hgrad, _⟩ := Rev129PeriodicTransmission.d2_complete.solve_unique
    (unitEquationData g ν μ ga gb) (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
    (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
    (Bdr / (ν * unitScale g.a g.b)) (lam / (ν * unitScale g.a g.b ^ 2))
    hunit hlamu hthu
  let u : Function2 := pulledSolution g ν μ v
  have hu : GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u :=
    pulledSolution_periodic_original hν hμ hv
  have hdxSup : stripSupNormOn (dx u) (openStripOn g.a g.b) =
      unitScale g.a g.b * Rev129PeriodicTransmission.stripSupNorm (dx v) openStrip := by
    exact stripSupNormOn_affine g hν hμ hs.le _ _
      (unitForward_maps_open g ν μ) (unitInverse_maps_open g hν hμ)
      (pulledSolution_dx hv)
  have hliftDx : ∀ p : ℝ × ℝ, affineLiftDxOn g ga gb p.1 p.2 =
      unitScale g.a g.b * Rev129PeriodicTransmission.affineLiftDx (unitEquationData g ν μ ga gb)
        (toUnitInterval g.a g.b p.1) (timeScale g ν μ * p.2) := by
    intro p
    rw [unit_affineLiftDx g ν μ ga gb hα.ne']
    field_simp [hs.ne']
  have hliftSup : stripSupNormOn (affineLiftDxOn g ga gb) (stripOn g.a g.b) =
      unitScale g.a g.b * Rev129PeriodicTransmission.stripSupNorm
        (Rev129PeriodicTransmission.affineLiftDx (unitEquationData g ν μ ga gb)) closedStrip := by
    exact stripSupNormOn_affine g hν hμ hs.le _ _
      (unitForward_maps_strip g ν μ) (unitInverse_maps_strip g ν μ) (fun p _ => hliftDx p)
  have hRHSSup : stripSupNormOn (affineLiftRHSOn g ν μ bm bp hm hp ga gb lam) (stripOn g.a g.b) =
      ν * unitScale g.a g.b ^ 2 * Rev129PeriodicTransmission.stripSupNorm
        (Rev129PeriodicTransmission.affineLiftRHS (unitEquationData g ν μ ga gb)
          (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
          (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
          (lam / (ν * unitScale g.a g.b ^ 2))) closedStrip := by
    exact stripSupNormOn_affine g hν hμ (mul_nonneg hν.le (sq_nonneg _)) _ _
      (unitForward_maps_strip g ν μ) (unitInverse_maps_strip g ν μ)
      (fun p _ => affineRHS_pullback g hν hμ hdata.ga_c2 hdata.gb_c2 p)
  have hsqrt : 0 < Real.sqrt (ν * lam) := Real.sqrt_pos.mpr (mul_pos hν hlam)
  have hden : 0 < Real.sqrt (ν * lam) - Bdr := by
    linarith [hdata.Bdr_nonneg]
  have hR : (ν * unitScale g.a g.b ^ 2 * Rev129PeriodicTransmission.stripSupNorm
        (Rev129PeriodicTransmission.affineLiftRHS (unitEquationData g ν μ ga gb)
          (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
          (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
          (lam / (ν * unitScale g.a g.b ^ 2))) closedStrip) /
        (Real.sqrt (ν * lam) - Bdr) =
      unitScale g.a g.b * (Rev129PeriodicTransmission.stripSupNorm
        (Rev129PeriodicTransmission.affineLiftRHS (unitEquationData g ν μ ga gb)
          (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
          (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
          (lam / (ν * unitScale g.a g.b ^ 2))) closedStrip /
        (Real.sqrt (lam / (ν * unitScale g.a g.b ^ 2)) - Bdr / (ν * unitScale g.a g.b))) := by
    rw [scaled_sqrt g hν hμ hlam]
    field_simp [hν.ne', hs.ne', hden.ne']
  refine ⟨u, hu, ?_, ?_⟩
  · rw [GeneralGradEstimate, hdxSup, hliftSup, hRHSSup, hR]
    have hg := mul_le_mul_of_nonneg_left hgrad hs.le
    calc
      unitScale g.a g.b * Rev129PeriodicTransmission.stripSupNorm (dx v) openStrip ≤
          unitScale g.a g.b * (Rev129PeriodicTransmission.stripSupNorm
              (Rev129PeriodicTransmission.affineLiftDx (unitEquationData g ν μ ga gb)) closedStrip +
            Rev129PeriodicTransmission.stripSupNorm
              (Rev129PeriodicTransmission.affineLiftRHS (unitEquationData g ν μ ga gb)
                (unitDriftOn g ν μ bm) (unitDriftOn g ν μ bp)
                (unitSourceOn g ν μ hm) (unitSourceOn g ν μ hp)
                (lam / (ν * unitScale g.a g.b ^ 2))) closedStrip /
              (Real.sqrt (lam / (ν * unitScale g.a g.b ^ 2)) -
                Bdr / (ν * unitScale g.a g.b))) := hg
      _ = _ := by ring
  · intro w hw
    have hdrift : PeriodicDriftBoundOn g bm bp :=
      ⟨Bdr, hdata.Bdr_nonneg, hdata.bm_bound, hdata.bp_bound⟩
    exact linearPeriodic_eqOn hdata.x0_c1 hν hμ hlam hdrift hw hu

theorem linearPeriodicExistence : LinearPeriodicExistenceResult := by
  constructor
  intro g ν μ bm bp hm hp ga gb Bdr lam hdata hν hμ hlam hthreshold
  exact existsUnique_linearPeriodic hdata hν hμ hlam hthreshold

end SingularPerturbation.ReactionDiffusion.LinearPeriodic
