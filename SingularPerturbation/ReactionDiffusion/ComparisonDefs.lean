/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.GeometryAndScaling

/-! Generic two-region comparison contracts on an arbitrary bounded interval. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularPerturbation.ReactionDiffusion
open scoped Topology Interval ContDiff

namespace SingularPerturbation.ReactionDiffusion.Comparison

abbrev Function2 := ℝ → ℝ → ℝ

def futureClosedOn (a b τ : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Ici τ

def futureOpenOn (τ : ℝ) : Set (ℝ × ℝ) := {p | τ < p.2}

noncomputable def generalLinearOp (ν μ : ℝ) (b c w : Function2) (x t : ℝ) : ℝ :=
  ν * dxx w x t - μ * dt w x t - b x t * dx w x t - c x t * w x t

noncomputable def interfaceJumpOn (x0 : ℝ → ℝ) (w : Function2) (t : ℝ) : ℝ :=
  derivWithin (fun x => w x t) (Ioi (x0 t)) (x0 t) -
    derivWithin (fun x => w x t) (Iio (x0 t)) (x0 t)

structure GeneralSpatialClassOn (w : Function2) (S : Set (ℝ × ℝ)) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S
  has_dx : ∀ p ∈ S, HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1
  continuous_dx : ContinuousOn (fun p : ℝ × ℝ => dx w p.1 p.2) S

structure GeneralParabolicClassOn (w : Function2) (S : Set (ℝ × ℝ)) : Prop
    extends GeneralSpatialClassOn w S where
  has_dxx : ∀ p ∈ S, HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1
  has_dt : ∀ p ∈ S, HasDerivAt (fun t => w p.1 t) (dt w p.1 p.2) p.2
  continuous_dxx : ContinuousOn (fun p : ℝ × ℝ => dxx w p.1 p.2) S
  continuous_dt : ContinuousOn (fun p : ℝ × ℝ => dt w p.1 p.2) S

structure FutureTracesOn (x0 : ℝ → ℝ) (times : Set ℝ) (w : Function2) : Prop where
  left : ∀ t ∈ times, HasDerivWithinAt (fun x => w x t)
    (derivWithin (fun x => w x t) (Iio (x0 t)) (x0 t)) (Iio (x0 t)) (x0 t)
  right : ∀ t ∈ times, HasDerivWithinAt (fun x => w x t)
    (derivWithin (fun x => w x t) (Ioi (x0 t)) (x0 t)) (Ioi (x0 t)) (x0 t)

structure IBClassOn (g : GeneralIntervalGeom) (τ : ℝ) (w : Function2) : Prop where
  continuous : ContinuousOn (Function.uncurry w) (futureClosedOn g.a g.b τ)
  parabolic_m : GeneralParabolicClassOn w (leftOpenOn g.a g.x0 ∩ futureOpenOn τ)
  parabolic_p : GeneralParabolicClassOn w (rightOpenOn g.b g.x0 ∩ futureOpenOn τ)
  traces : FutureTracesOn g.x0 (Ioi τ) w

structure PeriodicClassOn (g : GeneralIntervalGeom) (w : Function2) : Prop where
  continuous : ContinuousOn (Function.uncurry w) (stripOn g.a g.b)
  parabolic_m : GeneralParabolicClassOn w (leftOpenOn g.a g.x0)
  parabolic_p : GeneralParabolicClassOn w (rightOpenOn g.b g.x0)
  traces : FutureTracesOn g.x0 univ w
  periodic : ∀ x ∈ Icc g.a g.b, ∀ t : ℝ, w x (t + g.T) = w x t

def NegativeJumpOn (x0 : ℝ → ℝ) (w : Function2) (times : Set ℝ) : Prop :=
  ∀ t ∈ times, w (x0 t) t < 0 → interfaceJumpOn x0 w t ≤ 0

def FiniteHorizonBoundsOn (g : GeneralIntervalGeom) (τ : ℝ)
    (bm bp cm cp : Function2) : Prop :=
  ∀ S : ℝ, τ < S → ∃ M ≥ 0,
    (∀ p ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, p.2 ≤ S →
      |bm p.1 p.2| ≤ M ∧ -M ≤ cm p.1 p.2) ∧
    (∀ p ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, p.2 ≤ S →
      |bp p.1 p.2| ≤ M ∧ -M ≤ cp p.1 p.2)

def PeriodicDriftBoundOn (g : GeneralIntervalGeom) (bm bp : Function2) : Prop :=
  ∃ M ≥ 0,
    (∀ p ∈ leftOpenOn g.a g.x0, |bm p.1 p.2| ≤ M) ∧
    (∀ p ∈ rightOpenOn g.b g.x0, |bp p.1 p.2| ≤ M)

def PositiveZeroOrderOn (g : GeneralIntervalGeom) (cm cp : Function2) : Prop :=
  ∃ γ > 0,
    (∀ p ∈ leftOpenOn g.a g.x0, γ ≤ cm p.1 p.2) ∧
    (∀ p ∈ rightOpenOn g.b g.x0, γ ≤ cp p.1 p.2)

structure PeriodicWeightOn (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp cm cp θ : Function2) : Prop where
  regular : PeriodicClassOn g θ
  positive : ∃ m > 0, ∀ p ∈ stripOn g.a g.b, m ≤ θ p.1 p.2
  spatial_bound : ∃ K ≥ 0, ∀ p ∈ leftOpenOn g.a g.x0 ∪ rightOpenOn g.b g.x0,
    |dx θ p.1 p.2| ≤ K
  jump : ∀ t : ℝ, interfaceJumpOn g.x0 θ t ≤ 0
  coercive : ∃ γ > 0,
    (∀ p ∈ leftOpenOn g.a g.x0,
      generalLinearOp ν μ bm cm θ p.1 p.2 ≤ -γ * θ p.1 p.2) ∧
    (∀ p ∈ rightOpenOn g.b g.x0,
      generalLinearOp ν μ bp cp θ p.1 p.2 ≤ -γ * θ p.1 p.2)

def sideOpenOn (a b : ℝ) (x0 : ℝ → ℝ) (side : Side) : Set (ℝ × ℝ) :=
  match side with
  | .minus => leftOpenOn a x0
  | .plus => rightOpenOn b x0

def StateRangeOn (P : GeneralRDAProblem) (u : Function2) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, u p.1 p.2 ∈ Icc P.lo P.hi

noncomputable def stateMeanOn (P : GeneralRDAProblem)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ) (lo hi : Function2) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    derivWithin (fun z => F z x t e) (Icc P.lo P.hi)
      (lo x t + s * (hi x t - lo x t))

/-- Closed physical side of a moving interface. -/
def sideClosedOn (a b : ℝ) (x0 : ℝ → ℝ) (side : Side) : Set (ℝ × ℝ) :=
  match side with
  | .minus => leftClosedOn a x0
  | .plus => rightClosedOn b x0

noncomputable def driftOn (P : GeneralRDAProblem) (side : Side) (e : ℝ)
    (u : Function2) : Function2 :=
  fun x t => e ^ P.advPow * P.A side (u x t) x t e

noncomputable def secantZeroOn (P : GeneralRDAProblem) (side : Side) (e : ℝ)
    (lo hi ref : Function2) : Function2 :=
  fun x t => e ^ P.advPow * stateMeanOn P (P.A side) e lo hi x t * dx ref x t +
    stateMeanOn P (P.f side) e lo hi x t

/-- Minimal coefficient regularity for state-segment linearization and comparison.
Bounds are uniform on each physical closed side; no equation-specific data appear. -/
structure GeneralCoeffRegularity (P : GeneralRDAProblem) (e : ℝ) : Prop where
  x0_c1 : ContDiff ℝ 1 P.x0
  state_deriv : ∀ side x t, (x,t) ∈ sideClosedOn P.a P.b P.x0 side →
    ∀ z ∈ Icc P.lo P.hi,
      HasDerivWithinAt (fun v => P.A side v x t e)
        (derivWithin (fun v => P.A side v x t e) (Icc P.lo P.hi) z) (Icc P.lo P.hi) z ∧
      HasDerivWithinAt (fun v => P.f side v x t e)
        (derivWithin (fun v => P.f side v x t e) (Icc P.lo P.hi) z) (Icc P.lo P.hi) z
  state_deriv_continuous : ∀ side x t, (x,t) ∈ sideClosedOn P.a P.b P.x0 side →
    ContinuousOn (derivWithin (fun v => P.A side v x t e) (Icc P.lo P.hi)) (Icc P.lo P.hi) ∧
    ContinuousOn (derivWithin (fun v => P.f side v x t e) (Icc P.lo P.hi)) (Icc P.lo P.hi)
  bounded : ∃ C ≥ 0, ∀ side x t z, (x,t) ∈ sideClosedOn P.a P.b P.x0 side →
    z ∈ Icc P.lo P.hi →
      |P.A side z x t e| ≤ C ∧ |P.f side z x t e| ≤ C ∧
      |derivWithin (fun v => P.A side v x t e) (Icc P.lo P.hi) z| ≤ C ∧
      |derivWithin (fun v => P.f side v x t e) (Icc P.lo P.hi) z| ≤ C

def FiniteHorizonGradientBoundOn (g : GeneralIntervalGeom) (τ : ℝ) (v : Function2) : Prop :=
  ∀ S : ℝ, τ < S → ∃ K ≥ 0,
    ∀ p ∈ (leftOpenOn g.a g.x0 ∪ rightOpenOn g.b g.x0) ∩ futureOpenOn τ, p.2 ≤ S →
      |dx v p.1 p.2| ≤ K

def BarrierGradientBoundOn (g : GeneralIntervalGeom) (α β : Function2) : Prop :=
  ∃ K ≥ 0, ∀ p ∈ leftOpenOn g.a g.x0 ∪ rightOpenOn g.b g.x0,
    |dx α p.1 p.2| ≤ K ∧ |dx β p.1 p.2| ≤ K

structure GeneralOrderedBarrierPair (P : GeneralRDAProblem) (e : ℝ)
    (α β : Function2) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < e
  continuous_lower : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) (stripOn P.a P.b)
  continuous_upper : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) (stripOn P.a P.b)
  range_lower : StateRangeOn P α (stripOn P.a P.b)
  range_upper : StateRangeOn P β (stripOn P.a P.b)
  periodic_lower : ∀ x ∈ Icc P.a P.b, Function.Periodic (α x) P.T
  periodic_upper : ∀ x ∈ Icc P.a P.b, Function.Periodic (β x) P.T
  parabolic_lower : ∀ side, GeneralParabolicClassOn α (sideOpenOn P.a P.b P.x0 side)
  parabolic_upper : ∀ side, GeneralParabolicClassOn β (sideOpenOn P.a P.b P.x0 side)
  traces_lower : FutureTracesOn P.x0 univ α
  traces_upper : FutureTracesOn P.x0 univ β
  order : ∀ p ∈ stripOn P.a P.b, α p.1 p.2 ≤ β p.1 p.2
  residual : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
    0 ≤ rdaResidual P side e α p.1 p.2 ∧ rdaResidual P side e β p.1 p.2 ≤ 0
  boundary : ∀ t : ℝ,
    (α P.a t ≤ P.ga t ∧ P.ga t ≤ β P.a t) ∧
    (α P.b t ≤ P.gb t ∧ P.gb t ≤ β P.b t)
  jumps : ∀ t : ℝ, 0 ≤ interfaceJumpOn P.x0 α t ∧ interfaceJumpOn P.x0 β t ≤ 0

structure GeneralIBSolutionAt (P : GeneralRDAProblem) (e τ : ℝ)
    (u0 : ℝ → ℝ) (u : Function2) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < e
  regular : IBClassOn geometry.geom τ u
  interface_jump : ∀ t ∈ Ioi τ, interfaceJumpOn P.x0 u t = 0
  range : StateRangeOn P u (futureClosedOn P.a P.b τ)
  equation : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ →
    rdaResidual P side e u p.1 p.2 = 0
  initial : ∀ x ∈ Icc P.a P.b, u x τ = u0 x
  boundary : ∀ t : ℝ, τ ≤ t → u P.a t = P.ga t ∧ u P.b t = P.gb t

structure GeneralPeriodicSolution (P : GeneralRDAProblem) (e : ℝ)
    (u : Function2) : Prop where
  geometry : GoodGeometry P
  eps_pos : 0 < e
  regular : PeriodicClassOn geometry.geom u
  interface_jump : ∀ t : ℝ, interfaceJumpOn P.x0 u t = 0
  range : StateRangeOn P u (stripOn P.a P.b)
  equation : ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
    rdaResidual P side e u p.1 p.2 = 0
  boundary : ∀ t : ℝ, u P.a t = P.ga t ∧ u P.b t = P.gb t

def GeneralStrictResidualBudget (P : GeneralRDAProblem) (m : ℕ) (e : ℝ)
    (α β : Function2) : Prop :=
  ∃ c > 0, ∃ C ≥ 0, ∃ Rα Rβ : Side → Function2,
    C * e ≤ c / 2 ∧
    ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
      c ≤ Rα side p.1 p.2 ∧ c ≤ Rβ side p.1 p.2 ∧
      |rdaResidual P side e α p.1 p.2 - e ^ m * Rα side p.1 p.2| ≤ C * e ^ (m + 1) ∧
      |rdaResidual P side e β p.1 p.2 + e ^ m * Rβ side p.1 p.2| ≤ C * e ^ (m + 1)

structure NonlinearComparisonResult : Prop where
  ib_weak : ∀ (g : GeneralIntervalGeom) (ν μ τ : ℝ) (bm bp cm cp w : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    IBClassOn g τ w → FiniteHorizonBoundsOn g τ bm bp cm cp →
    NegativeJumpOn g.x0 w (Ioi τ) →
    (∀ x ∈ Icc g.a g.b, 0 ≤ w x τ) →
    (∀ t : ℝ, τ ≤ t → 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ,
      generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ,
      generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ futureClosedOn g.a g.b τ, 0 ≤ w p.1 p.2

  periodic_damped : ∀ (g : GeneralIntervalGeom) (ν μ : ℝ) (bm bp cm cp w : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    PeriodicClassOn g w → PeriodicDriftBoundOn g bm bp → PositiveZeroOrderOn g cm cp →
    NegativeJumpOn g.x0 w univ →
    (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2

  periodic_weighted : ∀ (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp cm cp w θ : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    PeriodicClassOn g w → PeriodicDriftBoundOn g bm bp →
    PeriodicWeightOn g ν μ bm bp cm cp θ → NegativeJumpOn g.x0 w univ →
    (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2

  ib_nonlinear_weak : ∀ (P : GeneralRDAProblem) (hP : GoodGeometry P)
    (e τ : ℝ) (lo hi : Function2), 0 < e → GeneralCoeffRegularity P e →
    IBClassOn hP.geom τ lo → IBClassOn hP.geom τ hi →
    StateRangeOn P lo (futureClosedOn P.a P.b τ) →
    StateRangeOn P hi (futureClosedOn P.a P.b τ) →
    (FiniteHorizonGradientBoundOn hP.geom τ lo ∨ FiniteHorizonGradientBoundOn hP.geom τ hi) →
    NegativeJumpOn P.x0 (fun x t => hi x t - lo x t) (Ioi τ) →
    (∀ x ∈ Icc P.a P.b, lo x τ ≤ hi x τ) →
    (∀ t : ℝ, τ ≤ t → lo P.a t ≤ hi P.a t ∧ lo P.b t ≤ hi P.b t) →
    (∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side ∩ futureOpenOn τ →
      rdaResidual P side e hi p.1 p.2 ≤ rdaResidual P side e lo p.1 p.2) →
    ∀ p ∈ futureClosedOn P.a P.b τ, lo p.1 p.2 ≤ hi p.1 p.2

  ib_barrier_enclosure : ∀ (P : GeneralRDAProblem) (e τ : ℝ)
    (u0 : ℝ → ℝ) (u α β : Function2),
    GeneralCoeffRegularity P e →
    (hpair : GeneralOrderedBarrierPair P e α β) → (hsol : GeneralIBSolutionAt P e τ u0 u) →
    BarrierGradientBoundOn hpair.geometry.geom α β →
    (∀ x ∈ Icc P.a P.b, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    ∀ p ∈ futureClosedOn P.a P.b τ, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2

  periodic_barrier_enclosure : ∀ (P : GeneralRDAProblem) (e : ℝ)
    (u α β θlo θhi : Function2),
    GeneralCoeffRegularity P e →
    (hpair : GeneralOrderedBarrierPair P e α β) → (hsol : GeneralPeriodicSolution P e u) →
    PeriodicWeightOn hpair.geometry.geom (e ^ P.diffPow) (e ^ P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e α u α) (secantZeroOn P .plus e α u α) θlo →
    PeriodicWeightOn hsol.geometry.geom (e ^ P.diffPow) (e ^ P.timePow)
      (driftOn P .minus e u) (driftOn P .plus e u)
      (secantZeroOn P .minus e u β β) (secantZeroOn P .plus e u β β) θhi →
    ∀ p ∈ stripOn P.a P.b, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2

  strict_budget_signs : ∀ (P : GeneralRDAProblem) (m : ℕ) (e : ℝ) (α β : Function2),
    0 < e → GeneralStrictResidualBudget P m e α β →
    ∀ side p, p ∈ sideOpenOn P.a P.b P.x0 side →
      0 < rdaResidual P side e α p.1 p.2 ∧ rdaResidual P side e β p.1 p.2 < 0

end SingularPerturbation.ReactionDiffusion.Comparison
