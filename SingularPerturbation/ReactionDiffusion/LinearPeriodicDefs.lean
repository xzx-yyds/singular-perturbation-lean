/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.ComparisonDefs

/-! General one-dimensional linear periodic transmission on an arbitrary interval. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularPerturbation.ReactionDiffusion SingularPerturbation.ReactionDiffusion.Comparison
open scoped Topology Interval ContDiff Classical

namespace SingularPerturbation.ReactionDiffusion.LinearPeriodic

abbrev Function2 := SingularPerturbation.ReactionDiffusion.Comparison.Function2

def openStripOn (a b : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ (univ : Set ℝ)

noncomputable def combinedSideOn (g : GeneralIntervalGeom) (fm fp : Function2) : Function2 :=
  fun x t =>
    if (x, t) ∈ leftOpenOn g.a g.x0 then fm x t
    else if (x, t) ∈ rightOpenOn g.b g.x0 then fp x t
    else 0

noncomputable def parabolicDistOn (p q : ℝ × ℝ) : ℝ :=
  |p.1 - q.1| + Real.sqrt |p.2 - q.2|

def ParabolicHolderOn (f : Function2) (η : ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ L ≥ 0, ∀ p ∈ S, ∀ q ∈ S,
    |f p.1 p.2 - f q.1 q.2| ≤ L * (parabolicDistOn p q) ^ η

noncomputable def stripSupNormOn (f : Function2) (S : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun p : ℝ × ℝ => |f p.1 p.2|) '' S)

noncomputable def affineLiftOn (g : GeneralIntervalGeom) (ga gb : ℝ → ℝ) : Function2 :=
  fun x t => ((g.b - x) * ga t + (x - g.a) * gb t) / (g.b - g.a)

noncomputable def affineLiftDxOn (g : GeneralIntervalGeom) (ga gb : ℝ → ℝ) : Function2 :=
  fun _ t => (gb t - ga t) / (g.b - g.a)

noncomputable def affineLiftDtOn (g : GeneralIntervalGeom) (ga gb : ℝ → ℝ) : Function2 :=
  fun x t => ((g.b - x) * deriv ga t + (x - g.a) * deriv gb t) / (g.b - g.a)

noncomputable def affineLiftRHSOn (g : GeneralIntervalGeom) (_ν μ : ℝ)
    (bm bp hm hp : Function2) (ga gb : ℝ → ℝ) (lam : ℝ) : Function2 :=
  fun x t =>
    combinedSideOn g hm hp x t - μ * affineLiftDtOn g ga gb x t -
      combinedSideOn g bm bp x t * affineLiftDxOn g ga gb x t -
      lam * affineLiftOn g ga gb x t

/-- Measurable bounded periodic data on a general moving strip. -/
structure GeneralLinMeasData (g : GeneralIntervalGeom)
    (bm bp hm hp : Function2) (ga gb : ℝ → ℝ) (Bdr : ℝ) : Prop where
  x0_c1 : ContDiff ℝ 1 g.x0
  ga_c2 : ContDiff ℝ 2 ga
  gb_c2 : ContDiff ℝ 2 gb
  ga_periodic : ∀ t, ga (t + g.T) = ga t
  gb_periodic : ∀ t, gb (t + g.T) = gb t
  bm_periodic : ∀ p ∈ leftOpenOn g.a g.x0, bm p.1 (p.2 + g.T) = bm p.1 p.2
  bp_periodic : ∀ p ∈ rightOpenOn g.b g.x0, bp p.1 (p.2 + g.T) = bp p.1 p.2
  hm_periodic : ∀ p ∈ leftOpenOn g.a g.x0, hm p.1 (p.2 + g.T) = hm p.1 p.2
  hp_periodic : ∀ p ∈ rightOpenOn g.b g.x0, hp p.1 (p.2 + g.T) = hp p.1 p.2
  b_meas : AEStronglyMeasurable (Function.uncurry (combinedSideOn g bm bp))
    (volume.restrict (stripOn g.a g.b))
  h_meas : AEStronglyMeasurable (Function.uncurry (combinedSideOn g hm hp))
    (volume.restrict (stripOn g.a g.b))
  Bdr_nonneg : 0 ≤ Bdr
  bm_bound : ∀ p ∈ leftOpenOn g.a g.x0, |bm p.1 p.2| ≤ Bdr
  bp_bound : ∀ p ∈ rightOpenOn g.b g.x0, |bp p.1 p.2| ≤ Bdr
  h_bound : ∃ Mh ≥ 0,
    (∀ p ∈ leftOpenOn g.a g.x0, |hm p.1 p.2| ≤ Mh) ∧
    (∀ p ∈ rightOpenOn g.b g.x0, |hp p.1 p.2| ≤ Mh)

/-- The same data with a common interior parabolic Hölder exponent on both sides. -/
structure GeneralLinData (g : GeneralIntervalGeom)
    (bm bp hm hp : Function2) (ga gb : ℝ → ℝ) (Bdr : ℝ) : Prop
    extends GeneralLinMeasData g bm bp hm hp ga gb Bdr where
  local_holder : ∃ η ∈ Ioo (0 : ℝ) 1,
    ∀ a₁ a₂ t₁ t₂ : ℝ, a₁ ≤ a₂ → t₁ ≤ t₂ →
      (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftOpenOn g.a g.x0 →
        ParabolicHolderOn bm η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) ∧
        ParabolicHolderOn hm η (Icc a₁ a₂ ×ˢ Icc t₁ t₂)) ∧
      (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightOpenOn g.b g.x0 →
        ParabolicHolderOn bp η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) ∧
        ParabolicHolderOn hp η (Icc a₁ a₂ ×ˢ Icc t₁ t₂))

/-- Classical periodic transmission solutions with a spatial derivative across the interface. -/
structure GeneralLinPeriodic (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp hm hp : Function2) (lam : ℝ) (ga gb : ℝ → ℝ) (u : Function2) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (stripOn g.a g.b)
  periodic : ∀ x ∈ Icc g.a g.b, ∀ t, u x (t + g.T) = u x t
  spatial : GeneralSpatialClassOn u (openStripOn g.a g.b)
  parabolic_m : GeneralParabolicClassOn u (leftOpenOn g.a g.x0)
  parabolic_p : GeneralParabolicClassOn u (rightOpenOn g.b g.x0)
  equation_m : ∀ p ∈ leftOpenOn g.a g.x0,
    μ * dt u p.1 p.2 - ν * dxx u p.1 p.2 + bm p.1 p.2 * dx u p.1 p.2 +
      lam * u p.1 p.2 = hm p.1 p.2
  equation_p : ∀ p ∈ rightOpenOn g.b g.x0,
    μ * dt u p.1 p.2 - ν * dxx u p.1 p.2 + bp p.1 p.2 * dx u p.1 p.2 +
      lam * u p.1 p.2 = hp p.1 p.2
  boundary_m : ∀ t, u g.a t = ga t
  boundary_p : ∀ t, u g.b t = gb t

def GeneralGradEstimate (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp hm hp : Function2) (ga gb : ℝ → ℝ) (Bdr lam : ℝ) (u : Function2) : Prop :=
  stripSupNormOn (dx u) (openStripOn g.a g.b) ≤
    stripSupNormOn (affineLiftDxOn g ga gb) (stripOn g.a g.b) +
      stripSupNormOn (affineLiftRHSOn g ν μ bm bp hm hp ga gb lam) (stripOn g.a g.b) /
        (Real.sqrt (ν * lam) - Bdr)

structure LinearPeriodicExistenceResult : Prop where
  solve_unique : ∀ (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp hm hp : Function2) (ga gb : ℝ → ℝ) (Bdr lam : ℝ),
    GeneralLinData g bm bp hm hp ga gb Bdr → 0 < ν → 0 < μ → 0 < lam →
    2 * Bdr ≤ Real.sqrt (ν * lam) →
    ∃ u : Function2,
      GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb u ∧
      GeneralGradEstimate g ν μ bm bp hm hp ga gb Bdr lam u ∧
      ∀ w : Function2, GeneralLinPeriodic g ν μ bm bp hm hp lam ga gb w →
        Set.EqOn (Function.uncurry w) (Function.uncurry u) (stripOn g.a g.b)

end SingularPerturbation.ReactionDiffusion.LinearPeriodic
