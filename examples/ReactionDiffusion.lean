/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion

open Set MeasureTheory
open SingularPerturbation.ReactionDiffusion
open SingularPerturbation.ReactionDiffusion.LinearPeriodic

private def geom : GeneralIntervalGeom where
  a := 0
  b := 2
  T := 1
  x0 := fun _ => 1
  hab := by norm_num
  hT := by norm_num
  cont := continuous_const
  per := fun _ => rfl
  inside := by intro; norm_num

example : fromUnitInterval geom.a geom.b (toUnitInterval geom.a geom.b (3 / 2)) = 3 / 2 :=
  fromUnit_toUnit geom.hab _

private theorem constant_holder (c η : ℝ) (S : Set (ℝ × ℝ)) :
    ParabolicHolderOn (fun _ _ => c) η S := by
  refine ⟨0, le_rfl, ?_⟩
  simp

private theorem constant_side_measurable (c d : ℝ) :
    AEStronglyMeasurable (Function.uncurry (combinedSideOn geom (fun _ _ => c) (fun _ _ => d)))
      (volume.restrict (stripOn geom.a geom.b)) := by
  have hl := (isOpen_leftOpenOn (a := geom.a) geom.cont).measurableSet
  have hr := (isOpen_rightOpenOn (b := geom.b) geom.cont).measurableSet
  exact (measurable_const.piecewise hl (measurable_const.piecewise hr measurable_const)).aestronglyMeasurable

private theorem data : GeneralLinData geom (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 2) (fun _ => 0) (fun _ => 1) 0 where
  x0_c1 := contDiff_const
  ga_c2 := contDiff_const
  gb_c2 := contDiff_const
  ga_periodic := fun _ => rfl
  gb_periodic := fun _ => rfl
  bm_periodic := fun _ _ => rfl
  bp_periodic := fun _ _ => rfl
  hm_periodic := fun _ _ => rfl
  hp_periodic := fun _ _ => rfl
  b_meas := constant_side_measurable 0 0
  h_meas := constant_side_measurable 1 2
  Bdr_nonneg := le_rfl
  bm_bound := by simp
  bp_bound := by simp
  h_bound := ⟨2, by norm_num, by norm_num, by norm_num⟩
  local_holder := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro a b s t _ _
    exact ⟨fun _ => ⟨constant_holder 0 _ _, constant_holder 1 _ _⟩,
      fun _ => ⟨constant_holder 0 _ _, constant_holder 2 _ _⟩⟩

/-- Periodic Dirichlet transmission with unit diffusion, unit damping, and a step source.
The two constant boundary values are distinct; uniqueness is equality on the physical strip. -/
example : ∃ u : Function2,
    GeneralLinPeriodic geom 1 1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 2)
      1 (fun _ => 0) (fun _ => 1) u ∧
    ∀ w : Function2,
      GeneralLinPeriodic geom 1 1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 2)
        1 (fun _ => 0) (fun _ => 1) w →
      EqOn (Function.uncurry w) (Function.uncurry u) (stripOn geom.a geom.b) := by
  obtain ⟨u, hu, _, huniq⟩ := existsUnique_linearPeriodic (ν := 1) (μ := 1) (lam := 1)
    data (by norm_num) (by norm_num) (by norm_num) (by simp)
  exact ⟨u, hu, huniq⟩
