/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.ReactionDiffusion.ComparisonDefs

set_option autoImplicit false
open Set Filter SingularPerturbation.ReactionDiffusion
open scoped Topology intervalIntegral ContDiff

namespace SingularPerturbation.ReactionDiffusion.Comparison

variable {μ ν : ℝ} {g : GeneralIntervalGeom} {bm bp cm cp w θ : Function2}

private theorem futureClosed_slab_eq (g : GeneralIntervalGeom) (τ S : ℝ) :
    futureClosedOn g.a g.b τ ∩ {p : ℝ × ℝ | p.2 ≤ S} = Icc g.a g.b ×ˢ Icc τ S := by
  ext p
  simp only [futureClosedOn, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
  tauto

private theorem isCompact_futureClosed_slab (g : GeneralIntervalGeom) (τ S : ℝ) :
    IsCompact (futureClosedOn g.a g.b τ ∩ {p : ℝ × ℝ | p.2 ≤ S}) := by
  rw [futureClosed_slab_eq g]
  exact isCompact_Icc.prod isCompact_Icc

private theorem nonempty_futureClosed_slab (g : GeneralIntervalGeom) {τ S : ℝ} (h : τ ≤ S) :
    (futureClosedOn g.a g.b τ ∩ {p : ℝ × ℝ | p.2 ≤ S}).Nonempty := by
  rw [futureClosed_slab_eq g]
  exact ⟨(g.a, τ), by simp [h, g.hab.le]⟩

private theorem exists_isMinOn_slab (g : GeneralIntervalGeom) {w : Function2} {τ S : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (futureClosedOn g.a g.b τ)) (hτS : τ ≤ S) :
    ∃ p ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S},
      IsMinOn (Function.uncurry w) (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p := by
  have hcont : ContinuousOn (Function.uncurry w) (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
    hw.mono inter_subset_left
  exact (isCompact_futureClosed_slab g τ S).exists_isMinOn
    (nonempty_futureClosed_slab g hτS) hcont


private theorem derivWithin_Iio_nonpos_of_le {g : ℝ → ℝ} {x L ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivWithinAt g L (Iio x) x)
    (hmin : ∀ y, x - ρ < y → y < x → g x ≤ g y) : L ≤ 0 := by
  have hslope : Tendsto (slope g x) (𝓝[Iio x] x) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg
  refine isClosed_Iic.mem_of_tendsto hslope ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith : x - ρ < x) (by linarith : x < x + 1)),
    self_mem_nhdsWithin] with y hy hyx
  have hyx' : y - x < 0 := sub_neg.mpr hyx
  have hge : 0 ≤ g y - g x := by linarith [hmin y hy.1 hyx]
  simpa [slope_fun_def_field, div_eq_inv_mul] using
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hyx'.le) hge

private theorem derivWithin_Ioi_nonneg_of_le {g : ℝ → ℝ} {x L ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivWithinAt g L (Ioi x) x)
    (hmin : ∀ y, x < y → y < x + ρ → g x ≤ g y) : 0 ≤ L := by
  have hslope : Tendsto (slope g x) (𝓝[Ioi x] x) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg
  refine isClosed_Ici.mem_of_tendsto hslope ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + ρ)),
    self_mem_nhdsWithin] with y hy hyx
  have hyx' : 0 < y - x := sub_pos.mpr hyx
  have hge : 0 ≤ g y - g x := by linarith [hmin y hyx hy.2]
  simpa [slope_fun_def_field, div_eq_inv_mul] using mul_nonneg (inv_nonneg.mpr hyx'.le) hge

private theorem section_deriv_eq_zero_of_le {w : Function2} {p : ℝ × ℝ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < ρ → |q.2 - p.2| < ρ → w p.1 p.2 ≤ w q.1 q.2) :
    (∀ x, HasDerivAt (fun y => w y p.2) x p.1 → x = 0) ∧
      (∀ t, HasDerivAt (fun s => w p.1 s) t p.2 → t = 0) := by
  have hnb1 : Metric.ball p.1 ρ ∈ 𝓝 p.1 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
  have hnb2 : Metric.ball p.2 ρ ∈ 𝓝 p.2 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
  constructor
  · intro x hx
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hx
    exact Filter.eventually_of_mem hnb1 (fun y hy => by
      have : |y - p.1| < ρ := by
        simpa [Real.dist_eq] using hy
      exact hmin (y, p.2) this (by simpa using hρ))
  · intro t ht
    refine IsLocalMin.hasDerivAt_eq_zero ?_ ht
    exact Filter.eventually_of_mem hnb2 (fun s hs => by
      have : |s - p.2| < ρ := by
        simpa [Real.dist_eq] using hs
      exact hmin (p.1, s) (by simpa using hρ) this)



private theorem dx_sub {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y => u y t) x) (hv : DifferentiableAt ℝ (fun y => v y t) x) :
    dx (fun x t => u x t - v x t) x t = dx u x t - dx v x t := by
  simp only [dx]
  exact deriv_sub hu hv

private theorem dxx_sub {u v : Function2} {x t : ℝ}
    (hu : ∀ y, HasDerivAt (fun z => u z t) (dx u y t) y)
    (hv : ∀ y, HasDerivAt (fun z => v z t) (dx v y t) y)
    (hu2 : HasDerivAt (fun y => dx u y t) (dxx u x t) x)
    (hv2 : HasDerivAt (fun y => dx v y t) (dxx v x t) x) :
    dxx (fun x t => u x t - v x t) x t = dxx u x t - dxx v x t := by
  simp only [dxx]
  have hfun : (fun y => dx (fun x t => u x t - v x t) y t)
      = (fun y => dx u y t) - (fun y => dx v y t) := by
    funext y
    exact dx_sub (hu y).differentiableAt (hv y).differentiableAt
  rw [hfun]
  exact deriv_sub hu2.differentiableAt hv2.differentiableAt

private theorem dt_sub {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s => u x s) t) (hv : DifferentiableAt ℝ (fun s => v x s) t) :
    dt (fun x t => u x t - v x t) x t = dt u x t - dt v x t := by
  simp only [dt]
  exact deriv_sub hu hv

private theorem derivWithin_Iio_eq_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    derivWithin f (Iio x) x = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)

private theorem derivWithin_Ioi_eq_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    derivWithin f (Ioi x) x = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

private theorem interfaceJump_eq_zero_of_hasDerivAt {g : GeneralIntervalGeom} {u : Function2} {t d : ℝ}
    (h : HasDerivAt (fun x => u x t) d (g.x0 t)) : interfaceJumpOn g.x0 u t = 0 := by
  have h1 := derivWithin_Ioi_eq_of_hasDerivAt h
  have h2 := derivWithin_Iio_eq_of_hasDerivAt h
  simp only [interfaceJumpOn, h1, h2, sub_self]

private theorem interfaceJump_sub {g : GeneralIntervalGeom} {v w : Function2} {t : ℝ}
    (hv1 : DifferentiableWithinAt ℝ (fun x => v x t) (Ioi (g.x0 t)) (g.x0 t))
    (hv2 : DifferentiableWithinAt ℝ (fun x => v x t) (Iio (g.x0 t)) (g.x0 t))
    (hw1 : DifferentiableWithinAt ℝ (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t))
    (hw2 : DifferentiableWithinAt ℝ (fun x => w x t) (Iio (g.x0 t)) (g.x0 t)) :
    interfaceJumpOn g.x0 (fun x t => v x t - w x t) t =
      interfaceJumpOn g.x0 v t - interfaceJumpOn g.x0 w t := by
  have hR : derivWithin (fun x => v x t - w x t) (Ioi (g.x0 t)) (g.x0 t) =
      derivWithin (fun x => v x t) (Ioi (g.x0 t)) (g.x0 t) -
        derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) :=
    derivWithin_sub hv1 hw1
  have hL : derivWithin (fun x => v x t - w x t) (Iio (g.x0 t)) (g.x0 t) =
      derivWithin (fun x => v x t) (Iio (g.x0 t)) (g.x0 t) -
        derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) :=
    derivWithin_sub hv2 hw2
  simp only [interfaceJumpOn, hR, hL]
  ring

private theorem isOpen_leftSide {g : GeneralIntervalGeom} (hx : Continuous g.x0) : IsOpen (leftOpenOn g.a g.x0) := by
  have h1 : IsOpen {p : ℝ × ℝ | g.a < p.1} :=
    isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => g.a) continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < g.x0 p.2} :=
    isOpen_lt continuous_fst (hx.comp continuous_snd)
  simpa only [leftOpenOn, ofPred_and] using h1.inter h2

private theorem isOpen_rightSide {g : GeneralIntervalGeom} (hx : Continuous g.x0) : IsOpen (rightOpenOn g.b g.x0) := by
  have h1 : IsOpen {p : ℝ × ℝ | g.x0 p.2 < p.1} :=
    isOpen_lt (hx.comp continuous_snd) continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < g.b} :=
    isOpen_lt continuous_fst (continuous_const : Continuous fun _ : ℝ × ℝ => g.b)
  simpa only [rightOpenOn, ofPred_and] using h1.inter h2

private theorem isOpen_futureOpenOn (τ : ℝ) : IsOpen (futureOpenOn τ) := by
  exact isOpen_lt continuous_const continuous_snd

private theorem spatialC1On_sub {S : Set (ℝ × ℝ)} (_hS : IsOpen S) {u v : Function2}
    (hu : GeneralSpatialClassOn u S) (hv : GeneralSpatialClassOn v S) :
    GeneralSpatialClassOn (fun x t => u x t - v x t) S where
  continuous := hu.continuous.sub hv.continuous
  has_dx := by
    intro p hp
    have h1 := hu.has_dx p hp
    have h2 := hv.has_dx p hp
    have hdx := dx_sub h1.differentiableAt h2.differentiableAt
    rw [hdx]
    exact h1.sub h2
  continuous_dx := by
    intro p0 hp0
    have heq : (fun p : ℝ × ℝ => dx (fun x t => u x t - v x t) p.1 p.2)
        =ᶠ[𝓝[S] p0] ((fun p : ℝ × ℝ => dx u p.1 p.2) - fun p : ℝ × ℝ => dx v p.1 p.2) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact dx_sub (hu.has_dx p hp).differentiableAt (hv.has_dx p hp).differentiableAt
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
      ((hu.continuous_dx.sub hv.continuous_dx) p0 hp0) heq hp0

private theorem parabolicC21On_sub {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : GeneralParabolicClassOn u S) (hv : GeneralParabolicClassOn v S) :
    GeneralParabolicClassOn (fun x t => u x t - v x t) S := by
  have hnb : ∀ {p : ℝ × ℝ}, p ∈ S → {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
    intro p hp
    have hcont : Continuous fun x : ℝ => (x, p.2) :=
      continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)
  have hdxeq : ∀ {p : ℝ × ℝ}, p ∈ S →
      (fun x => dx (fun x t => u x t - v x t) x p.2)
        =ᶠ[𝓝 p.1] ((fun x => dx u x p.2) - fun x => dx v x p.2) := by
    intro p hp
    filter_upwards [hnb hp] with x hx
    exact dx_sub (hu.has_dx (x, p.2) hx).differentiableAt
      (hv.has_dx (x, p.2) hx).differentiableAt
  have hdxxval : ∀ p ∈ S,
      dxx (fun x t => u x t - v x t) p.1 p.2 = dxx u p.1 p.2 - dxx v p.1 p.2 := by
    intro p hp
    simp only [dxx]
    exact (hdxeq hp).deriv_eq.trans
      (deriv_sub (hu.has_dxx p hp).differentiableAt (hv.has_dxx p hp).differentiableAt)
  have hdtval : ∀ p ∈ S,
      dt (fun x t => u x t - v x t) p.1 p.2 = dt u p.1 p.2 - dt v p.1 p.2 := by
    intro p hp
    exact dt_sub (hu.has_dt p hp).differentiableAt (hv.has_dt p hp).differentiableAt
  exact
    { toGeneralSpatialClassOn := spatialC1On_sub hS hu.toGeneralSpatialClassOn hv.toGeneralSpatialClassOn
      has_dxx := by
        intro p hp
        have hval := hdxxval p hp
        rw [hval]
        exact (hdxeq hp).hasDerivAt_iff.mpr ((hu.has_dxx p hp).sub (hv.has_dxx p hp))
      has_dt := by
        intro p hp
        have hval := hdtval p hp
        rw [hval]
        exact (hu.has_dt p hp).sub (hv.has_dt p hp)
      continuous_dxx := by
        intro p0 hp0
        have heq : (fun p : ℝ × ℝ => dxx (fun x t => u x t - v x t) p.1 p.2)
            =ᶠ[𝓝[S] p0]
              ((fun p : ℝ × ℝ => dxx u p.1 p.2) - fun p : ℝ × ℝ => dxx v p.1 p.2) := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          exact hdxxval p hp
        exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
          ((hu.continuous_dxx.sub hv.continuous_dxx) p0 hp0) heq hp0
      continuous_dt := by
        intro p0 hp0
        have heq : (fun p : ℝ × ℝ => dt (fun x t => u x t - v x t) p.1 p.2)
            =ᶠ[𝓝[S] p0]
              ((fun p : ℝ × ℝ => dt u p.1 p.2) - fun p : ℝ × ℝ => dt v p.1 p.2) := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          exact hdtval p hp
        exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
          ((hu.continuous_dt.sub hv.continuous_dt) p0 hp0) heq hp0 }

private theorem futureTraces_sub {g : GeneralIntervalGeom} {τ : ℝ} {v w : Function2}
    (hv : FutureTracesOn g.x0 (Ioi τ) v) (hw : FutureTracesOn g.x0 (Ioi τ) w) :
    FutureTracesOn g.x0 (Ioi τ) (fun x t => v x t - w x t) where
  left := by
    intro t ht
    have h1 := hv.left t ht
    have h2 := hw.left t ht
    have hval : derivWithin (fun x => v x t - w x t) (Iio (g.x0 t)) (g.x0 t) =
        derivWithin (fun x => v x t) (Iio (g.x0 t)) (g.x0 t) -
          derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2
  right := by
    intro t ht
    have h1 := hv.right t ht
    have h2 := hw.right t ht
    have hval : derivWithin (fun x => v x t - w x t) (Ioi (g.x0 t)) (g.x0 t) =
        derivWithin (fun x => v x t) (Ioi (g.x0 t)) (g.x0 t) -
          derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2

private theorem interfaceTraces_sub {g : GeneralIntervalGeom} {v w : Function2}
    (hv : FutureTracesOn g.x0 univ v) (hw : FutureTracesOn g.x0 univ w) :
    FutureTracesOn g.x0 univ (fun x t => v x t - w x t) where
  left := by
    intro t _
    have h1 := hv.left t (mem_univ _)
    have h2 := hw.left t (mem_univ _)
    have hval : derivWithin (fun x => v x t - w x t) (Iio (g.x0 t)) (g.x0 t) =
        derivWithin (fun x => v x t) (Iio (g.x0 t)) (g.x0 t) -
          derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2
  right := by
    intro t _
    have h1 := hv.right t (mem_univ _)
    have h2 := hw.right t (mem_univ _)
    have hval : derivWithin (fun x => v x t - w x t) (Ioi (g.x0 t)) (g.x0 t) =
        derivWithin (fun x => v x t) (Ioi (g.x0 t)) (g.x0 t) -
          derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2

private theorem ibClass_sub {g : GeneralIntervalGeom} {τ : ℝ} {v w : Function2}
    (hx : Continuous g.x0) (hv : IBClassOn g τ v) (hw : IBClassOn g τ w) :
    IBClassOn g τ (fun x t => v x t - w x t) where
  continuous := hv.continuous.sub hw.continuous
  parabolic_m := parabolicC21On_sub ((isOpen_leftSide hx).inter (isOpen_futureOpenOn τ))
    hv.parabolic_m hw.parabolic_m
  parabolic_p := parabolicC21On_sub ((isOpen_rightSide hx).inter (isOpen_futureOpenOn τ))
    hv.parabolic_p hw.parabolic_p
  traces := futureTraces_sub hv.traces hw.traces

private theorem periodicClass_sub {g : GeneralIntervalGeom} {v w : Function2}
    (hx : Continuous g.x0) (hv : PeriodicClassOn g v) (hw : PeriodicClassOn g w) :
    PeriodicClassOn g (fun x t => v x t - w x t) where
  continuous := hv.continuous.sub hw.continuous
  parabolic_m := parabolicC21On_sub (isOpen_leftSide hx) hv.parabolic_m hw.parabolic_m
  parabolic_p := parabolicC21On_sub (isOpen_rightSide hx) hv.parabolic_p hw.parabolic_p
  traces := interfaceTraces_sub hv.traces hw.traces
  periodic := by
    intro x hx1 t
    show (v x (t + g.T) - w x (t + g.T)) = v x t - w x t
    rw [hv.periodic x hx1 t, hw.periodic x hx1 t]




private theorem second_deriv_nonneg_of_localMin {g g' : ℝ → ℝ} {x g'' η : ℝ}
    (hη : 0 < η)
    (hg : ∀ y ∈ Ioo (x - η) (x + η), HasDerivAt g (g' y) y)
    (hg' : HasDerivAt g' g'' x)
    (hmin : ∀ y, |y - x| < η → g x ≤ g y) : 0 ≤ g'' := by
  have hgx : g' x = 0 := by
    have h1 : HasDerivAt g (g' x) x := hg x (by constructor <;> linarith)
    refine IsLocalMin.hasDerivAt_eq_zero ?_ h1
    show ∀ᶠ y in 𝓝 x, g x ≤ g y
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη, fun y hy => ?_⟩
    exact hmin y (by simpa [Real.dist_eq] using hy)
  have step : ∀ h : ℝ, 0 < h → h < η → ∃ c ∈ Ioo x (x + h), 0 ≤ g' c := by
    intro h hh hhη
    have hcont : ContinuousOn g (Icc x (x + h)) := by
      intro y hy
      exact ((hg y (by constructor <;> linarith [hy.1, hy.2])).continuousAt).continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo x (x + h)) := by
      intro y hy
      exact ((hg y (by constructor <;> linarith [hy.1, hy.2])).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g (by linarith) hcont hdiff
    refine ⟨c, hc, ?_⟩
    rw [← (hg c (by constructor <;> linarith [hc.1, hc.2])).deriv, hcd]
    have hmono : g x ≤ g (x + h) := by
      refine hmin (x + h) ?_
      rw [show x + h - x = h by ring, abs_of_pos hh]
      exact hhη
    exact div_nonneg (by linarith) (by linarith)
  choose c hc hcpos using fun n : ℕ =>
    step (η / (2 * ((n : ℝ) + 1))) (by positivity) (by
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith [hη])
  have hcpos' : ∀ n : ℕ, x < c n := fun n => (hc n).1
  have hle : ∀ n : ℕ, c n - x ≤ η / 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have h2 := (hc n).2
    have heq : η / (2 * ((n : ℝ) + 1)) = η / 2 * (1 / ((n : ℝ) + 1)) := by
      field_simp
    linarith
  have hcnonneg : ∀ n : ℕ, 0 ≤ c n - x := fun n => by linarith [hcpos' n]
  have hzero : Tendsto (fun n : ℕ => c n - x) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => η / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (η / 2 * 0)) :=
      Tendsto.const_mul (η / 2) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hbase
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase hcnonneg hle
  have hct : Tendsto c atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x)).add hzero
    simpa using h
  have hcne : ∀ᶠ n : ℕ in atTop, c n ≠ x := by
    filter_upwards with n
    exact ne_of_gt (hcpos' n)
  have hcwithin : Tendsto c atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.mpr ⟨hct, hcne⟩
  have hslopeT : Tendsto (fun n : ℕ => slope g' x (c n)) atTop (𝓝 g'') :=
    hg'.tendsto_slope.comp hcwithin
  have hbound : ∀ n : ℕ, slope g' x (c n) ∈ Ici (0 : ℝ) := by
    intro n
    show 0 ≤ slope g' x (c n)
    rw [slope_fun_def_field, hgx]
    exact div_nonneg (by linarith [hcpos n]) (by linarith [hcpos' n])
  exact isClosed_Ici.mem_of_tendsto hslopeT (Eventually.of_forall hbound)


private theorem generalLinearOp_pos_of_neg_interior_min {ν : ℝ} {b c w : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hν : 0 < ν) (hη : 0 < η)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → w p.1 p.2 ≤ w q.1 q.2)
    (hdx : ∀ y, HasDerivAt (fun z => w z p.2) (dx w y p.2) y)
    (hdxx : HasDerivAt (fun y => dx w y p.2) (dxx w p.1 p.2) p.1)
    (hdt : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2)
    (hneg : w p.1 p.2 < 0) (hc : 0 < c p.1 p.2) :
    0 < generalLinearOp ν μ b c w p.1 p.2 := by
  obtain ⟨hdx0, hdt0⟩ := section_deriv_eq_zero_of_le hη hmin
  have hdxval : dx w p.1 p.2 = 0 := hdx0 _ (hdx p.1)
  have hdtval : dt w p.1 p.2 = 0 := hdt0 _ hdt
  have hdxxnn : 0 ≤ dxx w p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη (fun y _ => hdx y) hdxx
      (fun y hy => hmin (y, p.2) (by simpa [Real.dist_eq] using hy) (by simpa using hη))
  have h1 : 0 ≤ ν * dxx w p.1 p.2 := mul_nonneg hν.le hdxxnn
  have h2 : 0 < -(c p.1 p.2 * w p.1 p.2) := by nlinarith [hc, hneg]
  have : generalLinearOp ν μ b c w p.1 p.2 = ν * dxx w p.1 p.2 + -(c p.1 p.2 * w p.1 p.2) := by
    simp only [generalLinearOp, hdxval, hdtval]
    ring
  rw [this]
  linarith







private noncomputable def theta (τ t : ℝ) : ℝ := 1 - Real.exp (-(t - τ))

private theorem theta_self (τ : ℝ) : theta τ τ = 0 := by
  simp [theta]

private theorem theta_pos {τ t : ℝ} (h : τ < t) : 0 < theta τ t := by
  have he : Real.exp (-(t - τ)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  unfold theta; linarith

private theorem theta_nonneg {τ t : ℝ} (h : τ ≤ t) : 0 ≤ theta τ t := by
  have he : Real.exp (-(t - τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  unfold theta; linarith

private theorem theta_le_one {τ t : ℝ} : theta τ t ≤ 1 := by
  have he : 0 < Real.exp (-(t - τ)) := Real.exp_pos _
  unfold theta; linarith

private theorem theta_eq_zero_iff {τ t : ℝ} (h : τ ≤ t) : theta τ t = 0 ↔ t = τ := by
  constructor
  · intro h0
    rcases lt_or_eq_of_le h with hlt | heq
    · exact absurd h0 (ne_of_gt (theta_pos hlt))
    · exact heq.symm
  · rintro rfl; exact theta_self _

private theorem hasDerivAt_theta (τ t : ℝ) :
    HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := by
  have hinner : HasDerivAt (fun s : ℝ => -(s - τ)) (-1) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - τ) 1 t := (hasDerivAt_id t).sub_const τ
    have he : (fun s : ℝ => -(s - τ)) = -(fun s : ℝ => s - τ) := rfl
    rw [he]
    exact h1.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s - τ)))
      (Real.exp (-(t - τ)) * (-1)) t := hinner.exp
  have h2 : HasDerivAt (fun s : ℝ => (1 : ℝ) - Real.exp (-(s - τ)))
      (0 - Real.exp (-(t - τ)) * (-1)) t :=
    (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub hexp
  have h3 : (0 : ℝ) - Real.exp (-(t - τ)) * (-1) = Real.exp (-(t - τ)) := by ring
  rw [h3] at h2
  exact h2

private noncomputable def foldP (g : GeneralIntervalGeom) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * (|x - g.x0 t| + κ)

private noncomputable def foldR (g : GeneralIntervalGeom) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * ((x - g.x0 t) + κ)

private noncomputable def foldL (g : GeneralIntervalGeom) (τ κ : ℝ) (x t : ℝ) : ℝ :=
  theta τ t * ((g.x0 t - x) + κ)

private theorem foldP_eq_foldR {g : GeneralIntervalGeom} {τ κ x t : ℝ} (h : g.x0 t < x) :
    foldP g τ κ x t = foldR g τ κ x t := by
  unfold foldP foldR
  rw [abs_of_pos (by linarith : (0:ℝ) < x - g.x0 t)]

private theorem foldP_eq_foldL {g : GeneralIntervalGeom} {τ κ x t : ℝ} (h : x < g.x0 t) :
    foldP g τ κ x t = foldL g τ κ x t := by
  unfold foldP foldL
  rw [abs_of_neg (by linarith : x - g.x0 t < 0)]
  ring_nf

private theorem foldP_nonneg {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (hτ : τ ≤ t) (hκ : 0 ≤ κ) : 0 ≤ foldP g τ κ x t := by
  have h1 : (0:ℝ) ≤ |x - g.x0 t| + κ := by
    have := abs_nonneg (x - g.x0 t); linarith
  exact mul_nonneg (theta_nonneg hτ) h1

private theorem foldP_pos_of_iface {g : GeneralIntervalGeom} {τ κ t : ℝ}
    (hτ : τ < t) (hκ : 0 < κ) : 0 < foldP g τ κ (g.x0 t) t := by
  unfold foldP
  rw [sub_self, abs_zero]
  exact mul_pos (theta_pos hτ) (by linarith)

private theorem foldP_zero_iff {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (hτ : τ ≤ t) (hκ : 0 < κ) : foldP g τ κ x t = 0 ↔ t = τ := by
  unfold foldP
  rw [mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · exact (theta_eq_zero_iff hτ).mp h1
    · have : (0:ℝ) ≤ |x - g.x0 t| := abs_nonneg _
      linarith
  · rintro rfl; exact Or.inl (theta_self _)

private theorem abs_foldP_le {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (ht : τ ≤ t) (hx1 : g.a ≤ x) (hx2 : x ≤ g.b)
    (hi1 : g.a < g.x0 t) (hi2 : g.x0 t < g.b) (hκ : 0 ≤ κ) :
    |foldP g τ κ x t| ≤ (g.b - g.a) + κ := by
  have h1 : |x - g.x0 t| ≤ g.b - g.a := by
    rw [abs_le]; constructor <;> linarith
  have h2 : 0 ≤ |x - g.x0 t| + κ := by linarith [abs_nonneg (x - g.x0 t)]
  have h3 : foldP g τ κ x t ≤ 1 * ((g.b - g.a) + κ) := by
    unfold foldP
    exact mul_le_mul theta_le_one (by linarith) h2 (by norm_num)
  have h4 : 0 ≤ foldP g τ κ x t := foldP_nonneg ht hκ
  rw [abs_of_nonneg h4]
  simpa using h3

private theorem foldR_hasDerivAt_x {g : GeneralIntervalGeom} {τ κ x t : ℝ} :
    HasDerivAt (fun y => foldR g τ κ y t) (theta τ t) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - g.x0 t) + κ) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const (g.x0 t)).const_add κ
  have h2 := h1.const_mul (theta τ t)
  simpa [foldR, mul_one] using h2

private theorem foldR_hasDerivAt_t {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (hx0 : HasDerivAt g.x0 (deriv g.x0 t) t) :
    HasDerivAt (fun s => foldR g τ κ x s)
      (Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x - g.x0 s) + κ) (-deriv g.x0 t) t := by
    have := hx0.const_sub x
    simpa [sub_eq_add_neg] using (this.const_add κ)
  have h2 : HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := hasDerivAt_theta τ t
  exact h2.mul h1

private theorem foldL_hasDerivAt_x {g : GeneralIntervalGeom} {τ κ x t : ℝ} :
    HasDerivAt (fun y => foldL g τ κ y t) (-theta τ t) x := by
  have h1 : HasDerivAt (fun y : ℝ => (g.x0 t - y) + κ) (-1) x := by
    have h3 : HasDerivAt (fun y : ℝ => -y + (κ + g.x0 t)) (-1) x := by
      have := (hasDerivAt_id x).neg
      simpa using this.const_add (κ + g.x0 t)
    have he : (fun y : ℝ => (g.x0 t - y) + κ) = (fun y : ℝ => -y + (κ + g.x0 t)) := by
      funext y; ring
    rw [he]; exact h3
  have h2 := h1.const_mul (theta τ t)
  simpa [foldL, mul_neg] using h2

private theorem foldL_hasDerivAt_t {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (hx0 : HasDerivAt g.x0 (deriv g.x0 t) t) :
    HasDerivAt (fun s => foldL g τ κ x s)
      (Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (g.x0 s - x) + κ) (deriv g.x0 t) t := by
    simpa using (hx0.sub_const x).const_add κ
  have h2 : HasDerivAt (theta τ) (Real.exp (-(t - τ))) t := hasDerivAt_theta τ t
  exact h2.mul h1



private theorem foldP_hasDerivWithinAt_Ioi (g : GeneralIntervalGeom) (τ κ t : ℝ) :
    HasDerivWithinAt (fun x => foldP g τ κ x t) (theta τ t)
      (Ioi (g.x0 t)) (g.x0 t) := by
  have hbase : HasDerivAt (fun y => foldR g τ κ y t) (theta τ t) (g.x0 t) :=
    foldR_hasDerivAt_x
  have hpt : foldP g τ κ (g.x0 t) t = foldR g τ κ (g.x0 t) t := by
    unfold foldP foldR; rw [sub_self, abs_zero]
  exact hbase.hasDerivWithinAt.congr (fun y hy => foldP_eq_foldR hy) hpt

private theorem foldP_hasDerivWithinAt_Iio (g : GeneralIntervalGeom) (τ κ t : ℝ) :
    HasDerivWithinAt (fun x => foldP g τ κ x t) (-(theta τ t))
      (Iio (g.x0 t)) (g.x0 t) := by
  have hbase : HasDerivAt (fun y => foldL g τ κ y t) (-(theta τ t)) (g.x0 t) :=
    foldL_hasDerivAt_x
  have hpt : foldP g τ κ (g.x0 t) t = foldL g τ κ (g.x0 t) t := by
    unfold foldP foldL; rw [sub_self, abs_zero]
  exact hbase.hasDerivWithinAt.congr (fun y hy => foldP_eq_foldL hy) hpt

private theorem interfaceJump_foldP (g : GeneralIntervalGeom) (τ κ t : ℝ) :
    interfaceJumpOn g.x0 (fun x t => foldP g τ κ x t) t = 2 * theta τ t := by
  have h1 : derivWithin (fun x => foldP g τ κ x t) (Ioi (g.x0 t)) (g.x0 t) = theta τ t :=
    (foldP_hasDerivWithinAt_Ioi g τ κ t).derivWithin (uniqueDiffWithinAt_Ioi _)
  have h2 : derivWithin (fun x => foldP g τ κ x t) (Iio (g.x0 t)) (g.x0 t) = -(theta τ t) :=
    (foldP_hasDerivWithinAt_Iio g τ κ t).derivWithin (uniqueDiffWithinAt_Iio _)
  unfold interfaceJumpOn
  rw [h1, h2]; ring

private theorem foldP_dx_of_lt {g : GeneralIntervalGeom} {τ κ x t : ℝ} (h : g.x0 t < x) :
    dx (fun x t => foldP g τ κ x t) x t = theta τ t := by
  unfold dx
  have hρ : (0:ℝ) < x - g.x0 t := by linarith
  have heq : (fun y => foldP g τ κ y t) =ᶠ[𝓝 x] (fun y => foldR g τ κ y t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < x - g.x0 t := by simpa [Real.dist_eq] using hy
    have h2 : g.x0 t < y := by
      have := abs_lt.mp h1
      linarith [this.1]
    exact foldP_eq_foldR h2
  rw [heq.deriv_eq]
  exact foldR_hasDerivAt_x.deriv

private theorem foldP_dx_of_gt {g : GeneralIntervalGeom} {τ κ x t : ℝ} (h : x < g.x0 t) :
    dx (fun x t => foldP g τ κ x t) x t = -(theta τ t) := by
  unfold dx
  have hρ : (0:ℝ) < g.x0 t - x := by linarith
  have heq : (fun y => foldP g τ κ y t) =ᶠ[𝓝 x] (fun y => foldL g τ κ y t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < g.x0 t - x := by simpa [Real.dist_eq] using hy
    have h2 : y < g.x0 t := by
      have := abs_lt.mp h1
      linarith [this.2]
    exact foldP_eq_foldL h2
  rw [heq.deriv_eq]
  exact foldL_hasDerivAt_x.deriv

private theorem foldP_dxx_of_ne {g : GeneralIntervalGeom} {τ κ x t : ℝ} (h : x ≠ g.x0 t) :
    dxx (fun x t => foldP g τ κ x t) x t = 0 := by
  unfold dxx
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hρ : (0:ℝ) < g.x0 t - x := by linarith
    have heq : (fun y => dx (fun x t => foldP g τ κ x t) y t) =ᶠ[𝓝 x]
        (fun _ => -(theta τ t)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < g.x0 t - x := by simpa [Real.dist_eq] using hy
      have h2 : y < g.x0 t := by
        have := abs_lt.mp h1; linarith [this.2]
      exact foldP_dx_of_gt h2
    rw [heq.deriv_eq, deriv_const]
  · have hρ : (0:ℝ) < x - g.x0 t := by linarith
    have heq : (fun y => dx (fun x t => foldP g τ κ x t) y t) =ᶠ[𝓝 x]
        (fun _ => theta τ t) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < x - g.x0 t := by simpa [Real.dist_eq] using hy
      have h2 : g.x0 t < y := by
        have := abs_lt.mp h1; linarith [this.1]
      exact foldP_dx_of_lt h2
    rw [heq.deriv_eq, deriv_const]

private theorem foldP_dt_of_lt {g : GeneralIntervalGeom} {τ κ x t : ℝ} (hx0c : ContinuousAt g.x0 t)
    (hxd : HasDerivAt g.x0 (deriv g.x0 t) t) (h : g.x0 t < x) :
    dt (fun x t => foldP g τ κ x t) x t =
      Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t) := by
  unfold dt
  have hnb : {s : ℝ | g.x0 s < x} ∈ 𝓝 t :=
    hx0c.preimage_mem_nhds (Iio_mem_nhds h)
  have heq : (fun s => foldP g τ κ x s) =ᶠ[𝓝 t] (fun s => foldR g τ κ x s) := by
    filter_upwards [hnb] with s hs
    exact foldP_eq_foldR hs
  rw [heq.deriv_eq]
  exact (foldR_hasDerivAt_t hxd).deriv

private theorem foldP_dt_of_gt {g : GeneralIntervalGeom} {τ κ x t : ℝ} (hx0c : ContinuousAt g.x0 t)
    (hxd : HasDerivAt g.x0 (deriv g.x0 t) t) (h : x < g.x0 t) :
    dt (fun x t => foldP g τ κ x t) x t =
      Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t := by
  unfold dt
  have hnb : {s : ℝ | x < g.x0 s} ∈ 𝓝 t :=
    hx0c.preimage_mem_nhds (Ioi_mem_nhds h)
  have heq : (fun s => foldP g τ κ x s) =ᶠ[𝓝 t] (fun s => foldL g τ κ x s) := by
    filter_upwards [hnb] with s hs
    exact foldP_eq_foldL hs
  rw [heq.deriv_eq]
  exact (foldL_hasDerivAt_t hxd).deriv


private theorem abs_dt_foldP_le {g : GeneralIntervalGeom} {τ κ x t K : ℝ}
    (hκ : 0 ≤ κ) (hx0c : ContinuousAt g.x0 t) (hxd : HasDerivAt g.x0 (deriv g.x0 t) t)
    (hside : x < g.x0 t ∨ g.x0 t < x) (hKx : |deriv g.x0 t| ≤ K) (ht : τ ≤ t)
    (hx1 : g.a ≤ x) (hx2 : x ≤ g.b) (hi1 : g.a < g.x0 t) (hi2 : g.x0 t < g.b) :
    |dt (fun x t => foldP g τ κ x t) x t| ≤ (g.b - g.a) + κ + K := by
  have hθ0 : 0 ≤ theta τ t := theta_nonneg ht
  have hθ1 : theta τ t ≤ 1 := theta_le_one
  have hexp1 : Real.exp (-(t - τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hexpnn : 0 ≤ Real.exp (-(t - τ)) := (Real.exp_pos _).le
  rcases hside with hlt | hgt
  · have hval : dt (fun x t => foldP g τ κ x t) x t =
        Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t :=
      foldP_dt_of_gt hx0c hxd hlt
    rw [hval]
    have hA : |(g.x0 t - x) + κ| ≤ (g.b - g.a) + κ := by
      have h2 : |g.x0 t - x| ≤ g.b - g.a := by rw [abs_le]; constructor <;> linarith
      have h3 : 0 ≤ (g.x0 t - x) + κ := by linarith
      rw [abs_of_nonneg h3]; linarith
    calc |Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t|
        ≤ |Real.exp (-(t - τ)) * ((g.x0 t - x) + κ)| + |theta τ t * deriv g.x0 t| :=
          abs_add_le _ _
      _ ≤ 1 * ((g.b - g.a) + κ) + 1 * K := by
          apply add_le_add
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp1 hA (abs_nonneg _) (by norm_num)
          · rw [abs_mul, abs_of_nonneg hθ0]
            exact mul_le_mul hθ1 hKx (abs_nonneg _) (by linarith)
      _ = (g.b - g.a) + κ + K := by ring
  · have hval : dt (fun x t => foldP g τ κ x t) x t =
        Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t) :=
      foldP_dt_of_lt hx0c hxd hgt
    rw [hval]
    have hA : |(x - g.x0 t) + κ| ≤ (g.b - g.a) + κ := by
      have h2 : |x - g.x0 t| ≤ g.b - g.a := by rw [abs_le]; constructor <;> linarith
      have h3 : 0 ≤ (x - g.x0 t) + κ := by linarith
      rw [abs_of_nonneg h3]; linarith
    calc |Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t)|
        ≤ |Real.exp (-(t - τ)) * ((x - g.x0 t) + κ)| + |theta τ t * (-deriv g.x0 t)| :=
          abs_add_le _ _
      _ ≤ 1 * ((g.b - g.a) + κ) + 1 * K := by
          apply add_le_add
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp1 hA (abs_nonneg _) (by norm_num)
          · rw [abs_mul, abs_neg, abs_of_nonneg hθ0]
            exact mul_le_mul hθ1 hKx (abs_nonneg _) (by linarith)
      _ = (g.b - g.a) + κ + K := by ring



private theorem generalLinearOp_foldP_ge {g : GeneralIntervalGeom} {τ κ ν K M N : ℝ} {b c : Function2}
    (_hν : 0 < ν) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {x t : ℝ} (hside : x < g.x0 t ∨ g.x0 t < x)
    (hx0c : ContinuousAt g.x0 t) (hxd : HasDerivAt g.x0 (deriv g.x0 t) t)
    (hb : |b x t| ≤ M) (hc : c x t ≤ N)
    (hKx : |deriv g.x0 t| ≤ K) (ht : τ ≤ t)
    (hx1 : g.a ≤ x) (hx2 : x ≤ g.b) (hi1 : g.a < g.x0 t) (hi2 : g.x0 t < g.b) :
    -(μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ)) ≤
      generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) x t := by
  have hφ : |foldP g τ κ x t| ≤ (g.b - g.a) + κ := abs_foldP_le ht hx1 hx2 hi1 hi2 hκ
  have hφnn : 0 ≤ foldP g τ κ x t := foldP_nonneg ht hκ
  have hθ0 : 0 ≤ theta τ t := theta_nonneg ht
  have hD := abs_dt_foldP_le hκ hx0c hxd hside hKx ht hx1 hx2 hi1 hi2
  have hD' := abs_le.mp hD
  have hφ' : foldP g τ κ x t ≤ (g.b - g.a) + κ := by
    rwa [abs_of_nonneg hφnn] at hφ
  have hcφ : c x t * foldP g τ κ x t ≤ N * ((g.b - g.a) + κ) := by
    have h1 : c x t * foldP g τ κ x t ≤ N * foldP g τ κ x t :=
      mul_le_mul_of_nonneg_right hc hφnn
    have h2 : N * foldP g τ κ x t ≤ N * ((g.b - g.a) + κ) := mul_le_mul_of_nonneg_left hφ' hN
    linarith
  have hb1 : |b x t * theta τ t| ≤ M := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc |b x t| * theta τ t ≤ M * 1 := mul_le_mul hb theta_le_one hθ0 hM
      _ = M := by ring
  have hb1' := abs_le.mp hb1
  rcases hside with hlt | hgt
  · have hdx : dx (fun x t => foldP g τ κ x t) x t = -(theta τ t) := foldP_dx_of_gt hlt
    have hdxx : dxx (fun x t => foldP g τ κ x t) x t = 0 := foldP_dxx_of_ne (ne_of_lt hlt)
    have hdt : dt (fun x t => foldP g τ κ x t) x t =
        Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t :=
      foldP_dt_of_gt hx0c hxd hlt
    rw [hdt] at hD'
    unfold generalLinearOp
    rw [hdxx, hdt, hdx]
    nlinarith [hD'.1, hD'.2, hb1'.1, hb1'.2, hμ.le, hcφ]
  · have hdx : dx (fun x t => foldP g τ κ x t) x t = theta τ t := foldP_dx_of_lt hgt
    have hdxx : dxx (fun x t => foldP g τ κ x t) x t = 0 := foldP_dxx_of_ne (ne_of_gt hgt)
    have hdt : dt (fun x t => foldP g τ κ x t) x t =
        Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t) :=
      foldP_dt_of_lt hx0c hxd hgt
    rw [hdt] at hD'
    unfold generalLinearOp
    rw [hdxx, hdt, hdx]
    nlinarith [hD'.1, hD'.2, hb1'.1, hb1'.2, hμ.le, hcφ]



private theorem continuousOn_foldP {g : GeneralIntervalGeom} {τ κ : ℝ} (hx0 : Continuous g.x0) :
    ContinuousOn (fun p : ℝ × ℝ => foldP g τ κ p.1 p.2) (futureClosedOn g.a g.b τ) := by
  have hinner : Continuous (fun s : ℝ => -(s - τ)) :=
    (continuous_id.sub continuous_const).neg
  have hθ : Continuous (fun p : ℝ × ℝ => theta τ p.2) := by
    unfold theta
    exact continuous_const.sub (Real.continuous_exp.comp (hinner.comp continuous_snd))
  have h1 : Continuous (fun p : ℝ × ℝ => |p.1 - g.x0 p.2| + κ) :=
    ((continuous_fst.sub (hx0.comp continuous_snd)).abs).add continuous_const
  exact (hθ.mul h1).continuousOn

private theorem dx_affine {u φ : Function2} {m δ y t : ℝ}
    (hu : DifferentiableAt ℝ (fun z => u z t) y)
    (hφ : DifferentiableAt ℝ (fun z => φ z t) y) :
    dx (fun x t => (u x t - m) - δ * φ x t) y t = dx u y t - δ * dx φ y t := by
  have hu' : HasDerivAt (fun z : ℝ => u z t) (dx u y t) y := hu.hasDerivAt
  have hφ' : HasDerivAt (fun z : ℝ => φ z t) (dx φ y t) y := hφ.hasDerivAt
  have hsum : HasDerivAt (fun z : ℝ => (u z t - m) - δ * φ z t) (dx u y t - δ * dx φ y t) y :=
    (hu'.sub_const m).sub (hφ'.const_mul δ)
  simp only [dx]
  exact hsum.deriv

private theorem dxx_affine {u φ : Function2} {m δ y t : ℝ}
    (hu1 : ∀ z, HasDerivAt (fun w => u w t) (dx u z t) z)
    (hφ1 : ∀ z, HasDerivAt (fun w => φ w t) (dx φ z t) z)
    (hu2 : HasDerivAt (fun z => dx u z t) (dxx u y t) y)
    (hφ2 : HasDerivAt (fun z => dx φ z t) (dxx φ y t) y) :
    dxx (fun x t => (u x t - m) - δ * φ x t) y t = dxx u y t - δ * dxx φ y t := by
  have heq : (fun z => dx (fun x t => (u x t - m) - δ * φ x t) z t)
      = (fun z => dx u z t - δ * dx φ z t) := by
    funext z
    exact dx_affine (hu1 z).differentiableAt (hφ1 z).differentiableAt
  have hd : HasDerivAt (fun z => dx (fun x t => (u x t - m) - δ * φ x t) z t)
      (dxx u y t - δ * dxx φ y t) y := by
    rw [heq]
    exact hu2.sub (hφ2.const_mul δ)
  simp only [dxx]
  exact hd.deriv

private theorem dt_affine {u φ : Function2} {m δ x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s => u x s) t)
    (hφ : DifferentiableAt ℝ (fun s => φ x s) t) :
    dt (fun x t => (u x t - m) - δ * φ x t) x t = dt u x t - δ * dt φ x t := by
  have hu' : HasDerivAt (fun s : ℝ => u x s) (dt u x t) t := hu.hasDerivAt
  have hφ' : HasDerivAt (fun s : ℝ => φ x s) (dt φ x t) t := hφ.hasDerivAt
  have hsum : HasDerivAt (fun s : ℝ => (u x s - m) - δ * φ x s) (dt u x t - δ * dt φ x t) t :=
    (hu'.sub_const m).sub (hφ'.const_mul δ)
  simp only [dt]
  exact hsum.deriv

private theorem hasDerivAt_nonpos_of_right_min {g : ℝ → ℝ} {D S ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivAt g D S) (hmin : ∀ s, S - ρ < s → s ≤ S → g S ≤ g s) :
    D ≤ 0 := by
  have hslope : Tendsto (slope g S) (𝓝[≠] S) (𝓝 D) := hg.tendsto_slope
  have hsub : Iio S ⊆ {x : ℝ | x ≠ S} := fun x hx => ne_of_lt hx
  have hsl : Tendsto (slope g S) (𝓝[Iio S] S) (𝓝 D) :=
    hslope.mono_left (nhdsWithin_mono S hsub)
  refine isClosed_Iic.mem_of_tendsto hsl ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : S - ρ < S)),
    self_mem_nhdsWithin] with s h1 h2
  have hsS : s < S := h2
  have hge : 0 ≤ g s - g S := by linarith [hmin s h1 hsS.le]
  have hneg : s - S < 0 := by linarith
  simp only [slope_fun_def_field, mem_Iic]
  exact div_nonpos_of_nonneg_of_nonpos hge hneg.le



private theorem foldP_hasDerivAt_of_gt {g : GeneralIntervalGeom} {τ κ y t : ℝ} (h : g.x0 t < y) :
    HasDerivAt (fun z => foldP g τ κ z t) (theta τ t) y := by
  have hρ : (0:ℝ) < y - g.x0 t := by linarith
  have he : (fun z => foldP g τ κ z t) =ᶠ[𝓝 y] (fun z => foldR g τ κ z t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
    intro z hz
    have h1 : |z - y| < y - g.x0 t := by simpa [Real.dist_eq] using hz
    exact foldP_eq_foldR (by linarith [abs_lt.mp h1 |>.1])
  exact (foldR_hasDerivAt_x (τ := τ) (κ := κ) (t := t) (x := y)).congr_of_eventuallyEq he

private theorem foldP_hasDerivAt_of_lt {g : GeneralIntervalGeom} {τ κ y t : ℝ} (h : y < g.x0 t) :
    HasDerivAt (fun z => foldP g τ κ z t) (-(theta τ t)) y := by
  have hρ : (0:ℝ) < g.x0 t - y := by linarith
  have he : (fun z => foldP g τ κ z t) =ᶠ[𝓝 y] (fun z => foldL g τ κ z t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
    intro z hz
    have h1 : |z - y| < g.x0 t - y := by simpa [Real.dist_eq] using hz
    exact foldP_eq_foldL (by linarith [abs_lt.mp h1 |>.2])
  exact (foldL_hasDerivAt_x (τ := τ) (κ := κ) (t := t) (x := y)).congr_of_eventuallyEq he


private theorem generalLinearOp_pos_of_neg_interior_min' {ν : ℝ} {b c Θ : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hν : 0 < ν) (hη : 0 < η)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → Θ p.1 p.2 ≤ Θ q.1 q.2)
    (hdx : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (hneg : Θ p.1 p.2 < 0) (hc : 0 < c p.1 p.2) :
    0 < generalLinearOp ν μ b c Θ p.1 p.2 := by
  obtain ⟨hdx0, hdt0⟩ := section_deriv_eq_zero_of_le hη hmin
  have hdxval : dx Θ p.1 p.2 = 0 := hdx0 _ (hdx p.1 (by constructor <;> linarith))
  have hdtval : dt Θ p.1 p.2 = 0 := hdt0 _ hdt
  have hdxxnn : 0 ≤ dxx Θ p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη hdx hdxx
      (fun y hy => hmin (y, p.2) (by simpa [Real.dist_eq] using hy) (by simpa using hη))
  have h1 : 0 ≤ ν * dxx Θ p.1 p.2 := mul_nonneg hν.le hdxxnn
  have h2 : 0 < -(c p.1 p.2 * Θ p.1 p.2) := by nlinarith [hc, hneg]
  have : generalLinearOp ν μ b c Θ p.1 p.2 = ν * dxx Θ p.1 p.2 + -(c p.1 p.2 * Θ p.1 p.2) := by
    simp only [generalLinearOp, hdxval, hdtval]
    ring
  rw [this]
  linarith


private theorem no_neg_min_interior {g : GeneralIntervalGeom} {τ S ν γ η : ℝ} {b c Θ : Function2} {p : ℝ × ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hη : 0 < η)
    (hηx : η ≤ min (p.1 - g.a) (g.b - p.1)) (hηt : η ≤ min (p.2 - τ) (S - p.2))
    (hmin : IsMinOn (Function.uncurry Θ) (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p)
    (hneg : Θ p.1 p.2 < 0) (hc : γ ≤ c p.1 p.2)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hdx : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (heq : generalLinearOp ν μ b c Θ p.1 p.2 ≤ 0) : False := by
  have hloc : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → Θ p.1 p.2 ≤ Θ q.1 q.2 := by
    intro q h1 h2
    have ha := abs_lt.mp h1
    have hb := abs_lt.mp h2
    have hx1 : min (p.1 - g.a) (g.b - p.1) ≤ p.1 - g.a := min_le_left _ _
    have hx2 : min (p.1 - g.a) (g.b - p.1) ≤ g.b - p.1 := min_le_right _ _
    have ht1 : min (p.2 - τ) (S - p.2) ≤ p.2 - τ := min_le_left _ _
    have ht2 : min (p.2 - τ) (S - p.2) ≤ S - p.2 := min_le_right _ _
    have hq1 : q.1 ∈ Icc g.a g.b := ⟨by linarith [ha.1, hx1, hηx], by linarith [ha.2, hx2, hηx]⟩
    have hq2 : τ ≤ q.2 := by linarith [hb.1, ht1, hηt]
    have hq3 : q.2 ≤ S := by linarith [hb.2, ht2, hηt]
    exact hmin ⟨⟨hq1, hq2⟩, hq3⟩
  have hpos := generalLinearOp_pos_of_neg_interior_min' (μ := μ) (ν := ν) (b := b) (c := c) (Θ := Θ)
    hν hη hloc hdx hdxx hdt hneg (by linarith)
  exact absurd hpos (not_lt.mpr heq)


private theorem no_neg_min_interface {g : GeneralIntervalGeom} {τ S δ κ m : ℝ} {w : Function2} {t : ℝ}
    (hδ : 0 < δ) (hθ : 0 < theta τ t) (hbnd : g.a < g.x0 t ∧ g.x0 t < g.b)
    (hτt : τ ≤ t) (htS : t ≤ S)
    (hmin : IsMinOn (Function.uncurry (fun x t => (w x t - m) - δ * foldP g τ κ x t))
      (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) (g.x0 t, t))
    (hjump : interfaceJumpOn g.x0 w t ≤ 0)
    (htrL : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t)) (Iio (g.x0 t)) (g.x0 t))
    (htrR : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t)) (Ioi (g.x0 t)) (g.x0 t)) :
    False := by
  have hρ1 : 0 < g.x0 t - g.a := by linarith [hbnd.1]
  have hρ2 : 0 < g.b - g.x0 t := by linarith [hbnd.2]

  have hLval : HasDerivWithinAt (fun z => (w z t - m) - δ * foldP g τ κ z t)
      (derivWithin (fun z => w z t) (Iio (g.x0 t)) (g.x0 t) - δ * (-(theta τ t)))
      (Iio (g.x0 t)) (g.x0 t) :=
    (htrL.sub_const m).sub ((foldP_hasDerivWithinAt_Iio g τ κ t).const_mul δ)
  have hL := derivWithin_Iio_nonpos_of_le hρ1 hLval (fun y hy1 hy2 => by
    have hy : y ∈ Icc g.a g.b := ⟨by linarith, by linarith⟩
    have hmem : ((y, t) : ℝ × ℝ) ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨hy, hτt⟩, htS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this)

  have hRval : HasDerivWithinAt (fun z => (w z t - m) - δ * foldP g τ κ z t)
      (derivWithin (fun z => w z t) (Ioi (g.x0 t)) (g.x0 t) - δ * theta τ t)
      (Ioi (g.x0 t)) (g.x0 t) :=
    (htrR.sub_const m).sub ((foldP_hasDerivWithinAt_Ioi g τ κ t).const_mul δ)
  have hR := derivWithin_Ioi_nonneg_of_le hρ2 hRval (fun y hy1 hy2 => by
    have hy : y ∈ Icc g.a g.b := ⟨by linarith, by linarith⟩
    have hmem : ((y, t) : ℝ × ℝ) ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨hy, hτt⟩, htS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this)

  have hjumpΘ : interfaceJumpOn g.x0 (fun x t => (w x t - m) - δ * foldP g τ κ x t) t
      = interfaceJumpOn g.x0 w t - 2 * δ * theta τ t := by
    unfold interfaceJumpOn
    have h1 : derivWithin (fun x => (w x t - m) - δ * foldP g τ κ x t) (Iio (g.x0 t)) (g.x0 t)
        = derivWithin (fun z => w z t) (Iio (g.x0 t)) (g.x0 t) - δ * (-(theta τ t)) :=
      (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
    have h2 : derivWithin (fun x => (w x t - m) - δ * foldP g τ κ x t) (Ioi (g.x0 t)) (g.x0 t)
        = derivWithin (fun z => w z t) (Ioi (g.x0 t)) (g.x0 t) - δ * theta τ t :=
      (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
    rw [h1, h2]; ring
  have hnonneg : 0 ≤ interfaceJumpOn g.x0 (fun x t => (w x t - m) - δ * foldP g τ κ x t) t := by
    unfold interfaceJumpOn
    have h1 : derivWithin (fun x => (w x t - m) - δ * foldP g τ κ x t) (Iio (g.x0 t)) (g.x0 t)
        = derivWithin (fun z => w z t) (Iio (g.x0 t)) (g.x0 t) - δ * (-(theta τ t)) :=
      (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
    have h2 : derivWithin (fun x => (w x t - m) - δ * foldP g τ κ x t) (Ioi (g.x0 t)) (g.x0 t)
        = derivWithin (fun z => w z t) (Ioi (g.x0 t)) (g.x0 t) - δ * theta τ t :=
      (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
    rw [h1, h2]
    linarith
  rw [hjumpΘ] at hnonneg
  have hstr : interfaceJumpOn g.x0 w t - 2 * δ * theta τ t < 0 := by
    nlinarith [hjump, hδ, hθ]
  linarith



private theorem no_neg_min_top {g : GeneralIntervalGeom} {τ S ν γ : ℝ} {b c Θ : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hγ : 0 < γ) (hpS : p.2 = S) (hη : 0 < η)
    (hmin : IsMinOn (Function.uncurry Θ) (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p)
    (hp1 : g.a < p.1) (hp2 : p.1 < g.b) (hpt : τ < p.2)
    (hneg : Θ p.1 p.2 < 0) (hc : γ ≤ c p.1 p.2)
    (hdxη : ∀ y ∈ Ioo (p.1 - η) (p.1 + η), HasDerivAt (fun z => Θ z p.2) (dx Θ y p.2) y)
    (hdxx : HasDerivAt (fun y => dx Θ y p.2) (dxx Θ p.1 p.2) p.1)
    (hminx : ∀ y, |y - p.1| < η → Θ p.1 p.2 ≤ Θ y p.2)
    (hdt : HasDerivAt (fun s => Θ p.1 s) (dt Θ p.1 p.2) p.2)
    (heq : generalLinearOp ν μ b c Θ p.1 p.2 ≤ 0) : False := by
  have hdx0 : dx Θ p.1 p.2 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hdxη p.1 (by constructor <;> linarith))
    show ∀ᶠ y in 𝓝 p.1, Θ p.1 p.2 ≤ Θ y p.2
    rw [Metric.eventually_nhds_iff]
    exact ⟨η, hη, fun y hy => hminx y (by simpa [Real.dist_eq] using hy)⟩
  have hdxxnn : 0 ≤ dxx Θ p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη hdxη hdxx hminx
  have hdtle : dt Θ p.1 p.2 ≤ 0 := by
    have hρ' : 0 < p.2 - τ := by linarith
    refine hasDerivAt_nonpos_of_right_min (g := fun s => Θ p.1 s) (D := dt Θ p.1 p.2)
      (S := p.2) (ρ := p.2 - τ) hρ' hdt ?_
    intro s h1 h2
    have hsτ : τ ≤ s := by linarith
    have hsS : s ≤ S := by linarith
    have hsx1 : g.a ≤ p.1 := by linarith
    have hsx2 : p.1 ≤ g.b := by linarith
    have hmem : (p.1, s) ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S} :=
      ⟨⟨⟨hsx1, hsx2⟩, hsτ⟩, hsS⟩
    have := hmin hmem
    simpa [Function.uncurry] using this
  have hval : generalLinearOp ν μ b c Θ p.1 p.2 = ν * dxx Θ p.1 p.2 - μ * dt Θ p.1 p.2 -
      b p.1 p.2 * dx Θ p.1 p.2 - c p.1 p.2 * Θ p.1 p.2 := by
    unfold generalLinearOp; ring
  have hpos : 0 < generalLinearOp ν μ b c Θ p.1 p.2 := by
    rw [hval, hdx0]
    have h1 : 0 < -c p.1 p.2 * Θ p.1 p.2 := by nlinarith [hγ, hc, hneg]
    nlinarith [hν, hdxxnn, hdtle]
  linarith









private noncomputable def dampFac (τ lam t : ℝ) : ℝ := Real.exp (-(lam * (t - τ)))

private noncomputable def scaleFun (τ lam : ℝ) (w : Function2) : Function2 :=
  fun x t => dampFac τ lam t * w x t

private theorem dampFac_pos (τ lam t : ℝ) : 0 < dampFac τ lam t := Real.exp_pos _

private theorem hasDerivAt_dampFac (τ lam t : ℝ) :
    HasDerivAt (dampFac τ lam) (-(lam * dampFac τ lam t)) t := by
  have hinner : HasDerivAt (fun s : ℝ => -(lam * (s - τ))) (-lam) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - τ) (1 : ℝ) t := (hasDerivAt_id t).sub_const τ
    have h2 : HasDerivAt (fun s : ℝ => lam * (s - τ)) (lam * 1) t := h1.const_mul lam
    have h3 : HasDerivAt (fun s : ℝ => -(lam * (s - τ))) (-(lam * 1)) t := h2.neg
    simpa using h3
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * (s - τ))))
      (Real.exp (-(lam * (t - τ))) * (-lam)) t := hinner.exp
  have hval : Real.exp (-(lam * (t - τ))) * (-lam) = -(lam * dampFac τ lam t) := by
    rw [dampFac]; ring
  rw [hval] at hexp
  exact hexp

private theorem continuous_dampFac (τ lam : ℝ) : Continuous (fun p : ℝ × ℝ => dampFac τ lam p.2) := by
  have hinner : Continuous (fun p : ℝ × ℝ => -(lam * (p.2 - τ))) := by fun_prop
  exact Real.continuous_exp.comp hinner

private theorem scaleFun_dx {τ lam : ℝ} {w : Function2} {y t : ℝ}
    (hw : DifferentiableAt ℝ (fun z => w z t) y) :
    dx (scaleFun τ lam w) y t = dampFac τ lam t * dx w y t := by
  have h := (hw.hasDerivAt).const_mul (dampFac τ lam t)
  have hval : HasDerivAt (fun z => dampFac τ lam t * w z t)
      (dampFac τ lam t * dx w y t) y := h
  exact hval.deriv

private theorem scaleFun_hasDerivAt_dx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun z => w z p.2) (dx w p.1 p.2) p.1) :
    HasDerivAt (fun z => scaleFun τ lam w z p.2) (dx (scaleFun τ lam w) p.1 p.2) p.1 := by
  have h := hw.const_mul (dampFac τ lam p.2)
  have hv : dx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dx w p.1 p.2 :=
    scaleFun_dx hw.differentiableAt
  rw [hv]
  simpa [scaleFun] using h

private theorem scaleFun_dxx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hdx : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z)
    (hw2 : HasDerivAt (fun z => dx w z p.2) (dxx w p.1 p.2) p.1) :
    dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2 := by
  have hev : (fun z => dx (scaleFun τ lam w) z p.2)
      =ᶠ[𝓝 p.1] (fun z => dampFac τ lam p.2 * dx w z p.2) := by
    filter_upwards [hdx] with z hz
    exact scaleFun_dx hz.differentiableAt
  have hD : HasDerivAt (fun z => dampFac τ lam p.2 * dx w z p.2)
      (dampFac τ lam p.2 * dxx w p.1 p.2) p.1 := hw2.const_mul _
  rw [show dxx (scaleFun τ lam w) p.1 p.2
      = deriv (fun z => dx (scaleFun τ lam w) z p.2) p.1 from rfl, hev.deriv_eq]
  exact hD.deriv

private theorem scaleFun_hasDerivAt_dt {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2) :
    HasDerivAt (fun s => scaleFun τ lam w p.1 s) (dt (scaleFun τ lam w) p.1 p.2) p.2 := by
  have h := (hasDerivAt_dampFac τ lam p.2).mul hw
  have hv : dt (scaleFun τ lam w) p.1 p.2
      = -(lam * dampFac τ lam p.2) * w p.1 p.2 + dampFac τ lam p.2 * dt w p.1 p.2 := by
    show deriv (fun s => dampFac τ lam s * w p.1 s) p.2 = _
    exact h.deriv
  rw [hv]
  exact h

private theorem scaleFun_dt_val {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2) :
    dt (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2) := by
  have h := (hasDerivAt_dampFac τ lam p.2).mul hw
  have hv : deriv (dampFac τ lam * fun s => w p.1 s) p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2) := by
    rw [h.deriv]; ring
  show deriv (fun s => scaleFun τ lam w p.1 s) p.2 = _
  exact hv

private theorem generalLinearOp_scaleFun {ν τ lam : ℝ} {b c w : Function2} {p : ℝ × ℝ}
    (hdx : dx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dx w p.1 p.2)
    (hdxx : dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2)
    (hdt : dt (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) :
    generalLinearOp ν μ b c (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * generalLinearOp ν μ b (fun x t => c x t - μ * lam) w p.1 p.2 := by
  simp only [generalLinearOp] at *
  rw [hdx, hdxx, hdt]
  have hv : scaleFun τ lam w p.1 p.2 = dampFac τ lam p.2 * w p.1 p.2 := rfl
  rw [hv]
  ring

private theorem continuousOn_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hw : ContinuousOn (Function.uncurry w) S) :
    ContinuousOn (Function.uncurry (scaleFun τ lam w)) S := by
  have hf : Continuous (fun p : ℝ × ℝ => dampFac τ lam p.2) := continuous_dampFac τ lam
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S := hw
  have h : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2 * w p.1 p.2) S :=
    hf.continuousOn.mul hw'
  have hgoal : (fun p : ℝ × ℝ => dampFac τ lam p.2 * w p.1 p.2)
      = Function.uncurry (scaleFun τ lam w) := rfl
  rw [hgoal] at h
  exact h

private theorem hasDerivAt_scaleFun_dx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun z => w z p.2) (dx w p.1 p.2) p.1) :
    HasDerivAt (fun z => scaleFun τ lam w z p.2) (dx (scaleFun τ lam w) p.1 p.2) p.1 :=
  scaleFun_hasDerivAt_dx hw

private theorem spatialC1On_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hw : GeneralSpatialClassOn w S) : GeneralSpatialClassOn (scaleFun τ lam w) S where
  continuous := continuousOn_scaleFun hw.continuous
  has_dx := by
    intro p hp
    exact scaleFun_hasDerivAt_dx (hw.has_dx p hp)
  continuous_dx := by
    intro p0 hp0
    have hf : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2) S :=
      (continuous_dampFac τ lam).continuousOn
    have hmul := hf.mul hw.continuous_dx
    refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hmul p0 hp0) ?_ hp0
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact scaleFun_dx (hw.has_dx p hp).differentiableAt

private theorem parabolicC21On_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hw : GeneralParabolicClassOn w S) : GeneralParabolicClassOn (scaleFun τ lam w) S := by
  have hnb : ∀ {p : ℝ × ℝ}, p ∈ S → {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
    intro p hp
    have hcont : Continuous fun x : ℝ => (x, p.2) := continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)
  have hf : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2) S :=
    (continuous_dampFac τ lam).continuousOn
  refine
    { toGeneralSpatialClassOn := spatialC1On_scaleFun hw.toGeneralSpatialClassOn
      has_dxx := ?_
      has_dt := ?_
      continuous_dxx := ?_
      continuous_dt := ?_ }
  · intro p hp
    have hdxnear : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z := by
      filter_upwards [hnb hp] with z hz
      exact hw.has_dx (z, p.2) hz
    have hcons : HasDerivAt (fun z => dampFac τ lam p.2 * dx w z p.2)
        (dampFac τ lam p.2 * dxx w p.1 p.2) p.1 := (hw.has_dxx p hp).const_mul _
    have hev : (fun z => dx (scaleFun τ lam w) z p.2)
        =ᶠ[𝓝 p.1] (fun z => dampFac τ lam p.2 * dx w z p.2) := by
      filter_upwards [hdxnear] with z hz
      exact scaleFun_dx hz.differentiableAt
    have hv2 : dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2 :=
      scaleFun_dxx hdxnear (hw.has_dxx p hp)
    rw [hv2]
    exact hcons.congr_of_eventuallyEq hev
  · intro p hp
    exact scaleFun_hasDerivAt_dt (hw.has_dt p hp)
  · intro p0 hp0
    have hval : (fun p : ℝ × ℝ => dxx (scaleFun τ lam w) p.1 p.2)
        =ᶠ[𝓝[S] p0] (fun p : ℝ × ℝ => dampFac τ lam p.2 * dxx w p.1 p.2) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hnear : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z := by
        filter_upwards [hnb hp] with z hz
        exact hw.has_dx (z, p.2) hz
      exact scaleFun_dxx hnear (hw.has_dxx p hp)
    have hcont : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2 * dxx w p.1 p.2) S :=
      hf.mul hw.continuous_dxx
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hcont p0 hp0) hval hp0
  · intro p0 hp0
    have hthird : ContinuousOn
        (fun p : ℝ × ℝ => dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) S :=
      hf.mul (hw.continuous_dt.sub (hw.continuous.const_mul lam))
    have hval : (fun p : ℝ × ℝ => dt (scaleFun τ lam w) p.1 p.2)
        =ᶠ[𝓝[S] p0]
          (fun p : ℝ × ℝ => dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact scaleFun_dt_val (hw.has_dt p hp)
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hthird p0 hp0) hval hp0

private theorem futureTraces_scaleFun {g : GeneralIntervalGeom} {τ lam : ℝ} {w : Function2}
    (hw : FutureTracesOn g.x0 (Ioi τ) w) : FutureTracesOn g.x0 (Ioi τ) (scaleFun τ lam w) where
  left := by
    intro t ht
    have hbase := hw.left t ht
    have h := hbase.const_mul (dampFac τ lam t)
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t))
        (Iio (g.x0 t)) (g.x0 t) := by
      simpa [scaleFun, mul_comm] using h
    show HasDerivWithinAt (fun x => scaleFun τ lam w x t)
      (derivWithin (fun x => scaleFun τ lam w x t) (Iio (g.x0 t)) (g.x0 t))
      (Iio (g.x0 t)) (g.x0 t)
    rw [hv.derivWithin (uniqueDiffWithinAt_Iio _)]
    exact hv
  right := by
    intro t ht
    have hbase := hw.right t ht
    have h := hbase.const_mul (dampFac τ lam t)
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t))
        (Ioi (g.x0 t)) (g.x0 t) := by
      simpa [scaleFun, mul_comm] using h
    show HasDerivWithinAt (fun x => scaleFun τ lam w x t)
      (derivWithin (fun x => scaleFun τ lam w x t) (Ioi (g.x0 t)) (g.x0 t))
      (Ioi (g.x0 t)) (g.x0 t)
    rw [hv.derivWithin (uniqueDiffWithinAt_Ioi _)]
    exact hv

private theorem ibClass_scaleFun {g : GeneralIntervalGeom} {τ lam : ℝ} {w : Function2}
    (hx : Continuous g.x0) (hw : IBClassOn g τ w) : IBClassOn g τ (scaleFun τ lam w) where
  continuous := continuousOn_scaleFun hw.continuous
  parabolic_m := parabolicC21On_scaleFun ((isOpen_leftSide hx).inter (isOpen_futureOpenOn τ))
    hw.parabolic_m
  parabolic_p := parabolicC21On_scaleFun ((isOpen_rightSide hx).inter (isOpen_futureOpenOn τ))
    hw.parabolic_p
  traces := futureTraces_scaleFun hw.traces

private theorem interfaceJump_scaleFun {g : GeneralIntervalGeom} {τ lam t : ℝ} {w : Function2}
    (hL : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t)) (Iio (g.x0 t)) (g.x0 t))
    (hR : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t)) (Ioi (g.x0 t)) (g.x0 t)) :
    interfaceJumpOn g.x0 (scaleFun τ lam w) t = dampFac τ lam t * interfaceJumpOn g.x0 w t := by
  have h1 : derivWithin (fun x => scaleFun τ lam w x t) (Iio (g.x0 t)) (g.x0 t)
      = dampFac τ lam t * derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) := by
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t))
        (Iio (g.x0 t)) (g.x0 t) := by
      have := hL.const_mul (dampFac τ lam t)
      simpa [scaleFun, mul_comm] using this
    exact hv.derivWithin (uniqueDiffWithinAt_Iio _)
  have h2 : derivWithin (fun x => scaleFun τ lam w x t) (Ioi (g.x0 t)) (g.x0 t)
      = dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) := by
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t))
        (Ioi (g.x0 t)) (g.x0 t) := by
      have := hR.const_mul (dampFac τ lam t)
      simpa [scaleFun, mul_comm] using this
    exact hv.derivWithin (uniqueDiffWithinAt_Ioi _)
  unfold interfaceJumpOn
  rw [h1, h2]
  ring

private theorem negativeJumpOn_scaleFun {g : GeneralIntervalGeom} {τ lam : ℝ} {w : Function2}
    (h : NegativeJumpOn g.x0 w (Ioi τ)) (htr : FutureTracesOn g.x0 (Ioi τ) w) :
    NegativeJumpOn g.x0 (scaleFun τ lam w) (Ioi τ) := by
  intro t ht hneg
  have hfac : 0 < dampFac τ lam t := dampFac_pos τ lam t
  have hwneg : w (g.x0 t) t < 0 := by
    by_contra hle
    have hle : 0 ≤ w (g.x0 t) t := not_lt.mp hle
    have hneg' : dampFac τ lam t * w (g.x0 t) t < 0 := hneg
    have : 0 ≤ dampFac τ lam t * w (g.x0 t) t := mul_nonneg hfac.le hle
    linarith
  have hle := h t ht hwneg
  rw [interfaceJump_scaleFun (htr.left t ht) (htr.right t ht)]
  nlinarith

private theorem dampFac_self (τ lam : ℝ) : dampFac τ lam τ = 1 := by
  simp [dampFac]

private theorem generalLinearOp_scaleFun_of_parabolic {ν τ lam : ℝ} {b c w : Function2} {S : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hS : IsOpen S) (hq : q ∈ S) (hw : GeneralParabolicClassOn w S) :
    generalLinearOp ν μ b c (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * generalLinearOp ν μ b (fun x t => c x t - μ * lam) w q.1 q.2 := by
  have hnb : ∀ᶠ z in 𝓝 q.1, (z, q.2) ∈ S := by
    have hcont : Continuous fun x : ℝ => (x, q.2) := continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := q.1)).preimage_mem_nhds (hS.mem_nhds hq)
  have hdxnear : ∀ᶠ z in 𝓝 q.1, HasDerivAt (fun z' => w z' q.2) (dx w z q.2) z := by
    filter_upwards [hnb] with z hz
    exact hw.has_dx (z, q.2) hz
  have hdx : dx (scaleFun τ lam w) q.1 q.2 = dampFac τ lam q.2 * dx w q.1 q.2 :=
    scaleFun_dx (hw.has_dx q hq).differentiableAt
  have hdxx : dxx (scaleFun τ lam w) q.1 q.2 = dampFac τ lam q.2 * dxx w q.1 q.2 :=
    scaleFun_dxx hdxnear (hw.has_dxx q hq)
  have hdt : dt (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * (dt w q.1 q.2 - lam * w q.1 q.2) :=
    scaleFun_dt_val (hw.has_dt q hq)
  exact generalLinearOp_scaleFun hdx hdxx hdt

private theorem generalLinearOp_scaleFun_add {ν τ lam : ℝ} {b c w : Function2} {S : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hS : IsOpen S) (hq : q ∈ S) (hw : GeneralParabolicClassOn w S) :
    generalLinearOp ν μ b (fun x t => c x t + μ * lam) (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * generalLinearOp ν μ b c w q.1 q.2 := by
  have h := generalLinearOp_scaleFun_of_parabolic (μ := μ) (S := S) (τ := τ) (lam := lam) (ν := ν) (b := b)
    (c := fun x t => c x t + μ * lam) (w := w) hS hq hw
  have hfun : (fun x t : ℝ => (fun x t => c x t + μ * lam) x t - μ * lam) = c := by
    funext x t; ring
  rw [hfun] at h
  exact h







private theorem lt_of_abs_sub_lt_abs_sub {a b y : ℝ} (h : |y - a| < |a - b|) :
    (a < b → y < b) ∧ (b < a → b < y) := by
  constructor
  · intro hab
    have h1 : |a - b| = b - a := by rw [abs_of_neg (by linarith : a - b < 0)]; ring
    have h2 : y - a ≤ |y - a| := le_abs_self _
    linarith
  · intro hba
    have h1 : |a - b| = a - b := abs_of_pos (by linarith : 0 < a - b)
    have h2 : -(y - a) ≤ |y - a| := neg_le_abs _
    linarith

private theorem foldP_hasDerivAt_t_of_ne {g : GeneralIntervalGeom} {τ κ x t : ℝ}
    (hx0c : ContinuousAt g.x0 t) (hx0d : HasDerivAt g.x0 (deriv g.x0 t) t)
    (h : x ≠ g.x0 t) :
    HasDerivAt (fun s => foldP g τ κ x s) (dt (fun x t => foldP g τ κ x t) x t) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun s => foldP g τ κ x s) =ᶠ[𝓝 t] (fun s => foldL g τ κ x s) := by
      filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      exact foldP_eq_foldL hs
    have hval : dt (fun x t => foldP g τ κ x t) x t
        = Real.exp (-(t - τ)) * ((g.x0 t - x) + κ) + theta τ t * deriv g.x0 t :=
      foldP_dt_of_gt hx0c hx0d hlt
    rw [hval]
    exact (foldL_hasDerivAt_t (g := g) (τ := τ) (κ := κ) (x := x) (t := t) hx0d).congr_of_eventuallyEq
      hev
  · have hev : (fun s => foldP g τ κ x s) =ᶠ[𝓝 t] (fun s => foldR g τ κ x s) := by
      filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds hgt)] with s hs
      exact foldP_eq_foldR hs
    have hval : dt (fun x t => foldP g τ κ x t) x t
        = Real.exp (-(t - τ)) * ((x - g.x0 t) + κ) + theta τ t * (-deriv g.x0 t) :=
      foldP_dt_of_lt hx0c hx0d hgt
    rw [hval]
    exact (foldR_hasDerivAt_t (g := g) (τ := τ) (κ := κ) (x := x) (t := t) hx0d).congr_of_eventuallyEq
      hev

private noncomputable def thetaP (g : GeneralIntervalGeom) (τ m δ κ : ℝ) (w : Function2) : Function2 :=
  fun x t => (w x t - m) - δ * foldP g τ κ x t

private theorem foldP_hasDerivAt_x_of_ne {g : GeneralIntervalGeom} {τ κ y t : ℝ} (h : y ≠ g.x0 t) :
    HasDerivAt (fun z => foldP g τ κ z t) (dx (fun x t => foldP g τ κ x t) y t) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [foldP_dx_of_gt hlt]; exact foldP_hasDerivAt_of_lt hlt
  · rw [foldP_dx_of_lt hgt]; exact foldP_hasDerivAt_of_gt hgt

private theorem thetaP_dx {g : GeneralIntervalGeom} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hw : HasDerivAt (fun z => w z t) (dx w y t) y) :
    dx (thetaP g τ m δ κ w) y t
      = dx w y t - δ * dx (fun x t => foldP g τ κ x t) y t := by
  have hφ := foldP_hasDerivAt_x_of_ne (g := g) (τ := τ) (κ := κ) hne
  have hcomb : HasDerivAt (fun z => thetaP g τ m δ κ w z t)
      (dx w y t - δ * dx (fun x t => foldP g τ κ x t) y t) y :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

private theorem thetaP_dxx {g : GeneralIntervalGeom} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    dxx (thetaP g τ m δ κ w) y t = dxx w y t := by
  have hev : (fun z => dx (thetaP g τ m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldP g τ κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds (show y ∈ ({g.x0 t} : Set ℝ)ᶜ from hne)]
      with z hz hzne
    exact thetaP_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldP g τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => -(theta τ t)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldP_dx_of_gt hz
    have hev2 : (fun z => dx (thetaP g τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * -(theta τ t)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * -(theta τ t)) (dxx w y t) y :=
      hw2.sub_const (δ * -(theta τ t))
    rw [show dxx (thetaP g τ m δ κ w) y t
        = deriv (fun z => dx (thetaP g τ m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]
  · have hconst : (fun z => dx (fun x t => foldP g τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => theta τ t) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldP_dx_of_lt hz
    have hev2 : (fun z => dx (thetaP g τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * theta τ t) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * theta τ t) (dxx w y t) y :=
      hw2.sub_const (δ * theta τ t)
    rw [show dxx (thetaP g τ m δ κ w) y t
        = deriv (fun z => dx (thetaP g τ m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]

private theorem thetaP_hasDerivAt_dxx {g : GeneralIntervalGeom} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    HasDerivAt (fun z => dx (thetaP g τ m δ κ w) z t)
      (dxx (thetaP g τ m δ κ w) y t) y := by
  have hd : dxx (thetaP g τ m δ κ w) y t = dxx w y t := thetaP_dxx (κ := κ) hne hwnear hw2
  rw [hd]
  have hev : (fun z => dx (thetaP g τ m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldP g τ κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds (show y ∈ ({g.x0 t} : Set ℝ)ᶜ from hne)]
      with z hz hzne
    exact thetaP_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldP g τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => -(theta τ t)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldP_dx_of_gt hz
    have hev2 : (fun z => dx (thetaP g τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * -(theta τ t)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * -(theta τ t))).congr_of_eventuallyEq hev2
  · have hconst : (fun z => dx (fun x t => foldP g τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => theta τ t) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldP_dx_of_lt hz
    have hev2 : (fun z => dx (thetaP g τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * theta τ t) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * theta τ t)).congr_of_eventuallyEq hev2

private theorem thetaP_dt_val {g : GeneralIntervalGeom} {τ m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldP g τ κ x s) (dt (fun x t => foldP g τ κ x t) x t) t) :
    dt (thetaP g τ m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldP g τ κ x t) x t := by
  have hcomb : HasDerivAt (fun s => thetaP g τ m δ κ w x s)
      (dt w x t - δ * dt (fun x t => foldP g τ κ x t) x t) t :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

private theorem generalLinearOp_thetaP_eq {g : GeneralIntervalGeom} {τ m δ κ ν : ℝ} {b c w : Function2} {p : ℝ × ℝ}
    (hdx : dx (thetaP g τ m δ κ w) p.1 p.2
      = dx w p.1 p.2 - δ * dx (fun x t => foldP g τ κ x t) p.1 p.2)
    (hdxx : dxx (thetaP g τ m δ κ w) p.1 p.2 = dxx w p.1 p.2)
    (hdxx0 : dxx (fun x t => foldP g τ κ x t) p.1 p.2 = 0)
    (hdt : dt (thetaP g τ m δ κ w) p.1 p.2
      = dt w p.1 p.2 - δ * dt (fun x t => foldP g τ κ x t) p.1 p.2) :
    generalLinearOp ν μ b c (thetaP g τ m δ κ w) p.1 p.2
      = generalLinearOp ν μ b c w p.1 p.2 + c p.1 p.2 * m
        - δ * generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) p.1 p.2 := by
  simp only [generalLinearOp] at *
  rw [hdx, hdxx, hdxx0, hdt]
  have hv : thetaP g τ m δ κ w p.1 p.2
      = (w p.1 p.2 - m) - δ * foldP g τ κ p.1 p.2 := rfl
  rw [hv]
  ring

private theorem generalLinearOp_thetaP_leb {g : GeneralIntervalGeom} {τ ν γ N M K κ δ m : ℝ}
    {b c w : Function2} {p : ℝ × ℝ}
    (hm : m < 0) (hδ : 0 < δ)
    (hcl : γ ≤ c p.1 p.2)
    (hLw : generalLinearOp ν μ b c w p.1 p.2 ≤ 0)
    (hLφ : -(μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ)) ≤
      generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) p.1 p.2)
    (hδM : δ * (μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ)) ≤ γ * (-m))
    (hid : generalLinearOp ν μ b c (thetaP g τ m δ κ w) p.1 p.2
      = generalLinearOp ν μ b c w p.1 p.2 + c p.1 p.2 * m
        - δ * generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) p.1 p.2) :
    generalLinearOp ν μ b c (thetaP g τ m δ κ w) p.1 p.2 ≤ 0 := by
  rw [hid]
  have hcm : c p.1 p.2 * m ≤ γ * m := by nlinarith
  have hδφ : -δ * generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) p.1 p.2
      ≤ δ * (μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ)) := by nlinarith
  nlinarith

private theorem damped_min_slab {g : GeneralIntervalGeom} {τ S ν γ N M K κ : ℝ} {b c w : Function2}
    (hν : 0 < ν) (hμ : 0 < μ) (hγ : 0 < γ) (hγN : γ ≤ N) (hM : 0 ≤ M) (hκpos : 0 < κ)
    (hτS : τ < S)
    (hx0c : Continuous g.x0) (hx0d : ∀ t, HasDerivAt g.x0 (deriv g.x0 t) t)
    (hx0K : ∀ t ∈ Icc τ S, |deriv g.x0 t| ≤ K)
    (hinside : ∀ t, g.x0 t ∈ Ioo g.a g.b)
    (hlb : ∀ p ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, p.2 ≤ S →
      |b p.1 p.2| ≤ M ∧ γ ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ N)
    (hrb : ∀ p ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, p.2 ≤ S →
      |b p.1 p.2| ≤ M ∧ γ ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ N)
    (hcont : ContinuousOn (Function.uncurry w) (futureClosedOn g.a g.b τ))
    (hpm : GeneralParabolicClassOn w (leftOpenOn g.a g.x0 ∩ futureOpenOn τ))
    (hpp : GeneralParabolicClassOn w (rightOpenOn g.b g.x0 ∩ futureOpenOn τ))
    (htr : FutureTracesOn g.x0 (Ioi τ) w)
    (hinit : ∀ x ∈ Icc g.a g.b, 0 ≤ w x τ)
    (hbdy : ∀ t, τ ≤ t → 0 ≤ w g.a t ∧ 0 ≤ w g.b t)
    (hjump : NegativeJumpOn g.x0 w (Ioi τ))
    (hL : ∀ p ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, p.2 ≤ S → w p.1 p.2 < 0 →
      generalLinearOp ν μ b c w p.1 p.2 ≤ 0)
    (hR : ∀ p ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, p.2 ≤ S → w p.1 p.2 < 0 →
      generalLinearOp ν μ b c w p.1 p.2 ≤ 0) :
    ∀ p ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}, 0 ≤ w p.1 p.2 := by
  have hdiam : 0 < g.b - g.a := sub_pos.mpr g.hab
  intro p hp
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  obtain ⟨r, hrK, hminr⟩ := exists_isMinOn_slab g (w := w) hcont hτS.le
  set m : ℝ := w r.1 r.2 with hmdef
  have hm_lt : m < 0 := by
    have h1 : w r.1 r.2 ≤ w p.1 p.2 := hminr hp
    rw [hmdef]; linarith
  have hκnn : 0 ≤ κ := hκpos.le
  have hKnn : 0 ≤ K := by
    have h := hx0K τ ⟨le_refl τ, hτS.le⟩
    linarith [abs_nonneg (deriv g.x0 τ)]
  set N1 : ℝ := μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ) with hN1def
  have hN1pos : 0 < N1 := by
    have h1 : 0 < μ * ((g.b - g.a) + κ + K) := by nlinarith
    rw [hN1def]; nlinarith
  have hNnn : 0 ≤ N := le_trans hγ.le hγN
  set δ : ℝ := min ((-m) / (2 * ((g.b - g.a) + κ))) (γ * (-m) / N1) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    apply lt_min
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : (0:ℝ) < 2 * ((g.b - g.a) + κ) := by nlinarith
      exact div_pos h1 h2
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : 0 < γ * (-m) := mul_pos hγ h1
      exact div_pos h2 hN1pos
  have hδ1 : δ * ((g.b - g.a) + κ) ≤ -m := by
    have hle : δ ≤ (-m) / (2 * ((g.b - g.a) + κ)) := by rw [hδdef]; exact min_le_left _ _
    have h2 : (0:ℝ) < 2 * ((g.b - g.a) + κ) := by nlinarith
    have hstep : δ * ((g.b - g.a) + κ) ≤ ((-m) / (2 * ((g.b - g.a) + κ))) * ((g.b - g.a) + κ) :=
      mul_le_mul_of_nonneg_right hle (by nlinarith)
    have heq : ((-m) / (2 * ((g.b - g.a) + κ))) * ((g.b - g.a) + κ) = (-m) / 2 := by
      rw [div_mul_eq_mul_div]; field_simp
    rw [heq] at hstep; linarith
  have hδ2 : δ * N1 ≤ γ * (-m) := by
    have hle : δ ≤ γ * (-m) / N1 := by rw [hδdef]; exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle hN1pos.le
    rwa [div_mul_cancel₀ _ hN1pos.ne'] at h

  have hwneg_of_neg : ∀ (q : ℝ × ℝ), g.a ≤ q.1 → q.1 ≤ g.b → τ ≤ q.2 →
      thetaP g τ m δ κ w q.1 q.2 < 0 → w q.1 q.2 < 0 := by
    intro q hq1 hq2 hqτ hΘneg
    have hφ : foldP g τ κ q.1 q.2 ≤ (g.b - g.a) + κ :=
      (abs_le.mp (abs_foldP_le hqτ hq1 hq2 (hinside q.2).1 (hinside q.2).2 hκnn)).2
    have hv : thetaP g τ m δ κ w q.1 q.2
        = (w q.1 q.2 - m) - δ * foldP g τ κ q.1 q.2 := rfl
    have hδφ : δ * foldP g τ κ q.1 q.2 ≤ -m :=
      le_trans (mul_le_mul_of_nonneg_left hφ hδpos.le) hδ1
    rw [hv] at hΘneg
    linarith

  have data : ∀ (q : ℝ × ℝ) (η : ℝ), g.a < q.1 → q.1 < g.b → τ < q.2 → q.2 ≤ S →
      q.1 ≠ g.x0 q.2 → thetaP g τ m δ κ w q.1 q.2 < 0 → 0 < η →
      η ≤ |q.1 - g.x0 q.2| → η ≤ q.1 - g.a → η ≤ g.b - q.1 →
      (∀ y ∈ Ioo (q.1 - η) (q.1 + η),
          HasDerivAt (fun z => thetaP g τ m δ κ w z q.2)
            (dx (thetaP g τ m δ κ w) y q.2) y) ∧
      HasDerivAt (fun y => dx (thetaP g τ m δ κ w) y q.2)
        (dxx (thetaP g τ m δ κ w) q.1 q.2) q.1 ∧
      HasDerivAt (fun t => thetaP g τ m δ κ w q.1 t)
        (dt (thetaP g τ m δ κ w) q.1 q.2) q.2 ∧
      generalLinearOp ν μ b c (thetaP g τ m δ κ w) q.1 q.2 ≤ 0 := by
    intro q η hq1 hq2 hqτ hqS hne hΘneg hη hηne hη1 hη2
    have hqτle : τ ≤ q.2 := hqτ.le
    have hsides : q.1 < g.x0 q.2 ∨ g.x0 q.2 < q.1 := lt_or_gt_of_ne hne
    have hwneg : w q.1 q.2 < 0 := hwneg_of_neg q hq1.le hq2.le hqτle hΘneg
    obtain ⟨hbq, hcq1, hcq2, hLw⟩ :
        |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N ∧
          generalLinearOp ν μ b c w q.1 q.2 ≤ 0 := by
      rcases hsides with hlt | hgt
      · have hmem : q ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ :=
          ⟨⟨hq1, hlt⟩, hqτ⟩
        obtain ⟨h1, h2, h3⟩ := hlb q hmem hqS
        exact ⟨h1, h2, h3, hL q hmem hqS hwneg⟩
      · have hmem : q ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ :=
          ⟨⟨hgt, hq2⟩, hqτ⟩
        obtain ⟨h1, h2, h3⟩ := hrb q hmem hqS
        exact ⟨h1, h2, h3, hR q hmem hqS hwneg⟩
    have hwdx : HasDerivAt (fun z => w z q.2) (dx w q.1 q.2) q.1 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dx q ⟨⟨hq1, hlt⟩, hqτ⟩
      · exact hpp.has_dx q ⟨⟨hgt, hq2⟩, hqτ⟩
    have hw2 : HasDerivAt (fun z => dx w z q.2) (dxx w q.1 q.2) q.1 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dxx q ⟨⟨hq1, hlt⟩, hqτ⟩
      · exact hpp.has_dxx q ⟨⟨hgt, hq2⟩, hqτ⟩
    have hwdt : HasDerivAt (fun s => w q.1 s) (dt w q.1 q.2) q.2 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dt q ⟨⟨hq1, hlt⟩, hqτ⟩
      · exact hpp.has_dt q ⟨⟨hgt, hq2⟩, hqτ⟩
    have hwnear : ∀ᶠ z in 𝓝 q.1, HasDerivAt (fun z' => w z' q.2) (dx w z q.2) z := by
      rcases hsides with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hq1] with z hz1 hz2
        have hz3 : z < g.b := lt_trans hz1 (hinside q.2).2
        exact hpm.has_dx (z, q.2) ⟨⟨hz2, hz1⟩, hqτ⟩
      · filter_upwards [Ioi_mem_nhds hgt, Iio_mem_nhds hq2] with z hz1 hz2
        have hz3 : g.a < z := lt_trans (hinside q.2).1 hz1
        exact hpp.has_dx (z, q.2) ⟨⟨hz1, hz2⟩, hqτ⟩
    have hx0cAt : ContinuousAt g.x0 q.2 := hx0c.continuousAt
    have hx0dAt : HasDerivAt g.x0 (deriv g.x0 q.2) q.2 := hx0d q.2
    have hKq : |deriv g.x0 q.2| ≤ K := hx0K q.2 ⟨hqτle, hqS⟩
    have hdxv : dx (thetaP g τ m δ κ w) q.1 q.2
        = dx w q.1 q.2 - δ * dx (fun x t => foldP g τ κ x t) q.1 q.2 :=
      thetaP_dx (g := g) (τ := τ) (m := m) (δ := δ) (κ := κ) hne hwdx
    have hdxxv : dxx (thetaP g τ m δ κ w) q.1 q.2 = dxx w q.1 q.2 :=
      thetaP_dxx (κ := κ) hne hwnear hw2
    have hφdt : HasDerivAt (fun s => foldP g τ κ q.1 s)
        (dt (fun x t => foldP g τ κ x t) q.1 q.2) q.2 :=
      foldP_hasDerivAt_t_of_ne hx0cAt hx0dAt hne
    have hdtv : dt (thetaP g τ m δ κ w) q.1 q.2
        = dt w q.1 q.2 - δ * dt (fun x t => foldP g τ κ x t) q.1 q.2 :=
      thetaP_dt_val hwdt hφdt
    have hdxx0 : dxx (fun x t => foldP g τ κ x t) q.1 q.2 = 0 := foldP_dxx_of_ne hne
    have hLφ : -(μ * ((g.b - g.a) + κ + K) + M + N * ((g.b - g.a) + κ)) ≤
        generalLinearOp ν μ b c (fun x t => foldP g τ κ x t) q.1 q.2 :=
      generalLinearOp_foldP_ge (g := g) (τ := τ) (κ := κ) (ν := ν) (K := K) (M := M) (N := N)
        (b := b) (c := c) (x := q.1) (t := q.2)
        hν hμ hκnn hM hNnn hsides hx0cAt hx0dAt hbq hcq2 hKq hqτle hq1.le hq2.le
        (hinside q.2).1 (hinside q.2).2
    have hid := generalLinearOp_thetaP_eq (μ := μ) (ν := ν) (b := b) (c := c) (p := q) hdxv hdxxv hdxx0 hdtv
    have heq : generalLinearOp ν μ b c (thetaP g τ m δ κ w) q.1 q.2 ≤ 0 :=
      generalLinearOp_thetaP_leb (γ := γ) (N := N) (M := M) (K := K) (κ := κ) (δ := δ) (m := m)
        (ν := ν) (b := b) (c := c) (w := w) (p := q)
        hm_lt hδpos hcq1 hLw hLφ (by simpa [hN1def] using hδ2) hid
    refine ⟨?_, ?_, ?_, heq⟩
    · intro y hy
      have hylt : |y - q.1| < η := by
        rw [abs_lt]; constructor <;> [linarith [hy.1]; linarith [hy.2]]
      have hyabs : |y - q.1| < |q.1 - g.x0 q.2| := lt_of_lt_of_le hylt hηne
      have hyne : y ≠ g.x0 q.2 := by
        rcases hsides with hlt | hgt
        · have := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt; linarith
        · have := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt; linarith
      have hyin : g.a < y ∧ y < g.b := by
        constructor
        · have h1 : -(y - q.1) ≤ |y - q.1| := neg_le_abs _
          have h2 : |y - q.1| < q.1 - g.a := lt_of_lt_of_le hylt hη1
          linarith
        · have h1 : y - q.1 ≤ |y - q.1| := le_abs_self _
          have h2 : |y - q.1| < g.b - q.1 := lt_of_lt_of_le hylt hη2
          linarith
      have hwdy : HasDerivAt (fun z => w z q.2) (dx w y q.2) y := by
        rcases hsides with hlt | hgt
        · have hys : y < g.x0 q.2 := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt
          exact hpm.has_dx (y, q.2) ⟨⟨hyin.1, hys⟩, hqτ⟩
        · have hys : g.x0 q.2 < y := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt
          exact hpp.has_dx (y, q.2) ⟨⟨hys, hyin.2⟩, hqτ⟩
      have hφy := foldP_hasDerivAt_x_of_ne (g := g) (τ := τ) (κ := κ) hyne
      have hcomb : HasDerivAt (fun z => thetaP g τ m δ κ w z q.2)
          (dx w y q.2 - δ * dx (fun x t => foldP g τ κ x t) y q.2) y :=
        (hwdy.sub_const m).sub (hφy.const_mul δ)
      rw [thetaP_dx (g := g) (τ := τ) (m := m) (δ := δ) (κ := κ) hyne hwdy]
      exact hcomb
    · exact thetaP_hasDerivAt_dxx (κ := κ) hne hwnear hw2
    · have hcomb : HasDerivAt (fun s => thetaP g τ m δ κ w q.1 s)
          (dt w q.1 q.2 - δ * dt (fun x t => foldP g τ κ x t) q.1 q.2) q.2 :=
        (hwdt.sub_const m).sub (hφdt.const_mul δ)
      rw [hdtv]
      exact hcomb

  have hkey : ∀ q ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S},
      0 ≤ thetaP g τ m δ κ w q.1 q.2 := by
    intro q hq
    by_contra hqn
    have hqneg : thetaP g τ m δ κ w q.1 q.2 < 0 := not_le.mp hqn
    have hΘcont : ContinuousOn (fun z : ℝ × ℝ => thetaP g τ m δ κ w z.1 z.2)
        (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2 - m)
          (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
        (hcont.mono inter_subset_left).sub continuousOn_const
      have h2 : ContinuousOn (fun z : ℝ × ℝ => δ * foldP g τ κ z.1 z.2)
          (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
        ((continuousOn_foldP hx0c).mono inter_subset_left).const_mul δ
      exact h1.sub h2
    obtain ⟨s, hsK, hminS⟩ := (isCompact_futureClosed_slab g τ S).exists_isMinOn
      (nonempty_futureClosed_slab g hτS.le) hΘcont
    have hsneg : thetaP g τ m δ κ w s.1 s.2 < 0 := lt_of_le_of_lt (hminS hq) hqneg
    have hminS_all : ∀ q : ℝ × ℝ, q ∈ futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S} →
        thetaP g τ m δ κ w s.1 s.2 ≤ thetaP g τ m δ κ w q.1 q.2 := by
      intro q hq'
      exact hminS hq'
    have hs1 : g.a ≤ s.1 := hsK.1.1.1
    have hs2 : s.1 ≤ g.b := hsK.1.1.2
    have hsτ : τ ≤ s.2 := hsK.1.2
    have hsS : s.2 ≤ S := hsK.2
    rcases eq_or_lt_of_le hsτ with hτ0 | hτ1
    · have hφ0 : foldP g τ κ s.1 s.2 = 0 := (foldP_zero_iff hsτ hκpos).mpr hτ0.symm
      have hws : 0 ≤ w s.1 s.2 := by
        rw [← hτ0]; exact hinit s.1 ⟨hs1, hs2⟩
      have hv : thetaP g τ m δ κ w s.1 s.2
          = (w s.1 s.2 - m) - δ * foldP g τ κ s.1 s.2 := rfl
      rw [hv, hφ0] at hsneg
      linarith
    · by_cases hxb : s.1 = g.a ∨ s.1 = g.b
      · have hws : 0 ≤ w s.1 s.2 := by
          rcases hxb with h | h
          · rw [h]; exact (hbdy s.2 hsτ).1
          · rw [h]; exact (hbdy s.2 hsτ).2
        have hφle : foldP g τ κ s.1 s.2 ≤ (g.b - g.a) + κ :=
          (abs_le.mp (abs_foldP_le hsτ hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκnn)).2
        have hv : thetaP g τ m δ κ w s.1 s.2
            = (w s.1 s.2 - m) - δ * foldP g τ κ s.1 s.2 := rfl
        have hδφ : δ * foldP g τ κ s.1 s.2 ≤ -m :=
          le_trans (mul_le_mul_of_nonneg_left hφle hδpos.le) hδ1
        rw [hv] at hsneg
        linarith
      · have hsx1 : g.a < s.1 := lt_of_le_of_ne hs1 (by
          intro h; exact hxb (Or.inl h.symm))
        have hsx2 : s.1 < g.b := lt_of_le_of_ne hs2 (by
          intro h; exact hxb (Or.inr h))
        by_cases hiface : s.1 = g.x0 s.2
        · have hminΘ : IsMinOn (Function.uncurry (thetaP g τ m δ κ w))
              (futureClosedOn g.a g.b τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) (g.x0 s.2, s.2) := by
            have he : (g.x0 s.2, s.2) = s := by rw [← hiface]
            rw [he]; exact hminS
          have hwneg : w (g.x0 s.2) s.2 < 0 := by
            have h := hwneg_of_neg s hs1 hs2 hsτ hsneg
            rwa [hiface] at h
          have hjs : interfaceJumpOn g.x0 w s.2 ≤ 0 := hjump s.2 hτ1 hwneg
          exact no_neg_min_interface (g := g) (τ := τ) (S := S) (δ := δ) (κ := κ) (m := m)
            (w := w) (t := s.2) hδpos (theta_pos hτ1) (hinside s.2) hsτ hsS hminΘ hjs
            (htr.left s.2 hτ1) (htr.right s.2 hτ1)
        ·
          have hbds : |b s.1 s.2| ≤ M ∧ γ ≤ c s.1 s.2 ∧ c s.1 s.2 ≤ N ∧
              generalLinearOp ν μ b c w s.1 s.2 ≤ 0 := by
            rcases lt_or_gt_of_ne hiface with hlt | hgt
            · have hmem : s ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ :=
                ⟨⟨hsx1, hlt⟩, hτ1⟩
              obtain ⟨h1, h2, h3⟩ := hlb s hmem hsS
              exact ⟨h1, h2, h3, hL s hmem hsS (hwneg_of_neg s hs1 hs2 hsτ hsneg)⟩
            · have hmem : s ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ :=
                ⟨⟨hgt, hsx2⟩, hτ1⟩
              obtain ⟨h1, h2, h3⟩ := hrb s hmem hsS
              exact ⟨h1, h2, h3, hR s hmem hsS (hwneg_of_neg s hs1 hs2 hsτ hsneg)⟩
          obtain ⟨hbq, hcq1, hcq2, hLw⟩ := hbds
          by_cases htop : s.2 = S
          ·
            set X : ℝ := min (min (s.1 - g.a) (g.b - s.1))
              (min (s.2 - τ) |s.1 - g.x0 s.2|) with hXdef
            have hXpos : 0 < X := by
              rw [hXdef]
              apply lt_min
              · exact lt_min (by linarith) (by linarith)
              · exact lt_min (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hiface))
            set η : ℝ := X / 2 with hηdef
            have hηpos : 0 < η := by rw [hηdef]; linarith
            have hηX : η ≤ X := by rw [hηdef]; linarith
            have hη1 : η ≤ s.1 - g.a := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_left _ _))
              linarith
            have hη2 : η ≤ g.b - s.1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_right _ _))
              linarith
            have hηne : η ≤ |s.1 - g.x0 s.2| := by
              have := le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
              linarith
            obtain ⟨hdxη, hdxx, hdt, heq⟩ :=
              data s η hsx1 hsx2 hτ1 hsS hiface hsneg hηpos hηne hη1 hη2
            have hminx : ∀ y, |y - s.1| < η →
                thetaP g τ m δ κ w s.1 s.2 ≤ thetaP g τ m δ κ w y s.2 := by
              intro y hy
              have hy1 : g.a ≤ y := by
                have h1 : -(y - s.1) ≤ |y - s.1| := neg_le_abs _
                have h2 : |y - s.1| < s.1 - g.a := lt_of_lt_of_le hy hη1
                linarith
              have hy2 : y ≤ g.b := by
                have h1 : y - s.1 ≤ |y - s.1| := le_abs_self _
                have h2 : |y - s.1| < g.b - s.1 := lt_of_lt_of_le hy hη2
                linarith
              exact hminS_all (y, s.2) ⟨⟨⟨hy1, hy2⟩, hsτ⟩, hsS⟩
            exact no_neg_min_top (τ := τ) (S := S) (ν := ν) (γ := γ) (b := b) (c := c)
              (Θ := thetaP g τ m δ κ w) (p := s) (η := η)
              hν hμ hγ htop hηpos hminS hsx1 hsx2 hτ1 hsneg hcq1
              hdxη hdxx hminx hdt heq
          ·
            have hsS' : s.2 < S := lt_of_le_of_ne hsS htop
            set X : ℝ := min (min (s.1 - g.a) (g.b - s.1))
              (min (min (s.2 - τ) (S - s.2)) |s.1 - g.x0 s.2|) with hXdef
            have hXpos : 0 < X := by
              rw [hXdef]
              apply lt_min
              · exact lt_min (by linarith) (by linarith)
              · exact lt_min (lt_min (by linarith) (by linarith))
                  (abs_pos.mpr (sub_ne_zero.mpr hiface))
            set η : ℝ := X / 2 with hηdef
            have hηpos : 0 < η := by rw [hηdef]; linarith
            have hηX : η ≤ X := by rw [hηdef]; linarith
            have hη1 : η ≤ s.1 - g.a := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_left _ _))
              linarith
            have hη2 : η ≤ g.b - s.1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_right _ _))
              linarith
            have hηne : η ≤ |s.1 - g.x0 s.2| := by
              have := le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
              linarith
            have hηt : η ≤ min (s.2 - τ) (S - s.2) :=
              le_trans (le_trans hηX (min_le_right _ _)) (min_le_left _ _)
            obtain ⟨hdxA, hdxx, hdt, heq⟩ :=
              data s η hsx1 hsx2 hτ1 hsS hiface hsneg hηpos hηne hη1 hη2
            exact no_neg_min_interior (τ := τ) (S := S) (ν := ν) (γ := γ)
              (b := b) (c := c) (Θ := thetaP g τ m δ κ w) (p := s) (η := η)
              hν hγ hηpos (le_min hη1 hη2) hηt hminS hsneg hcq1 hdxx hdxA hdt heq

  have h1 : 0 ≤ thetaP g τ m δ κ w r.1 r.2 := hkey r hrK
  have h2 : thetaP g τ m δ κ w r.1 r.2 = -(δ * foldP g τ κ r.1 r.2) := by
    show (w r.1 r.2 - m) - δ * foldP g τ κ r.1 r.2 = _
    rw [← hmdef]; ring
  rw [h2] at h1
  have h3 : δ * foldP g τ κ r.1 r.2 ≤ 0 := by linarith
  have h4 : 0 ≤ foldP g τ κ r.1 r.2 := foldP_nonneg hrK.1.2 hκnn
  have h5 : foldP g τ κ r.1 r.2 = 0 := by nlinarith [h3, h4, hδpos]
  have h6 : r.2 = τ := (foldP_zero_iff hrK.1.2 hκpos).mp h5
  have h8 : 0 ≤ w r.1 r.2 := by
    rw [h6]; exact hinit r.1 hrK.1.1
  linarith [hm_lt]

private noncomputable def mergeL (g : GeneralIntervalGeom) (f k : Function2) : Function2 :=
  fun x t => if x < g.x0 t then f x t else k x t

private theorem mergeL_left {g : GeneralIntervalGeom} {f k : Function2} {q : ℝ × ℝ}
    (h : q ∈ leftOpenOn g.a g.x0) : mergeL g f k q.1 q.2 = f q.1 q.2 := by
  unfold mergeL
  split
  · rfl
  · rename_i hlt
    exact absurd h.2 hlt

private theorem mergeL_right {g : GeneralIntervalGeom} {f k : Function2} {q : ℝ × ℝ}
    (h : q ∈ rightOpenOn g.b g.x0) : mergeL g f k q.1 q.2 = k q.1 q.2 := by
  unfold mergeL
  split
  · rename_i hlt
    exact absurd hlt (not_lt.mpr h.1.le)
  · rfl

theorem ib_weak_on : ∀ (g : GeneralIntervalGeom) (ν μ τ : ℝ) (bm bp cm cp w : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    IBClassOn g τ w → FiniteHorizonBoundsOn g τ bm bp cm cp →
    NegativeJumpOn g.x0 w (Ioi τ) →
    (∀ x ∈ Icc g.a g.b, 0 ≤ w x τ) →
    (∀ t : ℝ, τ ≤ t → 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ futureClosedOn g.a g.b τ, 0 ≤ w p.1 p.2 := by
  intro g ν μ τ bm bp cm cp w hx0 hν hμ hcls hbnd hjump hinit hbd hm hp p hpf
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  set S : ℝ := p.2 + 2 with hSdef
  have hτS : τ < S := by rw [hSdef]; linarith [show τ ≤ p.2 from hpf.2]
  obtain ⟨M, hMnn, hMl, hMr⟩ := hbnd S hτS
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc τ S)
    hx0derivcont.continuousOn
  have hK' : ∀ t ∈ Icc τ S, |deriv g.x0 t| ≤ K := by
    intro t ht
    have := hK t ht
    simpa [Real.norm_eq_abs] using this
  have hx0d : ∀ t, HasDerivAt g.x0 (deriv g.x0 t) t := fun t => (hx0diff t).hasDerivAt
  set lam : ℝ := (1 + M) / μ with hlamdef
  have hμlam : μ * lam = 1 + M := by
    rw [hlamdef]; field_simp
  have hopenL : IsOpen (leftOpenOn g.a g.x0 ∩ futureOpenOn τ) :=
    (isOpen_leftSide g.cont).inter (isOpen_futureOpenOn τ)
  have hopenR : IsOpen (rightOpenOn g.b g.x0 ∩ futureOpenOn τ) :=
    (isOpen_rightSide g.cont).inter (isOpen_futureOpenOn τ)

  have hbL : ∀ q ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, q.2 ≤ S →
      |mergeL g bm bp q.1 q.2| ≤ M ∧
        (1 : ℝ) ≤ min (mergeL g cm cp q.1 q.2 + μ * lam) 1 ∧
        min (mergeL g cm cp q.1 q.2 + μ * lam) 1 ≤ 1 := by
    intro q hq hqS
    obtain ⟨h1, h2⟩ := hMl q hq hqS
    have hbq : mergeL g bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq.1
    have hcq : mergeL g cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq.1
    refine ⟨by rw [hbq]; exact h1, le_min (by rw [hcq, hμlam]; linarith) le_rfl,
      min_le_right _ _⟩
  have hbR : ∀ q ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, q.2 ≤ S →
      |mergeL g bm bp q.1 q.2| ≤ M ∧
        (1 : ℝ) ≤ min (mergeL g cm cp q.1 q.2 + μ * lam) 1 ∧
        min (mergeL g cm cp q.1 q.2 + μ * lam) 1 ≤ 1 := by
    intro q hq hqS
    obtain ⟨h1, h2⟩ := hMr q hq hqS
    have hbq : mergeL g bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq.1
    have hcq : mergeL g cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq.1
    refine ⟨by rw [hbq]; exact h1, le_min (by rw [hcq, hμlam]; linarith) le_rfl,
      min_le_right _ _⟩

  have heqL : ∀ q ∈ leftOpenOn g.a g.x0 ∩ futureOpenOn τ, q.2 ≤ S →
      scaleFun τ lam w q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t + μ * lam) 1)
        (scaleFun τ lam w) q.1 q.2 ≤ 0 := by
    intro q hq hqS hvneg
    have hfac : 0 < dampFac τ lam q.2 := dampFac_pos _ _ _
    have hwneg : w q.1 q.2 < 0 := by
      have hvq : scaleFun τ lam w q.1 q.2 = dampFac τ lam q.2 * w q.1 q.2 := rfl
      rw [hvq] at hvneg
      by_contra hle
      have hle' : 0 ≤ w q.1 q.2 := not_lt.mp hle
      nlinarith [hvneg, hfac, hle']
    have hLin : generalLinearOp ν μ (mergeL g bm bp)
        (fun x t => mergeL g cm cp x t + μ * lam) (scaleFun τ lam w) q.1 q.2
        = dampFac τ lam q.2 * generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 :=
      generalLinearOp_scaleFun_add (ν := ν) (τ := τ) (lam := lam) (b := mergeL g bm bp)
        (c := mergeL g cm cp) (w := w) hopenL hq hcls.parabolic_m
    have hLwle : generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 ≤ 0 := by
      have hbq : mergeL g bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq.1
      have hcq : mergeL g cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq.1
      have h := hm q hq
      simp only [generalLinearOp, hbq, hcq] at h ⊢
      exact h
    have hsplit : generalLinearOp ν μ (mergeL g bm bp)
        (fun x t => min (mergeL g cm cp x t + μ * lam) 1) (scaleFun τ lam w) q.1 q.2
        = generalLinearOp ν μ (mergeL g bm bp) (fun x t => mergeL g cm cp x t + μ * lam)
            (scaleFun τ lam w) q.1 q.2
          + ((mergeL g cm cp q.1 q.2 + μ * lam)
              - min (mergeL g cm cp q.1 q.2 + μ * lam) 1) * scaleFun τ lam w q.1 q.2 := by
      simp only [generalLinearOp]; ring
    rw [hsplit, hLin]
    have hd1 : dampFac τ lam q.2 * generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac.le hLwle
    have hd2 : ((mergeL g cm cp q.1 q.2 + μ * lam)
        - min (mergeL g cm cp q.1 q.2 + μ * lam) 1) * scaleFun τ lam w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [min_le_left (mergeL g cm cp q.1 q.2 + μ * lam) 1])
        hvneg.le
    linarith
  have heqR : ∀ q ∈ rightOpenOn g.b g.x0 ∩ futureOpenOn τ, q.2 ≤ S →
      scaleFun τ lam w q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t + μ * lam) 1)
        (scaleFun τ lam w) q.1 q.2 ≤ 0 := by
    intro q hq hqS hvneg
    have hfac : 0 < dampFac τ lam q.2 := dampFac_pos _ _ _
    have hwneg : w q.1 q.2 < 0 := by
      have hvq : scaleFun τ lam w q.1 q.2 = dampFac τ lam q.2 * w q.1 q.2 := rfl
      rw [hvq] at hvneg
      by_contra hle
      have hle' : 0 ≤ w q.1 q.2 := not_lt.mp hle
      nlinarith [hvneg, hfac, hle']
    have hLin : generalLinearOp ν μ (mergeL g bm bp)
        (fun x t => mergeL g cm cp x t + μ * lam) (scaleFun τ lam w) q.1 q.2
        = dampFac τ lam q.2 * generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 :=
      generalLinearOp_scaleFun_add (ν := ν) (τ := τ) (lam := lam) (b := mergeL g bm bp)
        (c := mergeL g cm cp) (w := w) hopenR hq hcls.parabolic_p
    have hLwle : generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 ≤ 0 := by
      have hbq : mergeL g bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq.1
      have hcq : mergeL g cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq.1
      have h := hp q hq
      simp only [generalLinearOp, hbq, hcq] at h ⊢
      exact h
    have hsplit : generalLinearOp ν μ (mergeL g bm bp)
        (fun x t => min (mergeL g cm cp x t + μ * lam) 1) (scaleFun τ lam w) q.1 q.2
        = generalLinearOp ν μ (mergeL g bm bp) (fun x t => mergeL g cm cp x t + μ * lam)
            (scaleFun τ lam w) q.1 q.2
          + ((mergeL g cm cp q.1 q.2 + μ * lam)
              - min (mergeL g cm cp q.1 q.2 + μ * lam) 1) * scaleFun τ lam w q.1 q.2 := by
      simp only [generalLinearOp]; ring
    rw [hsplit, hLin]
    have hd1 : dampFac τ lam q.2 * generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac.le hLwle
    have hd2 : ((mergeL g cm cp q.1 q.2 + μ * lam)
        - min (mergeL g cm cp q.1 q.2 + μ * lam) 1) * scaleFun τ lam w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [min_le_left (mergeL g cm cp q.1 q.2 + μ * lam) 1])
        hvneg.le
    linarith

  have hinitS : ∀ x ∈ Icc g.a g.b, 0 ≤ scaleFun τ lam w x τ := by
    intro x hx
    have h1 : scaleFun τ lam w x τ = dampFac τ lam τ * w x τ := rfl
    rw [h1, dampFac_self, one_mul]
    exact hinit x hx
  have hbdS : ∀ t : ℝ, τ ≤ t → 0 ≤ scaleFun τ lam w g.a t ∧
      0 ≤ scaleFun τ lam w g.b t := by
    intro t ht
    have h1 : scaleFun τ lam w g.a t = dampFac τ lam t * w g.a t := rfl
    have h2 : scaleFun τ lam w g.b t = dampFac τ lam t * w g.b t := rfl
    obtain ⟨ha, hb⟩ := hbd t ht
    exact ⟨by rw [h1]; exact mul_nonneg (dampFac_pos _ _ _).le ha,
      by rw [h2]; exact mul_nonneg (dampFac_pos _ _ _).le hb⟩
  have hmaster := damped_min_slab (g := g) (τ := τ) (S := S) (ν := ν) (γ := 1) (N := 1)
    (M := M) (K := K) (κ := 1) (b := mergeL g bm bp)
    (c := fun x t => min (mergeL g cm cp x t + μ * lam) 1) (w := scaleFun τ lam w)
    hν hμ one_pos le_rfl hMnn one_pos hτS g.cont hx0d hK'
    g.inside hbL hbR (continuousOn_scaleFun hcls.continuous)
    (parabolicC21On_scaleFun hopenL hcls.parabolic_m)
    (parabolicC21On_scaleFun hopenR hcls.parabolic_p)
    (futureTraces_scaleFun hcls.traces) hinitS hbdS
    (negativeJumpOn_scaleFun hjump hcls.traces) heqL heqR
  have h1 : 0 ≤ scaleFun τ lam w p.1 p.2 := by
    refine hmaster p ⟨hpf, ?_⟩
    show p.2 ≤ S
    rw [hSdef]; linarith
  have h2 : scaleFun τ lam w p.1 p.2 = dampFac τ lam p.2 * w p.1 p.2 := rfl
  rw [h2] at h1
  have h3 : dampFac τ lam p.2 * w p.1 p.2 < 0 :=
    mul_neg_of_pos_of_neg (dampFac_pos _ _ _) hpneg
  linarith





private noncomputable def foldPer (g : GeneralIntervalGeom) (κ : ℝ) (x t : ℝ) : ℝ := |x - g.x0 t| + κ

private noncomputable def thetaPer (g : GeneralIntervalGeom) (m δ κ : ℝ) (w : Function2) : Function2 :=
  fun x t => (w x t - m) - δ * foldPer g κ x t

private theorem foldPer_nonneg {g : GeneralIntervalGeom} {κ x t : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ foldPer g κ x t := by
  simp only [foldPer]
  have := abs_nonneg (x - g.x0 t)
  linarith

private theorem abs_foldPer_le {g : GeneralIntervalGeom} {κ x t : ℝ}
    (hx1 : g.a ≤ x) (hx2 : x ≤ g.b)
    (hi1 : g.a < g.x0 t) (hi2 : g.x0 t < g.b) (hκ : 0 ≤ κ) :
    |foldPer g κ x t| ≤ (g.b - g.a) + κ := by
  have h1 : |x - g.x0 t| ≤ g.b - g.a := by
    rw [abs_le]; constructor <;> linarith
  have h2 : 0 ≤ |x - g.x0 t| + κ := by linarith [abs_nonneg (x - g.x0 t)]
  simp only [foldPer]
  rw [abs_of_nonneg h2]
  linarith

private theorem foldPer_at_iface {g : GeneralIntervalGeom} {κ t : ℝ} :
    foldPer g κ (g.x0 t) t = κ := by
  simp only [foldPer]
  rw [sub_self, abs_zero]; ring

private theorem continuousOn_foldPer {g : GeneralIntervalGeom} {κ : ℝ} (hx0 : Continuous g.x0) :
    Continuous (fun p : ℝ × ℝ => foldPer g κ p.1 p.2) := by
  simp only [foldPer]
  exact (((continuous_fst.sub (hx0.comp continuous_snd)).abs).add continuous_const)

private theorem foldPer_dx_of_lt {g : GeneralIntervalGeom} {κ x t : ℝ} (h : g.x0 t < x) :
    dx (fun x t => foldPer g κ x t) x t = 1 := by
  unfold dx
  have hρ : (0:ℝ) < x - g.x0 t := by linarith
  have heq : (fun y => foldPer g κ y t) =ᶠ[𝓝 x] (fun y => (y - g.x0 t) + κ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < x - g.x0 t := by simpa [Real.dist_eq] using hy
    have h2 : g.x0 t < y := by
      have := abs_lt.mp h1; linarith [this.1]
    simp only [foldPer]
    rw [abs_of_pos (by linarith : (0:ℝ) < y - g.x0 t)]
  rw [heq.deriv_eq]
  simp

private theorem foldPer_dx_of_gt {g : GeneralIntervalGeom} {κ x t : ℝ} (h : x < g.x0 t) :
    dx (fun x t => foldPer g κ x t) x t = -1 := by
  unfold dx
  have hρ : (0:ℝ) < g.x0 t - x := by linarith
  have heq : (fun y => foldPer g κ y t) =ᶠ[𝓝 x] (fun y => (g.x0 t - y) + κ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < g.x0 t - x := by simpa [Real.dist_eq] using hy
    have h2 : y < g.x0 t := by
      have := abs_lt.mp h1; linarith [this.2]
    simp only [foldPer]
    rw [abs_of_neg (by linarith : y - g.x0 t < 0)]; ring
  rw [heq.deriv_eq]
  simp

private theorem foldPer_dxx_of_ne {g : GeneralIntervalGeom} {κ x t : ℝ} (h : x ≠ g.x0 t) :
    dxx (fun x t => foldPer g κ x t) x t = 0 := by
  unfold dxx
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hρ : (0:ℝ) < g.x0 t - x := by linarith
    have heq : (fun y => dx (fun x t => foldPer g κ x t) y t) =ᶠ[𝓝 x] (fun _ => (-1:ℝ)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < g.x0 t - x := by simpa [Real.dist_eq] using hy
      exact foldPer_dx_of_gt (by have := abs_lt.mp h1; linarith [this.2])
    rw [heq.deriv_eq, deriv_const]
  · have hρ : (0:ℝ) < x - g.x0 t := by linarith
    have heq : (fun y => dx (fun x t => foldPer g κ x t) y t) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < x - g.x0 t := by simpa [Real.dist_eq] using hy
      exact foldPer_dx_of_lt (by have := abs_lt.mp h1; linarith [this.1])
    rw [heq.deriv_eq, deriv_const]

private theorem foldPer_hasDerivAt_x {g : GeneralIntervalGeom} {κ y t : ℝ} (h : y ≠ g.x0 t) :
    HasDerivAt (fun z => foldPer g κ z t) (dx (fun x t => foldPer g κ x t) y t) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [foldPer_dx_of_gt hlt]

    have hρ : (0:ℝ) < g.x0 t - y := by linarith
    have heq : (fun z => foldPer g κ z t) =ᶠ[𝓝 y] (fun z => (g.x0 t - z) + κ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
      intro z hz
      have h1 : |z - y| < g.x0 t - y := by simpa [Real.dist_eq] using hz
      have h2 : z < g.x0 t := by have := abs_lt.mp h1; linarith [this.2]
      simp only [foldPer]
      rw [abs_of_neg (by linarith : z - g.x0 t < 0)]; ring
    have hbase : HasDerivAt (fun z : ℝ => (g.x0 t - z) + κ) (-1) y := by
      have h1 : HasDerivAt (fun z : ℝ => g.x0 t - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (g.x0 t)
      simpa using h1.const_add κ
    exact hbase.congr_of_eventuallyEq heq
  · rw [foldPer_dx_of_lt hgt]
    have hρ : (0:ℝ) < y - g.x0 t := by linarith
    have heq : (fun z => foldPer g κ z t) =ᶠ[𝓝 y] (fun z => (z - g.x0 t) + κ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
      intro z hz
      have h1 : |z - y| < y - g.x0 t := by simpa [Real.dist_eq] using hz
      have h2 : g.x0 t < z := by have := abs_lt.mp h1; linarith [this.1]
      simp only [foldPer]
      rw [abs_of_pos (by linarith : (0:ℝ) < z - g.x0 t)]
    have hbase : HasDerivAt (fun z : ℝ => (z - g.x0 t) + κ) (1:ℝ) y := by
      have h1 : HasDerivAt (fun z : ℝ => z - g.x0 t) (1:ℝ) y := (hasDerivAt_id y).sub_const _
      simpa using h1.const_add κ
    exact hbase.congr_of_eventuallyEq heq

private theorem foldPer_dt_of_ne {g : GeneralIntervalGeom} {κ x t : ℝ}
    (hx0c : ContinuousAt g.x0 t) (hx0d : HasDerivAt g.x0 (deriv g.x0 t) t)
    (h : x ≠ g.x0 t) :
    HasDerivAt (fun s => foldPer g κ x s) (dt (fun x t => foldPer g κ x t) x t) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun s => foldPer g κ x s) =ᶠ[𝓝 t] (fun s => (g.x0 s - x) + κ) := by
      filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      have hs' : g.x0 s ∈ Ioi x := hs
      simp only [foldPer]
      rw [abs_of_neg (by linarith [mem_Ioi.mp hs'] : x - g.x0 s < 0)]
      ring
    have hbase : HasDerivAt (fun s : ℝ => (g.x0 s - x) + κ) (deriv g.x0 t) t := by
      simpa using (hx0d.sub_const x).const_add κ
    have hval : dt (fun x t => foldPer g κ x t) x t = deriv g.x0 t := by
      unfold dt
      exact (hbase.congr_of_eventuallyEq hev).deriv
    rw [hval]
    exact hbase.congr_of_eventuallyEq hev
  · have hev : (fun s => foldPer g κ x s) =ᶠ[𝓝 t] (fun s => (x - g.x0 s) + κ) := by
      filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds hgt)] with s hs
      have hs' : g.x0 s ∈ Iio x := hs
      simp only [foldPer]
      rw [abs_of_pos (by linarith [mem_Iio.mp hs'] : (0:ℝ) < x - g.x0 s)]
    have hbase : HasDerivAt (fun s : ℝ => (x - g.x0 s) + κ) (-deriv g.x0 t) t := by
      have h1 : HasDerivAt (fun s : ℝ => x - g.x0 s) (-deriv g.x0 t) t := by
        simpa using hx0d.const_sub x
      simpa using h1.const_add κ
    have hval : dt (fun x t => foldPer g κ x t) x t = -deriv g.x0 t := by
      unfold dt
      exact (hbase.congr_of_eventuallyEq hev).deriv
    rw [hval]
    exact hbase.congr_of_eventuallyEq hev

private theorem foldPer_dt_of_lt {g : GeneralIntervalGeom} {κ x t : ℝ}
    (hx0c : ContinuousAt g.x0 t) (hx0d : HasDerivAt g.x0 (deriv g.x0 t) t)
    (h : x < g.x0 t) :
    dt (fun x t => foldPer g κ x t) x t = deriv g.x0 t := by
  have hev : (fun s => foldPer g κ x s) =ᶠ[𝓝 t] (fun s => (g.x0 s - x) + κ) := by
    filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds h)] with s hs
    have hs' : g.x0 s ∈ Ioi x := hs
    simp only [foldPer]
    rw [abs_of_neg (by linarith [mem_Ioi.mp hs'] : x - g.x0 s < 0)]
    ring
  have hbase : HasDerivAt (fun s : ℝ => (g.x0 s - x) + κ) (deriv g.x0 t) t := by
    simpa using (hx0d.sub_const x).const_add κ
  unfold dt
  exact (hbase.congr_of_eventuallyEq hev).deriv

private theorem foldPer_dt_of_gt {g : GeneralIntervalGeom} {κ x t : ℝ}
    (hx0c : ContinuousAt g.x0 t) (hx0d : HasDerivAt g.x0 (deriv g.x0 t) t)
    (h : g.x0 t < x) :
    dt (fun x t => foldPer g κ x t) x t = -deriv g.x0 t := by
  have hev : (fun s => foldPer g κ x s) =ᶠ[𝓝 t] (fun s => (x - g.x0 s) + κ) := by
    filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds h)] with s hs
    have hs' : g.x0 s ∈ Iio x := hs
    simp only [foldPer]
    rw [abs_of_pos (by linarith [mem_Iio.mp hs'] : (0:ℝ) < x - g.x0 s)]
  have hbase : HasDerivAt (fun s : ℝ => (x - g.x0 s) + κ) (-deriv g.x0 t) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - g.x0 s) (-deriv g.x0 t) t := by
      simpa using hx0d.const_sub x
    simpa using h1.const_add κ
  unfold dt
  exact (hbase.congr_of_eventuallyEq hev).deriv

private theorem foldPer_hasDerivWithinAt_Ioi (g : GeneralIntervalGeom) (κ t : ℝ) :
    HasDerivWithinAt (fun x => foldPer g κ x t) 1 (Ioi (g.x0 t)) (g.x0 t) := by
  have hbase : HasDerivWithinAt (fun z : ℝ => (z - g.x0 t) + κ) (1:ℝ)
      (Ioi (g.x0 t)) (g.x0 t) := by
    have h1 : HasDerivAt (fun z : ℝ => (z - g.x0 t) + κ) (1:ℝ) (g.x0 t) := by
      have h2 : HasDerivAt (fun z : ℝ => z - g.x0 t) (1:ℝ) (g.x0 t) :=
        (hasDerivAt_id _).sub_const _
      simpa using h2.const_add κ
    exact h1.hasDerivWithinAt
  refine hbase.congr (fun z hz => ?_) ?_
  · simp only [foldPer]
    rw [abs_of_pos (by linarith [mem_Ioi.mp hz] : (0:ℝ) < z - g.x0 t)]
  · simp only [foldPer]
    rw [sub_self, abs_zero]

private theorem foldPer_hasDerivWithinAt_Iio (g : GeneralIntervalGeom) (κ t : ℝ) :
    HasDerivWithinAt (fun x => foldPer g κ x t) (-1) (Iio (g.x0 t)) (g.x0 t) := by
  have hbase : HasDerivWithinAt (fun z : ℝ => (g.x0 t - z) + κ) (-1:ℝ)
      (Iio (g.x0 t)) (g.x0 t) := by
    have h1 : HasDerivAt (fun z : ℝ => (g.x0 t - z) + κ) (-1:ℝ) (g.x0 t) := by
      have h2 : HasDerivAt (fun z : ℝ => g.x0 t - z) (-1:ℝ) (g.x0 t) := by
        simpa using (hasDerivAt_id (g.x0 t)).const_sub (g.x0 t)
      simpa using h2.const_add κ
    exact h1.hasDerivWithinAt
  refine hbase.congr (fun z hz => ?_) ?_
  · simp only [foldPer]
    rw [abs_of_neg (by linarith [mem_Iio.mp hz] : z - g.x0 t < 0)]
    ring
  · simp only [foldPer]
    rw [sub_self, abs_zero]

private theorem interfaceJump_foldPer (g : GeneralIntervalGeom) (κ t : ℝ) :
    interfaceJumpOn g.x0 (fun x t => foldPer g κ x t) t = 2 := by
  have h1 : derivWithin (fun x => foldPer g κ x t) (Ioi (g.x0 t)) (g.x0 t) = 1 :=
    (foldPer_hasDerivWithinAt_Ioi g κ t).derivWithin (uniqueDiffWithinAt_Ioi _)
  have h2 : derivWithin (fun x => foldPer g κ x t) (Iio (g.x0 t)) (g.x0 t) = -1 :=
    (foldPer_hasDerivWithinAt_Iio g κ t).derivWithin (uniqueDiffWithinAt_Iio _)
  unfold interfaceJumpOn
  rw [h1, h2]; ring

private theorem thetaPer_dx {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hw : HasDerivAt (fun z => w z t) (dx w y t) y) :
    dx (thetaPer g m δ κ w) y t
      = dx w y t - δ * dx (fun x t => foldPer g κ x t) y t := by
  have hcomb : HasDerivAt (fun z => thetaPer g m δ κ w z t)
      (dx w y t - δ * dx (fun x t => foldPer g κ x t) y t) y :=
    (hw.sub_const m).sub
      ((foldPer_hasDerivAt_x (g := g) (κ := κ) hne).const_mul δ)
  exact hcomb.deriv

private theorem thetaPer_dxx {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    dxx (thetaPer g m δ κ w) y t = dxx w y t := by
  have hev : (fun z => dx (thetaPer g m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldPer g κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds
      (show y ∈ ({g.x0 t} : Set ℝ)ᶜ from hne)] with z hz hzne
    exact thetaPer_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldPer g κ x t) z t) =ᶠ[𝓝 y] (fun _ => (-1:ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldPer_dx_of_gt hz
    have hev2 : (fun z => dx (thetaPer g m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * (-1)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * (-1)) (dxx w y t) y :=
      hw2.sub_const (δ * (-1))
    rw [show dxx (thetaPer g m δ κ w) y t
        = deriv (fun z => dx (thetaPer g m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]
  · have hconst : (fun z => dx (fun x t => foldPer g κ x t) z t) =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldPer_dx_of_lt hz
    have hev2 : (fun z => dx (thetaPer g m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * 1) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * 1) (dxx w y t) y :=
      hw2.sub_const (δ * 1)
    rw [show dxx (thetaPer g m δ κ w) y t
        = deriv (fun z => dx (thetaPer g m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]

private theorem thetaPer_hasDerivAt_dxx {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ g.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    HasDerivAt (fun z => dx (thetaPer g m δ κ w) z t)
      (dxx (thetaPer g m δ κ w) y t) y := by
  have hd : dxx (thetaPer g m δ κ w) y t = dxx w y t :=
    thetaPer_dxx (κ := κ) hne hwnear hw2
  rw [hd]
  have hev : (fun z => dx (thetaPer g m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldPer g κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds
      (show y ∈ ({g.x0 t} : Set ℝ)ᶜ from hne)] with z hz hzne
    exact thetaPer_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldPer g κ x t) z t) =ᶠ[𝓝 y] (fun _ => (-1:ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldPer_dx_of_gt hz
    have hev2 : (fun z => dx (thetaPer g m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * (-1)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * (-1))).congr_of_eventuallyEq hev2
  · have hconst : (fun z => dx (fun x t => foldPer g κ x t) z t) =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldPer_dx_of_lt hz
    have hev2 : (fun z => dx (thetaPer g m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * 1) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * 1)).congr_of_eventuallyEq hev2

private theorem thetaPer_dt_val {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldPer g κ x s) (dt (fun x t => foldPer g κ x t) x t) t) :
    dt (thetaPer g m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldPer g κ x t) x t := by
  have hcomb : HasDerivAt (fun s => thetaPer g m δ κ w x s)
      (dt w x t - δ * dt (fun x t => foldPer g κ x t) x t) t :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

private theorem thetaPer_hasDerivAt_dt {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldPer g κ x s) (dt (fun x t => foldPer g κ x t) x t) t) :
    HasDerivAt (fun s => thetaPer g m δ κ w x s) (dt (thetaPer g m δ κ w) x t) t := by
  have hd : dt (thetaPer g m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldPer g κ x t) x t :=
    thetaPer_dt_val (g := g) hw hφ
  rw [hd]
  exact (hw.sub_const m).sub (hφ.const_mul δ)

private theorem generalLinearOp_thetaPer_eq {g : GeneralIntervalGeom} {m δ κ ν : ℝ} {b c w : Function2}
    {q : ℝ × ℝ}
    (hdx : dx (thetaPer g m δ κ w) q.1 q.2
      = dx w q.1 q.2 - δ * dx (fun x t => foldPer g κ x t) q.1 q.2)
    (hdxx : dxx (thetaPer g m δ κ w) q.1 q.2 = dxx w q.1 q.2)
    (hdxx0 : dxx (fun x t => foldPer g κ x t) q.1 q.2 = 0)
    (hdt : dt (thetaPer g m δ κ w) q.1 q.2
      = dt w q.1 q.2 - δ * dt (fun x t => foldPer g κ x t) q.1 q.2) :
    generalLinearOp ν μ b c (thetaPer g m δ κ w) q.1 q.2
      = generalLinearOp ν μ b c w q.1 q.2 + c q.1 q.2 * m
        - δ * generalLinearOp ν μ b c (fun x t => foldPer g κ x t) q.1 q.2 := by
  simp only [generalLinearOp] at *
  rw [hdx, hdxx, hdxx0, hdt]
  have hv : thetaPer g m δ κ w q.1 q.2
      = (w q.1 q.2 - m) - δ * foldPer g κ q.1 q.2 := rfl
  rw [hv]
  ring

private theorem generalLinearOp_thetaPer_leb {g : GeneralIntervalGeom} {ν γ N M K κ δ m : ℝ}
    {b c w : Function2} {q : ℝ × ℝ}
    (hm : m < 0) (hδ : 0 < δ)
    (hcl : γ ≤ c q.1 q.2)
    (hLw : generalLinearOp ν μ b c w q.1 q.2 ≤ 0)
    (hLφ : -(μ * (1 + K) + M + N * ((g.b - g.a) + κ)) ≤
      generalLinearOp ν μ b c (fun x t => foldPer g κ x t) q.1 q.2)
    (hδM : δ * (μ * (1 + K) + M + N * ((g.b - g.a) + κ)) ≤ γ * (-m))
    (hid : generalLinearOp ν μ b c (thetaPer g m δ κ w) q.1 q.2
      = generalLinearOp ν μ b c w q.1 q.2 + c q.1 q.2 * m
        - δ * generalLinearOp ν μ b c (fun x t => foldPer g κ x t) q.1 q.2) :
    generalLinearOp ν μ b c (thetaPer g m δ κ w) q.1 q.2 ≤ 0 := by
  rw [hid]
  have hcm : c q.1 q.2 * m ≤ γ * m := by nlinarith
  have hδφ : -δ * generalLinearOp ν μ b c (fun x t => foldPer g κ x t) q.1 q.2
      ≤ δ * (μ * (1 + K) + M + N * ((g.b - g.a) + κ)) := by nlinarith
  nlinarith

private theorem generalLinearOp_foldPer_ge {g : GeneralIntervalGeom} {κ ν K M N : ℝ} {b c : Function2}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (_hν : 0 < ν) (hμ : 0 < μ)
    {q : ℝ × ℝ} (hside : q.1 < g.x0 q.2 ∨ g.x0 q.2 < q.1)
    (hx0c : ContinuousAt g.x0 q.2) (hxd : HasDerivAt g.x0 (deriv g.x0 q.2) q.2)
    (hb : |b q.1 q.2| ≤ M) (hc : c q.1 q.2 ≤ N) (hKx : |deriv g.x0 q.2| ≤ K)
    (hx1 : g.a ≤ q.1) (hx2 : q.1 ≤ g.b) (hi1 : g.a < g.x0 q.2) (hi2 : g.x0 q.2 < g.b)
    (hκ : 0 ≤ κ) :
    -(μ * (1 + K) + M + N * ((g.b - g.a) + κ)) ≤
      generalLinearOp ν μ b c (fun x t => foldPer g κ x t) q.1 q.2 := by
  have hφnn : 0 ≤ foldPer g κ q.1 q.2 := foldPer_nonneg hκ
  have hφ : foldPer g κ q.1 q.2 ≤ (g.b - g.a) + κ :=
    (abs_le.mp (abs_foldPer_le hx1 hx2 hi1 hi2 hκ)).2
  have hdxv : |dx (fun x t => foldPer g κ x t) q.1 q.2| ≤ 1 := by
    rcases hside with hlt | hgt
    · rw [foldPer_dx_of_gt hlt]; norm_num
    · rw [foldPer_dx_of_lt hgt]; norm_num
  have hdtv : |dt (fun x t => foldPer g κ x t) q.1 q.2| ≤ K := by
    rcases hside with hlt | hgt
    · rw [foldPer_dt_of_lt hx0c hxd hlt]; exact hKx
    · rw [foldPer_dt_of_gt hx0c hxd hgt, abs_neg]; exact hKx
  have hdxx0 : dxx (fun x t => foldPer g κ x t) q.1 q.2 = 0 := by
    rcases hside with hlt | hgt
    · exact foldPer_dxx_of_ne (ne_of_lt hlt)
    · exact foldPer_dxx_of_ne (ne_of_gt hgt)
  have hcφ : c q.1 q.2 * foldPer g κ q.1 q.2 ≤ N * ((g.b - g.a) + κ) := by
    have h1 : c q.1 q.2 * foldPer g κ q.1 q.2 ≤ N * foldPer g κ q.1 q.2 :=
      mul_le_mul_of_nonneg_right hc hφnn
    nlinarith [mul_le_mul_of_nonneg_left hφ hN]
  have hbdx : |b q.1 q.2 * dx (fun x t => foldPer g κ x t) q.1 q.2| ≤ M := by
    rw [abs_mul]
    calc |b q.1 q.2| * |dx (fun x t => foldPer g κ x t) q.1 q.2| ≤ M * 1 :=
          mul_le_mul hb hdxv (abs_nonneg _) hM
      _ = M := by ring
  have hbdx' := abs_le.mp hbdx
  have hνdt : |μ * dt (fun x t => foldPer g κ x t) q.1 q.2| ≤ μ * K := by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_le_mul le_rfl hdtv (abs_nonneg _) hμ.le
  have hνdt' := abs_le.mp hνdt
  simp only [generalLinearOp, hdxx0]
  nlinarith [hνdt'.1, hνdt'.2, hbdx'.1, hbdx'.2, hcφ]

private theorem foldPer_periodic {g : GeneralIntervalGeom} {κ : ℝ} (hper : ∀ t, g.x0 (t + g.T) = g.x0 t)
    (x t : ℝ) : foldPer g κ x (t + g.T) = foldPer g κ x t := by
  simp only [foldPer, hper]

private theorem thetaPer_periodic {g : GeneralIntervalGeom} {m δ κ : ℝ} {w : Function2}
    (hper : ∀ t, g.x0 (t + g.T) = g.x0 t)
    (hwper : ∀ x ∈ Icc g.a g.b, ∀ t, w x (t + g.T) = w x t)
    {x t : ℝ} (hx : x ∈ Icc g.a g.b) :
    thetaPer g m δ κ w x (t + g.T) = thetaPer g m δ κ w x t := by
  simp only [thetaPer, hwper x hx t, foldPer_periodic hper]

private theorem periodic_min_principle {g : GeneralIntervalGeom} {ν γ N M K κ : ℝ} {b c w : Function2}
    (hν : 0 < ν) (hμ : 0 < μ) (hγ : 0 < γ) (hγN : γ ≤ N) (hM : 0 ≤ M) (hκ : 0 < κ) (hKnn : 0 ≤ K)
    (hT : 0 < g.T) (hx0per : ∀ t, g.x0 (t + g.T) = g.x0 t)
    (hx0c : Continuous g.x0) (hx0d : ∀ t, HasDerivAt g.x0 (deriv g.x0 t) t)
    (hx0K : ∀ t, |deriv g.x0 t| ≤ K)
    (hinside : ∀ t, g.x0 t ∈ Ioo g.a g.b)
    (hbL : ∀ q ∈ leftOpenOn g.a g.x0, |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N)
    (hbR : ∀ q ∈ rightOpenOn g.b g.x0, |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N)
    (hcls : PeriodicClassOn g w)
    (hbdy : ∀ t, 0 ≤ w g.a t ∧ 0 ≤ w g.b t)
    (hjump : NegativeJumpOn g.x0 w univ)
    (heqL : ∀ q ∈ leftOpenOn g.a g.x0, w q.1 q.2 < 0 → generalLinearOp ν μ b c w q.1 q.2 ≤ 0)
    (heqR : ∀ q ∈ rightOpenOn g.b g.x0, w q.1 q.2 < 0 → generalLinearOp ν μ b c w q.1 q.2 ≤ 0) :
    ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2 := by
  have hdiam : 0 < g.b - g.a := sub_pos.mpr g.hab
  intro p hp
  have hpI : p.1 ∈ Icc g.a g.b := hp.1
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  set t₀ : ℝ := p.2 with ht₀def
  set S₁ : ℝ := t₀ + g.T with hS₁def
  have ht₀S : t₀ ≤ S₁ := by rw [hS₁def]; linarith
  set W : Set (ℝ × ℝ) := Icc g.a g.b ×ˢ Icc t₀ S₁ with hWdef
  have hWcompact : IsCompact W := by rw [hWdef]; exact isCompact_Icc.prod isCompact_Icc
  have hWne : W.Nonempty := ⟨(g.a, t₀), by
    rw [hWdef]; exact ⟨⟨le_rfl, g.hab.le⟩, ⟨le_rfl, ht₀S⟩⟩⟩
  have hWsub : W ⊆ stripOn g.a g.b := by
    intro q hq
    rw [hWdef] at hq
    exact ⟨hq.1, trivial⟩
  have hWcont : ContinuousOn (Function.uncurry w) W := hcls.continuous.mono hWsub
  obtain ⟨r, hrW, hminr⟩ := hWcompact.exists_isMinOn hWne hWcont
  have hpW : p ∈ W := by
    rw [hWdef]; exact ⟨hpI, ⟨le_rfl, ht₀S⟩⟩
  set m : ℝ := w r.1 r.2 with hmdef
  have hmlt : m < 0 := by
    have h1 : w r.1 r.2 ≤ w p.1 p.2 := hminr hpW
    rw [hmdef]; linarith
  have hNnn : 0 ≤ N := le_trans hγ.le hγN
  set N₁ : ℝ := μ * (1 + K) + M + N * ((g.b - g.a) + κ) with hN₁def
  have hN₁pos : 0 < N₁ := by
    have h1 : 0 < μ * (1 + K) := by nlinarith
    rw [hN₁def]; nlinarith
  set δ : ℝ := min ((-m) / (2 * ((g.b - g.a) + κ))) (γ * (-m) / N₁) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    apply lt_min
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : (0:ℝ) < 2 * ((g.b - g.a) + κ) := by nlinarith
      exact div_pos h1 h2
    · have h1 : (0:ℝ) < -m := by linarith
      exact div_pos (mul_pos hγ h1) hN₁pos
  have hδ1 : δ * ((g.b - g.a) + κ) ≤ -m := by
    have hle : δ ≤ (-m) / (2 * ((g.b - g.a) + κ)) := by rw [hδdef]; exact min_le_left _ _
    have h2 : (0:ℝ) < 2 * ((g.b - g.a) + κ) := by nlinarith
    have hstep : δ * ((g.b - g.a) + κ) ≤ ((-m) / (2 * ((g.b - g.a) + κ))) * ((g.b - g.a) + κ) :=
      mul_le_mul_of_nonneg_right hle (by nlinarith)
    have heq : ((-m) / (2 * ((g.b - g.a) + κ))) * ((g.b - g.a) + κ) = (-m) / 2 := by
      rw [div_mul_eq_mul_div]; field_simp
    rw [heq] at hstep; linarith
  have hδ2 : δ * N₁ ≤ γ * (-m) := by
    have hle : δ ≤ γ * (-m) / N₁ := by rw [hδdef]; exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle hN₁pos.le
    rwa [div_mul_cancel₀ _ hN₁pos.ne'] at h
  have hN₁eq : N₁ = μ * (1 + K) + M + N * ((g.b - g.a) + κ) := hN₁def

  have hwneg_of_neg : ∀ q ∈ stripOn g.a g.b, thetaPer g m δ κ w q.1 q.2 < 0 → w q.1 q.2 < 0 := by
    intro q hq hΘneg
    have hφ : foldPer g κ q.1 q.2 ≤ (g.b - g.a) + κ :=
      (abs_le.mp (abs_foldPer_le hq.1.1 hq.1.2 (hinside q.2).1 (hinside q.2).2 hκ.le)).2
    have hv : thetaPer g m δ κ w q.1 q.2 = (w q.1 q.2 - m) - δ * foldPer g κ q.1 q.2 := rfl
    have hδφ : δ * foldPer g κ q.1 q.2 ≤ -m :=
      le_trans (mul_le_mul_of_nonneg_left hφ hδpos.le) hδ1
    rw [hv] at hΘneg
    linarith

  have hkey : ∀ q ∈ W, 0 ≤ thetaPer g m δ κ w q.1 q.2 := by
    intro q hqW
    by_contra hqn
    have hqneg : thetaPer g m δ κ w q.1 q.2 < 0 := not_le.mp hqn
    have hΘcont : ContinuousOn (fun z : ℝ × ℝ => thetaPer g m δ κ w z.1 z.2) W := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2 - m) W :=
        hWcont.sub continuousOn_const
      have h2 : ContinuousOn (fun z : ℝ × ℝ => δ * foldPer g κ z.1 z.2) W :=
        ((continuousOn_foldPer hx0c).continuousOn.mono hWsub).const_mul δ
      exact h1.sub h2
    obtain ⟨s, hsW, hminS⟩ := hWcompact.exists_isMinOn hWne hΘcont
    have hminS_all : ∀ q : ℝ × ℝ, q ∈ W →
        thetaPer g m δ κ w s.1 s.2 ≤ thetaPer g m δ κ w q.1 q.2 := by
      intro q hq'
      exact hminS hq'
    have hsneg : thetaPer g m δ κ w s.1 s.2 < 0 := lt_of_le_of_lt (hminS hqW) hqneg
    have hs1 : g.a ≤ s.1 := hsW.1.1
    have hs2 : s.1 ≤ g.b := hsW.1.2
    have hsτ : t₀ ≤ s.2 := hsW.2.1
    have hsS : s.2 ≤ S₁ := hsW.2.2
    have hsStrip : s ∈ stripOn g.a g.b := hWsub hsW
    have hwsneg : w s.1 s.2 < 0 := hwneg_of_neg s hsStrip hsneg
    by_cases hxb : s.1 = g.a ∨ s.1 = g.b
    ·
      have hws : 0 ≤ w s.1 s.2 := by
        rcases hxb with h | h
        · rw [h]; exact (hbdy s.2).1
        · rw [h]; exact (hbdy s.2).2
      have hφle : foldPer g κ s.1 s.2 ≤ (g.b - g.a) + κ :=
        (abs_le.mp (abs_foldPer_le hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκ.le)).2
      have hv : thetaPer g m δ κ w s.1 s.2
          = (w s.1 s.2 - m) - δ * foldPer g κ s.1 s.2 := rfl
      have hδφ : δ * foldPer g κ s.1 s.2 ≤ -m :=
        le_trans (mul_le_mul_of_nonneg_left hφle hδpos.le) hδ1
      rw [hv] at hsneg
      linarith
    · have hsx1 : g.a < s.1 := lt_of_le_of_ne hs1 (by intro h; exact hxb (Or.inl h.symm))
      have hsx2 : s.1 < g.b := lt_of_le_of_ne hs2 (by intro h; exact hxb (Or.inr h))
      by_cases hiface : s.1 = g.x0 s.2
      ·
        have hminΘ : IsMinOn (Function.uncurry (thetaPer g m δ κ w)) W (g.x0 s.2, s.2) := by
          have he : (g.x0 s.2, s.2) = s := by rw [← hiface]
          rw [he]; exact hminS
        have hwneg : w (g.x0 s.2) s.2 < 0 := by
          have h := hwsneg
          rwa [hiface] at h
        have hjs : interfaceJumpOn g.x0 w s.2 ≤ 0 := hjump s.2 (mem_univ _) hwneg

        have hL := hcls.traces.left s.2 (mem_univ _)
        have hR := hcls.traces.right s.2 (mem_univ _)
        have hLval : HasDerivWithinAt (fun z => thetaPer g m δ κ w z s.2)
            (derivWithin (fun z => w z s.2) (Iio (g.x0 s.2)) (g.x0 s.2) - δ * (-1))
            (Iio (g.x0 s.2)) (g.x0 s.2) :=
          (hL.sub_const m).sub ((foldPer_hasDerivWithinAt_Iio g κ s.2).const_mul δ)
        have hRval : HasDerivWithinAt (fun z => thetaPer g m δ κ w z s.2)
            (derivWithin (fun z => w z s.2) (Ioi (g.x0 s.2)) (g.x0 s.2) - δ * 1)
            (Ioi (g.x0 s.2)) (g.x0 s.2) :=
          (hR.sub_const m).sub ((foldPer_hasDerivWithinAt_Ioi g κ s.2).const_mul δ)
        have hρ1 : (0:ℝ) < g.x0 s.2 - g.a := by linarith [(hinside s.2).1]
        have hρ2 : (0:ℝ) < g.b - g.x0 s.2 := by linarith [(hinside s.2).2]
        have hminL : ∀ y, g.x0 s.2 - (g.x0 s.2 - g.a) < y → y < g.x0 s.2 →
            thetaPer g m δ κ w (g.x0 s.2) s.2 ≤ thetaPer g m δ κ w y s.2 := by
          intro y hy1 hy2
          have hy : y ∈ Icc g.a g.b := ⟨by linarith, by linarith⟩
          have h := hminS_all (y, s.2) ⟨hy, ⟨hsτ, hsS⟩⟩
          rwa [hiface] at h
        have hminR : ∀ y, g.x0 s.2 < y → y < g.x0 s.2 + (g.b - g.x0 s.2) →
            thetaPer g m δ κ w (g.x0 s.2) s.2 ≤ thetaPer g m δ κ w y s.2 := by
          intro y hy1 hy2
          have hy : y ∈ Icc g.a g.b := ⟨by linarith, by linarith⟩
          have h := hminS_all (y, s.2) ⟨hy, ⟨hsτ, hsS⟩⟩
          rwa [hiface] at h
        have hdL := derivWithin_Iio_nonpos_of_le hρ1 hLval hminL
        have hdR := derivWithin_Ioi_nonneg_of_le hρ2 hRval hminR
        have hjΘ : 0 ≤ interfaceJumpOn g.x0 (fun x t => thetaPer g m δ κ w x t) s.2 := by
          unfold interfaceJumpOn
          have h1 : derivWithin (fun x => thetaPer g m δ κ w x s.2) (Iio (g.x0 s.2)) (g.x0 s.2)
              = derivWithin (fun z => w z s.2) (Iio (g.x0 s.2)) (g.x0 s.2) - δ * (-1) :=
            (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
          have h2 : derivWithin (fun x => thetaPer g m δ κ w x s.2) (Ioi (g.x0 s.2)) (g.x0 s.2)
              = derivWithin (fun z => w z s.2) (Ioi (g.x0 s.2)) (g.x0 s.2) - δ * 1 :=
            (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
          rw [h1, h2]; linarith
        have hjΘ' : interfaceJumpOn g.x0 (fun x t => thetaPer g m δ κ w x t) s.2
            = interfaceJumpOn g.x0 w s.2 - 2 * δ := by
          unfold interfaceJumpOn
          have h1 : derivWithin (fun x => thetaPer g m δ κ w x s.2) (Iio (g.x0 s.2)) (g.x0 s.2)
              = derivWithin (fun z => w z s.2) (Iio (g.x0 s.2)) (g.x0 s.2) - δ * (-1) :=
            (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
          have h2 : derivWithin (fun x => thetaPer g m δ κ w x s.2) (Ioi (g.x0 s.2)) (g.x0 s.2)
              = derivWithin (fun z => w z s.2) (Ioi (g.x0 s.2)) (g.x0 s.2) - δ * 1 :=
            (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
          rw [h1, h2]; ring
        rw [hjΘ'] at hjΘ
        nlinarith [hjs, hδpos]
      ·
        have hs_sides : s.1 < g.x0 s.2 ∨ g.x0 s.2 < s.1 := lt_or_gt_of_ne hiface
        obtain ⟨hbq, hcq1, hcq2, hLw⟩ :
            |b s.1 s.2| ≤ M ∧ γ ≤ c s.1 s.2 ∧ c s.1 s.2 ≤ N ∧
              generalLinearOp ν μ b c w s.1 s.2 ≤ 0 := by
          rcases hs_sides with hlt | hgt
          · have hmem : s ∈ leftOpenOn g.a g.x0 := ⟨hsx1, hlt⟩
            obtain ⟨h1, h2, h3⟩ := hbL s hmem
            exact ⟨h1, h2, h3, heqL s hmem hwsneg⟩
          · have hmem : s ∈ rightOpenOn g.b g.x0 := ⟨hgt, hsx2⟩
            obtain ⟨h1, h2, h3⟩ := hbR s hmem
            exact ⟨h1, h2, h3, heqR s hmem hwsneg⟩
        have hwdx : HasDerivAt (fun z => w z s.2) (dx w s.1 s.2) s.1 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dx s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dx s ⟨hgt, hsx2⟩
        have hw2 : HasDerivAt (fun z => dx w z s.2) (dxx w s.1 s.2) s.1 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dxx s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dxx s ⟨hgt, hsx2⟩
        have hwdt : HasDerivAt (fun t => w s.1 t) (dt w s.1 s.2) s.2 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dt s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dt s ⟨hgt, hsx2⟩
        have hwnear : ∀ᶠ z in 𝓝 s.1, HasDerivAt (fun z' => w z' s.2) (dx w z s.2) z := by
          rcases hs_sides with hlt | hgt
          · filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hsx1] with z hz1 hz2
            exact hcls.parabolic_m.has_dx (z, s.2) ⟨hz2, hz1⟩
          · filter_upwards [Ioi_mem_nhds hgt, Iio_mem_nhds hsx2] with z hz1 hz2
            exact hcls.parabolic_p.has_dx (z, s.2) ⟨hz1, hz2⟩
        have hx0cAt : ContinuousAt g.x0 s.2 := hx0c.continuousAt
        have hx0dAt : HasDerivAt g.x0 (deriv g.x0 s.2) s.2 := hx0d s.2
        have hKq : |deriv g.x0 s.2| ≤ K := hx0K s.2
        have hdxv : dx (thetaPer g m δ κ w) s.1 s.2
            = dx w s.1 s.2 - δ * dx (fun x t => foldPer g κ x t) s.1 s.2 :=
          thetaPer_dx (g := g) (m := m) (δ := δ) (κ := κ) hiface hwdx
        have hdxxv : dxx (thetaPer g m δ κ w) s.1 s.2 = dxx w s.1 s.2 :=
          thetaPer_dxx (κ := κ) hiface hwnear hw2
        have hφdt : HasDerivAt (fun t => foldPer g κ s.1 t)
            (dt (fun x t => foldPer g κ x t) s.1 s.2) s.2 :=
          foldPer_dt_of_ne hx0cAt hx0dAt hiface
        have hdtv : dt (thetaPer g m δ κ w) s.1 s.2
            = dt w s.1 s.2 - δ * dt (fun x t => foldPer g κ x t) s.1 s.2 :=
          thetaPer_dt_val (g := g) hwdt hφdt
        have hdxx0 : dxx (fun x t => foldPer g κ x t) s.1 s.2 = 0 :=
          foldPer_dxx_of_ne hiface
        have hLφ : -(μ * (1 + K) + M + N * ((g.b - g.a) + κ)) ≤
            generalLinearOp ν μ b c (fun x t => foldPer g κ x t) s.1 s.2 :=
          generalLinearOp_foldPer_ge (g := g) (κ := κ) (ν := ν) (K := K) (M := M) (N := N)
            (b := b) (c := c) (q := s) hM hNnn hν hμ hs_sides hx0cAt hx0dAt hbq hcq2 hKq
            hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκ.le
        have hid := generalLinearOp_thetaPer_eq (μ := μ) (ν := ν) (b := b) (c := c) (q := s)
          hdxv hdxxv hdxx0 hdtv
        have heq : generalLinearOp ν μ b c (thetaPer g m δ κ w) s.1 s.2 ≤ 0 :=
          generalLinearOp_thetaPer_leb (κ := κ) (δ := δ) (m := m) (γ := γ) (N := N) (M := M)
            (K := K) (ν := ν) (b := b) (c := c) (w := w) (q := s)
            hmlt hδpos hcq1 hLw hLφ (by simpa [hN₁def] using hδ2) hid

        set X : ℝ := min (min (s.1 - g.a) (g.b - s.1)) (min g.T |s.1 - g.x0 s.2|) with hXdef
        have hXpos : 0 < X := by
          rw [hXdef]
          exact lt_min (lt_min (by linarith) (by linarith))
            (lt_min hT (abs_pos.mpr (sub_ne_zero.mpr hiface)))
        set η : ℝ := X / 2 with hηdef
        have hηpos : 0 < η := by rw [hηdef]; linarith
        have hηX : η ≤ X := by rw [hηdef]; linarith
        have hηx : η ≤ min (s.1 - g.a) (g.b - s.1) := le_trans hηX (min_le_left _ _)
        have hηT : η ≤ g.T := le_trans hηX (le_trans (min_le_right _ _) (min_le_left _ _))
        have hηne : η ≤ |s.1 - g.x0 s.2| :=
          le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
        have hloc : ∀ q : ℝ × ℝ, |q.1 - s.1| < η → |q.2 - s.2| < η →
            thetaPer g m δ κ w s.1 s.2 ≤ thetaPer g m δ κ w q.1 q.2 := by
          intro q hq1 hq2
          have hq1a : q.1 - s.1 ≤ |q.1 - s.1| := le_abs_self _
          have hq1b : -(q.1 - s.1) ≤ |q.1 - s.1| := neg_le_abs _
          have hqx1 : g.a ≤ q.1 := by
            have h2 : |q.1 - s.1| < s.1 - g.a :=
              lt_of_lt_of_le hq1 (le_trans hηx (min_le_left _ _))
            linarith
          have hqx2 : q.1 ≤ g.b := by
            have h2 : |q.1 - s.1| < g.b - s.1 :=
              lt_of_lt_of_le hq1 (le_trans hηx (min_le_right _ _))
            linarith
          have hq2a : q.2 - s.2 ≤ |q.2 - s.2| := le_abs_self _
          have hq2b : -(q.2 - s.2) ≤ |q.2 - s.2| := neg_le_abs _
          have hq2t : q.2 - s.2 < g.T := lt_of_le_of_lt hq2a (lt_of_lt_of_le hq2 hηT)
          have hq2u : -(q.2 - s.2) < g.T := lt_of_le_of_lt hq2b (lt_of_lt_of_le hq2 hηT)

          have hshift : ∃ σ : ℝ, σ ∈ Icc t₀ S₁ ∧
              thetaPer g m δ κ w q.1 σ = thetaPer g m δ κ w q.1 q.2 := by
            by_cases hlt : q.2 < t₀
            · refine ⟨q.2 + g.T, ⟨by linarith, by linarith [hS₁def]⟩, ?_⟩
              exact thetaPer_periodic (g := g) (m := m) (δ := δ) (κ := κ) (w := w)
                hx0per hcls.periodic (x := q.1) (t := q.2) ⟨hqx1, hqx2⟩
            · by_cases hle : S₁ ≤ q.2
              · refine ⟨q.2 - g.T, ⟨by linarith, by linarith⟩, ?_⟩
                have h := thetaPer_periodic (g := g) (m := m) (δ := δ) (κ := κ) (w := w)
                  hx0per hcls.periodic (x := q.1) (t := q.2 - g.T) ⟨hqx1, hqx2⟩
                rw [show q.2 - g.T + g.T = q.2 by ring] at h
                exact h.symm
              · exact ⟨q.2, ⟨not_lt.mp hlt, le_of_lt (not_le.mp hle)⟩, rfl⟩
          obtain ⟨σ, hσmem, hσeq⟩ := hshift
          have hmin' := hminS_all (q.1, σ) ⟨⟨hqx1, hqx2⟩, hσmem⟩
          rw [← hσeq]
          exact hmin'
        have hdxη : ∀ y ∈ Ioo (s.1 - η) (s.1 + η),
            HasDerivAt (fun z => thetaPer g m δ κ w z s.2)
              (dx (thetaPer g m δ κ w) y s.2) y := by
          intro y hy
          have hylt : |y - s.1| < η := by
            rw [abs_lt]; constructor <;> [linarith [hy.1]; linarith [hy.2]]
          have hyabs : |y - s.1| < |s.1 - g.x0 s.2| := lt_of_lt_of_le hylt hηne
          have hyne : y ≠ g.x0 s.2 := by
            rcases hs_sides with hlt | hgt
            · have := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt; linarith
            · have := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt; linarith
          have hyin : g.a < y ∧ y < g.b := by
            constructor
            · have h1 : -(y - s.1) ≤ |y - s.1| := neg_le_abs _
              have h2 : |y - s.1| < s.1 - g.a := lt_of_lt_of_le hylt (le_trans hηx (min_le_left _ _))
              linarith
            · have h1 : y - s.1 ≤ |y - s.1| := le_abs_self _
              have h2 : |y - s.1| < g.b - s.1 := lt_of_lt_of_le hylt (le_trans hηx (min_le_right _ _))
              linarith
          have hwdy : HasDerivAt (fun z => w z s.2) (dx w y s.2) y := by
            rcases hs_sides with hlt | hgt
            · have hys : y < g.x0 s.2 := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt
              exact hcls.parabolic_m.has_dx (y, s.2) ⟨hyin.1, hys⟩
            · have hys : g.x0 s.2 < y := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt
              exact hcls.parabolic_p.has_dx (y, s.2) ⟨hys, hyin.2⟩
          have hcomb : HasDerivAt (fun z => thetaPer g m δ κ w z s.2)
              (dx w y s.2 - δ * dx (fun x t => foldPer g κ x t) y s.2) y :=
            (hwdy.sub_const m).sub
              ((foldPer_hasDerivAt_x (g := g) (κ := κ) hyne).const_mul δ)
          rw [thetaPer_dx (g := g) (m := m) (δ := δ) (κ := κ) hyne hwdy]
          exact hcomb
        have hdxx' : HasDerivAt (fun y => dx (thetaPer g m δ κ w) y s.2)
            (dxx (thetaPer g m δ κ w) s.1 s.2) s.1 :=
          thetaPer_hasDerivAt_dxx (κ := κ) hiface hwnear hw2
        have hdt' : HasDerivAt (fun t => thetaPer g m δ κ w s.1 t)
            (dt (thetaPer g m δ κ w) s.1 s.2) s.2 :=
          thetaPer_hasDerivAt_dt (g := g) hwdt hφdt
        have hpos := generalLinearOp_pos_of_neg_interior_min' (μ := μ) (ν := ν) (b := b) (c := c)
          (Θ := thetaPer g m δ κ w) (p := s) (η := η) hν hηpos hloc hdxη hdxx' hdt' hsneg
          (by linarith)
        linarith

  have h1 : 0 ≤ thetaPer g m δ κ w r.1 r.2 := hkey r hrW
  have h2 : thetaPer g m δ κ w r.1 r.2 = -(δ * foldPer g κ r.1 r.2) := by
    show (w r.1 r.2 - m) - δ * foldPer g κ r.1 r.2 = _
    rw [← hmdef]; ring
  rw [h2] at h1
  have h3 : foldPer g κ r.1 r.2 ≤ 0 := by nlinarith [h1, hδpos]
  have h4 : κ ≤ foldPer g κ r.1 r.2 := by
    simp only [foldPer]; linarith [abs_nonneg (r.1 - g.x0 r.2)]
  linarith

private theorem deriv_periodic_of_periodic {f : ℝ → ℝ} {c : ℝ} (h : ∀ t, f (t + c) = f t) (x : ℝ) :
    deriv f (x + c) = deriv f x := by
  have heq : (fun s => f (s + c)) = f := funext h
  have h1 : deriv (fun s => f (s + c)) x = deriv f (x + c) := deriv_comp_add_const f c x
  rw [heq] at h1
  exact h1.symm

theorem periodic_damped_on : ∀ (g : GeneralIntervalGeom) (ν μ : ℝ) (bm bp cm cp w : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    PeriodicClassOn g w → PeriodicDriftBoundOn g bm bp → PositiveZeroOrderOn g cm cp →
    NegativeJumpOn g.x0 w univ →
    (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2 := by
  intro g ν μ bm bp cm cp w hx0 hν hμ hcls hdrift hpos hjump hbdy hm hp
  obtain ⟨M, hMnn, hbL', hbR'⟩ := hdrift
  obtain ⟨γ, hγpos, hcL, hcR⟩ := hpos
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  have hx0d : ∀ t, HasDerivAt g.x0 (deriv g.x0 t) t := fun t => (hx0diff t).hasDerivAt

  obtain ⟨K, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) g.T) hx0derivcont.continuousOn
  have hderivper : Function.Periodic (deriv g.x0) g.T :=
    deriv_periodic_of_periodic g.per
  have hK : ∀ t : ℝ, |deriv g.x0 t| ≤ K := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t - (n : ℝ) * g.T ∈ Icc (0:ℝ) g.T := by
      refine ⟨⌊t / g.T⌋, ?_⟩
      have hT := g.hT
      constructor
      · have h1 : (⌊t / g.T⌋ : ℝ) * g.T ≤ t := by
          have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / g.T)) hT.le
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
      · have h1 : t < ((⌊t / g.T⌋ : ℝ) + 1) * g.T := by
          have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / g.T)) hT
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        nlinarith
    have hper : Function.Periodic (deriv g.x0) ((n : ℝ) * g.T) :=
      Function.Periodic.int_mul hderivper n
    have hval : deriv g.x0 (t - (n : ℝ) * g.T) = deriv g.x0 t :=
      Function.Periodic.sub_eq hper t
    rw [← hval]
    exact hK0 _ hn
  have hKnn : 0 ≤ K := by
    have h := hK 0
    linarith [abs_nonneg (deriv g.x0 0)]

  have hredL : ∀ q ∈ leftOpenOn g.a g.x0, |mergeL g bm bp q.1 q.2| ≤ M ∧
      γ ≤ min (mergeL g cm cp q.1 q.2) γ ∧ min (mergeL g cm cp q.1 q.2) γ ≤ γ := by
    intro q hq
    have hbq : mergeL g bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq
    have hcq : mergeL g cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq
    exact ⟨by rw [hbq]; exact hbL' q hq, le_min (by rw [hcq]; exact hcL q hq) le_rfl,
      min_le_right _ _⟩
  have hredR : ∀ q ∈ rightOpenOn g.b g.x0, |mergeL g bm bp q.1 q.2| ≤ M ∧
      γ ≤ min (mergeL g cm cp q.1 q.2) γ ∧ min (mergeL g cm cp q.1 q.2) γ ≤ γ := by
    intro q hq
    have hbq : mergeL g bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq
    have hcq : mergeL g cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq
    exact ⟨by rw [hbq]; exact hbR' q hq, le_min (by rw [hcq]; exact hcR q hq) le_rfl,
      min_le_right _ _⟩
  have heqL : ∀ q ∈ leftOpenOn g.a g.x0,
      w q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t) γ) w q.1 q.2 ≤ 0 := by
    intro q hq hwneg
    have hcq : mergeL g cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq
    have hbq : mergeL g bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq
    have hsplit : generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t) γ) w q.1 q.2
        = generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2
          + (mergeL g cm cp q.1 q.2 - min (mergeL g cm cp q.1 q.2) γ) * w q.1 q.2 := by
      simp only [generalLinearOp]; ring
    have hbase : generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 ≤ 0 := by
      have h := hm q hq
      simp only [generalLinearOp, hbq, hcq] at h ⊢
      exact h
    have hd2 : (mergeL g cm cp q.1 q.2 - min (mergeL g cm cp q.1 q.2) γ) * w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by linarith [min_le_left (mergeL g cm cp q.1 q.2) γ]) hwneg.le
    rw [hsplit]; linarith
  have heqR : ∀ q ∈ rightOpenOn g.b g.x0,
      w q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t) γ) w q.1 q.2 ≤ 0 := by
    intro q hq hwneg
    have hcq : mergeL g cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq
    have hbq : mergeL g bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq
    have hsplit : generalLinearOp ν μ (mergeL g bm bp) (fun x t => min (mergeL g cm cp x t) γ) w q.1 q.2
        = generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2
          + (mergeL g cm cp q.1 q.2 - min (mergeL g cm cp q.1 q.2) γ) * w q.1 q.2 := by
      simp only [generalLinearOp]; ring
    have hbase : generalLinearOp ν μ (mergeL g bm bp) (mergeL g cm cp) w q.1 q.2 ≤ 0 := by
      have h := hp q hq
      simp only [generalLinearOp, hbq, hcq] at h ⊢
      exact h
    have hd2 : (mergeL g cm cp q.1 q.2 - min (mergeL g cm cp q.1 q.2) γ) * w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by linarith [min_le_left (mergeL g cm cp q.1 q.2) γ]) hwneg.le
    rw [hsplit]; linarith
  exact periodic_min_principle (g := g) (ν := ν) (γ := γ) (N := γ) (M := M) (K := K) (κ := 1)
    hν hμ hγpos le_rfl hMnn one_pos hKnn g.hT g.per
    g.cont hx0d hK g.inside hredL hredR hcls hbdy hjump
    heqL heqR







private noncomputable def quoF (w θ : Function2) : Function2 := fun x t => w x t / θ x t

private noncomputable def quoDX (w θ : Function2) : Function2 :=
  fun x t => (dx w x t * θ x t - w x t * dx θ x t) / (θ x t) ^ 2

private noncomputable def quoDXX (w θ : Function2) : Function2 :=
  fun x t =>
    ((dxx w x t * θ x t + dx w x t * dx θ x t
        - (dx w x t * dx θ x t + w x t * dxx θ x t)) * (θ x t) ^ 2
      - (dx w x t * θ x t - w x t * dx θ x t) * (2 * θ x t * dx θ x t))
      / ((θ x t) ^ 2) ^ 2

private noncomputable def quoDT (w θ : Function2) : Function2 :=
  fun x t => (dt w x t * θ x t - w x t * dt θ x t) / (θ x t) ^ 2

private theorem mem_nhds_slice {S : Set (ℝ × ℝ)} (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S) :
    {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
  have hcont : Continuous fun x : ℝ => (x, p.2) := continuous_id.prodMk continuous_const
  exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)

private theorem quoF_mul (hθ : ∀ x t, θ x t ≠ 0) (x t : ℝ) :
    quoF w θ x t * θ x t = w x t :=
  div_mul_cancel₀ _ (hθ x t)

private theorem quoF_dx {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S) (hθ : GeneralParabolicClassOn θ S)
    (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => quoF w θ x p.2) (quoDX w θ p.1 p.2) p.1 :=
  (hw.has_dx p hp).div (hθ.has_dx p hp) (hθpos p hp)

private theorem continuousOn_quoDX {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDX w θ p.1 p.2) S := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ => dx w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dx θ p.1 p.2) S :=
    (hw.continuous_dx.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dx)
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S :=
    hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (hθpos p hp)
  exact hnum.div hden hden'

private theorem differentiableAt_quoDX {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (fun x => quoDX w θ x p.2) p.1 := by
  have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hnum : HasDerivAt
      (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
      (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
    (hA.mul hB).sub (hC.mul hD)
  have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
    have h := hB.pow 2
    have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2 = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
      norm_num
    rw [hv] at h
    exact h
  exact (hnum.div hden (pow_ne_zero 2 (hθpos p hp))).differentiableAt

private theorem quoF_hasDerivAt_dxx {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => dx (quoF w θ) x p.2) (dxx (quoF w θ) p.1 p.2) p.1 := by
  have hev : (fun x => dx (quoF w θ) x p.2) =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact (quoF_dx (S := S) hw hθ hθpos hx).deriv
  have hd : dxx (quoF w θ) p.1 p.2 = deriv (fun x => quoDX w θ x p.2) p.1 := hev.deriv_eq
  rw [hd]
  exact (differentiableAt_quoDX hw hθ hθpos hp).hasDerivAt.congr_of_eventuallyEq hev

private theorem quoF_dxx_value {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx (quoF w θ) p.1 p.2 = quoDXX w θ p.1 p.2 := by
  have hev : (fun x => dx (quoF w θ) x p.2) =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact (quoF_dx (S := S) hw hθ hθpos hx).deriv
  have hquot : HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 := by
    have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
    have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
    have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
    have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
    have hnum : HasDerivAt
        (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
        (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
          (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
      (hA.mul hB).sub (hC.mul hD)
    have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
      have h := hB.pow 2
      have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2
          = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
        norm_num
      rw [hv] at h
      exact h
    exact hnum.div hden (pow_ne_zero 2 (hθpos p hp))
  have h1 : deriv (fun x => quoDX w θ x p.2) p.1 = quoDXX w θ p.1 p.2 := hquot.deriv
  rw [show dxx (quoF w θ) p.1 p.2 = deriv (fun x => dx (quoF w θ) x p.2) p.1 from rfl,
    hev.deriv_eq, h1]

private theorem continuousOn_quoDXX {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDXX w θ p.1 p.2) S := by
  have hnum : ContinuousOn
      (fun p : ℝ × ℝ => dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) S :=
    ((hw.continuous_dxx.mul hθ.continuous).add (hw.continuous_dx.mul hθ.continuous_dx)).sub
      ((hw.continuous_dx.mul hθ.continuous_dx).add (hw.continuous.mul hθ.continuous_dxx))
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S := hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hθpos p hp)
  have h1 := hnum.div hden hden'
  have hnum2 : ContinuousOn
      (fun p : ℝ × ℝ => (dx w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dx θ p.1 p.2) *
        (2 * θ p.1 p.2 * dx θ p.1 p.2)) S :=
    ((hw.continuous_dx.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dx)).mul
      ((continuousOn_const.mul hθ.continuous).mul hθ.continuous_dx)
  have hden2 : ContinuousOn (fun p : ℝ × ℝ => ((θ p.1 p.2) ^ 2) ^ 2) S :=
    (hθ.continuous.pow 2).pow 2
  have hden2' : ∀ p ∈ S, ((θ p.1 p.2) ^ 2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (pow_ne_zero 2 (hθpos p hp))
  refine (h1.sub (hnum2.div hden2 hden2')).congr ?_
  intro p hp
  simp only [Pi.sub_apply, Pi.div_apply, quoDXX]
  have hθnz : θ p.1 p.2 ≠ 0 := hθpos p hp
  field_simp

private theorem quoF_hasDerivAt_dt {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun t => quoF w θ p.1 t) (dt (quoF w θ) p.1 p.2) p.2 := by
  have hquot : HasDerivAt (fun t => quoF w θ p.1 t) (quoDT w θ p.1 p.2) p.2 :=
    (hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)
  have hd : dt (quoF w θ) p.1 p.2 = quoDT w θ p.1 p.2 := hquot.deriv
  rw [hd]
  exact hquot

private theorem continuousOn_quoDT {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDT w θ p.1 p.2) S := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ => dt w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dt θ p.1 p.2) S :=
    (hw.continuous_dt.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dt)
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S := hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hθpos p hp)
  exact hnum.div hden hden'

private theorem parabolicC21On_quo {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    GeneralParabolicClassOn (quoF w θ) S where
  toGeneralSpatialClassOn :=
    { continuous := hw.continuous.div hθ.continuous hθpos
      has_dx := fun p hp => by
        have h := quoF_dx hw hθ hθpos hp
        show HasDerivAt (fun x => quoF w θ x p.2) (deriv (fun x => quoF w θ x p.2) p.1) p.1
        rw [h.deriv]; exact h
      continuous_dx :=
        ContinuousOn.congr (continuousOn_quoDX hw hθ hθpos)
          (fun p hp => (quoF_dx (S := S) hw hθ hθpos hp).deriv) }
  has_dxx := fun p hp => quoF_hasDerivAt_dxx hS hw hθ hθpos hp
  has_dt := fun p hp => quoF_hasDerivAt_dt hw hθ hθpos hp
  continuous_dxx :=
    ContinuousOn.congr (continuousOn_quoDXX hw hθ hθpos)
      (fun p hp => quoF_dxx_value hS hw hθ hθpos hp)
  continuous_dt :=
    ContinuousOn.congr (continuousOn_quoDT hw hθ hθpos)
      (fun p hp => ((hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)).deriv)







private theorem mem_stripOn_iff {p : ℝ × ℝ} : p ∈ stripOn g.a g.b ↔ p.1 ∈ Icc g.a g.b := by
  simp [stripOn]

private theorem mem_leftSide_iff {p : ℝ × ℝ} : p ∈ leftOpenOn g.a g.x0 ↔ g.a < p.1 ∧ p.1 < g.x0 p.2 := Iff.rfl
private theorem mem_rightSide_iff {p : ℝ × ℝ} : p ∈ rightOpenOn g.b g.x0 ↔ g.x0 p.2 < p.1 ∧ p.1 < g.b := Iff.rfl

private theorem leftSide_subset_strip :
    leftOpenOn g.a g.x0 ⊆ stripOn g.a g.b := by
  rintro p ⟨h1, h2⟩
  have h3 := (g.inside p.2).2
  exact mem_stripOn_iff.mpr ⟨by linarith, by linarith⟩

private theorem rightSide_subset_strip :
    rightOpenOn g.b g.x0 ⊆ stripOn g.a g.b := by
  rintro p ⟨h1, h2⟩
  have h3 := (g.inside p.2).1
  exact mem_stripOn_iff.mpr ⟨by linarith, by linarith⟩

private theorem leftOpen_subset_futureClosed (τ : ℝ) : leftOpenOn g.a g.x0 ∩ futureOpenOn τ ⊆ futureClosedOn g.a g.b τ := by
  rintro p ⟨⟨h1, h2⟩, h4⟩
  exact ⟨⟨h1.le, (h2.trans (g.inside p.2).2).le⟩, (show τ ≤ p.2 from h4.le)⟩

private theorem rightOpen_subset_futureClosed (τ : ℝ) : rightOpenOn g.b g.x0 ∩ futureOpenOn τ ⊆ futureClosedOn g.a g.b τ := by
  rintro p ⟨⟨h1, h2⟩, h4⟩
  exact ⟨⟨((g.inside p.2).1.trans h1).le, h2.le⟩, (show τ ≤ p.2 from h4.le)⟩

private theorem leftClosedSide_subset_strip :
    leftClosedOn g.a g.x0 ⊆ stripOn g.a g.b := by
  rintro p ⟨h1, h2⟩
  have h3 := (g.inside p.2).2
  exact mem_stripOn_iff.mpr ⟨h1, by linarith⟩

private theorem periodicClass_quo (hw : PeriodicClassOn g w)
    (hθ : PeriodicClassOn g θ) (hθpos : ∀ p ∈ stripOn g.a g.b, 0 < θ p.1 p.2) :
    PeriodicClassOn g (quoF w θ) where
  continuous := hw.continuous.div hθ.continuous (fun p hp => (hθpos p hp).ne')
  parabolic_m :=
    parabolicC21On_quo (isOpen_leftSide g.cont) hw.parabolic_m hθ.parabolic_m
      (fun p hp => (hθpos p (leftSide_subset_strip (g := g) hp)).ne')
  parabolic_p :=
    parabolicC21On_quo (isOpen_rightSide g.cont) hw.parabolic_p hθ.parabolic_p
      (fun p hp => (hθpos p (rightSide_subset_strip (g := g) hp)).ne')
  traces := by
    have hne : ∀ t, θ (g.x0 t) t ≠ 0 := fun t =>
      (hθpos (g.x0 t, t) (mem_stripOn_iff.mpr ⟨(g.inside t).1.le,
        (g.inside t).2.le⟩)).ne'
    refine ⟨?_, ?_⟩
    · intro t _
      have h := (hw.traces.left t (mem_univ _)).div (hθ.traces.left t (mem_univ _)) (hne t)
      have h' : HasDerivWithinAt (fun x => w x t / θ x t)
          ((derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) * θ (g.x0 t) t -
            w (g.x0 t) t * derivWithin (fun x => θ x t) (Iio (g.x0 t)) (g.x0 t)) /
            (θ (g.x0 t) t) ^ 2) (Iio (g.x0 t)) (g.x0 t) := h
      have hval := h'.derivWithin (uniqueDiffWithinAt_Iio (g.x0 t))
      show HasDerivWithinAt (fun x => w x t / θ x t)
        (derivWithin (fun x => w x t / θ x t) (Iio (g.x0 t)) (g.x0 t))
        (Iio (g.x0 t)) (g.x0 t)
      rw [hval]
      exact h'
    · intro t _
      have h := (hw.traces.right t (mem_univ _)).div (hθ.traces.right t (mem_univ _)) (hne t)
      have h' : HasDerivWithinAt (fun x => w x t / θ x t)
          ((derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) * θ (g.x0 t) t -
            w (g.x0 t) t * derivWithin (fun x => θ x t) (Ioi (g.x0 t)) (g.x0 t)) /
            (θ (g.x0 t) t) ^ 2) (Ioi (g.x0 t)) (g.x0 t) := h
      have hval := h'.derivWithin (uniqueDiffWithinAt_Ioi (g.x0 t))
      show HasDerivWithinAt (fun x => w x t / θ x t)
        (derivWithin (fun x => w x t / θ x t) (Ioi (g.x0 t)) (g.x0 t))
        (Ioi (g.x0 t)) (g.x0 t)
      rw [hval]
      exact h'
  periodic := by
    intro x hx t
    show w x (t + g.T) / θ x (t + g.T) = w x t / θ x t
    rw [hw.periodic x hx t, hθ.periodic x hx t]

private theorem interfaceJump_quo (hwt : FutureTracesOn g.x0 univ w) (hθt : FutureTracesOn g.x0 univ θ)
    (hθne : ∀ t, θ (g.x0 t) t ≠ 0) (t : ℝ) :
    interfaceJumpOn g.x0 (quoF w θ) t =
      (interfaceJumpOn g.x0 w t * θ (g.x0 t) t - w (g.x0 t) t * interfaceJumpOn g.x0 θ t)
        / (θ (g.x0 t) t) ^ 2 := by
  have hR := (hwt.right t (mem_univ _)).div (hθt.right t (mem_univ _)) (hθne t)
  have hR' : HasDerivWithinAt (fun x => w x t / θ x t)
      ((derivWithin (fun x => w x t) (Ioi (g.x0 t)) (g.x0 t) * θ (g.x0 t) t -
        w (g.x0 t) t * derivWithin (fun x => θ x t) (Ioi (g.x0 t)) (g.x0 t)) /
        (θ (g.x0 t) t) ^ 2) (Ioi (g.x0 t)) (g.x0 t) := hR
  have hvR := hR'.derivWithin (uniqueDiffWithinAt_Ioi (g.x0 t))
  have hL := (hwt.left t (mem_univ _)).div (hθt.left t (mem_univ _)) (hθne t)
  have hL' : HasDerivWithinAt (fun x => w x t / θ x t)
      ((derivWithin (fun x => w x t) (Iio (g.x0 t)) (g.x0 t) * θ (g.x0 t) t -
        w (g.x0 t) t * derivWithin (fun x => θ x t) (Iio (g.x0 t)) (g.x0 t)) /
        (θ (g.x0 t) t) ^ 2) (Iio (g.x0 t)) (g.x0 t) := hL
  have hvL := hL'.derivWithin (uniqueDiffWithinAt_Iio (g.x0 t))
  simp only [interfaceJumpOn, quoF] at hvR hvL ⊢
  rw [hvR, hvL]
  ring

private theorem negativeJumpOn_quo (hwt : FutureTracesOn g.x0 univ w)
    (hθ : PeriodicClassOn g θ)
    (hθpos : ∀ p ∈ stripOn g.a g.b, 0 < θ p.1 p.2) (hjw : NegativeJumpOn g.x0 w univ)
    (hjθ : ∀ t, interfaceJumpOn g.x0 θ t ≤ 0) :
    NegativeJumpOn g.x0 (quoF w θ) univ := by
  intro t _ hneg
  have hmem : (g.x0 t, t) ∈ stripOn g.a g.b :=
    mem_stripOn_iff.mpr ⟨(g.inside t).1.le, (g.inside t).2.le⟩
  have hθp : 0 < θ (g.x0 t) t := hθpos (g.x0 t, t) hmem
  have hwneg : w (g.x0 t) t < 0 := by
    have h1 : quoF w θ (g.x0 t) t = w (g.x0 t) t / θ (g.x0 t) t := rfl
    rw [h1] at hneg
    by_contra hle
    have hle' : 0 ≤ w (g.x0 t) t := not_lt.mp hle
    have : 0 ≤ w (g.x0 t) t / θ (g.x0 t) t := div_nonneg hle' hθp.le
    linarith
  have hj := hjw t trivial hwneg
  have hj2 := hjθ t
  have hval := interfaceJump_quo (g := g) (w := w) (θ := θ) hwt hθ.traces
    (fun s => (hθpos (g.x0 s, s) (mem_stripOn_iff.mpr ⟨(g.inside s).1.le,
      (g.inside s).2.le⟩)).ne') t
  rw [hval]
  have hnum : interfaceJumpOn g.x0 w t * θ (g.x0 t) t - w (g.x0 t) t * interfaceJumpOn g.x0 θ t ≤ 0 := by
    have h1 : interfaceJumpOn g.x0 w t * θ (g.x0 t) t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hj hθp.le
    have h2 : 0 ≤ w (g.x0 t) t * interfaceJumpOn g.x0 θ t :=
      mul_nonneg_of_nonpos_of_nonpos hwneg.le hj2
    linarith
  have hsq : (0 : ℝ) < (θ (g.x0 t) t) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hsq.le

private theorem mem_nhds_slice_t {S : Set (ℝ × ℝ)} (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S) :
    {t : ℝ | (p.1, t) ∈ S} ∈ 𝓝 p.2 := by
  have hcont : Continuous fun t : ℝ => (p.1, t) := continuous_const.prodMk continuous_id
  exact (hcont.continuousAt (x := p.2)).preimage_mem_nhds (hS.mem_nhds hp)

private theorem quoDX_hasDerivAt {S : Set (ℝ × ℝ)} (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 := by
  have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hnum : HasDerivAt
      (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
      (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
    (hA.mul hB).sub (hC.mul hD)
  have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
    have h := hB.pow 2
    have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2 = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
      norm_num
    rw [hv] at h
    exact h
  exact hnum.div hden (pow_ne_zero 2 (hθpos p hp))

private theorem dx_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dx w p.1 p.2 = quoDX w θ p.1 p.2 * θ p.1 p.2 + quoF w θ p.1 p.2 * dx θ p.1 p.2 := by
  have hprod := (quoF_dx hw hθ hθpos hp).mul (hθ.has_dx p hp)
  have hev : (fun x => quoF w θ x p.2 * θ x p.2) =ᶠ[𝓝 p.1] (fun x => w x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact div_mul_cancel₀ _ (hθpos (x, p.2) hx)
  exact hprod.congr_of_eventuallyEq hev.symm |>.deriv

private theorem dt_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dt w p.1 p.2 = quoDT w θ p.1 p.2 * θ p.1 p.2 + quoF w θ p.1 p.2 * dt θ p.1 p.2 := by
  have hquot := (hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)
  have hprod := hquot.mul (hθ.has_dt p hp)
  have hev : (fun s => quoF w θ p.1 s * θ p.1 s) =ᶠ[𝓝 p.2] (fun s => w p.1 s) := by
    filter_upwards [mem_nhds_slice_t hS hp] with s hs
    exact div_mul_cancel₀ _ (hθpos (p.1, s) hs)
  exact hprod.congr_of_eventuallyEq hev.symm |>.deriv

private theorem dxx_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx w p.1 p.2 = quoDXX w θ p.1 p.2 * θ p.1 p.2
      + 2 * (quoDX w θ p.1 p.2 * dx θ p.1 p.2) + quoF w θ p.1 p.2 * dxx θ p.1 p.2 := by
  have hev : (fun x => dx w x p.2)
      =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2 * θ x p.2 + quoF w θ x p.2 * dx θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact dx_quoF_mul hS hw hθ hθpos hx
  have hA : HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 :=
    quoDX_hasDerivAt hw hθ hθpos hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => quoF w θ x p.2) (quoDX w θ p.1 p.2) p.1 := quoF_dx hw hθ hθpos hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hsum := (hA.mul hB).add (hC.mul hD)
  have hd := hsum.deriv
  rw [show ((fun x => quoDX w θ x p.2) * (fun x => θ x p.2)
        + (fun x => quoF w θ x p.2) * (fun x => dx θ x p.2))
      = (fun x => quoDX w θ x p.2 * θ x p.2 + quoF w θ x p.2 * dx θ x p.2) from rfl] at hd
  rw [show dxx w p.1 p.2 = deriv (fun x => dx w x p.2) p.1 from rfl, hev.deriv_eq, hd]
  ring


private theorem generalLinearOp_offset (b c b' c' u : Function2) (ν x t : ℝ) :
    generalLinearOp ν μ b' c' u x t =
      generalLinearOp ν μ b c u x t - (b' x t - b x t) * dx u x t - (c' x t - c x t) * u x t := by
  simp only [generalLinearOp]; ring

private theorem generalLinearOp_quoF {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : GeneralParabolicClassOn w S)
    (hθ : GeneralParabolicClassOn θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {b c : Function2}
    {p : ℝ × ℝ} (hp : p ∈ S) :
    generalLinearOp ν μ b c w p.1 p.2 =
      θ p.1 p.2 * generalLinearOp ν μ (fun x t => b x t - 2 * ν * (dx θ x t / θ x t))
        (fun x t => -(generalLinearOp ν μ b c θ x t) / θ x t) (quoF w θ) p.1 p.2 := by
  have hdxw := dx_quoF_mul hS hw hθ hθpos hp
  have hdtw := dt_quoF_mul hS hw hθ hθpos hp
  have hdxxw := dxx_quoF_mul hS hw hθ hθpos hp
  have hdxxφ : dxx (quoF w θ) p.1 p.2 = quoDXX w θ p.1 p.2 :=
    quoF_dxx_value hS hw hθ hθpos hp
  have hdtφ : dt (quoF w θ) p.1 p.2 = quoDT w θ p.1 p.2 :=
    ((hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)).deriv
  have hdxφ : dx (quoF w θ) p.1 p.2 = quoDX w θ p.1 p.2 :=
    (quoF_dx hw hθ hθpos hp).deriv
  have hθne := hθpos p hp
  have hwval : w p.1 p.2 = quoF w θ p.1 p.2 * θ p.1 p.2 :=
    (div_mul_cancel₀ (w p.1 p.2) hθne).symm
  simp only [generalLinearOp] at hdxxφ hdtφ hdxφ hdxw hdtw hdxxw hwval ⊢
  rw [hdxxw, hdtw, hdxw, hwval, hdxxφ, hdtφ, hdxφ]
  field_simp
  ring

private theorem dx_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dx u p.1 p.2 = dx v p.1 p.2 := by
  have hc : Tendsto (fun x : ℝ => (x, p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hslice : (fun x => u x p.2) =ᶠ[𝓝 p.1] (fun x => v x p.2) := h.comp_tendsto hc
  exact hslice.deriv_eq

private theorem slice_open {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, u q.1 q.2 = v q.1 q.2 := by
  have h' : {q : ℝ × ℝ | u q.1 q.2 = v q.1 q.2} ∈ 𝓝 p := h
  obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_nhds_iff.mp h'
  exact ⟨V, hVopen, hpV, hVsub⟩

private theorem dxx_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dxx u p.1 p.2 = dxx v p.1 p.2 := by
  obtain ⟨V, hVopen, hpV, hVeq⟩ := slice_open h
  have hnb : ∀ᶠ x : ℝ in 𝓝 p.1, (x, p.2) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt (hVopen.mem_nhds hpV)
  have hdxeq : (fun x => dx u x p.2) =ᶠ[𝓝 p.1] (fun x => dx v x p.2) := by
    filter_upwards [hnb] with x hx
    exact dx_of_eventuallyEq (Filter.eventually_of_mem (hVopen.mem_nhds hx) hVeq)
  exact hdxeq.deriv_eq

private theorem dt_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dt u p.1 p.2 = dt v p.1 p.2 := by
  obtain ⟨V, hVopen, hpV, hVeq⟩ := slice_open h
  have hnb : ∀ᶠ t : ℝ in 𝓝 p.2, (p.1, t) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt (hVopen.mem_nhds hpV)
  have hdteq : (fun t => u p.1 t) =ᶠ[𝓝 p.2] (fun t => v p.1 t) := by
    filter_upwards [hnb] with t ht
    exact hVeq _ ht
  exact hdteq.deriv_eq

private theorem generalLinearOp_eventuallyEq {b c u v : Function2} {ν : ℝ} {p : ℝ × ℝ}
    (hu : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    generalLinearOp ν μ b c u p.1 p.2 = generalLinearOp ν μ b c v p.1 p.2 := by
  simp only [generalLinearOp, dx_of_eventuallyEq hu, dxx_of_eventuallyEq hu, dt_of_eventuallyEq hu,
    hu.eq_of_nhds]

private theorem generalLinearOp_congr_b {b b' c u : Function2} {ν : ℝ} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => b q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => b' q.1 q.2)) :
    generalLinearOp ν μ b c u p.1 p.2 = generalLinearOp ν μ b' c u p.1 p.2 := by
  simp only [generalLinearOp, h.eq_of_nhds]

private theorem generalLinearOp_congr_c {b c c' u : Function2} {ν : ℝ} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => c q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => c' q.1 q.2)) :
    generalLinearOp ν μ b c u p.1 p.2 = generalLinearOp ν μ b c' u p.1 p.2 := by
  simp only [generalLinearOp, h.eq_of_nhds]

private theorem mergeL_eventuallyEq_left {g : GeneralIntervalGeom} (hx0 : Continuous g.x0)
    {f k : Function2} {q : ℝ × ℝ} (hq : q ∈ leftOpenOn g.a g.x0) :
    (fun p : ℝ × ℝ => mergeL g f k p.1 p.2) =ᶠ[𝓝 q] (fun p : ℝ × ℝ => f p.1 p.2) := by
  have hopen : leftOpenOn g.a g.x0 ∈ 𝓝 q := (isOpen_leftSide hx0).mem_nhds hq
  filter_upwards [hopen] with p hp
  exact mergeL_left hp

private theorem mergeL_eventuallyEq_right {g : GeneralIntervalGeom} (hx0 : Continuous g.x0)
    {f k : Function2} {q : ℝ × ℝ} (hq : q ∈ rightOpenOn g.b g.x0) :
    (fun p : ℝ × ℝ => mergeL g f k p.1 p.2) =ᶠ[𝓝 q] (fun p : ℝ × ℝ => k p.1 p.2) := by
  have hopen : rightOpenOn g.b g.x0 ∈ 𝓝 q := (isOpen_rightSide hx0).mem_nhds hq
  filter_upwards [hopen] with p hp
  exact mergeL_right hp

private theorem periodic_deriv_bound {g : GeneralIntervalGeom} (hT : 0 < g.T)
    (hx0per : ∀ t, g.x0 (t + g.T) = g.x0 t) (hderivcont : Continuous (deriv g.x0)) :
    ∃ K ≥ 0, ∀ t, |deriv g.x0 t| ≤ K := by
  obtain ⟨K, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) g.T) hderivcont.continuousOn
  have hderivper : Function.Periodic (deriv g.x0) g.T :=
    deriv_periodic_of_periodic hx0per
  have hK : ∀ t : ℝ, |deriv g.x0 t| ≤ K := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t - (n : ℝ) * g.T ∈ Icc (0 : ℝ) g.T := by
      refine ⟨⌊t / g.T⌋, ?_⟩
      constructor
      · have h1 : (⌊t / g.T⌋ : ℝ) * g.T ≤ t := by
          have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / g.T)) hT.le
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
      · have h1 : t < ((⌊t / g.T⌋ : ℝ) + 1) * g.T := by
          have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / g.T)) hT
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        nlinarith
    have hper : Function.Periodic (deriv g.x0) ((n : ℝ) * g.T) :=
      Function.Periodic.int_mul hderivper n
    have hval : deriv g.x0 (t - (n : ℝ) * g.T) = deriv g.x0 t :=
      Function.Periodic.sub_eq hper t
    rw [← hval]
    simpa [Real.norm_eq_abs] using hK0 _ hn
  refine ⟨K, ?_, hK⟩
  have h0 := hK 0
  linarith [abs_nonneg (deriv g.x0 0)]

theorem periodic_weighted_on : ∀ (g : GeneralIntervalGeom) (ν μ : ℝ)
    (bm bp cm cp w θ : Function2),
    ContDiff ℝ 1 g.x0 → 0 < ν → 0 < μ →
    PeriodicClassOn g w → PeriodicDriftBoundOn g bm bp →
    PeriodicWeightOn g ν μ bm bp cm cp θ → NegativeJumpOn g.x0 w univ →
    (∀ t : ℝ, 0 ≤ w g.a t ∧ 0 ≤ w g.b t) →
    (∀ p ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ stripOn g.a g.b, 0 ≤ w p.1 p.2 := by
  intro g ν μ bm bp cm cp w θ hx0 hν hμ hcls hdrift hweight hjump hbdy hm hp
  obtain ⟨M, hMnn, hbLb, hbRb⟩ := hdrift
  obtain ⟨m, hmpos, hmle⟩ := hweight.positive
  obtain ⟨K, hKnn, hKdx⟩ := hweight.spatial_bound
  obtain ⟨γ, hγpos, hcohL, hcohR⟩ := hweight.coercive
  have hjθ : ∀ t, interfaceJumpOn g.x0 θ t ≤ 0 := hweight.jump
  have hθcls : PeriodicClassOn g θ := hweight.regular
  have hθpos : ∀ p ∈ stripOn g.a g.b, 0 < θ p.1 p.2 := fun p hq =>
    lt_of_lt_of_le hmpos (hmle p hq)
  have hθneStrip : ∀ p ∈ stripOn g.a g.b, θ p.1 p.2 ≠ 0 := fun p hq => (hθpos p hq).ne'
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  have hx0d : ∀ t, HasDerivAt g.x0 (deriv g.x0 t) t := fun t => (hx0diff t).hasDerivAt
  obtain ⟨Kx, hKxnn, hKx⟩ :=
    periodic_deriv_bound g.hT g.per hx0derivcont
  set bhatm : Function2 := fun x t => bm x t - 2 * ν * (dx θ x t / θ x t) with hbhatm
  set bhatp : Function2 := fun x t => bp x t - 2 * ν * (dx θ x t / θ x t) with hbhatp
  set chatm : Function2 := fun x t => -(generalLinearOp ν μ bm cm θ x t) / θ x t with hchatm
  set chatp : Function2 := fun x t => -(generalLinearOp ν μ bp cp θ x t) / θ x t with hchatp
  set coef : Function2 := fun _ _ => γ with hcoef
  have hMs : 0 ≤ M + 2 * ν * K / m := by positivity

  have hshiftL : ∀ q ∈ leftOpenOn g.a g.x0, |bhatm q.1 q.2| ≤ M + 2 * ν * K / m := by
    intro q hq
    have hmem := leftSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hdxq : |dx θ q.1 q.2| ≤ K := hKdx q (Or.inl hq)
    have hmq : m ≤ |θ q.1 q.2| := by rw [abs_of_pos hθq]; exact hmle q hmem
    have hratio : |dx θ q.1 q.2| / |θ q.1 q.2| ≤ K / m := by
      rw [div_le_iff₀ (abs_pos.mpr hθq.ne')]
      have h3 : K = K / m * m := by field_simp
      have h4 : K / m * m ≤ K / m * |θ q.1 q.2| :=
        mul_le_mul_of_nonneg_left hmq (by positivity)
      linarith
    have hval : |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)|
        = 2 * ν * (|dx θ q.1 q.2| / |θ q.1 q.2|) := by
      rw [abs_mul, abs_mul, abs_div]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hν]
    have h2 : |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)| ≤ 2 * ν * K / m := by
      rw [hval]
      have h3 : 2 * ν * (|dx θ q.1 q.2| / |θ q.1 q.2|) ≤ 2 * ν * (K / m) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h4 : 2 * ν * (K / m) = 2 * ν * K / m := by ring
      linarith
    rw [hbhatm]
    calc |bm q.1 q.2 - 2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)|
        ≤ |bm q.1 q.2| + |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)| := abs_sub _ _
      _ ≤ M + 2 * ν * K / m := by linarith [hbLb q hq]
  have hshiftR : ∀ q ∈ rightOpenOn g.b g.x0, |bhatp q.1 q.2| ≤ M + 2 * ν * K / m := by
    intro q hq
    have hmem := rightSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hdxq : |dx θ q.1 q.2| ≤ K := hKdx q (Or.inr hq)
    have hmq : m ≤ |θ q.1 q.2| := by rw [abs_of_pos hθq]; exact hmle q hmem
    have hratio : |dx θ q.1 q.2| / |θ q.1 q.2| ≤ K / m := by
      rw [div_le_iff₀ (abs_pos.mpr hθq.ne')]
      have h3 : K = K / m * m := by field_simp
      have h4 : K / m * m ≤ K / m * |θ q.1 q.2| :=
        mul_le_mul_of_nonneg_left hmq (by positivity)
      linarith
    have hval : |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)|
        = 2 * ν * (|dx θ q.1 q.2| / |θ q.1 q.2|) := by
      rw [abs_mul, abs_mul, abs_div]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hν]
    have h2 : |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)| ≤ 2 * ν * K / m := by
      rw [hval]
      have h3 : 2 * ν * (|dx θ q.1 q.2| / |θ q.1 q.2|) ≤ 2 * ν * (K / m) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h4 : 2 * ν * (K / m) = 2 * ν * K / m := by ring
      linarith
    rw [hbhatp]
    calc |bp q.1 q.2 - 2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)|
        ≤ |bp q.1 q.2| + |2 * ν * (dx θ q.1 q.2 / θ q.1 q.2)| := abs_sub _ _
      _ ≤ M + 2 * ν * K / m := by linarith [hbRb q hq]

  have hchatm_ge : ∀ q ∈ leftOpenOn g.a g.x0, γ ≤ chatm q.1 q.2 := by
    intro q hq
    have hmem := leftSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    rw [hchatm]
    refine (le_div_iff₀ hθq).mpr ?_
    have h := hcohL q hq
    linarith
  have hchatp_ge : ∀ q ∈ rightOpenOn g.b g.x0, γ ≤ chatp q.1 q.2 := by
    intro q hq
    have hmem := rightSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    rw [hchatp]
    refine (le_div_iff₀ hθq).mpr ?_
    have h := hcohR q hq
    linarith

  have hquoL : ∀ q ∈ leftOpenOn g.a g.x0, generalLinearOp ν μ bhatm chatm (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq
    have hmem := leftSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hid := generalLinearOp_quoF (μ := μ) (ν := ν) (w := w) (θ := θ) (b := bm) (c := cm)
      (isOpen_leftSide g.cont) hcls.parabolic_m hθcls.parabolic_m
      (fun p hp => hθneStrip p (leftSide_subset_strip (g := g) hp)) hq
    have hsub : generalLinearOp ν μ bhatm chatm (quoF w θ) q.1 q.2
        = generalLinearOp ν μ (fun x t => bm x t - 2 * ν * (dx θ x t / θ x t))
            (fun x t => -(generalLinearOp ν μ bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 := by
      rw [hbhatm, hchatm]
    rw [hsub]
    have h1 : θ q.1 q.2 * generalLinearOp ν μ (fun x t => bm x t - 2 * ν * (dx θ x t / θ x t))
        (fun x t => -(generalLinearOp ν μ bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 ≤ 0 := by
      rw [← hid]
      exact hm q hq
    by_contra hcon
    have hpos : 0 < generalLinearOp ν μ (fun x t => bm x t - 2 * ν * (dx θ x t / θ x t))
        (fun x t => -(generalLinearOp ν μ bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 := not_le.mp hcon
    nlinarith [mul_pos hθq hpos]
  have hquoR : ∀ q ∈ rightOpenOn g.b g.x0, generalLinearOp ν μ bhatp chatp (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq
    have hmem := rightSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hid := generalLinearOp_quoF (μ := μ) (ν := ν) (w := w) (θ := θ) (b := bp) (c := cp)
      (isOpen_rightSide g.cont) hcls.parabolic_p hθcls.parabolic_p
      (fun p hp => hθneStrip p (rightSide_subset_strip (g := g) hp)) hq
    have hsub : generalLinearOp ν μ bhatp chatp (quoF w θ) q.1 q.2
        = generalLinearOp ν μ (fun x t => bp x t - 2 * ν * (dx θ x t / θ x t))
            (fun x t => -(generalLinearOp ν μ bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 := by
      rw [hbhatp, hchatp]
    rw [hsub]
    have h1 : θ q.1 q.2 * generalLinearOp ν μ (fun x t => bp x t - 2 * ν * (dx θ x t / θ x t))
        (fun x t => -(generalLinearOp ν μ bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 ≤ 0 := by
      rw [← hid]
      exact hp q hq
    by_contra hcon
    have hpos : 0 < generalLinearOp ν μ (fun x t => bp x t - 2 * ν * (dx θ x t / θ x t))
        (fun x t => -(generalLinearOp ν μ bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 := not_le.mp hcon
    nlinarith [mul_pos hθq hpos]

  have hredL : ∀ q ∈ leftOpenOn g.a g.x0,
      |mergeL g bhatm bhatp q.1 q.2| ≤ M + 2 * ν * K / m ∧
        γ ≤ coef q.1 q.2 ∧ coef q.1 q.2 ≤ γ := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [mergeL_left hq]; exact hshiftL q hq
    · simp [hcoef]
    · simp [hcoef]
  have hredR : ∀ q ∈ rightOpenOn g.b g.x0,
      |mergeL g bhatm bhatp q.1 q.2| ≤ M + 2 * ν * K / m ∧
        γ ≤ coef q.1 q.2 ∧ coef q.1 q.2 ≤ γ := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [mergeL_right hq]; exact hshiftR q hq
    · simp [hcoef]
    · simp [hcoef]

  have heqL : ∀ q ∈ leftOpenOn g.a g.x0, quoF w θ q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bhatm bhatp) coef (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq hqneg
    have hmem := leftSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hqle := hquoL q hq
    have hcge := hchatm_ge q hq
    have hb_eq : generalLinearOp ν μ (mergeL g bhatm bhatp) chatm (quoF w θ) q.1 q.2
        = generalLinearOp ν μ bhatm chatm (quoF w θ) q.1 q.2 :=
      generalLinearOp_congr_b (mergeL_eventuallyEq_left g.cont hq)
    have hstep : generalLinearOp ν μ (mergeL g bhatm bhatp) coef (quoF w θ) q.1 q.2
        = generalLinearOp ν μ (mergeL g bhatm bhatp) chatm (quoF w θ) q.1 q.2
          - (γ - chatm q.1 q.2) * quoF w θ q.1 q.2 := by
      rw [hcoef]
      simp only [generalLinearOp]
      ring
    rw [hstep, hb_eq]
    have hfin : 0 ≤ (γ - chatm q.1 q.2) * quoF w θ q.1 q.2 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hqneg.le
    linarith
  have heqR : ∀ q ∈ rightOpenOn g.b g.x0, quoF w θ q.1 q.2 < 0 →
      generalLinearOp ν μ (mergeL g bhatm bhatp) coef (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq hqneg
    have hmem := rightSide_subset_strip (g := g) hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hqle := hquoR q hq
    have hcge := hchatp_ge q hq
    have hb_eq : generalLinearOp ν μ (mergeL g bhatm bhatp) chatp (quoF w θ) q.1 q.2
        = generalLinearOp ν μ bhatp chatp (quoF w θ) q.1 q.2 :=
      generalLinearOp_congr_b (mergeL_eventuallyEq_right g.cont hq)
    have hstep : generalLinearOp ν μ (mergeL g bhatm bhatp) coef (quoF w θ) q.1 q.2
        = generalLinearOp ν μ (mergeL g bhatm bhatp) chatp (quoF w θ) q.1 q.2
          - (γ - chatp q.1 q.2) * quoF w θ q.1 q.2 := by
      rw [hcoef]
      simp only [generalLinearOp]
      ring
    rw [hstep, hb_eq]
    have hfin : 0 ≤ (γ - chatp q.1 q.2) * quoF w θ q.1 q.2 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hqneg.le
    linarith

  have hbdy' : ∀ t : ℝ, 0 ≤ quoF w θ g.a t ∧ 0 ≤ quoF w θ g.b t := by
    intro t
    have h1 : g.a ∈ Icc g.a g.b := ⟨le_rfl, g.hab.le⟩
    have h2 : g.b ∈ Icc g.a g.b := ⟨g.hab.le, le_rfl⟩
    have hm1 : 0 < θ g.a t := hθpos (g.a, t) (mem_stripOn_iff.mpr h1)
    have hp1 : 0 < θ g.b t := hθpos (g.b, t) (mem_stripOn_iff.mpr h2)
    obtain ⟨ha, hb⟩ := hbdy t
    exact ⟨div_nonneg ha hm1.le, div_nonneg hb hp1.le⟩
  have hcls' : PeriodicClassOn g (quoF w θ) := periodicClass_quo (g := g) hcls hθcls hθpos
  have hjump' : NegativeJumpOn g.x0 (quoF w θ) univ :=
    negativeJumpOn_quo (g := g) hcls.traces hθcls hθpos hjump hjθ
  have hall := periodic_min_principle (g := g) (ν := ν) (γ := γ) (N := γ)
    (M := M + 2 * ν * K / m) (K := Kx) (κ := 1)
    (b := mergeL g bhatm bhatp) (c := coef) (w := quoF w θ)
    hν hμ hγpos le_rfl hMs one_pos hKxnn g.hT g.per
    g.cont hx0d hKx g.inside hredL hredR hcls' hbdy'
    hjump' heqL heqR
  intro p hpc
  have hp' := hall p hpc
  have hθp : 0 < θ p.1 p.2 := hθpos p hpc
  have hwval : w p.1 p.2 = quoF w θ p.1 p.2 * θ p.1 p.2 :=
    (div_mul_cancel₀ (w p.1 p.2) hθp.ne').symm
  rw [hwval]
  exact mul_nonneg hp' hθp.le

end SingularPerturbation.ReactionDiffusion.Comparison
