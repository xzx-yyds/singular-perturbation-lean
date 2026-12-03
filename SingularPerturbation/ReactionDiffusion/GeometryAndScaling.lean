/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.MovingInterval

/-! Geometry and true physical derivatives for reaction–drift–diffusion on a moving strip. -/

set_option autoImplicit false
open Set Filter
open scoped Topology Interval

namespace SingularPerturbation.ReactionDiffusion

noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => u y t) x
noncomputable def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => dx u y t) x
noncomputable def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s => u x s) t

structure SpatialC1On (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) S
  has_dx : ∀ p ∈ S, HasDerivAt (fun x => u x p.2) (dx u p.1 p.2) p.1
  continuous_dx : ContinuousOn (fun p : ℝ × ℝ => dx u p.1 p.2) S

structure ParabolicC21On (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop
    extends SpatialC1On u S where
  has_dxx : ∀ p ∈ S, HasDerivAt (fun x => dx u x p.2) (dxx u p.1 p.2) p.1
  has_dt : ∀ p ∈ S, HasDerivAt (fun t => u p.1 t) (dt u p.1 p.2) p.2
  continuous_dxx : ContinuousOn (fun p : ℝ × ℝ => dxx u p.1 p.2) S
  continuous_dt : ContinuousOn (fun p : ℝ × ℝ => dt u p.1 p.2) S

structure InterfaceTraces (u : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) : Prop where
  left : ∀ t, HasDerivWithinAt (fun x => u x t)
    (derivWithin (fun x => u x t) (Iio (x0 t)) (x0 t)) (Iio (x0 t)) (x0 t)
  right : ∀ t, HasDerivWithinAt (fun x => u x t)
    (derivWithin (fun x => u x t) (Ioi (x0 t)) (x0 t)) (Ioi (x0 t)) (x0 t)

/-! ### Physical geometry -/

structure GeneralIntervalGeom where
  (a b T : ℝ)
  x0 : ℝ → ℝ
  hab : a < b
  hT : 0 < T
  cont : Continuous x0
  per : Function.Periodic x0 T
  inside : ∀ t, x0 t ∈ Ioo a b

abbrev stripOn (a b : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ univ

def leftClosedOn (a : ℝ) (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ x0 p.2}

def rightClosedOn (b : ℝ) (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | x0 p.2 ≤ p.1 ∧ p.1 ≤ b}

def leftOpenOn (a : ℝ) (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < x0 p.2}

def rightOpenOn (b : ℝ) (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | x0 p.2 < p.1 ∧ p.1 < b}

def interfaceOn (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 = x0 p.2}

theorem closedSide_union (g : GeneralIntervalGeom) :
    leftClosedOn g.a g.x0 ∪ rightClosedOn g.b g.x0 = stripOn g.a g.b := by
  ext ⟨x,t⟩
  change (g.a ≤ x ∧ x ≤ g.x0 t) ∨ (g.x0 t ≤ x ∧ x ≤ g.b) ↔ (g.a ≤ x ∧ x ≤ g.b) ∧ True
  constructor
  · rintro (⟨ha,h⟩ | ⟨h,hb⟩)
    · exact ⟨⟨ha,h.trans (g.inside t).2.le⟩, trivial⟩
    · exact ⟨⟨(g.inside t).1.le.trans h,hb⟩, trivial⟩
  · rintro ⟨⟨ha,hb⟩,_⟩
    exact (le_total x (g.x0 t)).imp (fun h => ⟨ha,h⟩) (fun h => ⟨h,hb⟩)

theorem closedSide_inter (g : GeneralIntervalGeom) :
    leftClosedOn g.a g.x0 ∩ rightClosedOn g.b g.x0 = interfaceOn g.x0 := by
  ext ⟨x,t⟩
  change (g.a ≤ x ∧ x ≤ g.x0 t) ∧ (g.x0 t ≤ x ∧ x ≤ g.b) ↔ x = g.x0 t
  constructor
  · exact fun h => le_antisymm h.1.2 h.2.1
  · rintro rfl
    exact ⟨⟨(g.inside t).1.le, le_rfl⟩, le_rfl, (g.inside t).2.le⟩

theorem openSide_union (g : GeneralIntervalGeom) :
    leftOpenOn g.a g.x0 ∪ rightOpenOn g.b g.x0 = (Ioo g.a g.b ×ˢ univ) \ interfaceOn g.x0 := by
  ext ⟨x,t⟩
  change (g.a < x ∧ x < g.x0 t) ∨ (g.x0 t < x ∧ x < g.b) ↔ ((g.a < x ∧ x < g.b) ∧ True) ∧ x ≠ g.x0 t
  constructor
  · rintro (⟨ha,h⟩ | ⟨h,hb⟩)
    · exact ⟨⟨⟨ha, h.trans (g.inside t).2⟩, trivial⟩, h.ne⟩
    · exact ⟨⟨⟨(g.inside t).1.trans h, hb⟩, trivial⟩, h.ne'⟩
  · rintro ⟨⟨⟨ha,hb⟩, _⟩, hn⟩
    exact (lt_or_gt_of_ne hn).imp (fun h => ⟨ha,h⟩) (fun h => ⟨h,hb⟩)

theorem isOpen_leftOpenOn {a : ℝ} {x0 : ℝ → ℝ} (hc : Continuous x0) :
    IsOpen (leftOpenOn a x0) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst (hc.comp continuous_snd))

theorem isOpen_rightOpenOn {b : ℝ} {x0 : ℝ → ℝ} (hc : Continuous x0) :
    IsOpen (rightOpenOn b x0) :=
  (isOpen_lt (hc.comp continuous_snd) continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

theorem side_eq_closedSide (g : GeneralIntervalGeom) :
    leftClosedOn g.a g.x0 = SingularPerturbation.Parametric.closedSide g.x0 g.a ∧
    rightClosedOn g.b g.x0 = SingularPerturbation.Parametric.closedSide g.x0 g.b := by
  constructor <;> ext p
  · change (g.a ≤ p.1 ∧ p.1 ≤ g.x0 p.2) ↔ p.1 ∈ uIcc g.a (g.x0 p.2)
    rw [uIcc_of_le (g.inside p.2).1.le, mem_Icc]
  · change (g.x0 p.2 ≤ p.1 ∧ p.1 ≤ g.b) ↔ p.1 ∈ uIcc g.b (g.x0 p.2)
    rw [uIcc_of_ge (g.inside p.2).2.le, mem_Icc]

theorem side_eq_openSide (g : GeneralIntervalGeom) :
    leftOpenOn g.a g.x0 = SingularPerturbation.Parametric.openSide g.x0 g.a ∧
    rightOpenOn g.b g.x0 = SingularPerturbation.Parametric.openSide g.x0 g.b := by
  constructor <;> ext p
  · change (g.a < p.1 ∧ p.1 < g.x0 p.2) ↔ p.1 ∈ uIoo g.a (g.x0 p.2)
    rw [uIoo_of_le (g.inside p.2).1.le, mem_Ioo]
  · change (g.x0 p.2 < p.1 ∧ p.1 < g.b) ↔ p.1 ∈ uIoo g.b (g.x0 p.2)
    rw [uIoo_of_ge (g.inside p.2).2.le, mem_Ioo]

theorem uniform_clearance (g : GeneralIntervalGeom) :
    ∃ dx > 0, ∀ t, g.a + dx ≤ g.x0 t ∧ g.x0 t ≤ g.b - dx := by
  have hl t := sub_pos.mpr (g.inside t).1
  have hr t := sub_neg.mpr (g.inside t).2
  obtain ⟨cl,hcl,hlb⟩ := SingularPerturbation.Parametric.abs_length_lower_bound g.hT g.cont g.per (fun t => (hl t).ne')
  obtain ⟨cr,hcr,hrb⟩ := SingularPerturbation.Parametric.abs_length_lower_bound g.hT g.cont g.per (fun t => (hr t).ne)
  refine ⟨min cl cr, lt_min hcl hcr, fun t => ?_⟩
  have h₁ := (min_le_left cl cr).trans (hlb t)
  have h₂ := (min_le_right cl cr).trans (hrb t)
  rw [abs_of_pos (hl t)] at h₁
  rw [abs_of_neg (hr t)] at h₂
  constructor <;> linarith

theorem sidePeriodic_uniform_bound (g : GeneralIntervalGeom) {uL uR : ℝ × ℝ → ℝ}
    (hl : ContinuousOn uL (leftClosedOn g.a g.x0)) (hr : ContinuousOn uR (rightClosedOn g.b g.x0))
    (hpl : ∀ x t, (x,t) ∈ leftClosedOn g.a g.x0 → uL (x,t+g.T) = uL (x,t))
    (hpr : ∀ x t, (x,t) ∈ rightClosedOn g.b g.x0 → uR (x,t+g.T) = uR (x,t)) :
    ∃ C ≥ 0, (∀ p ∈ leftClosedOn g.a g.x0, |uL p| ≤ C) ∧
      (∀ p ∈ rightClosedOn g.b g.x0, |uR p| ≤ C) := by
  obtain ⟨el,er⟩ := side_eq_closedSide g
  rw [el] at hl hpl ⊢
  rw [er] at hr hpr ⊢
  obtain ⟨L,hL⟩ := SingularPerturbation.Parametric.sidePeriodic_uniform_bound g.hT g.cont g.per
    (fun t => sub_ne_zero.mpr (g.inside t).1.ne') hl hpl
  obtain ⟨R,hR⟩ := SingularPerturbation.Parametric.sidePeriodic_uniform_bound g.hT g.cont g.per
    (fun t => sub_ne_zero.mpr (g.inside t).2.ne) hr hpr
  exact ⟨max 0 (max L R), le_max_left ..,
    fun p hp => (hL p hp).trans ((le_max_left L R).trans (le_max_right ..)),
    fun p hp => (hR p hp).trans ((le_max_right L R).trans (le_max_right ..))⟩

/-! ### Fixed affine change of spatial variable -/

noncomputable def toUnitInterval (a b x : ℝ) : ℝ := 2 * (x - a) / (b - a) - 1

noncomputable def fromUnitInterval (a b y : ℝ) : ℝ := a + (b - a) * (y + 1) / 2

noncomputable def unitScale (a b : ℝ) : ℝ := 2 / (b - a)

section Affine
variable {a b : ℝ}

theorem fromUnit_toUnit (hab : a < b) (x : ℝ) : fromUnitInterval a b (toUnitInterval a b x) = x := by
  unfold fromUnitInterval toUnitInterval
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem toUnit_fromUnit (hab : a < b) (y : ℝ) : toUnitInterval a b (fromUnitInterval a b y) = y := by
  unfold fromUnitInterval toUnitInterval
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem toUnit_endpoints (hab : a < b) : toUnitInterval a b a = -1 ∧ toUnitInterval a b b = 1 := by
  constructor
  · simp [toUnitInterval]
  · have hn := sub_ne_zero.mpr hab.ne'
    unfold toUnitInterval
    field_simp [hn]
    ring

theorem fromUnit_endpoints (hab : a < b) : fromUnitInterval a b (-1) = a ∧ fromUnitInterval a b 1 = b := by
  obtain ⟨hl,hr⟩ := toUnit_endpoints hab
  exact ⟨hl ▸ fromUnit_toUnit hab a, hr ▸ fromUnit_toUnit hab b⟩

theorem toUnit_strictMono (hab : a < b) : StrictMono (toUnitInterval a b) := by
  intro x y h
  unfold toUnitInterval
  gcongr

theorem fromUnit_strictMono (hab : a < b) : StrictMono (fromUnitInterval a b) := by
  intro x y h
  unfold fromUnitInterval
  gcongr

theorem toUnit_mapsTo (hab : a < b) : MapsTo (toUnitInterval a b) (Icc a b) (Icc (-1) 1) := by
  intro x hx
  obtain ⟨hl,hr⟩ := toUnit_endpoints hab
  exact ⟨hl ▸ (toUnit_strictMono hab).monotone hx.1, hr ▸ (toUnit_strictMono hab).monotone hx.2⟩

theorem fromUnit_mapsTo (hab : a < b) : MapsTo (fromUnitInterval a b) (Icc (-1) 1) (Icc a b) := by
  intro y hy
  obtain ⟨hl,hr⟩ := fromUnit_endpoints hab
  have h₁ := (fromUnit_strictMono hab).monotone hy.1
  have h₂ := (fromUnit_strictMono hab).monotone hy.2
  rw [hl] at h₁
  rw [hr] at h₂
  exact ⟨h₁,h₂⟩

noncomputable def unitIntervalEquiv (hab : a < b) : Icc a b ≃ Icc (-1 : ℝ) 1 where
  toFun x := ⟨toUnitInterval a b x, toUnit_mapsTo hab x.property⟩
  invFun y := ⟨fromUnitInterval a b y, fromUnit_mapsTo hab y.property⟩
  left_inv x := Subtype.ext (fromUnit_toUnit hab x)
  right_inv y := Subtype.ext (toUnit_fromUnit hab y)

theorem unit_side_transport (hab : a < b) (x0 : ℝ → ℝ) (p : ℝ × ℝ) :
    let q := (toUnitInterval a b p.1,p.2)
    let y0 := toUnitInterval a b ∘ x0
    (q ∈ leftClosedOn (-1) y0 ↔ p ∈ leftClosedOn a x0) ∧
    (q ∈ rightClosedOn 1 y0 ↔ p ∈ rightClosedOn b x0) ∧
    (q ∈ leftOpenOn (-1) y0 ↔ p ∈ leftOpenOn a x0) ∧
    (q ∈ rightOpenOn 1 y0 ↔ p ∈ rightOpenOn b x0) ∧
    (q ∈ interfaceOn y0 ↔ p ∈ interfaceOn x0) := by
  obtain ⟨hl,hr⟩ := toUnit_endpoints hab
  have h := toUnit_strictMono hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (-1 ≤ toUnitInterval a b p.1 ∧ toUnitInterval a b p.1 ≤ toUnitInterval a b (x0 p.2)) ↔ _
    rw [← hl, h.le_iff_le, h.le_iff_le]
    rfl
  · change (toUnitInterval a b (x0 p.2) ≤ toUnitInterval a b p.1 ∧ toUnitInterval a b p.1 ≤ 1) ↔ _
    rw [← hr, h.le_iff_le, h.le_iff_le]
    rfl
  · change (-1 < toUnitInterval a b p.1 ∧ toUnitInterval a b p.1 < toUnitInterval a b (x0 p.2)) ↔ _
    rw [← hl, h.lt_iff_lt, h.lt_iff_lt]
    rfl
  · change (toUnitInterval a b (x0 p.2) < toUnitInterval a b p.1 ∧ toUnitInterval a b p.1 < 1) ↔ _
    rw [← hr, h.lt_iff_lt, h.lt_iff_lt]
    rfl
  · exact h.injective.eq_iff

theorem hasDerivAt_toUnitInterval (a b x : ℝ) :
    HasDerivAt (toUnitInterval a b) (unitScale a b) x := by
  change HasDerivAt (fun z => 2 * (z-a) / (b-a) - 1) (2/(b-a)) x
  convert ((((hasDerivAt_id x).sub_const a).const_mul 2).div_const (b - a)).sub_const 1 using 1
  · rfl
  · rw [mul_one]

theorem hasDerivAt_fromUnitInterval (a b y : ℝ) :
    HasDerivAt (fromUnitInterval a b) (unitScale a b)⁻¹ y := by
  change HasDerivAt (fun z => a + (b-a) * (z+1) / 2) (2/(b-a))⁻¹ y
  convert ((((hasDerivAt_id y).add_const 1).const_mul (b - a)).div_const 2).const_add a using 1
  · rfl
  · rw [mul_one, inv_div]

theorem unit_derivative_scaling {v : ℝ → ℝ → ℝ} {x t vy vyy vt : ℝ}
    (hy : ∀ᶠ z in 𝓝 (toUnitInterval a b x), DifferentiableAt ℝ (fun y => v y t) z)
    (h₁ : HasDerivAt (fun y => v y t) vy (toUnitInterval a b x))
    (h₂ : HasDerivAt (fun y => dx v y t) vyy (toUnitInterval a b x))
    (ht : HasDerivAt (v (toUnitInterval a b x)) vt t) :
    let u := fun x' t' => v (toUnitInterval a b x') t'
    dx u x t = unitScale a b * vy ∧ dxx u x t = unitScale a b ^ 2 * vyy ∧ dt u x t = vt := by
  dsimp only
  have hF := hasDerivAt_toUnitInterval a b x
  have hn : (fun z => dx (fun x' t' => v (toUnitInterval a b x') t') z t) =ᶠ[𝓝 x]
      fun z => unitScale a b * dx v (toUnitInterval a b z) t := by
    filter_upwards [hF.continuousAt.eventually hy] with z hz
    exact ((hz.hasDerivAt.comp z (hasDerivAt_toUnitInterval a b z)).deriv).trans (mul_comm ..)
  have hxx := ((h₂.comp x hF).const_mul (unitScale a b)).congr_of_eventuallyEq hn
  refine ⟨(h₁.comp x hF).deriv.trans (mul_comm ..), hxx.deriv.trans ?_, ht.deriv⟩
  ring

theorem unit_interface_velocity {x0 : ℝ → ℝ} {t s : ℝ} (hd : HasDerivAt x0 s t) :
    HasDerivAt (toUnitInterval a b ∘ x0) (unitScale a b * s) t :=
  (hasDerivAt_toUnitInterval a b (x0 t)).comp t hd

theorem unit_interval_identity :
    toUnitInterval (-1) 1 = id ∧ fromUnitInterval (-1) 1 = id ∧ unitScale (-1) 1 = 1 := by
  refine ⟨funext (fun x => ?_), funext (fun y => ?_), by norm_num [unitScale]⟩
  · change 2 * (x - (-1)) / (1 - (-1)) - 1 = x
    ring
  · change -1 + (1 - (-1)) * (y + 1) / 2 = y
    ring

end Affine

/-! ### Raw equation data, admissible geometry, and the regular outer slot -/

inductive Side
  | minus
  | plus

structure GeneralRDAProblem where
  (a b T : ℝ)
  (x0 ga gb : ℝ → ℝ)
  (lo hi : ℝ)
  (A f : Side → ℝ → ℝ → ℝ → ℝ → ℝ)
  (diffPow timePow advPow : ℕ)

structure GoodGeometry (P : GeneralRDAProblem) : Prop where
  hab : P.a < P.b
  hT : 0 < P.T
  cont : Continuous P.x0
  per : Function.Periodic P.x0 P.T
  inside : ∀ t, P.x0 t ∈ Ioo P.a P.b
  state_le : P.lo ≤ P.hi

def GoodGeometry.geom {P : GeneralRDAProblem} (g : GoodGeometry P) : GeneralIntervalGeom where
  a := P.a
  b := P.b
  T := P.T
  x0 := P.x0
  hab := g.hab
  hT := g.hT
  cont := g.cont
  per := g.per
  inside := g.inside

noncomputable def rdaResidual (P : GeneralRDAProblem) (side : Side) (e : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  e ^ P.diffPow * dxx u x t - e ^ P.timePow * dt u x t -
    e ^ P.advPow * P.A side (u x t) x t e * dx u x t - P.f side (u x t) x t e

/-- The positive-sign outer equation is used only for positive diffusion exponent. -/
noncomputable def reduceOuter (P : GeneralRDAProblem) (_hα : 0 < P.diffPow) (side : Side)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (if P.timePow = 0 then dt u x t else 0) +
  (if P.advPow = 0 then P.A side (u x t) x t 0 * dx u x t else 0) + P.f side (u x t) x t 0

theorem reduceOuter_eq_neg_regular_zero (P : GeneralRDAProblem) (hα : 0 < P.diffPow) (side : Side)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : reduceOuter P hα side u x t = -rdaResidual P side 0 u x t := by
  unfold reduceOuter rdaResidual
  by_cases hβ : P.timePow = 0 <;> by_cases hγ : P.advPow = 0 <;>
    simp [zero_pow hα.ne', hβ, hγ] <;> ring

theorem reduceOuter_spatial (P : GeneralRDAProblem) (hα : 0 < P.diffPow) (hβ : P.timePow = 1)
    (hγ : P.advPow = 0) (side : Side) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reduceOuter P hα side u x t = P.A side (u x t) x t 0 * dx u x t + P.f side (u x t) x t 0 := by
  simp [reduceOuter, hβ, hγ]

theorem reduceOuter_transport (P : GeneralRDAProblem) (hα : 0 < P.diffPow) (hβ : P.timePow = 0)
    (hγ : P.advPow = 0) (side : Side) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reduceOuter P hα side u x t = dt u x t + P.A side (u x t) x t 0 * dx u x t + P.f side (u x t) x t 0 := by
  simp [reduceOuter, hβ, hγ]

/-! ### Local stretched jets and exact residual -/

noncomputable def stretched (x0 : ℝ → ℝ) (h : ℝ) (W : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  W ((x - x0 t) / h, t)

/-- A physical representative of a side profile can be changed outside the open side. -/
theorem eventuallyEq_on_open_side {u v : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {x t : ℝ}
    (hS : IsOpen S) (hp : (x,t) ∈ S) (heq : EqOn (fun p => u p.1 p.2) (fun p => v p.1 p.2) S) :
    (fun p : ℝ × ℝ => u p.1 p.2) =ᶠ[𝓝 (x,t)] (fun p => v p.1 p.2) :=
  Filter.Eventually.mono (hS.mem_nhds hp) heq

theorem stretched_jet {x0 : ℝ → ℝ} {h x t s wx wxx wt : ℝ} {W : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {DW : (ℝ × ℝ) →L[ℝ] ℝ}
    (hjoint : ∀ᶠ p in 𝓝 ((x-x0 t)/h,t), DifferentiableAt ℝ W p)
    (hW : HasFDerivAt W DW ((x-x0 t)/h,t))
    (hDW : ∀ v : ℝ × ℝ, DW v = wx * v.1 + wt * v.2)
    (hWW : HasDerivAt (fun z => deriv (fun y => W (y,t)) z) wxx ((x-x0 t)/h))
    (hs : HasDerivAt x0 s t)
    (heq : (fun p : ℝ × ℝ => u p.1 p.2) =ᶠ[𝓝 (x,t)] (fun p => stretched x0 h W p.1 p.2)) :
    dx u x t = wx / h ∧ dxx u x t = wxx / h^2 ∧ dt u x t = wt - s * wx / h := by
  let F := fun z : ℝ => (z - x0 t) / h
  have hF (z : ℝ) : HasDerivAt F (1 / h) z := by
    simpa [F] using ((hasDerivAt_id z).sub_const (x0 t)).div_const h
  have hspace (z : ℝ) : HasDerivAt (fun y : ℝ => (y,t)) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
  have htime : HasDerivAt (fun r => ((x-x0 r)/h,r)) (-s/h,1) t :=
    ((hs.const_sub x).div_const h).prodMk (hasDerivAt_id t)
  have hlocalx : (fun z => u z t) =ᶠ[𝓝 x] fun z => stretched x0 h W z t :=
    heq.comp_tendsto (hspace x).continuousAt
  have hlocalt : (fun r => u x r) =ᶠ[𝓝 t] fun r => stretched x0 h W x r :=
    heq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hx := ((hW.comp_hasDerivAt (F x) (hspace (F x))).comp x (hF x)).congr_of_eventuallyEq hlocalx
  have hn : (fun z => dx u z t) =ᶠ[𝓝 x] fun z => (1 / h) * deriv (fun y => W (y,t)) (F z) := by
    have H := ((hspace (F x)).continuousAt.comp (hF x).continuousAt).eventually hjoint
    filter_upwards [hlocalx.deriv, H] with z hz hd
    have hd' : DifferentiableAt ℝ (fun y => W (y,t)) (F z) :=
      (hd.hasFDerivAt.comp_hasDerivAt (F z) (hspace (F z))).differentiableAt
    have hb := (hd'.hasDerivAt.comp z (hF z)).deriv
    exact hz.trans (hb.trans (mul_comm ..))
  have hxx := ((hWW.comp x (hF x)).const_mul (1/h)).congr_of_eventuallyEq hn
  have htd : HasDerivAt (fun r => stretched x0 h W x r) (DW (-s/h,1)) t :=
    hW.comp_hasDerivAt t (f := fun r => ((x-x0 r)/h,r)) htime
  have ht := htd.congr_of_eventuallyEq hlocalt
  refine ⟨hx.deriv.trans ?_, hxx.deriv.trans ?_, ht.deriv.trans ?_⟩
  · rw [hDW]
    ring
  · ring
  · rw [hDW]
    ring

theorem residual_stretch_exact (P : GeneralRDAProblem) (side : Side) {e x t s wx wxx wt : ℝ}
    (σ : ℕ) {W : ℝ × ℝ → ℝ} {u : ℝ → ℝ → ℝ} {DW : (ℝ × ℝ) →L[ℝ] ℝ}
    (he : 0 < e)
    (hjoint : ∀ᶠ p in 𝓝 ((x-P.x0 t)/e^σ,t), DifferentiableAt ℝ W p)
    (hW : HasFDerivAt W DW ((x-P.x0 t)/e^σ,t))
    (hDW : ∀ v : ℝ × ℝ, DW v = wx * v.1 + wt * v.2)
    (hWW : HasDerivAt (fun z => deriv (fun y => W (y,t)) z) wxx ((x-P.x0 t)/e^σ))
    (hs : HasDerivAt P.x0 s t)
    (heq : (fun p : ℝ × ℝ => u p.1 p.2) =ᶠ[𝓝 (x,t)]
      (fun p => stretched P.x0 (e^σ) W p.1 p.2)) :
    let h := e^σ
    let v := W ((x-P.x0 t)/h,t)
    h^2 * rdaResidual P side e u x t = e^P.diffPow * wxx -
      (e^P.advPow * P.A side v x t e - e^P.timePow * s) * h * wx -
      h^2 * (e^P.timePow * wt + P.f side v x t e) := by
  obtain ⟨hx,hxx,ht⟩ := stretched_jet hjoint hW hDW hWW hs heq
  have hv := heq.eq_of_nhds
  dsimp [stretched] at hv
  dsimp only
  rw [rdaResidual, hx, hxx, ht, hv]
  field_simp [ne_of_gt (pow_pos he σ)]
  ring

/-- The unit exponent identity for scaled and unscaled time, before freezing either coefficient. -/
theorem residual_stretch_unit {P : GeneralRDAProblem} {side : Side} {e x t s wx wxx wt v : ℝ}
    {u : ℝ → ℝ → ℝ} (he : 0 < e) (hα : P.diffPow = 1) (hγ : P.advPow = 0)
    (hexact : e^2 * rdaResidual P side e u x t = e^P.diffPow * wxx -
      (e^P.advPow * P.A side v x t e - e^P.timePow * s) * e * wx -
      e^2 * (e^P.timePow * wt + P.f side v x t e)) :
    e * rdaResidual P side e u x t = wxx - (P.A side v x t e - e^P.timePow * s) * wx -
      e * (e^P.timePow * wt + P.f side v x t e) := by
  apply mul_left_cancel₀ (ne_of_gt he)
  rw [← mul_assoc, ← pow_two, hexact, hα, hγ]
  ring

theorem residual_stretch_scaled_time {P : GeneralRDAProblem} {side : Side} {e x t s wx wxx wt v : ℝ}
    {u : ℝ → ℝ → ℝ} (he : 0 < e) (hα : P.diffPow = 1) (hβ : P.timePow = 1) (hγ : P.advPow = 0)
    (hexact : e^2 * rdaResidual P side e u x t = e^P.diffPow * wxx -
      (e^P.advPow * P.A side v x t e - e^P.timePow * s) * e * wx -
      e^2 * (e^P.timePow * wt + P.f side v x t e)) :
    e * rdaResidual P side e u x t = wxx - P.A side v x t e * wx +
      e * (s * wx - e * wt - P.f side v x t e) := by
  rw [residual_stretch_unit he hα hγ hexact, hβ]
  ring

theorem residual_stretch_unscaled_time {P : GeneralRDAProblem} {side : Side} {e x t s wx wxx wt v : ℝ}
    {u : ℝ → ℝ → ℝ} (he : 0 < e) (hα : P.diffPow = 1) (hβ : P.timePow = 0) (hγ : P.advPow = 0)
    (hexact : e^2 * rdaResidual P side e u x t = e^P.diffPow * wxx -
      (e^P.advPow * P.A side v x t e - e^P.timePow * s) * e * wx -
      e^2 * (e^P.timePow * wt + P.f side v x t e)) :
    e * rdaResidual P side e u x t = wxx - (P.A side v x t e - s) * wx -
      e * (wt + P.f side v x t e) := by
  rw [residual_stretch_unit he hα hγ hexact, hβ]
  ring

/-- At fixed layer coordinates the *sampled* coefficients tend to their frozen values.
The positive-parameter identity is the input, never a substitution into the layer at zero. -/
theorem leading_limit {P : GeneralRDAProblem} {side : Side} {ξ t s wx wxx wt v : ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} (hβ : P.timePow = 0 ∨ P.timePow = 1)
    (hA : Tendsto (fun e => P.A side v (P.x0 t + e*ξ) t e) (𝓝[>] (0:ℝ))
      (𝓝 (P.A side v (P.x0 t) t 0)))
    (hf : Tendsto (fun e => P.f side v (P.x0 t + e*ξ) t e) (𝓝[>] (0:ℝ))
      (𝓝 (P.f side v (P.x0 t) t 0)))
    (hexact : ∀ᶠ e in 𝓝[>] (0:ℝ), e * rdaResidual P side e (u e) (P.x0 t + e*ξ) t =
      wxx - (P.A side v (P.x0 t + e*ξ) t e - e^P.timePow * s) * wx -
      e * (e^P.timePow * wt + P.f side v (P.x0 t + e*ξ) t e)) :
    Tendsto (fun e => e * rdaResidual P side e (u e) (P.x0 t + e*ξ) t) (𝓝[>] (0:ℝ))
      (𝓝 (wxx - (P.A side v (P.x0 t) t 0 - (if P.timePow = 0 then s else 0)) * wx)) := by
  have hE : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun e : ℝ => e ^ P.timePow) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ)^P.timePow)) :=
    hE.pow P.timePow
  have hw : Tendsto (fun _ : ℝ => wxx) (𝓝[>] (0:ℝ)) (𝓝 wxx) := tendsto_const_nhds
  have H := (hw.sub ((hA.sub (hp.mul_const s)).mul_const wx)).sub
    (hE.mul ((hp.mul_const wt).add hf))
  have H' := H.congr' (Eventually.mono hexact (fun _ h => h.symm))
  rcases hβ with h | h <;> simpa [h] using H'

/-! ### State buffers on the sampled set -/

def BufferedStateRangeOn (S : Set (ℝ × ℝ)) (lo hi δ : ℝ) (U : ℝ × ℝ → ℝ) : Prop :=
  0 < δ ∧ ∀ p ∈ S, lo + δ ≤ U p ∧ U p ≤ hi - δ

theorem add_mem_of_buffer {S : Set (ℝ × ℝ)} {lo hi δ : ℝ} {U v : ℝ × ℝ → ℝ}
    (hU : BufferedStateRangeOn S lo hi δ U) (hv : ∀ p ∈ S, |v p| ≤ δ) :
    ∀ p ∈ S, U p + v p ∈ Icc lo hi ∧ ∀ θ ∈ Icc (0:ℝ) 1, U p + θ * v p ∈ Icc lo hi := by
  intro p hp
  obtain ⟨hl,hr⟩ := hU.2 p hp
  have hθ (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : U p + θ * v p ∈ Icc lo hi := by
    have hb : |θ * v p| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hv p hp)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact ⟨by linarith, by linarith⟩
  exact ⟨by simpa using hθ 1 ⟨zero_le_one, le_rfl⟩, hθ⟩

theorem small_pow_preserves {S : Set (ℝ × ℝ)} {lo hi δ C e : ℝ} {m : ℕ}
    {U v : ℝ × ℝ → ℝ} (hU : BufferedStateRangeOn S lo hi δ U) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (he : 0 < e) (hsmall : e < min 1 (δ / (C+1))) (hv : ∀ p ∈ S, |v p| ≤ C * e^m) :
    ∀ p ∈ S, U p + v p ∈ Icc lo hi ∧ ∀ θ ∈ Icc (0:ℝ) 1, U p + θ * v p ∈ Icc lo hi := by
  apply add_mem_of_buffer hU
  intro p hp
  have hpow : e^m ≤ e := by
    simpa using pow_le_pow_of_le_one he.le (hsmall.trans_le (min_le_left ..)).le hm
  have hwin := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (hsmall.trans_le (min_le_right ..))
  calc
    |v p| ≤ C * e^m := hv p hp
    _ ≤ C * e := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ δ := by nlinarith only [hwin, he]

/-! ### Local correction of the physical slope jump -/

noncomputable def slopeCorrectionProfile (γ z : ℝ) : ℝ := z * Real.exp (-γ*z)

theorem slopeCorrectionProfile_zero (γ : ℝ) : slopeCorrectionProfile γ 0 = 0 := by simp [slopeCorrectionProfile]

theorem slopeCorrectionProfile_hasDerivAt (γ z : ℝ) :
    HasDerivAt (slopeCorrectionProfile γ) ((1-γ*z)*Real.exp (-γ*z)) z := by
  have he := ((hasDerivAt_id z).const_mul (-γ)).exp
  convert (hasDerivAt_id z).mul he using 1
  · rfl
  · simp only [id_eq, mul_one, one_mul]
    ring

theorem slopeCorrectionProfile_hasDerivAt_zero (γ : ℝ) : HasDerivAt (slopeCorrectionProfile γ) 1 0 := by
  simpa using slopeCorrectionProfile_hasDerivAt γ 0

theorem slopeCorrectionProfile_hasDerivAt_second (γ z : ℝ) :
    HasDerivAt (deriv (slopeCorrectionProfile γ)) ((γ^2*z-2*γ)*Real.exp (-γ*z)) z := by
  have hf : deriv (slopeCorrectionProfile γ) = fun y => (1-γ*y)*Real.exp (-γ*y) :=
    funext fun y => (slopeCorrectionProfile_hasDerivAt γ y).deriv
  rw [hf]
  have he := ((hasDerivAt_id z).const_mul (-γ)).exp
  have hl := (((hasDerivAt_id z).const_mul γ).const_sub 1)
  convert hl.mul he using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

noncomputable def jumpCorrection (γ e J : ℝ) (χ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -e * J * χ y * slopeCorrectionProfile γ (y/e)

noncomputable def repairedRight (c γ e J : ℝ) (χ uR : ℝ → ℝ) (x : ℝ) : ℝ :=
  uR x + jumpCorrection γ e J χ (x-c)

noncomputable def repairedJoin (c γ e J : ℝ) (χ uL uR : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then uL x else repairedRight c γ e J χ uR x

theorem jumpCorrection_of_power {γ e J j y : ℝ} {M : ℕ} {χ : ℝ → ℝ} (hJ : J = e^M*j) :
    jumpCorrection γ e J χ y = -e^(M+1)*j*χ y*slopeCorrectionProfile γ (y/e) := by
  rw [jumpCorrection, hJ, pow_succ]
  ring

/-- The spatial domain is the two half-lines near `c`; only local one-sided data matter.
`B` is any right-end collar, and may be chosen as a neighborhood of the physical endpoint. -/
theorem repair_jump {c γ e l r : ℝ} {χ uL uR : ℝ → ℝ} {B : Set ℝ}
    (he : 0 < e) (hχ : χ =ᶠ[𝓝 0] fun _ => 1)
    (hB : ∀ x ∈ B, χ (x-c) = 0) (hval : uL c = uR c)
    (hL : HasDerivWithinAt uL l (Iic c) c) (hR : HasDerivWithinAt uR r (Ici c) c) :
    let J := r-l
    repairedRight c γ e J χ uR c = uL c ∧
    EqOn (repairedRight c γ e J χ uR) uR B ∧
    EqOn (repairedJoin c γ e J χ uL uR) uL (Iic c) ∧
    EqOn (repairedJoin c γ e J χ uL uR) (repairedRight c γ e J χ uR) (Ici c) ∧
    HasDerivWithinAt (repairedRight c γ e J χ uR) l (Ici c) c ∧
    HasDerivAt (repairedJoin c γ e J χ uL uR) l c := by
  dsimp only
  have hbase := ((hasDerivAt_id c).sub_const c).div_const e
  have hd : HasDerivAt (fun x => slopeCorrectionProfile γ ((x-c)/e)) (1/e) c := by
    have hj : HasDerivAt (slopeCorrectionProfile γ) 1 ((c-c)/e) := by
      simpa using slopeCorrectionProfile_hasDerivAt_zero γ
    have H : HasDerivAt (fun x => slopeCorrectionProfile γ ((x-c)/e)) (1*(1/e)) c := by
      exact hj.comp c (h := fun x => (x-c)/e) hbase
    rwa [one_mul] at H
  have hlocal : (fun x => jumpCorrection γ e (r-l) χ (x-c)) =ᶠ[𝓝 c]
      fun x => (-e*(r-l))*slopeCorrectionProfile γ ((x-c)/e) := by
    have hh : Tendsto (fun x : ℝ => x-c) (𝓝 c) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => x-c) c := (continuous_id.sub continuous_const).continuousAt
      simpa only [ContinuousAt, sub_self] using hc
    filter_upwards [hχ.comp_tendsto hh] with x hx
    change χ (x-c) = 1 at hx
    simp [jumpCorrection, hx]
  have hd' := (hd.const_mul (-e*(r-l))).congr_of_eventuallyEq hlocal
  have hcoeff : -e*(r-l)*(1/e) + r = l := by field_simp [he.ne']; ring
  have hright : HasDerivWithinAt (repairedRight c γ e (r-l) χ uR) l (Ici c) c := by
    have H := hd'.hasDerivWithinAt.add hR
    rw [hcoeff] at H
    exact H.congr (fun _ _ => add_comm ..) (add_comm ..)
  have hv : repairedRight c γ e (r-l) χ uR c = uL c := by
    simp [repairedRight, jumpCorrection, slopeCorrectionProfile_zero, hval]
  have el : EqOn (repairedJoin c γ e (r-l) χ uL uR) uL (Iic c) :=
    fun _ hx => ite_eq_left hx
  have er : EqOn (repairedJoin c γ e (r-l) χ uL uR) (repairedRight c γ e (r-l) χ uR) (Ici c) := by
    intro x hx
    rcases eq_or_lt_of_le (show c ≤ x from hx) with h | h
    · subst x
      exact (el (mem_Iic.mpr (le_refl c))).trans hv.symm
    · exact ite_eq_right h.not_ge
  have hfull := (hL.congr el (el (mem_Iic.mpr (le_refl c)))).union
    (hright.congr er (er (mem_Ici.mpr (le_refl c))))
  rw [Iic_union_Ici] at hfull
  exact ⟨hv, fun x hx => by simp [repairedRight, jumpCorrection, hB x hx], el, er, hright,
    hasDerivWithinAt_univ.mp hfull⟩

/-- The finite-interval variant uses only true derivatives on the physical closed sides. -/
theorem repair_jump_on_interval {a b c γ e l r : ℝ} {χ uL uR : ℝ → ℝ} {B : Set ℝ}
    (ha : a < c) (hb : c < b) (he : 0 < e) (hχ : χ =ᶠ[𝓝 0] fun _ => 1)
    (hB : ∀ x ∈ B, χ (x-c) = 0) (hval : uL c = uR c)
    (hL : HasDerivWithinAt uL l (Icc a c) c) (hR : HasDerivWithinAt uR r (Icc c b) c) :
    let J := r-l
    repairedRight c γ e J χ uR c = uL c ∧
    EqOn (repairedRight c γ e J χ uR) uR B ∧
    EqOn (repairedJoin c γ e J χ uL uR) uL (Icc a c) ∧
    EqOn (repairedJoin c γ e J χ uL uR) (repairedRight c γ e J χ uR) (Icc c b) ∧
    HasDerivWithinAt (repairedRight c γ e J χ uR) l (Icc c b) c ∧
    HasDerivAt (repairedJoin c γ e J χ uL uR) l c := by
  have hl : Icc a c ∈ 𝓝[Iic c] c := by
    have H : Ioi a ∈ 𝓝[Iic c] c := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha)
    exact Filter.Eventually.mono (Filter.Eventually.and H self_mem_nhdsWithin)
      (fun x hx => ⟨(mem_Ioi.mp hx.1).le,hx.2⟩)
  have hr : Icc c b ∈ 𝓝[Ici c] c := by
    have H : Iio b ∈ 𝓝[Ici c] c := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hb)
    exact Filter.Eventually.mono (Filter.Eventually.and self_mem_nhdsWithin H)
      (fun x hx => ⟨hx.1,(mem_Iio.mp hx.2).le⟩)
  obtain ⟨hv,hb',el,er,hd,h⟩ := repair_jump he hχ hB hval
    (hL.mono_of_mem_nhdsWithin hl) (hR.mono_of_mem_nhdsWithin hr)
  exact ⟨hv,hb',fun _ hp => el hp.2,fun _ hp => er hp.1,hd.mono (fun _ hp => hp.1),h⟩

/-! ### Quasilinear cross term and strict residual signs -/

/-- The exponent is written without hidden natural-number subtraction. -/
theorem cross_exponent {M σ : ℕ} (h : σ ≤ M) : 2*M-σ = M+(M-σ) := by omega

theorem quasilinear_cross_budget {A Au : ℝ → ℝ} {V z zx e L K K' : ℝ} {M σ : ℕ}
    (hM : σ < M) (he : 0 < e) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hA : ∀ w ∈ uIcc V (V+z), HasDerivWithinAt A (Au w) (uIcc V (V+z)) w)
    (hAu : ∀ w ∈ uIcc V (V+z), |Au w| ≤ L) (hz : |z| ≤ K*e^M) (hzx : |zx| ≤ K'*e^(M-σ)) :
    |(A (V+z)-A V)*zx| ≤ L*K*K'*e^(2*M-σ) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hA
    (fun w hw => by simpa only [Real.norm_eq_abs] using hAu w hw)
    (convex_uIcc V (V+z)) left_mem_uIcc right_mem_uIcc
  have hA' : |A (V+z)-A V| ≤ L*|z| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have h1 := mul_nonneg hL (mul_nonneg hK (pow_pos he M).le)
  rw [abs_mul, cross_exponent hM.le, pow_add]
  calc
    _ ≤ (L*|z|)*|zx| := mul_le_mul_of_nonneg_right hA' (abs_nonneg _)
    _ ≤ (L*(K*e^M))*(K'*e^(M-σ)) := mul_le_mul
      (mul_le_mul_of_nonneg_left hz hL) hzx (abs_nonneg _) h1
    _ = _ := by ring

/-- A quadratic Taylor bound on the same legal segment, requiring no extension outside it. -/
theorem state_taylor_bound {A Au Auu : ℝ → ℝ} {V z L : ℝ}
    (hA : ∀ w ∈ uIcc V (V+z), HasDerivWithinAt A (Au w) (uIcc V (V+z)) w)
    (hAu : ∀ w ∈ uIcc V (V+z), HasDerivWithinAt Au (Auu w) (uIcc V (V+z)) w)
    (hAuu : ∀ w ∈ uIcc V (V+z), |Auu w| ≤ L) :
    |A (V+z)-A V-Au V*z| ≤ L*|z|^2 := by
  let S := uIcc V (V+z)
  have hS : Convex ℝ S := convex_uIcc ..
  have hV : V ∈ S := left_mem_uIcc
  have hVz : V+z ∈ S := right_mem_uIcc
  have hL : 0 ≤ L := (abs_nonneg _).trans (hAuu V hV)
  have hderiv (w : ℝ) (hw : w ∈ S) : |Au w-Au V| ≤ L*|z| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hAu
      (fun x hx => by simpa only [Real.norm_eq_abs] using hAuu x hx) hS hV hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hL
    change w ∈ uIcc V (V+z) at hw
    rcases le_total V (V+z) with hp | hn
    · rw [uIcc_of_le hp] at hw
      have hw₁ : 0 ≤ w-V := sub_nonneg.mpr hw.1
      have hz : 0 ≤ z := by linarith
      rw [abs_of_nonneg hw₁, abs_of_nonneg hz]
      linarith [hw.2]
    · rw [uIcc_of_ge hn] at hw
      have hw₂ : w-V ≤ 0 := sub_nonpos.mpr hw.2
      have hz : z ≤ 0 := by linarith
      rw [abs_of_nonpos hw₂, abs_of_nonpos hz]
      linarith [hw.1]
  have hf (w : ℝ) (hw : w ∈ S) :
      HasDerivWithinAt (fun x => A x-Au V*(x-V)) (Au w-Au V) S w := by
    have H := (hA w hw).sub ((((hasDerivAt_id w).sub_const V).const_mul (Au V)).hasDerivWithinAt)
    rwa [mul_one] at H
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun w hw => by simpa only [Real.norm_eq_abs] using hderiv w hw) hS hV hVz
  rw [show A (V+z) - A V - Au V*z = A (V+z) - Au V*z - A V by ring]
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, sub_self, mul_zero, sub_zero, pow_two, mul_assoc] using H

theorem taylor_gradient_budget {A Au Auu : ℝ → ℝ} {V z Vx e L K D : ℝ} {M σ : ℕ}
    (hM : σ ≤ M) (he : 0 < e)
    (hA : ∀ w ∈ uIcc V (V+z), HasDerivWithinAt A (Au w) (uIcc V (V+z)) w)
    (hAu : ∀ w ∈ uIcc V (V+z), HasDerivWithinAt Au (Auu w) (uIcc V (V+z)) w)
    (hAuu : ∀ w ∈ uIcc V (V+z), |Auu w| ≤ L)
    (hz : |z| ≤ K*e^M) (hx : |Vx| ≤ D/e^σ) :
    |(A (V+z)-A V-Au V*z)*Vx| ≤ L*K^2*D*e^(2*M-σ) := by
  have hL := (abs_nonneg (Auu V)).trans (hAuu V left_mem_uIcc)
  have hpow : 0 < e^σ := pow_pos he σ
  have hc : e^M = e^(M-σ)*e^σ := by rw [← pow_add, Nat.sub_add_cancel hM]
  rw [abs_mul, cross_exponent hM, pow_add]
  calc
    _ ≤ (L*|z|^2)*|Vx| := mul_le_mul_of_nonneg_right (state_taylor_bound hA hAu hAuu) (abs_nonneg _)
    _ ≤ (L*(K*e^M)^2)*(D/e^σ) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz 2) hL)
      hx (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [hc]
      field_simp [hpow.ne']

theorem cross_budget_raise {e C : ℝ} {M σ : ℕ} (hM : σ < M)
    (he : 0 < e) (he1 : e ≤ 1) (hC : 0 ≤ C) :
    C*e^(2*M-σ) ≤ C*e^(M+1) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he1 (by omega)) hC

private theorem small_budget_coeff {e C m₀ : ℝ} (hC : 0 ≤ C)
    (he : 0 < e) (hsmall : e < min 1 (m₀/(2*(C+1)))) : C*e ≤ m₀/2 := by
  have hwin := (lt_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (hsmall.trans_le (min_le_right ..))
  nlinarith only [hwin, he]

theorem cross_budget_absorb {e C m₀ : ℝ} {M σ : ℕ} (hM : σ < M)
    (hC : 0 ≤ C) (he : 0 < e) (hsmall : e < min 1 (m₀/(2*(C+1)))) :
    C*e^(2*M-σ) ≤ m₀*e^M/2 := by
  calc
    _ ≤ C*e^(M+1) := cross_budget_raise hM he (hsmall.trans_le (min_le_left ..)).le hC
    _ = (C*e)*e^M := by rw [pow_succ]; ring
    _ ≤ (m₀/2)*e^M := mul_le_mul_of_nonneg_right (small_budget_coeff hC he hsmall) (pow_pos he M).le
    _ = _ := by ring

/-- The leading coefficients already account for any same-order center residual. -/
theorem strict_operator_signs_of_cross_budget {X : Type*} {D : Set X}
    {Rm Rp rm rp : X → ℝ} {e C m₀ : ℝ} {M σ : ℕ} (hM : σ < M) (hC : 0 ≤ C)
    (hm₀ : 0 < m₀) (he : 0 < e) (hsmall : e < min 1 (m₀/(2*(C+1))))
    (h : ∀ x ∈ D, m₀ ≤ rm x ∧ m₀ ≤ rp x ∧
      |Rm x - rm x * e^M| ≤ C*e^(2*M-σ) ∧ |Rp x + rp x * e^M| ≤ C*e^(2*M-σ)) :
    ∀ x ∈ D, 0 < Rm x ∧ Rp x < 0 := by
  intro x hx
  obtain ⟨hl, hr, hleft, hright⟩ := h x hx
  have hp := pow_pos he M
  have hmargin := mul_pos hm₀ hp
  have hleft := abs_le.mp (hleft.trans (cross_budget_absorb hM hC he hsmall))
  have hright := abs_le.mp (hright.trans (cross_budget_absorb hM hC he hsmall))
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  have hr' := mul_le_mul_of_nonneg_right hr hp.le
  constructor <;> linarith

end SingularPerturbation.ReactionDiffusion
