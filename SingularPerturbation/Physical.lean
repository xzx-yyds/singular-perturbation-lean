import SingularPerturbation.MathlibBridge
open Set Classical MeasureTheory Filter Topology
open scoped Topology intervalIntegral NNReal ContDiff
namespace Diplom
def SmoothData (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (k : ℕ) : Prop :=
  ContDiff ℝ k x0 ∧
  ContDiff ℝ k uMinus ∧
  ContDiff ℝ k uPlus ∧
  (∀ t, x0 (t + T) = x0 t) ∧
  (∀ t, uMinus (t + T) = uMinus t) ∧
  (∀ t, uPlus (t + T) = uPlus t) ∧
  (∀ u x t ε, Aminus u x (t + T) ε = Aminus u x t ε) ∧
  (∀ u x t ε, Aplus u x (t + T) ε = Aplus u x t ε) ∧
  (∀ u x t ε, fminus u x (t + T) ε = fminus u x t ε) ∧
  (∀ u x t ε, fplus u x (t + T) ε = fplus u x t ε) ∧
  ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => Aminus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
  ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => Aplus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
  ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => fminus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
  ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => fplus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
  (∀ t, x0 t ∈ Ioo (-1 : ℝ) 1)

def Condition1Jump (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) : Prop :=
  ∀ t,
    Aminus 0 (x0 t) t 0 ≠ Aplus 0 (x0 t) t 0 ∧
    fminus 0 (x0 t) t 0 ≠ fplus 0 (x0 t) t 0

structure ReducedSolutions (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (φm φp : ℝ → ℝ → ℝ) : Prop where
  periodic_m : ∀ x t, φm x (t + T) = φm x t
  periodic_p : ∀ x t, φp x (t + T) = φp x t
  eq_m : ∀ x t,
    Aminus (φm x t) x t 0 * deriv (fun y => φm y t) x
      + fminus (φm x t) x t 0 = 0
  eq_p : ∀ x t,
    Aplus (φp x t) x t 0 * deriv (fun y => φp y t) x
      + fplus (φp x t) x t 0 = 0
  bc_m : ∀ t, φm (-1) t = uMinus t
  bc_p : ∀ t, φp 1 t = uPlus t
  order : ∀ t, φm (x0 t) t < φp (x0 t) t
  sign_m : ∀ x t, 0 < Aminus (φm x t) x t 0
  sign_p : ∀ x t, Aplus (φp x t) x t 0 < 0

def PhaseCondition (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ u ∈ Ioc (φm (x0 t) t) (φp (x0 t) t),
      0 < ∫ s in (φm (x0 t) t)..u, Aminus s (x0 t) t 0) ∧
  (∀ t, ∀ u ∈ Ico (φm (x0 t) t) (φp (x0 t) t),
      0 < ∫ s in (φp (x0 t) t)..u, Aplus s (x0 t) t 0)

noncomputable def H0 (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  (∫ s in (φp (x0 t) t)..p, Aplus s (x0 t) t 0)
    - (∫ s in (φm (x0 t) t)..p, Aminus s (x0 t) t 0)

structure Transversality (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ) (T : ℝ) (p0 : ℝ → ℝ) : Prop where
  periodic : ∀ t, p0 (t + T) = p0 t
  in_interval : ∀ t, p0 t ∈ Ioo (φm (x0 t) t) (φp (x0 t) t)
  root : ∀ t, H0 Aminus Aplus x0 φm φp t (p0 t) = 0
  deriv_neg : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t) < 0
  unique : ∀ q : ℝ → ℝ,
    (∀ t, q (t + T) = q t) →
    (∀ t, q t ∈ Ioo (φm (x0 t) t) (φp (x0 t) t)) →
    (∀ t, H0 Aminus Aplus x0 φm φp t (q t) = 0) →
    q = p0

structure Conditions (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop where
  hT : 0 < T
  smooth : SmoothData Aminus Aplus fminus fplus x0 uMinus uPlus T (n + 3)
  jump : Condition1Jump Aminus Aplus fminus fplus x0
  reduced : ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
    ReducedSolutions Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp ∧
    PhaseCondition Aminus Aplus x0 φm φp ∧
    Transversality Aminus Aplus x0 φm φp T p0
end Diplom
namespace DiplomEngine

noncomputable def heatKernel (t x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

theorem heatKernel_pos (t x : ℝ) (ht : 0 < t) : 0 < heatKernel t x := by
  unfold heatKernel
  have h1 : 0 < Real.exp (-(x ^ 2) / (4 * t)) := Real.exp_pos _
  have h2 : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos h1 h2

theorem heatKernel_nonneg (t x : ℝ) (ht : 0 < t) : 0 ≤ heatKernel t x :=
  (heatKernel_pos t x ht).le

theorem heatKernel_hasDerivAt_x (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (heatKernel t) (-(x / (2 * t)) * heatKernel t x) x := by
  have hden : Real.sqrt (4 * Real.pi * t) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu : HasDerivAt (fun x : ℝ => -(x ^ 2) / (4 * t)) (-(2 * x) / (4 * t)) x := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (h1.neg).div_const (4 * t)
  have hexp := hu.exp
  have hdiv := hexp.div_const (Real.sqrt (4 * Real.pi * t))
  have hfun : heatKernel t =
      fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) := rfl
  rw [hfun]
  convert hdiv using 1
  field_simp
  ring

theorem heatKernel_hasDerivAt_xx (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => -(x / (2 * t)) * heatKernel t x)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x / (2 * t))) (-(1 / (2 * t))) x := by
    have h : HasDerivAt (fun x : ℝ => x / (2 * t)) (1 / (2 * t)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * t)
    exact h.neg
  have h2 : HasDerivAt (heatKernel t) (-(x / (2 * t)) * heatKernel t x) x :=
    heatKernel_hasDerivAt_x t x ht
  have hmul := h1.mul h2
  have hfun : (fun x => -(x / (2 * t)) * heatKernel t x)
      = (fun x => -(x / (2 * t))) * heatKernel t := rfl
  rw [hfun]
  convert hmul using 1
  field_simp
  ring

theorem heatKernel_hasDerivAt_t (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => heatKernel t x)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) t := by
  have hs_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hden : Real.sqrt (4 * Real.pi * t) ≠ 0 := hs_pos.ne'
  have h4t : (4 : ℝ) * t ≠ 0 := by positivity
  have h4pit : (4 : ℝ) * Real.pi * t ≠ 0 := by positivity

  have hu : HasDerivAt (fun t : ℝ => -(x ^ 2) / (4 * t)) (x ^ 2 / (4 * t ^ 2)) t := by
    have hd4 : HasDerivAt (fun t : ℝ => (4 : ℝ) * t) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h := (hasDerivAt_const (x := t) (-(x ^ 2))).div hd4 h4t
    convert h using 1
    field_simp
    ring
  have hexp := hu.exp

  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (4 * Real.pi * t))
      (2 * Real.pi / Real.sqrt (4 * Real.pi * t)) t := by
    have hinner : HasDerivAt (fun t : ℝ => (4 : ℝ) * Real.pi * t) (4 * Real.pi) t := by
      have := (hasDerivAt_id t).const_mul (4 * Real.pi)
      simpa [mul_assoc] using this
    have h := (Real.hasDerivAt_sqrt h4pit).comp t hinner
    have h' : HasDerivAt (fun t : ℝ => Real.sqrt (4 * Real.pi * t))
        (1 / (2 * Real.sqrt (4 * Real.pi * t)) * (4 * Real.pi)) t := h
    convert h' using 1
    field_simp
    ring
  have hquot := hexp.div hsq hden
  have hfun : (fun t => heatKernel t x) =
      fun t => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) := rfl
  rw [hfun]
  convert hquot using 1
  unfold heatKernel
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * Real.pi * t)]
  field_simp
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * t * Real.pi)]
  ring

theorem heatKernel_le_inv_sqrt (t x : ℝ) (ht : 0 < t) :
    heatKernel t x ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
  unfold heatKernel
  have hexp : Real.exp (-(x ^ 2) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have ht4 : 0 < 4 * t := by positivity
    have h1 : 0 ≤ x ^ 2 / (4 * t) := div_nonneg hx ht4.le
    have h2 : -x ^ 2 / (4 * t) = -(x ^ 2 / (4 * t)) := by ring
    rw [h2]
    linarith
  gcongr

theorem heatKernel_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => heatKernel t x) := by
  have hv0 : (0 : ℝ) ≤ 2 * t := by positivity
  let v : ℝ≥0 := ⟨2 * t, hv0⟩
  have hvco : (v : ℝ) = 2 * t := rfl
  have hfun : (fun x => heatKernel t x) = fun x => ProbabilityTheory.gaussianPDFReal 0 v x := by
    funext x
    unfold heatKernel ProbabilityTheory.gaussianPDFReal
    simp only [sub_zero]
    rw [hvco]
    rw [show Real.sqrt (2 * Real.pi * (2 * t)) = Real.sqrt (4 * Real.pi * t) by
      rw [Real.sqrt_inj (by positivity) (by positivity)]
      ring]
    rw [show -(x ^ 2) / (2 * (2 * t)) = -(x ^ 2) / (4 * t) by ring]
    ring
  rw [hfun]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 v

theorem heatKernel_integral_eq_one (t : ℝ) (ht : 0 < t) :
    ∫ x, heatKernel t x = 1 := by
  have hv0 : (0 : ℝ) ≤ 2 * t := by positivity
  let v : ℝ≥0 := ⟨2 * t, hv0⟩
  have hvco : (v : ℝ) = 2 * t := rfl
  have hvne : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := by rw [h]; simp
    rw [hvco] at h0
    linarith
  have hfun : (fun x => heatKernel t x) = fun x => ProbabilityTheory.gaussianPDFReal 0 v x := by
    funext x
    unfold heatKernel ProbabilityTheory.gaussianPDFReal
    simp only [sub_zero]
    rw [hvco]
    rw [show Real.sqrt (2 * Real.pi * (2 * t)) = Real.sqrt (4 * Real.pi * t) by
      rw [Real.sqrt_inj (by positivity) (by positivity)]
      ring]
    rw [show -(x ^ 2) / (2 * (2 * t)) = -(x ^ 2) / (4 * t) by ring]
    ring
  rw [hfun]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvne

theorem heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel
  rw [show (-x) ^ 2 = x ^ 2 by ring]

theorem abs_heatKernel_integral_self (t : ℝ) (ht : 0 < t) :
    ∫ x, |heatKernel t x| = 1 := by
  rw [show (fun x => |heatKernel t x|) = fun x => heatKernel t x from
    funext (fun x => abs_of_nonneg (by unfold heatKernel; positivity))]
  exact heatKernel_integral_eq_one t ht

theorem heatKernel_continuous (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop
noncomputable def thetaKernel (L t x : ℝ) : ℝ := ∑' n : ℤ, heatKernel t (x + L*n)
theorem thetaKernel_periodic (L t : ℝ) : Function.Periodic (thetaKernel L t) L := by
  intro x
  unfold thetaKernel
  have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => heatKernel t (x + L*n))
  convert h using 1
  congr 1
  funext n
  congr 1
  change x + L + L * (n : ℝ) = x + L * ((n + 1 : ℤ) : ℝ)
  push_cast
  ring
end DiplomEngine
namespace DiplomPhysical
def openStrip : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
def closedStrip : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
def leftClosed (x0 : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | -1 ≤ p.1 ∧ p.1 ≤ x0 p.2}
def rightClosed (x0 : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | x0 p.2 ≤ p.1 ∧ p.1 ≤ 1}
def leftOpen (x0 : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | -1 < p.1 ∧ p.1 < x0 p.2}
def rightOpen (x0 : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | x0 p.2 < p.1 ∧ p.1 < 1}
def futureClosed (τ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ τ ≤ p.2}
def futureOpen (τ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ τ < p.2}
noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => u y t) x
noncomputable def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => dx u y t) x
noncomputable def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s => u x s) t

structure EquationData where
  Am : ℝ → ℝ → ℝ → ℝ → ℝ
  Ap : ℝ → ℝ → ℝ → ℝ → ℝ
  fm : ℝ → ℝ → ℝ → ℝ → ℝ
  fp : ℝ → ℝ → ℝ → ℝ → ℝ
  x0 : ℝ → ℝ
  um : ℝ → ℝ
  up : ℝ → ℝ
  T : ℝ
  stateLo : ℝ
  stateHi : ℝ
structure PhysicalGeometry (P : EquationData) : Prop where
  period_pos : 0 < P.T
  interface_continuous : Continuous P.x0
  interface_periodic : ∀ t, P.x0 (t + P.T) = P.x0 t
  interface_inside : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1
  state_order : P.stateLo ≤ P.stateHi
def StateRangeOn (P : EquationData) (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, u p.1 p.2 ∈ Icc P.stateLo P.stateHi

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

noncomputable def physicalResidual (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * (dxx u x t - dt u x t) - A (u x t) x t ε * dx u x t - f (u x t) x t ε
structure PeriodicSolution (P : EquationData) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  geometry : PhysicalGeometry P
  eps_pos : 0 < ε
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) closedStrip
  range : StateRangeOn P u closedStrip
  periodic : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t
  spatial : SpatialC1On u openStrip
  parabolic_m : ParabolicC21On u (leftOpen P.x0)
  parabolic_p : ParabolicC21On u (rightOpen P.x0)
  equation_m : ∀ p ∈ leftOpen P.x0, physicalResidual P.Am P.fm ε u p.1 p.2 = 0
  equation_p : ∀ p ∈ rightOpen P.x0, physicalResidual P.Ap P.fp ε u p.1 p.2 = 0
  boundary_m : ∀ t, u (-1) t = P.um t
  boundary_p : ∀ t, u 1 t = P.up t

structure ReducedOnSides (P : EquationData) (φm φp : ℝ → ℝ → ℝ) : Prop where
  geometry : PhysicalGeometry P
  continuous_m : ∀ t, ContinuousOn (fun x => φm x t) (Icc (-1) (P.x0 t))
  continuous_p : ∀ t, ContinuousOn (fun x => φp x t) (Icc (P.x0 t) 1)
  range_m : StateRangeOn P φm (leftClosed P.x0)
  range_p : StateRangeOn P φp (rightClosed P.x0)
  periodic_m : ∀ p ∈ leftClosed P.x0, φm p.1 (p.2 + P.T) = φm p.1 p.2
  periodic_p : ∀ p ∈ rightClosed P.x0, φp p.1 (p.2 + P.T) = φp p.1 p.2
  ode_m : ∀ p ∈ leftOpen P.x0,
    HasDerivAt (fun x => φm x p.2)
      (-P.fm (φm p.1 p.2) p.1 p.2 0 / P.Am (φm p.1 p.2) p.1 p.2 0) p.1
  ode_p : ∀ p ∈ rightOpen P.x0,
    HasDerivAt (fun x => φp x p.2)
      (-P.fp (φp p.1 p.2) p.1 p.2 0 / P.Ap (φp p.1 p.2) p.1 p.2 0) p.1
  sign_m : ∀ p ∈ leftClosed P.x0, 0 < P.Am (φm p.1 p.2) p.1 p.2 0
  sign_p : ∀ p ∈ rightClosed P.x0, P.Ap (φp p.1 p.2) p.1 p.2 0 < 0
  boundary_m : ∀ t, φm (-1) t = P.um t
  boundary_p : ∀ t, φp 1 t = P.up t
  interface_order : ∀ t, φm (P.x0 t) t < φp (P.x0 t) t

structure InterfaceTraces (u : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) : Prop where
  left : ∀ t, HasDerivWithinAt (fun x => u x t)
    (derivWithin (fun x => u x t) (Iio (x0 t)) (x0 t)) (Iio (x0 t)) (x0 t)
  right : ∀ t, HasDerivWithinAt (fun x => u x t)
    (derivWithin (fun x => u x t) (Ioi (x0 t)) (x0 t)) (Ioi (x0 t)) (x0 t)
structure OrderedBarrierPair (P : EquationData) (ε : ℝ) (α β : ℝ → ℝ → ℝ) : Prop where
  geometry : PhysicalGeometry P
  eps_pos : 0 < ε
  continuous_lower : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) closedStrip
  continuous_upper : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) closedStrip
  range_lower : StateRangeOn P α closedStrip
  range_upper : StateRangeOn P β closedStrip
  periodic_lower : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, α x (t + P.T) = α x t
  periodic_upper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, β x (t + P.T) = β x t
  parabolic_lower : ParabolicC21On α (leftOpen P.x0 ∪ rightOpen P.x0)
  parabolic_upper : ParabolicC21On β (leftOpen P.x0 ∪ rightOpen P.x0)
  traces_lower : InterfaceTraces α P.x0
  traces_upper : InterfaceTraces β P.x0
  ordered : ∀ p ∈ closedStrip, α p.1 p.2 ≤ β p.1 p.2
  operator_lower_m : ∀ p ∈ leftOpen P.x0, 0 ≤ physicalResidual P.Am P.fm ε α p.1 p.2
  operator_lower_p : ∀ p ∈ rightOpen P.x0, 0 ≤ physicalResidual P.Ap P.fp ε α p.1 p.2
  operator_upper_m : ∀ p ∈ leftOpen P.x0, physicalResidual P.Am P.fm ε β p.1 p.2 ≤ 0
  operator_upper_p : ∀ p ∈ rightOpen P.x0, physicalResidual P.Ap P.fp ε β p.1 p.2 ≤ 0
  boundary_m : ∀ t, α (-1) t ≤ P.um t ∧ P.um t ≤ β (-1) t
  boundary_p : ∀ t, α 1 t ≤ P.up t ∧ P.up t ≤ β 1 t
  jump_lower : ∀ t,
    0 ≤ derivWithin (fun x => α x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => α x t) (Iio (P.x0 t)) (P.x0 t)
  jump_upper : ∀ t,
    derivWithin (fun x => β x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => β x t) (Iio (P.x0 t)) (P.x0 t) ≤ 0
structure InitialAt (P : EquationData) (τ : ℝ) (u0 : ℝ → ℝ) : Prop where
  continuous : ContinuousOn u0 (Icc (-1 : ℝ) 1)
  range : ∀ x ∈ Icc (-1 : ℝ) 1, u0 x ∈ Icc P.stateLo P.stateHi
  left : u0 (-1) = P.um τ
  right : u0 1 = P.up τ
structure IBSolutionAt (P : EquationData) (ε τ : ℝ) (u0 : ℝ → ℝ)
    (v : ℝ → ℝ → ℝ) : Prop where
  geometry : PhysicalGeometry P
  eps_pos : 0 < ε
  initial : InitialAt P τ u0
  continuous : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (futureClosed τ)
  range : StateRangeOn P v (futureClosed τ)
  spatial : SpatialC1On v (futureOpen τ)
  parabolic_m : ParabolicC21On v (leftOpen P.x0 ∩ futureOpen τ)
  parabolic_p : ParabolicC21On v (rightOpen P.x0 ∩ futureOpen τ)
  equation_m : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
    physicalResidual P.Am P.fm ε v p.1 p.2 = 0
  equation_p : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
    physicalResidual P.Ap P.fp ε v p.1 p.2 = 0
  boundary_m : ∀ t, τ ≤ t → v (-1) t = P.um t
  boundary_p : ∀ t, τ ≤ t → v 1 t = P.up t
  initial_value : ∀ x ∈ Icc (-1 : ℝ) 1, v x τ = u0 x
end DiplomPhysical
namespace DiplomPhysical.Pullback

def coordinate (b : ℝ) (x0 : ℝ → ℝ) (s t : ℝ) : ℝ := b + s * (x0 t - b)
theorem coordinate_left_closed (x0 : ℝ → ℝ) (s t : ℝ)
    (hx : -1 < x0 t) (hs : s ∈ Icc (0 : ℝ) 1) :
    coordinate (-1) x0 s t ∈ Icc (-1) (x0 t) := by
  simpa only [coordinate, smul_eq_mul] using
    (convex_Icc (-1 : ℝ) (x0 t) : Convex ℝ (Icc (-1 : ℝ) (x0 t))).add_smul_sub_mem
      ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hs
theorem coordinate_right_closed (x0 : ℝ → ℝ) (s t : ℝ)
    (hx : x0 t < 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    coordinate 1 x0 s t ∈ Icc (x0 t) 1 := by
  simpa only [coordinate, smul_eq_mul] using
    (convex_Icc (x0 t) (1 : ℝ) : Convex ℝ (Icc (x0 t) (1 : ℝ))).add_smul_sub_mem
      ⟨hx.le, le_rfl⟩ ⟨le_rfl, hx.le⟩ hs
end DiplomPhysical.Pullback
namespace DiplomPhysical.Pullback.FirstJet
abbrev Point := ℝ × ℝ × ℝ
abbrev Coeff := ℝ → ℝ → ℝ → ℝ → ℝ
end DiplomPhysical.Pullback.FirstJet
namespace DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstJet
def SliceC3 (a : Coeff) (l r : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 3 (fun q : Point => a q.1 q.2.1 q.2.2 0) (Icc l r ×ˢ D)
end DiplomPhysical.Pullback.ThirdCoefficients
namespace DiplomPhysical.Pullback.SideJets
noncomputable def direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Set V) (f : V → ℝ) (v p : V) : ℝ := fderivWithin ℝ f D p v
theorem direction_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} {f : V → ℝ} {n : ℕ} (hu : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ (n+1) f D) (v : V) :
    ContDiffOn ℝ n (direction D f v) D := (hf.fderivWithin hu (by norm_cast)).clm_apply contDiffOn_const
end DiplomPhysical.Pullback.SideJets
namespace DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
abbrev BoxPoint := Point × ℝ
def box (l r E : ℝ) (D : Set (ℝ × ℝ)) := (Icc l r ×ˢ D) ×ˢ Icc 0 E
def full (A : Coeff) (z : BoxPoint) := A z.1.1 z.1.2.1 z.1.2.2 z.2
def PeriodicData (A : Coeff) (l r E T : ℝ) (D : Set (ℝ × ℝ)) := ∀ z ∈ box l r E D, A z.1.1 z.1.2.1 (z.1.2.2+T) z.2 = full A z
end DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.RegularData

structure Inputs (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) : Prop where
  h : ReducedOnSides P φm φp
  hE : 0 < E
  hx : ContDiff ℝ 3 P.x0
  hum : ContDiff ℝ 3 P.um
  hup : ContDiff ℝ 3 P.up
  hAm : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0))
  sAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0)
  pAm : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0)
  hfm : ContDiffOn ℝ 2 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0))
  sfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)
  pfm : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0)
  hAp : ContDiffOn ℝ 2 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0))
  sAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0)
  pAp : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0)
  hfp : ContDiffOn ℝ 2 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0))
  sfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)
  pfp : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0)
  tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀
  ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp
end DiplomPhysical.Pullback.FirstMatch
