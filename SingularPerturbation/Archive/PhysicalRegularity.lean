import SingularPerturbation.Archive.OuterExpansion
import SingularPerturbation.Core
import SingularPerturbation.HalfLine
import SingularPerturbation.Physical
import SingularPerturbation.Range

open Set Classical MeasureTheory
open scoped Topology intervalIntegral
open Diplom
set_option linter.unusedVariables false
open Set Classical MeasureTheory
open scoped Topology
open Set Classical MeasureTheory
open scoped Topology
open Filter MeasureTheory
open scoped Topology
open MeasureTheory Filter
open scoped Topology
namespace DiplomPhysical
open Set Filter
open scoped Topology
def SameOnFuture (τ : ℝ) (v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ futureClosed τ, v p.1 p.2 = w p.1 p.2
def WellPosedAt (P : EquationData) (ε τ : ℝ) (u0 : ℝ → ℝ) : Prop :=
  (∃ v, IBSolutionAt P ε τ u0 v) ∧
    ∀ v w, IBSolutionAt P ε τ u0 v → IBSolutionAt P ε τ u0 w → SameOnFuture τ v w
def CloseAt (v u : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1, |v x t - u x t| < r
def ConvergesAfter (τ : ℝ) (v u : ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ S ≥ τ, ∀ t ≥ S, CloseAt v u t η
def LocallyUniquePeriodic (P : EquationData) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ r > 0, ∀ v, PeriodicSolution P ε v →
    (∀ t, CloseAt v u t r) → ∀ p ∈ closedStrip, v p.1 p.2 = u p.1 p.2
def LyapunovStable (P : EquationData) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ, ∀ η > 0, ∃ δ > 0, ∀ u0, InitialAt P τ u0 →
    (∀ x ∈ Icc (-1 : ℝ) 1, |u0 x - u x τ| < δ) →
    WellPosedAt P ε τ u0 ∧
      ∀ v, IBSolutionAt P ε τ u0 v → ∀ t ≥ τ, CloseAt v u t η
def AttractsBetween (P : EquationData) (ε : ℝ) (u α β : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ u0, InitialAt P τ u0 →
    (∀ x ∈ Icc (-1 : ℝ) 1, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    WellPosedAt P ε τ u0 ∧
      ∀ v, IBSolutionAt P ε τ u0 v → ConvergesAfter τ v u
structure StabilityForSamePair (P : EquationData) (ε : ℝ)
    (u α β : ℝ → ℝ → ℝ) : Prop where
  periodic_solution : PeriodicSolution P ε u
  barriers : OrderedBarrierPair P ε α β
  trapped : ∀ p ∈ closedStrip, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2
  locally_unique : LocallyUniquePeriodic P ε u
  lyapunov : LyapunovStable P ε u
  attracts : AttractsBetween P ε u α β
structure HalfLayerPairAt (Am Ap : ℝ → ℝ) (φm φp p : ℝ)
    (Qm Qp : ℝ → ℝ) : Prop where
  continuous_m : ContinuousOn Qm (Iic 0)
  continuous_p : ContinuousOn Qp (Ici 0)
  has_dx_m : ∀ ξ < 0, HasDerivAt Qm (deriv Qm ξ) ξ
  has_dx_p : ∀ ξ > 0, HasDerivAt Qp (deriv Qp ξ) ξ
  ode_m : ∀ ξ < 0, HasDerivAt (deriv Qm) (Am (φm + Qm ξ) * deriv Qm ξ) ξ
  ode_p : ∀ ξ > 0, HasDerivAt (deriv Qp) (Ap (φp + Qp ξ) * deriv Qp ξ) ξ
  trace_m : HasDerivWithinAt Qm (derivWithin Qm (Iic 0) 0) (Iic 0) 0
  trace_p : HasDerivWithinAt Qp (derivWithin Qp (Ici 0) 0) (Ici 0) 0
  match_m : φm + Qm 0 = p
  match_p : φp + Qp 0 = p
  match_dx : derivWithin Qm (Iic 0) 0 = derivWithin Qp (Ici 0) 0
  decay_m : Tendsto Qm atBot (𝓝 0)
  decay_p : Tendsto Qp atTop (𝓝 0)
  exp_m : ∃ C > 0, ∃ κ > 0, ∀ ξ ≤ 0, |Qm ξ| ≤ C * Real.exp (κ * ξ)
  exp_p : ∃ C > 0, ∃ κ > 0, ∀ ξ ≥ 0, |Qp ξ| ≤ C * Real.exp (-κ * ξ)
end DiplomPhysical
namespace DiplomPhysical
theorem closedStrip_eq_OmegaBar : closedStrip = Diplom.OmegaBar := by
  rfl
theorem physicalResidual_eq_NOpB (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalResidual A f ε u x t = Diplom.NOpB A f ε u x t := by
  rfl
end DiplomPhysical
namespace DiplomPhysical.Pullback
open Set
def solution (b : ℝ) (x0 : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  φ (coordinate b x0 s t) t
noncomputable def field (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (b : ℝ) (x0 : ℝ → ℝ) (s y t : ℝ) : ℝ :=
  (-f y (coordinate b x0 s t) t 0 / A y (coordinate b x0 s t) t 0) * (x0 t - b)
theorem coordinate_zero (b : ℝ) (x0 : ℝ → ℝ) (t : ℝ) : coordinate b x0 0 t = b := by
  simp [coordinate]
theorem coordinate_one (b : ℝ) (x0 : ℝ → ℝ) (t : ℝ) : coordinate b x0 1 t = x0 t := by
  simp [coordinate]
theorem coordinate_hasDerivAt (b : ℝ) (x0 : ℝ → ℝ) (s t : ℝ) :
    HasDerivAt (fun q => coordinate b x0 q t) (x0 t - b) s := by
  convert! (AffineMap.hasDerivAt_lineMap (a := b) (b := x0 t) (x := s) :
    HasDerivAt (AffineMap.lineMap b (x0 t) : ℝ → ℝ) (x0 t - b) s) using 1
  exact (funext (fun q => (AffineMap.lineMap_apply_ring' b (x0 t) q).trans
    (add_comm _ _))).symm
theorem coordinate_continuous (b : ℝ) (x0 : ℝ → ℝ) (t : ℝ) :
    Continuous (fun s => coordinate b x0 s t) :=
  continuous_const.add (continuous_id.mul continuous_const)
theorem coordinate_left_open (x0 : ℝ → ℝ) (s t : ℝ)
    (hx : -1 < x0 t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    coordinate (-1) x0 s t ∈ Ioo (-1) (x0 t) := by
  exact ⟨lt_add_of_pos_right (-1) (mul_pos hs.1 (sub_pos.mpr hx)),
    (show -1 + s * (x0 t - (-1)) < x0 t from by
      nlinarith [mul_lt_mul_of_pos_right hs.2 (sub_pos.mpr hx)])⟩
theorem coordinate_right_open (x0 : ℝ → ℝ) (s t : ℝ)
    (hx : x0 t < 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    coordinate 1 x0 s t ∈ Ioo (x0 t) 1 := by
  exact ⟨(show x0 t < 1 + s * (x0 t - 1) from by
    nlinarith [mul_lt_mul_of_neg_right hs.2 (sub_neg.mpr hx)]),
    add_lt_of_neg_right 1 (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hx))⟩
theorem state_interval_nondegenerate {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) : P.stateLo < P.stateHi :=
  lt_of_le_of_lt
    (h.range_m (P.x0 0, 0) ⟨(h.geometry.interface_inside 0).1.le, le_rfl⟩).1
    (lt_of_lt_of_le (h.interface_order 0)
      (h.range_p (P.x0 0, 0) ⟨le_rfl, (h.geometry.interface_inside 0).2.le⟩).2)
theorem left_slice_continuous {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t : ℝ) :
    ContinuousOn (fun s => solution (-1) P.x0 φm s t) (Icc (0 : ℝ) 1) := by
  simpa only [solution, Function.comp_def] using
    (h.continuous_m t).comp (coordinate_continuous (-1) P.x0 t).continuousOn
      (fun s hs => coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs)
theorem right_slice_continuous {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t : ℝ) :
    ContinuousOn (fun s => solution 1 P.x0 φp s t) (Icc (0 : ℝ) 1) := by
  simpa only [solution, Function.comp_def] using
    (h.continuous_p t).comp (coordinate_continuous 1 P.x0 t).continuousOn
      (fun s hs => coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs)
theorem left_state_range {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    solution (-1) P.x0 φm s t ∈ Icc P.stateLo P.stateHi :=
  h.range_m (coordinate (-1) P.x0 s t, t)
    (coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs)
theorem right_state_range {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    solution 1 P.x0 φp s t ∈ Icc P.stateLo P.stateHi :=
  h.range_p (coordinate 1 P.x0 s t, t)
    (coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs)
theorem left_initial_value {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t : ℝ) : solution (-1) P.x0 φm 0 t = P.um t := by
  simpa only [solution, coordinate_zero] using h.boundary_m t
theorem right_initial_value {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t : ℝ) : solution 1 P.x0 φp 0 t = P.up t := by
  simpa only [solution, coordinate_zero] using h.boundary_p t
theorem left_spatial_ode {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (s t : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => solution (-1) P.x0 φm q t)
      (field P.Am P.fm (-1) P.x0 s (solution (-1) P.x0 φm s t) t) s := by
  simpa only [solution, field, Function.comp_def] using
    (h.ode_m (coordinate (-1) P.x0 s t, t)
      (coordinate_left_open P.x0 s t (h.geometry.interface_inside t).1 hs)).comp s
        (coordinate_hasDerivAt (-1) P.x0 s t)
theorem right_spatial_ode {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (s t : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => solution 1 P.x0 φp q t)
      (field P.Ap P.fp 1 P.x0 s (solution 1 P.x0 φp s t) t) s := by
  simpa only [solution, field, Function.comp_def] using
    (h.ode_p (coordinate 1 P.x0 s t, t)
      (coordinate_right_open P.x0 s t (h.geometry.interface_inside t).2 hs)).comp s
        (coordinate_hasDerivAt 1 P.x0 s t)
end DiplomPhysical.Pullback
namespace ParameterDerivativeContract
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
def spatialInterval : Set ℝ := Icc 0 1
def parameterInterval (t0 σ : ℝ) : Set ℝ := Ioo (t0 - σ) (t0 + σ)
def relativeTube (φ : ℝ → ℝ → ℝ) (t0 σ ρ l r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ spatialInterval ∧ q.2.1 ∈ Icc l r ∧
    |q.2.1 - φ q.1 t0| ≤ ρ ∧ |q.2.2 - t0| ≤ σ}
structure Hypotheses (F Fy Ft : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (b : ℝ → ℝ) (t0 σ ρ l r d : ℝ) : Prop where
  state_nondegenerate : l < r
  parameter_radius_pos : 0 < σ
  tube_radius_pos : 0 < ρ
  slices_continuous : ∀ t ∈ parameterInterval t0 σ,
    ContinuousOn (fun s => φ s t) spatialInterval
  slices_ode : ∀ t ∈ parameterInterval t0 σ, ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun q => φ q t) (F s (φ s t) t) s
  state_range : ∀ t ∈ parameterInterval t0 σ, ∀ s ∈ spatialInterval, φ s t ∈ Icc l r
  initial_value : ∀ t ∈ parameterInterval t0 σ, φ 0 t = b t
  initial_derivative : HasDerivAt b d t0
  field_continuous : ContinuousOn (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)
    (relativeTube φ t0 σ ρ l r)
  state_partial_continuous : ContinuousOn (fun q : ℝ × ℝ × ℝ => Fy q.1 q.2.1 q.2.2)
    (relativeTube φ t0 σ ρ l r)
  parameter_partial_continuous : ContinuousOn (fun q : ℝ × ℝ × ℝ => Ft q.1 q.2.1 q.2.2)
    (relativeTube φ t0 σ ρ l r)
  state_partial_actual : ∀ s ∈ spatialInterval, ∀ t ∈ parameterInterval t0 σ,
    ∀ y ∈ Icc l r, |y - φ s t0| < ρ →
      HasDerivWithinAt (fun y' => F s y' t) (Fy s y t) (Icc l r) y
  parameter_partial_actual : ∀ s ∈ spatialInterval, ∀ t ∈ parameterInterval t0 σ,
    ∀ y ∈ Icc l r, |y - φ s t0| < ρ →
      HasDerivAt (fun t' => F s y t') (Ft s y t) t
def alpha (Fy : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t0 s : ℝ) : ℝ :=
  Fy s (φ s t0) t0
def beta (Ft : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t0 s : ℝ) : ℝ :=
  Ft s (φ s t0) t0
noncomputable def integratingFactor (Fy : ℝ → ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (t0 s : ℝ) : ℝ :=
  Real.exp (∫ q in (0 : ℝ)..s, alpha Fy φ t0 q)
noncomputable def variationalSolution (Fy Ft : ℝ → ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (t0 d s : ℝ) : ℝ :=
  integratingFactor Fy φ t0 s *
    (d + ∫ q in (0 : ℝ)..s, beta Ft φ t0 q / integratingFactor Fy φ t0 q)
def C0UniformContinuity (φ : ℝ → ℝ → ℝ) (t0 σ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ t ∈ parameterInterval t0 σ,
    |t - t0| < δ → ∀ s ∈ spatialInterval, |φ s t - φ s t0| < η
def C1VariationalSolution (Fy Ft : ℝ → ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (t0 d : ℝ) : Prop :=
  (∀ s ∈ spatialInterval,
    IntervalIntegrable (alpha Fy φ t0) volume 0 s ∧
    IntervalIntegrable (fun q => beta Ft φ t0 q / integratingFactor Fy φ t0 q) volume 0 s) ∧
  (∀ s ∈ spatialInterval, 0 < integratingFactor Fy φ t0 s) ∧
  ContinuousOn (variationalSolution Fy Ft φ t0 d) spatialInterval ∧
  variationalSolution Fy Ft φ t0 d 0 = d ∧
  (∀ s ∈ spatialInterval,
    HasDerivWithinAt (variationalSolution Fy Ft φ t0 d)
      (alpha Fy φ t0 s * variationalSolution Fy Ft φ t0 d s + beta Ft φ t0 s)
      spatialInterval s) ∧
  (∀ v : ℝ → ℝ, ContinuousOn v spatialInterval → v 0 = d →
    (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt v (alpha Fy φ t0 s * v s + beta Ft φ t0 s) s) →
      EqOn v (variationalSolution Fy Ft φ t0 d) spatialInterval)
def C2UniformDifferenceQuotient (Fy Ft : ℝ → ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (t0 σ d : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, δ < σ ∧ ∀ h : ℝ, 0 < |h| → |h| < δ →
    ∀ s ∈ spatialInterval,
      |(φ s (t0 + h) - φ s t0) / h - variationalSolution Fy Ft φ t0 d s| < η
def C3ActualParameterDerivative (Fy Ft : ℝ → ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (t0 d : ℝ) : Prop :=
  ∀ s ∈ spatialInterval,
    HasDerivAt (fun t => φ s t) (variationalSolution Fy Ft φ t0 d s) t0
def Target (F Fy Ft : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (t0 σ ρ l r d : ℝ) : Prop :=
  Hypotheses F Fy Ft φ b t0 σ ρ l r d →
    C0UniformContinuity φ t0 σ ∧
    C1VariationalSolution Fy Ft φ t0 d ∧
    C2UniformDifferenceQuotient Fy Ft φ t0 σ d ∧
    C3ActualParameterDerivative Fy Ft φ t0 d
end ParameterDerivativeContract
namespace DiplomPhysical.FiniteInterval
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem primitive_continuous {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, g s) (Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using
    intervalIntegral.continuousOn_primitive_interval' (hg.intervalIntegrable_of_Icc zero_le_one)
      (show (0 : ℝ) ∈ uIcc (0 : ℝ) 1 from left_mem_uIcc)
theorem primitive_hasDerivWithinAt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g x) (Icc (0 : ℝ) 1) x := by
  let _ : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)
theorem recover_from_interior {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x = f 0 + ∫ s in (0 : ℝ)..x, g s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.mono (Icc_subset_Icc le_rfl hx.2))
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
    ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
  linarith
noncomputable def factor (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..x, α s)
noncomputable def variation (α β : ℝ → ℝ) (d x : ℝ) : ℝ :=
  factor α x * (d + ∫ s in (0 : ℝ)..x, β s / factor α s)
theorem factor_pos (α : ℝ → ℝ) (x : ℝ) : 0 < factor α x := Real.exp_pos _
theorem factor_initial (α : ℝ → ℝ) : factor α 0 = 1 := by
  simp [factor]
theorem factor_continuous {α : ℝ → ℝ} (hα : ContinuousOn α (Icc (0 : ℝ) 1)) :
    ContinuousOn (factor α) (Icc (0 : ℝ) 1) :=
  Real.continuous_exp.comp_continuousOn (primitive_continuous hα)
theorem factor_hasDerivWithinAt {α : ℝ → ℝ} (hα : ContinuousOn α (Icc (0 : ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (factor α) (α x * factor α x) (Icc (0 : ℝ) 1) x := by
  convert! (primitive_hasDerivWithinAt hα x hx).exp using 1
  exact mul_comm _ _
theorem quotient_continuous {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => β x / factor α x) (Icc (0 : ℝ) 1) :=
  hβ.div (factor_continuous hα) (fun x _ => (factor_pos α x).ne')
theorem variation_continuous {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (d : ℝ) : ContinuousOn (variation α β d) (Icc (0 : ℝ) 1) :=
  (factor_continuous hα).mul
    (continuousOn_const.add (primitive_continuous (quotient_continuous hα hβ)))
theorem variation_initial (α β : ℝ → ℝ) (d : ℝ) : variation α β d 0 = d := by
  simp [variation, factor_initial]
theorem variation_hasDerivWithinAt {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (d x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (variation α β d)
      (α x * variation α β d x + β x) (Icc (0 : ℝ) 1) x := by
  have hp := factor_hasDerivWithinAt hα x hx
  have hq := (primitive_hasDerivWithinAt (quotient_continuous hα hβ) x hx).const_add d
  convert! hp.mul hq using 1
  change α x * (factor α x * (d + ∫ s in (0 : ℝ)..x, β s / factor α s)) + β x = _
  field_simp [(factor_pos α x).ne']
theorem solution_quotient_hasDerivAt {α β v : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hv : HasDerivAt v (α x * v x + β x) x) :
    HasDerivAt (fun s => v s / factor α s) (β x / factor α x) x := by
  have hp := (factor_hasDerivWithinAt hα x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  convert! hv.div hp (factor_pos α x).ne' using 1
  field_simp [(factor_pos α x).ne']
  ring
theorem variation_unique {α β v : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hv : ContinuousOn v (Icc (0 : ℝ) 1)) (d : ℝ) (hv0 : v 0 = d)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (α x * v x + β x) x) :
    EqOn v (variation α β d) (Icc (0 : ℝ) 1) := by
  intro x hx
  have hq := hv.div (factor_continuous hα) (fun s _ => (factor_pos α s).ne')
  have heq := recover_from_interior hq (quotient_continuous hα hβ)
    (fun s hs => solution_quotient_hasDerivAt hα s hs (hode s hs)) x hx
  have hval : v x / factor α x = d + ∫ s in (0 : ℝ)..x, β s / factor α s := by
    simpa only [Pi.div_apply, factor_initial, div_one, hv0] using heq
  simpa only [variation, mul_comm] using (div_eq_iff (factor_pos α x).ne').mp hval
theorem variation_integrals {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable α volume 0 x ∧
      IntervalIntegrable (fun s => β s / factor α s) volume 0 x :=
  ⟨(hα.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1,
    ((quotient_continuous hα hβ).mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1⟩
end DiplomPhysical.FiniteInterval
namespace ParameterDerivativeContract
open Set
theorem reference_mem_tube {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (s : ℝ) (hs : s ∈ spatialInterval) : (s, φ s t0, t0) ∈ relativeTube φ t0 σ ρ l r := by
  have ht : t0 ∈ parameterInterval t0 σ := by
    constructor <;> linarith [h.parameter_radius_pos]
  exact ⟨hs, h.state_range t0 ht s hs, by simpa using h.tube_radius_pos.le,
    by simpa using h.parameter_radius_pos.le⟩
theorem variational_coefficients_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ}
    (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ContinuousOn (alpha Fy φ t0) spatialInterval ∧ ContinuousOn (beta Ft φ t0) spatialInterval := by
  have ht : t0 ∈ parameterInterval t0 σ := by
    constructor <;> linarith [h.parameter_radius_pos]
  have hm : ContinuousOn (fun s : ℝ => (s, φ s t0, t0)) spatialInterval :=
    continuousOn_id.prodMk ((h.slices_continuous t0 ht).prodMk continuousOn_const)
  exact ⟨h.state_partial_continuous.comp hm (fun s hs => reference_mem_tube h s hs),
    h.parameter_partial_continuous.comp hm (fun s hs => reference_mem_tube h s hs)⟩
theorem c1_variational_of_hypotheses {F Fy Ft : ℝ → ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ}
    (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) : C1VariationalSolution Fy Ft φ t0 d := by
  obtain ⟨hα, hβ⟩ := variational_coefficients_continuous h
  exact ⟨fun x hx => DiplomPhysical.FiniteInterval.variation_integrals hα hβ x hx,
    fun x _ => DiplomPhysical.FiniteInterval.factor_pos _ x,
    DiplomPhysical.FiniteInterval.variation_continuous hα hβ d,
    DiplomPhysical.FiniteInterval.variation_initial _ _ d,
    fun x hx => DiplomPhysical.FiniteInterval.variation_hasDerivWithinAt hα hβ d x hx,
    fun v hv hv0 hode => DiplomPhysical.FiniteInterval.variation_unique hα hβ hv d hv0 hode⟩
end ParameterDerivativeContract
namespace ParameterDerivativeContract.Continuity
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem reference_time_mem {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    t0 ∈ parameterInterval t0 σ := by
  constructor <;> linarith [h.parameter_radius_pos]
theorem relativeTube_isCompact {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    IsCompact (relativeTube φ t0 σ ρ l r) := by
  let K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc l r ×ˢ Icc (t0 - σ) (t0 + σ))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hφ : ContinuousOn (fun q : ℝ × ℝ × ℝ => φ q.1 t0) K :=
    (h.slices_continuous t0 (reference_time_mem h)).comp continuous_fst.continuousOn
      (fun _ hq => hq.1)
  have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ => |q.2.1 - φ q.1 t0|) K :=
    ((continuous_fst.comp continuous_snd).continuousOn.sub hφ).abs
  have hc : IsClosed (K ∩ (fun q : ℝ × ℝ × ℝ => |q.2.1 - φ q.1 t0|) ⁻¹' Iic ρ) :=
    hg.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have heq : relativeTube φ t0 σ ρ l r =
      K ∩ (fun q : ℝ × ℝ × ℝ => |q.2.1 - φ q.1 t0|) ⁻¹' Iic ρ := by
    ext q
    constructor
    · intro hq
      have ht := abs_le.mp hq.2.2.2
      exact ⟨⟨hq.1, hq.2.1, by constructor <;> linarith [ht.1, ht.2]⟩, hq.2.2.1⟩
    · intro hq
      exact ⟨hq.1.1, hq.1.2.1, hq.2,
        abs_le.mpr ⟨by linarith [hq.1.2.2.1], by linarith [hq.1.2.2.2]⟩⟩
  rw [heq]
  exact hK.of_isClosed_subset hc inter_subset_left
theorem partial_bounds {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ q ∈ relativeTube φ t0 σ ρ l r,
      |Fy q.1 q.2.1 q.2.2| ≤ L ∧ |Ft q.1 q.2.1 q.2.2| ≤ M := by
  obtain ⟨L, hL⟩ := (relativeTube_isCompact h).exists_bound_of_continuousOn
    h.state_partial_continuous
  obtain ⟨M, hM⟩ := (relativeTube_isCompact h).exists_bound_of_continuousOn
    h.parameter_partial_continuous
  simp only [Real.norm_eq_abs] at hL hM
  exact ⟨|L|, |M|, abs_nonneg L, abs_nonneg M,
    fun q hq => ⟨(hL q hq).trans (le_abs_self L), (hM q hq).trans (le_abs_self M)⟩⟩
theorem partial_uniformContinuousOn {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    UniformContinuousOn (fun q : ℝ × ℝ × ℝ => Fy q.1 q.2.1 q.2.2)
      (relativeTube φ t0 σ ρ l r) ∧
    UniformContinuousOn (fun q : ℝ × ℝ × ℝ => Ft q.1 q.2.1 q.2.2)
      (relativeTube φ t0 σ ρ l r) :=
  ⟨(relativeTube_isCompact h).uniformContinuousOn_of_continuous h.state_partial_continuous,
    (relativeTube_isCompact h).uniformContinuousOn_of_continuous h.parameter_partial_continuous⟩
end ParameterDerivativeContract.Continuity
namespace ParameterDerivativeContract.Continuity
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem parameter_distance_le {t0 σ t : ℝ} (ht : t ∈ parameterInterval t0 σ) :
    |t - t0| ≤ σ := by
  exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
theorem state_segment_distance {u v z : ℝ} (hz : z ∈ uIcc u v) :
    |z - u| ≤ |v - u| := by
  simpa only [Real.dist_eq, abs_sub_comm] using Real.dist_left_le_of_mem_uIcc hz
theorem state_difference_bound {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d L R : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hL : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Fy q.1 q.2.1 q.2.2| ≤ L)
    (hR : R < ρ) (s y t : ℝ) (hs : s ∈ spatialInterval)
    (hy : y ∈ Icc l r) (ht : t ∈ parameterInterval t0 σ) (hyr : |y - φ s t0| ≤ R) :
    |F s y t - F s (φ s t0) t| ≤ L * |y - φ s t0| := by
  have hy0 : φ s t0 ∈ Icc l r := h.state_range t0 (reference_time_mem h) s hs
  have hseg : uIcc (φ s t0) y ⊆ Icc l r := uIcc_subset_Icc hy0 hy
  have hdist (z : ℝ) (hz : z ∈ uIcc (φ s t0) y) : |z - φ s t0| < ρ :=
    ((state_segment_distance hz).trans hyr).trans_lt hR
  have hmem (z : ℝ) (hz : z ∈ uIcc (φ s t0) y) :
      (s,z,t) ∈ relativeTube φ t0 σ ρ l r :=
    ⟨hs, hseg hz, (hdist z hz).le, parameter_distance_le ht⟩
  have hd : ∀ z ∈ uIcc (φ s t0) y,
      HasDerivWithinAt (fun z' => F s z' t) (Fy s z t) (uIcc (φ s t0) y) z :=
    fun z hz => (h.state_partial_actual s hs t ht z (hseg hz) (hdist z hz)).mono hseg
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun z hz => by simpa only [Real.norm_eq_abs] using hL (s,z,t) (hmem z hz))
    (convex_uIcc (φ s t0) y) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hn
theorem time_difference_bound {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d M : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hM : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Ft q.1 q.2.1 q.2.2| ≤ M)
    (s t : ℝ) (hs : s ∈ spatialInterval) (ht : t ∈ parameterInterval t0 σ) :
    |F s (φ s t0) t - F s (φ s t0) t0| ≤ M * |t - t0| := by
  have hy0 : φ s t0 ∈ Icc l r := h.state_range t0 (reference_time_mem h) s hs
  have hseg : uIcc t0 t ⊆ parameterInterval t0 σ :=
    ordConnected_Ioo.uIcc_subset (reference_time_mem h) ht
  have hrad : |φ s t0 - φ s t0| < ρ := by simpa using h.tube_radius_pos
  have hmem (v : ℝ) (hv : v ∈ uIcc t0 t) :
      (s,φ s t0,v) ∈ relativeTube φ t0 σ ρ l r :=
    ⟨hs, hy0, hrad.le, parameter_distance_le (hseg hv)⟩
  have hd : ∀ v ∈ uIcc t0 t,
      HasDerivWithinAt (fun v' => F s (φ s t0) v') (Ft s (φ s t0) v) (uIcc t0 t) v :=
    fun v hv => (h.parameter_partial_actual s hs v (hseg hv) (φ s t0) hy0 hrad).hasDerivWithinAt
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun v hv => by simpa only [Real.norm_eq_abs] using hM (s,φ s t0,v) (hmem v hv))
    (convex_uIcc t0 t) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hn
theorem field_difference_bound {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d L M R : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hL : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Fy q.1 q.2.1 q.2.2| ≤ L)
    (hM : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Ft q.1 q.2.1 q.2.2| ≤ M)
    (hR : R < ρ) (s y t : ℝ) (hs : s ∈ spatialInterval)
    (hy : y ∈ Icc l r) (ht : t ∈ parameterInterval t0 σ) (hyr : |y - φ s t0| ≤ R) :
    |F s y t - F s (φ s t0) t0| ≤ L * |y - φ s t0| + M * |t - t0| :=
  (abs_sub_le (F s y t) (F s (φ s t0) t) (F s (φ s t0) t0)).trans
    (add_le_add (state_difference_bound h hL hR s y t hs hy ht hyr)
      (time_difference_bound h hM s t hs ht))
end ParameterDerivativeContract.Continuity

namespace ParameterDerivativeContract.Continuity
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem controlled_prefix_bound {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d L M K η c : ℝ}
    (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hL : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Fy q.1 q.2.1 q.2.2| ≤ L)
    (hM : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Ft q.1 q.2.1 q.2.2| ≤ M)
    (hLK : L ≤ K) (hK : 0 ≤ K) (hη : 0 ≤ η) (hc : c < ρ)
    (B t : ℝ) (hB : B ∈ Icc (0 : ℝ) 1) (ht : t ∈ parameterInterval t0 σ)
    (hinit : |b t - b t0| ≤ η) (hforcing : M * |t - t0| ≤ η)
    (hstay : ∀ s ∈ Icc (0 : ℝ) B, |φ s t - φ s t0| ≤ c) :
    |φ B t - φ B t0| ≤ gronwallBound η K η 1 := by
  have hsub : Icc (0 : ℝ) B ⊆ spatialInterval := Icc_subset_Icc le_rfl hB.2
  have hφt := (h.slices_continuous t ht).mono hsub
  have hφ0 := (h.slices_continuous t0 (reference_time_mem h)).mono hsub
  have hmapt : ContinuousOn (fun s : ℝ => (s, φ s t, t)) (Icc (0 : ℝ) B) :=
    continuousOn_id.prodMk (hφt.prodMk continuousOn_const)
  have hmap0 : ContinuousOn (fun s : ℝ => (s, φ s t0, t0)) (Icc (0 : ℝ) B) :=
    continuousOn_id.prodMk (hφ0.prodMk continuousOn_const)
  have hmemt : ∀ s ∈ Icc (0 : ℝ) B, (s,φ s t,t) ∈ relativeTube φ t0 σ ρ l r :=
    fun s hs => ⟨hsub hs, h.state_range t ht s (hsub hs),
      (hstay s hs).trans hc.le, parameter_distance_le ht⟩
  have hmem0 : ∀ s ∈ Icc (0 : ℝ) B, (s,φ s t0,t0) ∈ relativeTube φ t0 σ ρ l r :=
    fun s hs => reference_mem_tube h s (hsub hs)
  let z : ℝ → ℝ := fun s => φ s t - φ s t0
  let g : ℝ → ℝ := fun s => F s (φ s t) t - F s (φ s t0) t0
  have hz : ContinuousOn z (Icc (0 : ℝ) B) := hφt.sub hφ0
  have hg : ContinuousOn g (Icc (0 : ℝ) B) :=
    (h.field_continuous.comp hmapt hmemt).sub (h.field_continuous.comp hmap0 hmem0)
  have hd : ∀ s ∈ Ioo (0 : ℝ) B, HasDerivAt z (g s) s := by
    intro s hs
    exact (h.slices_ode t ht s ⟨hs.1, hs.2.trans_le hB.2⟩).sub
      (h.slices_ode t0 (reference_time_mem h) s ⟨hs.1, hs.2.trans_le hB.2⟩)
  have hz0 : |z 0| ≤ η := by
    simpa only [z, h.initial_value t ht, h.initial_value t0 (reference_time_mem h)] using hinit
  have hbound : ∀ s ∈ Icc (0 : ℝ) B, |g s| ≤ K * |z s| + η := by
    intro s hs
    exact (field_difference_bound h hL hM hc s (φ s t) t (hsub hs)
      (h.state_range t ht s (hsub hs)) ht (hstay s hs)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hLK (abs_nonneg (z s))) hforcing)
  have hb := DiplomPhysical.FiniteInterval.gronwall_from_interior hz hg hd hz0 hbound
    B ⟨hB.1, le_rfl⟩
  exact (show |φ B t - φ B t0| ≤ gronwallBound η K η B from by simpa only [z, sub_zero] using hb).trans
    ((gronwallBound_mono hη hη hK) hB.2)
end ParameterDerivativeContract.Continuity
namespace DiplomPhysical.FiniteInterval
open Set
theorem bound_of_controlled_prefix (z : ℝ → ℝ) (c Q : ℝ)
    (hz : ContinuousOn z (Icc (0 : ℝ) 1)) (hzero : |z 0| < c) (hQc : Q < c)
    (hprefix : ∀ B ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) B, |z s| ≤ c) → |z B| ≤ Q) :
    ∀ s ∈ Icc (0 : ℝ) 1, |z s| ≤ Q := by
  have hlevel (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hcy : c ≤ |z y|) :
      ∃ v ∈ Icc (0 : ℝ) y, |z v| = c :=
    intermediate_value_Icc hy.1 (hz.abs.mono (Icc_subset_Icc le_rfl hy.2)) ⟨hzero.le, hcy⟩
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, |z s| < c := by
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hxc⟩ := hn
    obtain ⟨y, hy, hyc⟩ := hlevel x hx hxc
    let bad : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s => |z s|) ⁻¹' {c}
    have hclosed : IsClosed bad :=
      hz.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn
      (show bad.Nonempty from ⟨y, ⟨hy.1, hy.2.trans hx.2⟩, hyc⟩) continuous_id.continuousOn
    have hpre : ∀ s ∈ Icc (0 : ℝ) w, |z s| ≤ c := by
      intro s hs
      by_contra hsbad
      obtain ⟨v, hv, hvc⟩ := hlevel s ⟨hs.1, hs.2.trans hw.1.2⟩ (lt_of_not_ge hsbad).le
      have hvbad : v ∈ bad := ⟨⟨hv.1, hv.2.trans (hs.2.trans hw.1.2)⟩, hvc⟩
      have hws : w ≤ s := (hmin hvbad).trans hv.2
      have heq : s = w := le_antisymm hs.2 hws
      have hsc : |z s| = c := by rw [heq]; exact hw.2
      exact hsbad hsc.le
    have hb := hprefix w hw.1 hpre
    have hwc : |z w| = c := hw.2
    linarith
  intro s hs
  exact hprefix s hs (fun y hy => (hstay y ⟨hy.1, hy.2.trans hs.2⟩).le)
end DiplomPhysical.FiniteInterval
namespace ParameterDerivativeContract.Continuity
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem c0_of_hypotheses {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    C0UniformContinuity φ t0 σ := by
  intro ε hε
  obtain ⟨L, M, hL0, hM0, hLM⟩ := partial_bounds h
  have hL : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Fy q.1 q.2.1 q.2.2| ≤ L :=
    fun q hq => (hLM q hq).1
  have hM : ∀ q ∈ relativeTube φ t0 σ ρ l r, |Ft q.1 q.2.1 q.2.2| ≤ M :=
    fun q hq => (hLM q hq).2
  let K := L + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hLK : L ≤ K := by dsimp [K]; linarith
  let E := Real.exp K
  have hE1 : 1 ≤ E := Real.one_le_exp hK.le
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one hE1
  have hρ : 0 < ρ := h.tube_radius_pos
  let c := min (ρ / 2) ε
  have hc : 0 < c := lt_min (by positivity) hε
  have hcρ : c < ρ := (min_le_left (ρ / 2) ε).trans_lt (by linarith)
  let η := c / (4 * E)
  have hη : 0 < η := by positivity
  have hηc : η < c := div_lt_self hc (by linarith : 1 < 4 * E)
  have hgb : gronwallBound η K η 1 ≤ c / 2 := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    simp only [mul_one]
    change η * E + η / K * (E - 1) ≤ c / 2
    calc η * E + η / K * (E - 1) ≤ η * E + η / K * E := by
          gcongr
          linarith
      _ ≤ η * E + η * E := by
          gcongr
          exact div_le_self hη.le hK1
      _ = c / 2 := by dsimp [η]; field_simp; ring
  obtain ⟨δb, hδb, hbc⟩ := Metric.continuousAt_iff.mp h.initial_derivative.continuousAt η hη
  have hden : 0 < M + 1 := by linarith
  refine ⟨min δb (η / (M + 1)), lt_min hδb (div_pos hη hden), ?_⟩
  intro t ht hdist
  have hdistb : dist t t0 < δb := by
    simpa only [Real.dist_eq] using hdist.trans_le (min_le_left δb (η / (M + 1)))
  have hinit : |b t - b t0| ≤ η := by
    simpa only [Real.dist_eq] using (hbc hdistb).le
  have hforcing : M * |t - t0| ≤ η := by
    have htM := (lt_div_iff₀ hden).mp (hdist.trans_le (min_le_right δb (η / (M + 1))))
    nlinarith [abs_nonneg (t - t0)]
  let z : ℝ → ℝ := fun s => φ s t - φ s t0
  have hz : ContinuousOn z (Icc (0 : ℝ) 1) :=
    (h.slices_continuous t ht).sub (h.slices_continuous t0 (reference_time_mem h))
  have hz0 : |z 0| < c := by
    have hh : |z 0| ≤ η := by
      simpa only [z, h.initial_value t ht, h.initial_value t0 (reference_time_mem h)] using hinit
    exact hh.trans_lt hηc
  have hprefix : ∀ B ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) B, |z s| ≤ c) → |z B| ≤ gronwallBound η K η 1 := by
    intro B hB hstay
    exact controlled_prefix_bound h hL hM hLK hK.le hη.le hcρ B t hB ht hinit hforcing hstay
  have hall := DiplomPhysical.FiniteInterval.bound_of_controlled_prefix z c
    (gronwallBound η K η 1) hz hz0 (hgb.trans_lt (by linarith)) hprefix
  intro s hs
  exact (hall s hs).trans_lt (hgb.trans_lt (by
    have hce : c ≤ ε := min_le_right (ρ / 2) ε
    linarith))
end ParameterDerivativeContract.Continuity
namespace ParameterDerivativeContract.Continuity
open Set
theorem nearby_tube_window {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ δ > 0, δ < σ ∧ ∀ e : ℝ, |e| < δ →
      t0 + e ∈ parameterInterval t0 σ ∧
      ∀ s ∈ spatialInterval, |φ s (t0 + e) - φ s t0| < ρ / 2 := by
  have hρ : 0 < ρ := h.tube_radius_pos
  have hσ : 0 < σ := h.parameter_radius_pos
  obtain ⟨δ0, hδ0, hnear⟩ := c0_of_hypotheses h (ρ / 2) (by positivity)
  refine ⟨min δ0 (σ / 2), lt_min hδ0 (by positivity),
    (min_le_right δ0 (σ / 2)).trans_lt (by linarith), ?_⟩
  intro e he
  have hes : |e| < σ := he.trans_le (min_le_right δ0 (σ / 2)) |>.trans (by linarith)
  have ht : t0 + e ∈ parameterInterval t0 σ := by
    constructor <;> linarith [(abs_lt.mp hes).1, (abs_lt.mp hes).2]
  refine ⟨ht, ?_⟩
  exact hnear (t0 + e) ht (by simpa using he.trans_le (min_le_left δ0 (σ / 2)))
theorem nearby_segments_in_tube {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ δ > 0, δ < σ ∧ ∀ e : ℝ, |e| < δ → ∀ s ∈ spatialInterval,
      ∀ y ∈ uIcc (φ s t0) (φ s (t0 + e)), ∀ t ∈ uIcc t0 (t0 + e),
        (s,y,t) ∈ relativeTube φ t0 σ ρ l r ∧ |y - φ s t0| < ρ ∧
          t ∈ parameterInterval t0 σ := by
  obtain ⟨δ, hδ, hδσ, hnear⟩ := nearby_tube_window h
  refine ⟨δ, hδ, hδσ, ?_⟩
  intro e he s hs y hy t ht
  have hnew := hnear e he
  have hyY : y ∈ Icc l r := uIcc_subset_Icc
    (h.state_range t0 (reference_time_mem h) s hs)
    (h.state_range (t0 + e) hnew.1 s hs) hy
  have hyρ : |y - φ s t0| < ρ :=
    ((state_segment_distance hy).trans_lt (hnew.2 s hs)).trans (by linarith [h.tube_radius_pos])
  have htJ : t ∈ parameterInterval t0 σ :=
    ordConnected_Ioo.uIcc_subset (reference_time_mem h) hnew.1 ht
  exact ⟨⟨hs, hyY, hyρ.le, parameter_distance_le htJ⟩, hyρ, htJ⟩
end ParameterDerivativeContract.Continuity
namespace ParameterDerivativeContract.Averages
open Set MeasureTheory
open scoped Topology intervalIntegral
def segmentPoint (u v θ : ℝ) : ℝ := u + θ * (v - u)
theorem segmentPoint_eq_lineMap (u v θ : ℝ) :
    segmentPoint u v θ = AffineMap.lineMap u v θ :=
  ((AffineMap.lineMap_apply_ring' u v θ).trans (add_comm _ _)).symm
theorem segmentPoint_zero (u v : ℝ) : segmentPoint u v 0 = u := by simp [segmentPoint]
theorem segmentPoint_one (u v : ℝ) : segmentPoint u v 1 = v := by simp [segmentPoint]
theorem segmentPoint_continuous (u v : ℝ) : Continuous (segmentPoint u v) :=
  continuous_const.add (continuous_id.mul continuous_const)
theorem segmentPoint_hasDerivAt (u v θ : ℝ) : HasDerivAt (segmentPoint u v) (v-u) θ := by
  convert! (AffineMap.hasDerivAt_lineMap (a := u) (b := v) (x := θ) :
    HasDerivAt (AffineMap.lineMap u v : ℝ → ℝ) (v-u) θ) using 1
  exact funext (segmentPoint_eq_lineMap u v)
theorem segmentPoint_mem_uIcc (u v θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    segmentPoint u v θ ∈ uIcc u v := by
  simpa only [segmentPoint, smul_eq_mul] using
    (convex_uIcc u v : Convex ℝ (uIcc u v)).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hθ
theorem segment_ftc (g g' : ℝ → ℝ) (S : Set ℝ) (u v : ℝ)
    (hmap : MapsTo (segmentPoint u v) (Icc (0 : ℝ) 1) S)
    (hd : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g' (segmentPoint u v θ)) S (segmentPoint u v θ))
    (hc : ContinuousOn (fun θ => g' (segmentPoint u v θ)) (Icc (0 : ℝ) 1)) :
    g v - g u = (v-u) * ∫ θ in (0 : ℝ)..1, g' (segmentPoint u v θ) := by
  have hcomp : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun q => g (segmentPoint u v q))
        (g' (segmentPoint u v θ) * (v-u)) (Icc (0 : ℝ) 1) θ :=
    fun θ hθ => (hd θ hθ).comp θ (segmentPoint_hasDerivAt u v θ).hasDerivWithinAt hmap
  have hcont : ContinuousOn (fun q => g (segmentPoint u v q)) (Icc (0 : ℝ) 1) :=
    fun θ hθ => (hcomp θ hθ).continuousWithinAt
  have hi : IntervalIntegrable (fun θ => g' (segmentPoint u v θ) * (v-u)) volume 0 1 :=
    (hc.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)
    hcont (fun θ hθ => (hcomp θ ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)) hi
  have hh : g v - g u = (∫ θ in (0 : ℝ)..1, g' (segmentPoint u v θ)) * (v-u) := by
    simpa only [segmentPoint_zero, segmentPoint_one, intervalIntegral.integral_mul_const] using hftc.symm
  exact hh.trans (mul_comm _ _)
end ParameterDerivativeContract.Averages
namespace ParameterDerivativeContract.Averages
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem slice_continuous {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun θ => f s θ) (Icc (0 : ℝ) 1) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨hs,hθ⟩)
theorem average_continuous {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => ∫ θ in (0 : ℝ)..1, f s θ) (Icc (0 : ℝ) 1) := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht hdist
  have its : IntervalIntegrable (fun θ => f t θ) volume 0 1 :=
    (slice_continuous hf t ht).intervalIntegrable_of_Icc zero_le_one
  have iss : IntervalIntegrable (fun θ => f s θ) volume 0 1 :=
    (slice_continuous hf s hs).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub its iss]
  have hbound : ∀ θ ∈ uIoc (0 : ℝ) 1, ‖f t θ - f s θ‖ ≤ ε/2 := by
    intro θ hθ
    have hθI : θ ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using uIoc_subset_uIcc hθ
    have hpair : dist (t,θ) (s,θ) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
    simpa only [Real.norm_eq_abs, Real.dist_eq] using
      (huniform (t,θ) ⟨ht,hθI⟩ (s,θ) ⟨hs,hθI⟩ hpair).le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hi' : |∫ θ in (0 : ℝ)..1, f t θ - f s θ| ≤ ε/2 := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hi
  exact hi'.trans_lt (half_lt_self hε)
theorem average_sub_const_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (c η : ℝ) (hb : ∀ θ ∈ Icc (0 : ℝ) 1, |f θ - c| ≤ η) :
    |(∫ θ in (0 : ℝ)..1, f θ) - c| ≤ η := by
  have hbound : ∀ θ ∈ uIoc (0 : ℝ) 1, ‖f θ - c‖ ≤ η := by
    intro θ hθ
    have hθI : θ ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using uIoc_subset_uIcc hθ
    simpa only [Real.norm_eq_abs] using hb θ hθI
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have heq : (∫ θ in (0 : ℝ)..1, f θ - c) = (∫ θ in (0 : ℝ)..1, f θ) - c := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Icc (0 : ℝ) 1)).intervalIntegrable_of_Icc zero_le_one)]
    simp
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, heq] using hi
end ParameterDerivativeContract.Averages
namespace ParameterDerivativeContract.Averages
open Set MeasureTheory
open scoped Topology intervalIntegral
def SamplingValid (φ : ℝ → ℝ → ℝ) (t0 σ ρ l r e : ℝ) : Prop :=
  ∀ s ∈ spatialInterval, ∀ y ∈ uIcc (φ s t0) (φ s (t0+e)), ∀ t ∈ uIcc t0 (t0+e),
    (s,y,t) ∈ relativeTube φ t0 σ ρ l r ∧ |y-φ s t0| < ρ ∧ t ∈ parameterInterval t0 σ
noncomputable def stateAverage (Fy : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t0 e s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, Fy s (segmentPoint (φ s t0) (φ s (t0+e)) θ) (t0+e)
noncomputable def timeAverage (Ft : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t0 e s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, Ft s (φ s t0) (segmentPoint t0 (t0+e) θ)
noncomputable def differenceQuotient (φ : ℝ → ℝ → ℝ) (t0 e s : ℝ) : ℝ :=
  (φ s (t0+e) - φ s t0) / e
theorem exists_sampling_window {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ δ > 0, δ < σ ∧ ∀ e : ℝ, |e| < δ → SamplingValid φ t0 σ ρ l r e :=
  Continuity.nearby_segments_in_tube h
theorem sampling_parameter {φ : ℝ → ℝ → ℝ} {t0 σ ρ l r e : ℝ}
    (hv : SamplingValid φ t0 σ ρ l r e) : t0+e ∈ parameterInterval t0 σ :=
  (hv 0 ⟨le_rfl,zero_le_one⟩ (φ 0 t0) left_mem_uIcc (t0+e) right_mem_uIcc).2.2
theorem state_sample_mem {φ : ℝ → ℝ → ℝ} {t0 σ ρ l r e : ℝ}
    (hv : SamplingValid φ t0 σ ρ l r e) (s θ : ℝ)
    (hs : s ∈ spatialInterval) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (s,segmentPoint (φ s t0) (φ s (t0+e)) θ,t0+e) ∈ relativeTube φ t0 σ ρ l r ∧
      |segmentPoint (φ s t0) (φ s (t0+e)) θ-φ s t0| < ρ ∧ t0+e ∈ parameterInterval t0 σ :=
  hv s hs _ (segmentPoint_mem_uIcc _ _ _ hθ) (t0+e) right_mem_uIcc
theorem time_sample_mem {φ : ℝ → ℝ → ℝ} {t0 σ ρ l r e : ℝ}
    (hv : SamplingValid φ t0 σ ρ l r e) (s θ : ℝ)
    (hs : s ∈ spatialInterval) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (s,φ s t0,segmentPoint t0 (t0+e) θ) ∈ relativeTube φ t0 σ ρ l r ∧
      |φ s t0-φ s t0| < ρ ∧ segmentPoint t0 (t0+e) θ ∈ parameterInterval t0 σ :=
  hv s hs (φ s t0) left_mem_uIcc _ (segmentPoint_mem_uIcc _ _ _ hθ)
theorem state_integrand_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) :
    ContinuousOn (fun p : ℝ × ℝ => Fy p.1
      (segmentPoint (φ p.1 t0) (φ p.1 (t0+e)) p.2) (t0+e))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hφ0 : ContinuousOn (fun p : ℝ × ℝ => φ p.1 t0) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (h.slices_continuous t0 (Continuity.reference_time_mem h)).comp continuous_fst.continuousOn
      (fun _ hp => hp.1)
  have hφe : ContinuousOn (fun p : ℝ × ℝ => φ p.1 (t0+e)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (h.slices_continuous (t0+e) (sampling_parameter hv)).comp continuous_fst.continuousOn
      (fun _ hp => hp.1)
  have hy : ContinuousOn (fun p : ℝ × ℝ => segmentPoint (φ p.1 t0) (φ p.1 (t0+e)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hφ0.add (continuous_snd.continuousOn.mul (hφe.sub hφ0))
  exact h.state_partial_continuous.comp (continuous_fst.continuousOn.prodMk
    (hy.prodMk continuousOn_const)) (fun p hp => (state_sample_mem hv p.1 p.2 hp.1 hp.2).1)
theorem time_integrand_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) :
    ContinuousOn (fun p : ℝ × ℝ => Ft p.1 (φ p.1 t0) (segmentPoint t0 (t0+e) p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hφ0 : ContinuousOn (fun p : ℝ × ℝ => φ p.1 t0) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (h.slices_continuous t0 (Continuity.reference_time_mem h)).comp continuous_fst.continuousOn
      (fun _ hp => hp.1)
  have ht : ContinuousOn (fun p : ℝ × ℝ => segmentPoint t0 (t0+e) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((segmentPoint_continuous t0 (t0+e)).comp continuous_snd).continuousOn
  exact h.parameter_partial_continuous.comp (continuous_fst.continuousOn.prodMk
    (hφ0.prodMk ht)) (fun p hp => (time_sample_mem hv p.1 p.2 hp.1 hp.2).1)
theorem stateAverage_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) : ContinuousOn (stateAverage Fy φ t0 e) spatialInterval :=
  average_continuous (state_integrand_continuous h hv)
theorem timeAverage_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) : ContinuousOn (timeAverage Ft φ t0 e) spatialInterval :=
  average_continuous (time_integrand_continuous h hv)
theorem state_ftc {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) (s : ℝ) (hs : s ∈ spatialInterval) :
    F s (φ s (t0+e)) (t0+e) - F s (φ s t0) (t0+e) =
      (φ s (t0+e)-φ s t0) * stateAverage Fy φ t0 e s := by
  apply segment_ftc (fun y => F s y (t0+e)) (fun y => Fy s y (t0+e)) (Icc l r)
  · exact fun θ hθ => (state_sample_mem hv s θ hs hθ).1.2.1
  · intro θ hθ
    have hm := state_sample_mem hv s θ hs hθ
    exact h.state_partial_actual s hs (t0+e) hm.2.2 _ hm.1.2.1 hm.2.1
  · exact slice_continuous
      (f := fun x θ => Fy x (segmentPoint (φ x t0) (φ x (t0+e)) θ) (t0+e))
      (state_integrand_continuous h hv) s hs
theorem time_ftc {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) (s : ℝ) (hs : s ∈ spatialInterval) :
    F s (φ s t0) (t0+e) - F s (φ s t0) t0 = e * timeAverage Ft φ t0 e s := by
  have hd : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => F s (φ s t0) t)
      (Ft s (φ s t0) (segmentPoint t0 (t0+e) θ)) univ (segmentPoint t0 (t0+e) θ) := by
    intro θ hθ
    have hm := time_sample_mem hv s θ hs hθ
    exact (h.parameter_partial_actual s hs _ hm.2.2 (φ s t0) hm.1.2.1 hm.2.1).hasDerivWithinAt
  have hh := segment_ftc (fun t => F s (φ s t0) t) (fun t => Ft s (φ s t0) t)
    univ t0 (t0+e) (fun _ _ => mem_univ _) hd
    (slice_continuous (f := fun x θ => Ft x (φ x t0) (segmentPoint t0 (t0+e) θ))
      (time_integrand_continuous h hv) s hs)
  simpa [timeAverage] using hh
theorem field_difference_identity {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) (s : ℝ) (hs : s ∈ spatialInterval) :
    F s (φ s (t0+e)) (t0+e) - F s (φ s t0) t0 =
      stateAverage Fy φ t0 e s * (φ s (t0+e)-φ s t0) + e * timeAverage Ft φ t0 e s := by
  nlinarith [state_ftc h hv s hs, time_ftc h hv s hs]
theorem differenceQuotient_continuous {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) : ContinuousOn (differenceQuotient φ t0 e) spatialInterval :=
  ((h.slices_continuous (t0+e) (sampling_parameter hv)).sub
    (h.slices_continuous t0 (Continuity.reference_time_mem h))).div_const e
theorem differenceQuotient_initial {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) :
    differenceQuotient φ t0 e 0 = (b (t0+e)-b t0)/e := by
  simp only [differenceQuotient, h.initial_value (t0+e) (sampling_parameter hv),
    h.initial_value t0 (Continuity.reference_time_mem h)]
theorem differenceQuotient_ode {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) (he : e ≠ 0) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (differenceQuotient φ t0 e)
      (stateAverage Fy φ t0 e s * differenceQuotient φ t0 e s + timeAverage Ft φ t0 e s) s := by
  have hd := ((h.slices_ode (t0+e) (sampling_parameter hv) s hs).sub
    (h.slices_ode t0 (Continuity.reference_time_mem h) s hs)).div_const e
  convert! hd using 1
  rw [field_difference_identity h hv s ⟨hs.1.le,hs.2.le⟩]
  change stateAverage Fy φ t0 e s * ((φ s (t0+e)-φ s t0)/e) + timeAverage Ft φ t0 e s = _
  field_simp [he]
end ParameterDerivativeContract.Averages
namespace ParameterDerivativeContract.Averages
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem state_sample_distance (φ : ℝ → ℝ → ℝ) (t0 e s θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    dist (s,segmentPoint (φ s t0) (φ s (t0+e)) θ,t0+e) (s,φ s t0,t0) ≤
      max |φ s (t0+e)-φ s t0| |e| := by
  have hy : dist (segmentPoint (φ s t0) (φ s (t0+e)) θ) (φ s t0) ≤ |φ s (t0+e)-φ s t0| := by
    simpa only [Real.dist_eq] using
      Continuity.state_segment_distance (segmentPoint_mem_uIcc (φ s t0) (φ s (t0+e)) θ hθ)
  change max (dist s s) (max (dist (segmentPoint (φ s t0) (φ s (t0+e)) θ) (φ s t0))
    (dist (t0+e) t0)) ≤ _
  simp only [dist_self]
  exact max_le ((abs_nonneg e).trans (le_max_right _ _))
    (max_le (hy.trans (le_max_left _ _))
      (by simpa only [Real.dist_eq, add_sub_cancel_left] using le_max_right |φ s (t0+e)-φ s t0| |e|))
theorem time_sample_distance (φ : ℝ → ℝ → ℝ) (t0 e s θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    dist (s,φ s t0,segmentPoint t0 (t0+e) θ) (s,φ s t0,t0) ≤ |e| := by
  have ht : dist (segmentPoint t0 (t0+e) θ) t0 ≤ |e| := by
    simpa only [Real.dist_eq, add_sub_cancel_left] using
      Continuity.state_segment_distance (segmentPoint_mem_uIcc t0 (t0+e) θ hθ)
  change max (dist s s) (max (dist (φ s t0) (φ s t0)) (dist (segmentPoint t0 (t0+e) θ) t0)) ≤ _
  simp only [dist_self]
  exact max_le (abs_nonneg e) (max_le (abs_nonneg e) ht)
theorem averages_uniform {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∀ η > 0, ∃ δ > 0, δ < σ ∧ ∀ e : ℝ, |e| < δ →
      SamplingValid φ t0 σ ρ l r e ∧ ∀ s ∈ spatialInterval,
        |stateAverage Fy φ t0 e s-alpha Fy φ t0 s| < η ∧
        |timeAverage Ft φ t0 e s-beta Ft φ t0 s| < η := by
  intro η hη
  obtain ⟨δs,hδs,hδsσ,hsampling⟩ := exists_sampling_window h
  obtain ⟨uy,ut⟩ := Continuity.partial_uniformContinuousOn h
  obtain ⟨δy,hδy,hy⟩ := Metric.uniformContinuousOn_iff.mp uy (η/2) (by positivity)
  obtain ⟨δt,hδt,ht⟩ := Metric.uniformContinuousOn_iff.mp ut (η/2) (by positivity)
  let δd := min δy δt
  have hδd : 0 < δd := lt_min hδy hδt
  obtain ⟨δφ,hδφ,hnear⟩ := Continuity.c0_of_hypotheses h δd hδd
  refine ⟨min δs (min δφ δd), lt_min hδs (lt_min hδφ hδd),
    (min_le_left δs (min δφ δd)).trans_lt hδsσ, ?_⟩
  intro e he
  have hes : |e| < δs := he.trans_le (min_le_left _ _)
  have heφ : |e| < δφ := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hed : |e| < δd := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hv := hsampling e hes
  refine ⟨hv,?_⟩
  intro s hs
  have hφnear : |φ s (t0+e)-φ s t0| < δd :=
    hnear (t0+e) (sampling_parameter hv) (by simpa using heφ) s hs
  have ha : |stateAverage Fy φ t0 e s-alpha Fy φ t0 s| ≤ η/2 := by
    apply average_sub_const_bound (slice_continuous
      (f := fun x θ => Fy x (segmentPoint (φ x t0) (φ x (t0+e)) θ) (t0+e))
      (state_integrand_continuous h hv) s hs) (alpha Fy φ t0 s) (η/2)
    intro θ hθ
    have hdist := (state_sample_distance φ t0 e s θ hθ).trans_lt (max_lt hφnear hed)
    simpa only [Real.dist_eq, alpha] using
      (hy _ (state_sample_mem hv s θ hs hθ).1 _ (reference_mem_tube h s hs)
        (hdist.trans_le (min_le_left δy δt))).le
  have hb : |timeAverage Ft φ t0 e s-beta Ft φ t0 s| ≤ η/2 := by
    apply average_sub_const_bound (slice_continuous
      (f := fun x θ => Ft x (φ x t0) (segmentPoint t0 (t0+e) θ))
      (time_integrand_continuous h hv) s hs) (beta Ft φ t0 s) (η/2)
    intro θ hθ
    have hdist := (time_sample_distance φ t0 e s θ hθ).trans_lt hed
    simpa only [Real.dist_eq, beta] using
      (ht _ (time_sample_mem hv s θ hs hθ).1 _ (reference_mem_tube h s hs)
        (hdist.trans_le (min_le_right δy δt))).le
  exact ⟨ha.trans_lt (half_lt_self hη), hb.trans_lt (half_lt_self hη)⟩
theorem averages_bounds {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ e, SamplingValid φ t0 σ ρ l r e →
      ∀ s ∈ spatialInterval, |stateAverage Fy φ t0 e s| ≤ L ∧ |timeAverage Ft φ t0 e s| ≤ M := by
  obtain ⟨L,M,hL,hM,hbounds⟩ := Continuity.partial_bounds h
  refine ⟨L,M,hL,hM,?_⟩
  intro e hv s hs
  constructor
  · have hb := average_sub_const_bound (slice_continuous
      (f := fun x θ => Fy x (segmentPoint (φ x t0) (φ x (t0+e)) θ) (t0+e))
      (state_integrand_continuous h hv) s hs) 0 L
      (fun θ hθ => by simpa only [sub_zero] using
        (hbounds _ (state_sample_mem hv s θ hs hθ).1).1)
    simpa only [stateAverage, sub_zero] using hb
  · have hb := average_sub_const_bound (slice_continuous
      (f := fun x θ => Ft x (φ x t0) (segmentPoint t0 (t0+e) θ))
      (time_integrand_continuous h hv) s hs) 0 M
      (fun θ hθ => by simpa only [sub_zero] using
        (hbounds _ (time_sample_mem hv s θ hs hθ).1).2)
    simpa only [timeAverage, sub_zero] using hb
end ParameterDerivativeContract.Averages
namespace ParameterDerivativeContract.Averages
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem initial_quotient_control (b : ℝ → ℝ) (t0 d : ℝ) (hb : HasDerivAt b d t0) :
    ∀ η > 0, ∃ δ > 0, ∀ e : ℝ, e ≠ 0 → |e| < δ → |(b (t0+e)-b t0)/e-d| < η := by
  have ht : Tendsto (fun e : ℝ => (b (t0+e)-b t0)/e) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hb.tendsto_slope_zero
  intro η hη
  obtain ⟨δ,hδ,hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht η hη
  refine ⟨δ,hδ,?_⟩
  intro e he hed
  have hdist : dist e 0 < δ := by simpa only [Real.dist_eq, sub_zero] using hed
  simpa only [Real.dist_eq] using hsmall (by simpa using he) hdist
theorem variational_bound {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ s ∈ spatialInterval, |variationalSolution Fy Ft φ t0 d s| ≤ W := by
  have hw := (c1_variational_of_hypotheses h).2.2.1
  obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  simp only [Real.norm_eq_abs] at hW
  exact ⟨|W|,abs_nonneg W,fun s hs => (hW s hs).trans (le_abs_self W)⟩
theorem error_hasDerivAt {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d e : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d)
    (hv : SamplingValid φ t0 σ ρ l r e) (he : e ≠ 0) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => differenceQuotient φ t0 e q-variationalSolution Fy Ft φ t0 d q)
      (stateAverage Fy φ t0 e s * (differenceQuotient φ t0 e s-variationalSolution Fy Ft φ t0 d s) +
        (stateAverage Fy φ t0 e s-alpha Fy φ t0 s) * variationalSolution Fy Ft φ t0 d s +
        (timeAverage Ft φ t0 e s-beta Ft φ t0 s)) s := by
  have hdq := differenceQuotient_ode h hv he s hs
  have hdw := ((c1_variational_of_hypotheses h).2.2.2.2.1 s ⟨hs.1.le,hs.2.le⟩).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  convert! hdq.sub hdw using 1
  ring
end ParameterDerivativeContract.Averages
namespace ParameterDerivativeContract.Averages
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem c2_of_hypotheses {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    C2UniformDifferenceQuotient Fy Ft φ t0 σ d := by
  intro ε hε
  obtain ⟨L,M,hL0,_hM0,havgBound⟩ := averages_bounds h
  obtain ⟨W,hW0,hwBound⟩ := variational_bound h
  let K := L+1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hLK : L ≤ K := by dsimp [K]; linarith
  let E := Real.exp K
  have hE1 : 1 ≤ E := Real.one_le_exp hK.le
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one hE1
  let η := ε / (4*E)
  have hη : 0 < η := by positivity
  have hgb : gronwallBound η K η 1 ≤ ε/2 := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    simp only [mul_one]
    change η*E+η/K*(E-1) ≤ ε/2
    calc η*E+η/K*(E-1) ≤ η*E+η/K*E := by gcongr; linarith
      _ ≤ η*E+η*E := by gcongr; exact div_le_self hη.le hK1
      _ = ε/2 := by dsimp [η]; field_simp; ring
  have hWden : 0 < W+1 := by linarith
  let γ := η/(W+1)
  have hγ : 0 < γ := div_pos hη hWden
  have hγeq : γ*W+γ = η := by
    dsimp [γ]
    field_simp
  obtain ⟨δa,hδa,hδaσ,hsmallAvg⟩ := averages_uniform h γ hγ
  obtain ⟨δb,hδb,hsmallInitial⟩ := initial_quotient_control b t0 d h.initial_derivative η hη
  refine ⟨min δa δb,lt_min hδa hδb,(min_le_left δa δb).trans_lt hδaσ,?_⟩
  intro e hepos heδ
  have he : e ≠ 0 := abs_pos.mp hepos
  obtain ⟨hv,hsmall⟩ := hsmallAvg e (heδ.trans_le (min_le_left δa δb))
  have hinit : |(b (t0+e)-b t0)/e-d| ≤ η :=
    (hsmallInitial e he (heδ.trans_le (min_le_right δa δb))).le
  obtain ⟨hα,hβ⟩ := variational_coefficients_continuous h
  have hwc := (c1_variational_of_hypotheses h).2.2.1
  have hw0 := (c1_variational_of_hypotheses h).2.2.2.1
  have ha := stateAverage_continuous h hv
  have hk := timeAverage_continuous h hv
  have hq := differenceQuotient_continuous h hv
  let w : ℝ → ℝ := variationalSolution Fy Ft φ t0 d
  let q : ℝ → ℝ := differenceQuotient φ t0 e
  let a : ℝ → ℝ := stateAverage Fy φ t0 e
  let k : ℝ → ℝ := timeAverage Ft φ t0 e
  let z : ℝ → ℝ := fun s => q s-w s
  let g : ℝ → ℝ := fun s => a s*z s+(a s-alpha Fy φ t0 s)*w s+(k s-beta Ft φ t0 s)
  have hz : ContinuousOn z (Icc (0 : ℝ) 1) := hq.sub hwc
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
    ((ha.mul hz).add ((ha.sub hα).mul hwc)).add (hk.sub hβ)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt z (g s) s :=
    fun s hs => error_hasDerivAt h hv he s hs
  have hz0 : |z 0| ≤ η := by
    change |differenceQuotient φ t0 e 0-variationalSolution Fy Ft φ t0 d 0| ≤ η
    rw [differenceQuotient_initial h hv,hw0]
    exact hinit
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ K*|z s|+η := by
    intro s hs
    have haL : |a s| ≤ L := (havgBound e hv s hs).1
    have hae : |a s-alpha Fy φ t0 s| ≤ γ := (hsmall s hs).1.le
    have hke : |k s-beta Ft φ t0 s| ≤ γ := (hsmall s hs).2.le
    have hwW : |w s| ≤ W := hwBound s hs
    change |a s*z s+(a s-alpha Fy φ t0 s)*w s+(k s-beta Ft φ t0 s)| ≤ K*|z s|+η
    calc |a s*z s+(a s-alpha Fy φ t0 s)*w s+(k s-beta Ft φ t0 s)|
        ≤ |a s*z s|+|(a s-alpha Fy φ t0 s)*w s|+|k s-beta Ft φ t0 s| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ L*|z s|+γ*W+γ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right haL (abs_nonneg (z s)))
          (mul_le_mul hae hwW (abs_nonneg (w s)) hγ.le)) hke
      _ = L*|z s|+η := by rw [add_assoc,hγeq]
      _ ≤ K*|z s|+η := add_le_add (mul_le_mul_of_nonneg_right hLK (abs_nonneg (z s))) le_rfl
  intro s hs
  have hb := DiplomPhysical.FiniteInterval.gronwall_from_interior hz hg hd hz0 hbound s hs
  have hb' : |z s| ≤ gronwallBound η K η s := by simpa only [sub_zero] using hb
  have hm := (gronwallBound_mono hη.le hη.le hK.le) hs.2
  exact (hb'.trans hm).trans_lt (hgb.trans_lt (half_lt_self hε))
theorem c3_of_c2 {Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {t0 σ d : ℝ}
    (h2 : C2UniformDifferenceQuotient Fy Ft φ t0 σ d) : C3ActualParameterDerivative Fy Ft φ t0 d := by
  intro s hs
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,_hδσ,hsmall⟩ := h2 η hη
  refine ⟨δ,hδ,?_⟩
  intro e he hdist
  have he0 : e ≠ (0 : ℝ) := by simpa using he
  have hval := hsmall e (abs_pos.mpr he0) (by simpa only [Real.dist_eq,sub_zero] using hdist) s hs
  simpa only [Real.dist_eq,smul_eq_mul,div_eq_mul_inv,mul_comm] using hval
theorem c3_of_hypotheses {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {t0 σ ρ l r d : ℝ} (h : Hypotheses F Fy Ft φ b t0 σ ρ l r d) :
    C3ActualParameterDerivative Fy Ft φ t0 d := c3_of_c2 (c2_of_hypotheses h)
theorem target_proved (F Fy Ft : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (t0 σ ρ l r d : ℝ) : Target F Fy Ft φ b t0 σ ρ l r d := by
  intro h
  have h2 := c2_of_hypotheses h
  exact ⟨Continuity.c0_of_hypotheses h,c1_variational_of_hypotheses h,h2,c3_of_c2 h2⟩
end ParameterDerivativeContract.Averages
namespace DiplomPhysical.Pullback
open Set ParameterDerivativeContract
theorem abs_lower_on_relativeTube {a : ℝ × ℝ × ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {t₀ l r : ℝ}
    (ha : ContinuousOn a (spatialInterval ×ˢ (Icc l r ×ˢ Icc (t₀-1) (t₀+1))))
    (hc : ContinuousOn (fun s => ψ s t₀) spatialInterval)
    (hr : ∀ s ∈ spatialInterval, ψ s t₀ ∈ Icc l r)
    (hn : ∀ s ∈ spatialInterval, a (s,ψ s t₀,t₀) ≠ 0) :
    ∃ R > 0, ∃ m > 0, ∀ q ∈ relativeTube ψ t₀ R R l r, m ≤ |a q| := by
  let B := spatialInterval ×ˢ (Icc l r ×ˢ Icc (t₀-1) (t₀+1))
  have hbase (s : ℝ) (hs : s ∈ spatialInterval) : (s,ψ s t₀,t₀) ∈ B :=
    ⟨hs, hr s hs, by constructor <;> linarith⟩
  have hg : ContinuousOn (fun s => |a (s,ψ s t₀,t₀)|) spatialInterval :=
    (ha.comp (continuousOn_id.prodMk (hc.prodMk continuousOn_const)) hbase).abs
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg
  let m := |a (z,ψ z t₀,t₀)| / 2
  have hm : 0 < m := half_pos (abs_pos.mpr (hn z hz))
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp (hB.uniformContinuousOn_of_continuous ha) m hm
  let R := min 1 (δ/2)
  have hR : 0 < R := lt_min one_pos (half_pos hδ)
  have hRδ : R < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨R,hR,m,hm,?_⟩
  rintro ⟨s,y,t⟩ ⟨hs,hy,hyd,htd⟩
  have ht := abs_le.mp (htd.trans (min_le_left _ _))
  have hq : (s,y,t) ∈ B := ⟨hs,hy,by constructor <;> linarith⟩
  have hd : dist (s,y,t) (s,ψ s t₀,t₀) < δ := by
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff] using
      And.intro hδ (And.intro (hyd.trans_lt hRδ) (htd.trans_lt hRδ))
  have hdiff := hu (s,y,t) hq (s,ψ s t₀,t₀) (hbase s hs) hd
  rw [Real.dist_eq] at hdiff
  have htri := abs_sub_abs_le_abs_sub (a (s,ψ s t₀,t₀)) (a (s,y,t))
  rw [abs_sub_comm (a (s,ψ s t₀,t₀))] at htri
  have hlow := hmin hs
  change |a (z,ψ z t₀,t₀)| ≤ |a (s,ψ s t₀,t₀)| at hlow
  dsimp only [m] at hdiff ⊢
  linarith
theorem coeff_continuous_on_box {A : ℝ → ℝ → ℝ → ℝ → ℝ} {b l r t₀ : ℝ}
    {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)} (hx : Continuous x₀)
    (hmap : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (hA : ContinuousOn (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2 0) (Icc l r ×ˢ D)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => A q.2.1 (coordinate b x₀ q.1 q.2.2) q.2.2 0)
      (spatialInterval ×ˢ (Icc l r ×ˢ Icc (t₀-1) (t₀+1))) := by
  apply hA.comp (f := fun q : ℝ × ℝ × ℝ => (q.2.1,coordinate b x₀ q.1 q.2.2,q.2.2))
  · unfold coordinate
    fun_prop
  · exact fun q hq => ⟨hq.2.1,hmap _ hq.1 _⟩
theorem left_denominator_tube {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t₀ : ℝ)
    (hA : ContinuousOn (fun q : ℝ × ℝ × ℝ => P.Am q.1 q.2.1 q.2.2 0)
      (Icc P.stateLo P.stateHi ×ˢ leftClosed P.x0)) :
    ∃ R > 0, ∃ m > 0, ∀ q ∈ relativeTube (solution (-1) P.x0 φm) t₀ R R P.stateLo P.stateHi,
      m ≤ |P.Am q.2.1 (coordinate (-1) P.x0 q.1 q.2.2) q.2.2 0| := by
  have hmap := fun s (hs : s ∈ spatialInterval) t =>
    coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs
  exact abs_lower_on_relativeTube (coeff_continuous_on_box h.geometry.interface_continuous hmap hA)
    (left_slice_continuous h t₀) (fun s hs => left_state_range h s t₀ hs)
    (fun s hs => (h.sign_m (_,t₀) (hmap s hs t₀)).ne')
theorem right_denominator_tube {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (t₀ : ℝ)
    (hA : ContinuousOn (fun q : ℝ × ℝ × ℝ => P.Ap q.1 q.2.1 q.2.2 0)
      (Icc P.stateLo P.stateHi ×ˢ rightClosed P.x0)) :
    ∃ R > 0, ∃ m > 0, ∀ q ∈ relativeTube (solution 1 P.x0 φp) t₀ R R P.stateLo P.stateHi,
      m ≤ |P.Ap q.2.1 (coordinate 1 P.x0 q.1 q.2.2) q.2.2 0| := by
  have hmap := fun s (hs : s ∈ spatialInterval) t =>
    coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs
  exact abs_lower_on_relativeTube (coeff_continuous_on_box h.geometry.interface_continuous hmap hA)
    (right_slice_continuous h t₀) (fun s hs => right_state_range h s t₀ hs)
    (fun s hs => (h.sign_p (_,t₀) (hmap s hs t₀)).ne)
end DiplomPhysical.Pullback
namespace DiplomPhysical.Pullback.FirstJet
open Set ParameterDerivativeContract
def prism (l r : ℝ) : Set Point := spatialInterval ×ˢ (Icc l r ×ˢ univ)
noncomputable def fieldDirection (F : ℝ → ℝ → ℝ → ℝ) (l r : ℝ) (v : Point) (s y t : ℝ) : ℝ :=
  fderivWithin ℝ (fun q : Point => F q.1 q.2.1 q.2.2) (prism l r) (s,y,t) v
def SliceC1 (a : Coeff) (l r : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 1 (fun q : Point => a q.1 q.2.1 q.2.2 0) (Icc l r ×ˢ D)
theorem sliceC1_of_data {a : Coeff} {l r e : ℝ} {D : Set (ℝ × ℝ)} (he : 0 ≤ e)
    (ha : ContDiffOn ℝ 1 (fun q : Point × ℝ => a q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc l r ×ˢ D) ×ˢ Icc 0 e)) : SliceC1 a l r D :=
  ha.comp (f := fun q : Point => (q,(0:ℝ))) (by fun_prop) (fun _ h => ⟨h,le_rfl,he⟩)
theorem field_c1_at {A f : Coeff} {b l r : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 1 x₀) (hmap : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (hA : SliceC1 A l r D) (hf : SliceC1 f l r D) {q : Point} (hq : q ∈ prism l r)
    (hn : A q.2.1 (coordinate b x₀ q.1 q.2.2) q.2.2 0 ≠ 0) :
    ContDiffWithinAt ℝ 1 (fun p : Point => field A f b x₀ p.1 p.2.1 p.2.2) (prism l r) q := by
  let g := fun p : Point => (p.2.1,coordinate b x₀ p.1 p.2.2,p.2.2)
  have hg : ContDiff ℝ 1 g := by unfold g coordinate; fun_prop
  have hm : MapsTo g (prism l r) (Icc l r ×ˢ D) := fun p hp => ⟨hp.2.1,hmap _ hp.1 _⟩
  have hL : ContDiff ℝ 1 (fun p : Point => x₀ p.2.2-b) := by fun_prop
  exact (((hf.comp hg.contDiffOn hm) q hq).neg.div ((hA.comp hg.contDiffOn hm) q hq) hn).mul hL.contDiffAt.contDiffWithinAt
theorem hypotheses_of_field_c1 {F : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    {t₀ R l r d : ℝ} (hlr : l < r) (hR : 0 < R)
    (hc : ∀ t, ContinuousOn (fun s => ψ s t) spatialInterval)
    (ho : ∀ t s, s ∈ Ioo (0:ℝ) 1 → HasDerivAt (fun p => ψ p t) (F s (ψ s t) t) s)
    (hr : ∀ t s, s ∈ spatialInterval → ψ s t ∈ Icc l r)
    (hi : ∀ t, ψ 0 t = u t) (hd : HasDerivAt u d t₀)
    (hF : ∀ q ∈ relativeTube ψ t₀ R R l r, ContDiffWithinAt ℝ 1
      (fun p : Point => F p.1 p.2.1 p.2.2) (prism l r) q) :
    Hypotheses F (fieldDirection F l r (0,1,0)) (fieldDirection F l r (0,0,1)) ψ u t₀ R R l r d := by
  have sub : relativeTube ψ t₀ R R l r ⊆ prism l r := fun _ h => ⟨h.1,h.2.1,trivial⟩
  have hu : UniqueDiffOn ℝ (prism l r) := uniqueDiffOn_Icc_zero_one.prod ((uniqueDiffOn_Icc hlr).prod uniqueDiffOn_univ)
  have hcont (v : Point) : ContinuousOn (fun p : Point => fieldDirection F l r v p.1 p.2.1 p.2.2) (relativeTube ψ t₀ R R l r) := by
    intro q hq
    exact (((hF q hq).continuousWithinAt_fderivWithin hu one_ne_zero (sub hq)).clm_apply (g := fun _ => v) continuousWithinAt_const).mono sub
  have hmem (s y t : ℝ) (hs : s ∈ spatialInterval) (hy : y ∈ Icc l r) (ht : t ∈ parameterInterval t₀ R)
      (h : |y-ψ s t₀| < R) : (s,y,t) ∈ relativeTube ψ t₀ R R l r :=
    ⟨hs,hy,h.le,abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine ⟨hlr,hR,hR,fun t _ => hc t,fun t _ => ho t,fun t _ => hr t,fun t _ => hi t,hd,
    fun q hq => (hF q hq).continuousWithinAt.mono sub,hcont _,hcont _,?_,?_⟩
  · intro s hs t ht y hy h
    have H := ((hF _ (hmem s y t hs hy ht h)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hp : HasDerivAt (fun z : ℝ => (s,z,t)) (0,1,0) y := (hasDerivAt_const y s).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
    have hm : MapsTo (fun z : ℝ => (s,z,t)) (Icc l r) (prism l r) := fun _ hz => ⟨hs,hz,trivial⟩
    exact H.comp_hasDerivWithinAt y hp.hasDerivWithinAt hm
  · intro s hs t ht y hy h
    have H := ((hF _ (hmem s y t hs hy ht h)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hp : HasDerivAt (fun z : ℝ => (s,y,z)) (0,0,1) t := (hasDerivAt_const t s).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    have hm (z : ℝ) : (s,y,z) ∈ prism l r := ⟨hs,hy,trivial⟩
    exact H.comp_hasDerivAt t hp (Filter.Eventually.of_forall hm)
theorem left_physical_hypotheses {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0))
    (hb : ContDiff ℝ 1 P.um) (t₀ : ℝ) :
    let F := field P.Am P.fm (-1) P.x0
    ∃ R > 0, Hypotheses F (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
      (solution (-1) P.x0 φm) P.um t₀ R R P.stateLo P.stateHi (deriv P.um t₀) := by
  obtain ⟨R,hR,m,hm,hbound⟩ := left_denominator_tube h t₀ hA.continuousOn
  refine ⟨R,hR,hypotheses_of_field_c1 (state_interval_nondegenerate h) hR (left_slice_continuous h)
    (fun t s => left_spatial_ode h s t) (fun t s => left_state_range h s t) (left_initial_value h)
    ((hb.differentiable one_ne_zero t₀).hasDerivAt) ?_⟩
  intro q hq
  exact field_c1_at hx (fun s hs t => coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs)
    hA hf ⟨hq.1,hq.2.1,trivial⟩ (abs_pos.mp (hm.trans_le (hbound q hq)))
theorem left_physical_parameter {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0))
    (hb : ContDiff ℝ 1 P.um) (t₀ : ℝ) :
    let F := field P.Am P.fm (-1) P.x0
    C3ActualParameterDerivative (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
      (solution (-1) P.x0 φm) t₀ (deriv P.um t₀) := by
  obtain ⟨_,_,H⟩ := left_physical_hypotheses h hx hA hf hb t₀
  exact Averages.c3_of_hypotheses H
theorem right_physical_hypotheses {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0))
    (hb : ContDiff ℝ 1 P.up) (t₀ : ℝ) :
    let F := field P.Ap P.fp 1 P.x0
    ∃ R > 0, Hypotheses F (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
      (solution 1 P.x0 φp) P.up t₀ R R P.stateLo P.stateHi (deriv P.up t₀) := by
  obtain ⟨R,hR,m,hm,hbound⟩ := right_denominator_tube h t₀ hA.continuousOn
  refine ⟨R,hR,hypotheses_of_field_c1 (state_interval_nondegenerate h) hR (right_slice_continuous h)
    (fun t s => right_spatial_ode h s t) (fun t s => right_state_range h s t) (right_initial_value h)
    ((hb.differentiable one_ne_zero t₀).hasDerivAt) ?_⟩
  intro q hq
  exact field_c1_at hx (fun s hs t => coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs)
    hA hf ⟨hq.1,hq.2.1,trivial⟩ (abs_pos.mp (hm.trans_le (hbound q hq)))
theorem right_physical_parameter {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0))
    (hb : ContDiff ℝ 1 P.up) (t₀ : ℝ) :
    let F := field P.Ap P.fp 1 P.x0
    C3ActualParameterDerivative (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
      (solution 1 P.x0 φp) t₀ (deriv P.up t₀) := by
  obtain ⟨_,_,H⟩ := right_physical_hypotheses h hx hA hf hb t₀
  exact Averages.c3_of_hypotheses H
theorem interface_parameter {b t₀ d : ℝ} {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {Fy Ft : ℝ → ℝ → ℝ → ℝ}
    (h : C3ActualParameterDerivative Fy Ft (solution b x₀ φ) t₀ d) :
    HasDerivAt (fun t => φ (x₀ t) t) (variationalSolution Fy Ft (solution b x₀ φ) t₀ d 1) t₀ := by
  simpa only [solution, coordinate_one] using h 1 ⟨zero_le_one,le_rfl⟩
end DiplomPhysical.Pullback.FirstJet
namespace DiplomPhysical.Pullback.TimeBridge
open Set Filter ParameterDerivativeContract FirstJet
open scoped Topology
theorem moving_sample {ψ : ℝ → ℝ → ℝ} {S w : ℝ → ℝ} {t₀ : ℝ}
    (hs : S t₀ ∈ Ioo (0:ℝ) 1) (hS : ContinuousAt S t₀) (hw : ContinuousOn w spatialInterval)
    (hu : ∀ η > 0, ∃ δ > 0, ∀ e : ℝ, 0 < |e| → |e| < δ → ∀ s ∈ spatialInterval,
      |(ψ s (t₀+e)-ψ s t₀)/e-w s| < η) :
    HasDerivAt (fun t => ψ (S t) t - ψ (S t) t₀) (w (S t₀)) t₀ := by
  have hI : spatialInterval ∈ 𝓝 (S t₀) := Icc_mem_nhds hs.1 hs.2
  have hSI := hS.eventually hI
  have hW := ((hw _ ⟨hs.1.le,hs.2.le⟩).continuousAt hI).comp hS
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hu'⟩ := hu (η/2) (half_pos hη)
  have hev : ∀ᶠ t in 𝓝 t₀, S t ∈ spatialInterval ∧ dist (w (S t)) (w (S t₀)) < η/2 :=
    hSI.and (hW.eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  intro e he hd
  have he' : e ≠ 0 := by simpa using he
  have hed : |e| < min r δ := by simpa only [Real.dist_eq,sub_zero] using hd
  obtain ⟨hsm,hwm⟩ := hr' (y := t₀+e) (by simpa [Real.dist_eq] using (hed.trans_le (min_le_left _ _)))
  have h1 := hu' e (abs_pos.mpr he') (hed.trans_le (min_le_right _ _)) _ hsm
  have h2 := dist_triangle ((ψ (S (t₀+e)) (t₀+e)-ψ (S (t₀+e)) t₀)/e) (w (S (t₀+e))) (w (S t₀))
  rw [Real.dist_eq] at hwm
  simp only [Real.dist_eq] at h2
  have H := lt_of_le_of_lt h2 (lt_of_lt_of_le (add_lt_add h1 hwm) (by linarith : η/2 + η/2 ≤ η))
  simpa only [sub_self,sub_zero,Real.dist_eq,smul_eq_mul,div_eq_mul_inv,mul_comm] using H
theorem along_path {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u S : ℝ → ℝ}
    {t₀ σ ρ l r d v : ℝ} (h : Hypotheses F Fy Ft ψ u t₀ σ ρ l r d)
    (hs : S t₀ ∈ Ioo (0:ℝ) 1) (hS : HasDerivAt S v t₀) :
    HasDerivAt (fun t => ψ (S t) t) (variationalSolution Fy Ft ψ t₀ d (S t₀) + F (S t₀) (ψ (S t₀) t₀) t₀ * v) t₀ := by
  have h2 := Averages.c2_of_hypotheses h
  have hp := moving_sample (ψ := ψ) hs hS.continuousAt (c1_variational_of_hypotheses h).2.2.1 (by
    intro η hη; obtain ⟨δ,hδ,_,hsmall⟩ := h2 η hη; exact ⟨δ,hδ,hsmall⟩)
  have ht : t₀ ∈ parameterInterval t₀ σ := ⟨by linarith [h.parameter_radius_pos], by linarith [h.parameter_radius_pos]⟩
  have hx := (h.slices_ode t₀ ht _ hs).comp t₀ hS
  have hsum := hp.add hx
  change HasDerivAt (fun t => (ψ (S t) t - ψ (S t) t₀) + ψ (S t) t₀) _ t₀ at hsum
  simpa only [sub_add_cancel] using hsum
noncomputable def inverseCoord (b x : ℝ) (x₀ : ℝ → ℝ) (t : ℝ) := (x-b)/(x₀ t-b)
theorem fixed_x_of_hypotheses {φ : ℝ → ℝ → ℝ} {x₀ u : ℝ → ℝ}
    {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {b x t₀ σ ρ l r d v : ℝ}
    (H : Hypotheses F Fy Ft (solution b x₀ φ) u t₀ σ ρ l r d)
    (hx : HasDerivAt x₀ v t₀) (hn : ∀ t, x₀ t - b ≠ 0)
    (hs : inverseCoord b x x₀ t₀ ∈ Ioo (0:ℝ) 1) :
    let s := inverseCoord b x x₀ t₀
    HasDerivAt (fun t => φ x t) (variationalSolution Fy Ft (solution b x₀ φ) t₀ d s - F s (φ x t₀) t₀ * (s*v/(x₀ t₀-b))) t₀ := by
  let S := inverseCoord b x x₀
  have hS : HasDerivAt S (-(S t₀*v/(x₀ t₀-b))) t₀ := by
    convert! (hasDerivAt_const t₀ (x-b)).div (hx.sub_const b) (hn t₀) using 1
    simp [S,inverseCoord,div_eq_mul_inv,pow_two,mul_comm,mul_left_comm,mul_assoc]
  have he (t : ℝ) : solution b x₀ φ (inverseCoord b x x₀ t) t = φ x t := by
    simp [inverseCoord,solution,coordinate,div_mul_cancel₀ _ (hn t)]
  simpa only [he,mul_neg,← sub_eq_add_neg] using along_path H hs hS
theorem left_fixed_x_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0))
    (hb : ContDiff ℝ 1 P.um) (x t₀ : ℝ) (hpos : x ∈ Ioo (-1) (P.x0 t₀)) :
    let F := field P.Am P.fm (-1) P.x0
    let s := inverseCoord (-1) x P.x0 t₀
    HasDerivAt (fun t => φm x t)
      (variationalSolution (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
        (solution (-1) P.x0 φm) t₀ (deriv P.um t₀) s - F s (φm x t₀) t₀ * (s*deriv P.x0 t₀/(P.x0 t₀-(-1)))) t₀ := by
  obtain ⟨_,_,H⟩ := left_physical_hypotheses h hx hA hf hb t₀
  apply fixed_x_of_hypotheses H (hx.differentiable one_ne_zero t₀).hasDerivAt
  · exact fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne'
  · unfold inverseCoord
    have hL := sub_pos.mpr (h.geometry.interface_inside t₀).1
    exact ⟨div_pos (sub_pos.mpr hpos.1) hL, (div_lt_one hL).mpr (sub_lt_sub_right hpos.2 _)⟩
theorem right_fixed_x_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0))
    (hb : ContDiff ℝ 1 P.up) (x t₀ : ℝ) (hpos : x ∈ Ioo (P.x0 t₀) 1) :
    let F := field P.Ap P.fp 1 P.x0
    let s := inverseCoord 1 x P.x0 t₀
    HasDerivAt (fun t => φp x t)
      (variationalSolution (fieldDirection F P.stateLo P.stateHi (0,1,0)) (fieldDirection F P.stateLo P.stateHi (0,0,1))
        (solution 1 P.x0 φp) t₀ (deriv P.up t₀) s - F s (φp x t₀) t₀ * (s*deriv P.x0 t₀/(P.x0 t₀-1))) t₀ := by
  obtain ⟨_,_,H⟩ := right_physical_hypotheses h hx hA hf hb t₀
  apply fixed_x_of_hypotheses H (hx.differentiable one_ne_zero t₀).hasDerivAt
  · exact fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne
  · unfold inverseCoord
    have hL := sub_neg.mpr (h.geometry.interface_inside t₀).2
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hpos.2) hL, (div_lt_one_of_neg hL).mpr (sub_lt_sub_right hpos.1 _)⟩
end DiplomPhysical.Pullback.TimeBridge
namespace DiplomPhysical.Pullback.JointVariation
open Set Filter ParameterDerivativeContract FirstJet MeasureTheory
open scoped Topology intervalIntegral
abbrev strip : Set (ℝ × ℝ) := spatialInterval ×ˢ univ
variable {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
def LocalFamily (F Fy Ft : ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (u d : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ t, ∃ R > 0, Hypotheses F Fy Ft ψ u t R R l r (d t)
theorem solution_joint (fam : LocalFamily F Fy Ft ψ u d l r) : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) strip := by
  rintro ⟨s,t⟩ hp
  obtain ⟨R,hR,H⟩ := fam t
  have ht : t ∈ parameterInterval t R := ⟨by linarith, by linarith⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hpar⟩ := Continuity.c0_of_hypotheses H (ε/2) (half_pos hε)
  obtain ⟨k,hk,hsp⟩ := Metric.continuousWithinAt_iff.mp (H.slices_continuous t ht s hp.1) (ε/2) (half_pos hε)
  refine ⟨min R (min δ k), lt_min hR (lt_min hδ hk), ?_⟩
  rintro ⟨a,b⟩ hq hd
  change max (dist a s) (dist b t) < _ at hd
  have hd' := max_lt_iff.mp hd
  have hb : |b-t| < R := (hd'.2.trans_le (min_le_left _ _) : dist b t < R)
  have hbt : b ∈ parameterInterval t R := ⟨by linarith [(abs_lt.mp hb).1],by linarith [(abs_lt.mp hb).2]⟩
  have h1 := hpar b hbt (hd'.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) a hq.1
  have h2 := hsp hq.1 (hd'.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact (dist_triangle (ψ a b) (ψ a t) (ψ s t)).trans_lt ((add_lt_add h1 h2).trans_le (by linarith))
theorem along_graph {G : ℝ → ℝ → ℝ → ℝ} (fam : LocalFamily F Fy Ft ψ u d l r)
    (hg : ∀ t R, Hypotheses F Fy Ft ψ u t R R l r (d t) →
      ContinuousOn (fun q : Point => G q.1 q.2.1 q.2.2) (relativeTube ψ t R R l r)) :
    ContinuousOn (fun p : ℝ × ℝ => G p.1 (ψ p.1 p.2) p.2) strip := by
  rintro ⟨s,t⟩ hp
  obtain ⟨R,hR,H⟩ := fam t
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hc : ContinuousOn g strip := continuous_fst.continuousOn.prodMk ((solution_joint fam).prodMk continuous_snd.continuousOn)
  obtain ⟨δ,hδ,hδR,hnear⟩ := Continuity.nearby_tube_window H
  have hev : ∀ᶠ p in 𝓝[strip] (s,t), p ∈ strip ∧ dist p.2 t < δ :=
    (show ∀ᶠ p in 𝓝[strip] (s,t), p ∈ strip from self_mem_nhdsWithin).and ((continuous_snd.continuousAt.continuousWithinAt : ContinuousWithinAt Prod.snd strip (s,t)).eventually (Metric.ball_mem_nhds t hδ))
  have hmap : Tendsto g (𝓝[strip] (s,t)) (𝓝[relativeTube ψ t R R l r] (g (s,t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc _ hp,?_⟩
    filter_upwards [hev] with p ha
    obtain ⟨ht,hclose⟩ := hnear (p.2-t) ha.2
    rw [add_sub_cancel] at ht hclose
    exact ⟨ha.1.1,H.state_range _ ht _ ha.1.1,(hclose _ ha.1.1).le.trans (half_le_self hR.le),ha.2.le.trans hδR.le⟩
  exact ((hg t R H _ (reference_mem_tube H s hp.1)).tendsto.comp hmap)
theorem strip_primitive {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) strip) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ q in (0:ℝ)..p.1, f q p.2) strip := by
  let g := fun t q : ℝ => f (projIcc 0 1 zero_le_one q) t
  have hg : Continuous (Function.uncurry g) := hf.comp_continuous
    (f := fun p : ℝ × ℝ => ((projIcc 0 1 zero_le_one p.2 : ℝ),p.1))
    ((continuous_subtype_val.comp ((continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd)).prodMk continuous_fst)
    (fun p => ⟨(projIcc 0 1 zero_le_one p.2).property,trivial⟩)
  have hi := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hg
  apply (hi.comp (continuous_snd.prodMk continuous_fst)).continuousOn.congr
  rintro ⟨s,t⟩ hp
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hp.1.1] at hq
  simp only [projIcc_of_mem zero_le_one (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans hp.1.2⟩)]
theorem variation_joint (fam : LocalFamily F Fy Ft ψ u d l r) (hd : Continuous d) :
    ContinuousOn (fun p : ℝ × ℝ => variationalSolution Fy Ft ψ p.2 (d p.2) p.1) strip := by
  have hα := along_graph fam (G := Fy) (fun _ _ H => H.state_partial_continuous)
  have hβ := along_graph fam (G := Ft) (fun _ _ H => H.parameter_partial_continuous)
  have hE : ContinuousOn (fun p : ℝ × ℝ => integratingFactor Fy ψ p.2 p.1) strip :=
    Real.continuous_exp.comp_continuousOn (strip_primitive (f := fun s t => alpha Fy ψ t s) hα)
  have hdiv := hβ.div hE (fun p _ => (Real.exp_pos _).ne')
  exact hE.mul ((hd.comp continuous_snd).continuousOn.add (strip_primitive (f := fun s t => beta Ft ψ t s / integratingFactor Fy ψ t s) hdiv))
theorem actual_dt_joint (fam : LocalFamily F Fy Ft ψ u d l r) (hd : Continuous d) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) strip := by
  apply (variation_joint fam hd).congr
  intro p hp
  obtain ⟨_,_,H⟩ := fam p.2
  exact (Averages.c3_of_hypotheses H _ hp.1).deriv
theorem left_dt_joint {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 1 P.um) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (solution (-1) P.x0 φm p.1) p.2) strip :=
  actual_dt_joint (left_physical_hypotheses h hx hA hf hb) hb.continuous_deriv_one
theorem right_dt_joint {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedOnSides P φm φp) (hx : ContDiff ℝ 1 P.x0)
    (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 1 P.up) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (solution 1 P.x0 φp p.1) p.2) strip :=
  actual_dt_joint (right_physical_hypotheses h hx hA hf hb) hb.continuous_deriv_one
end DiplomPhysical.Pullback.JointVariation
namespace DiplomPhysical.Pullback.JointCOne
open Set Filter ParameterDerivativeContract FirstJet JointVariation
open scoped Topology
variable {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
theorem spatial_on_closed (fam : LocalFamily F Fy Ft ψ u d l r) (s t : ℝ) (hs : s ∈ spatialInterval) :
    HasDerivWithinAt (fun q => ψ q t) (F s (ψ s t) t) spatialInterval s := by
  obtain ⟨R,hR,H⟩ := fam t
  have ht : t ∈ parameterInterval t R := ⟨by linarith,by linarith⟩
  have hg := along_graph fam (G := F) (fun _ _ h => h.field_continuous)
  exact FiniteInterval.within_derivative_of_interior (H.slices_continuous t ht)
    (hg.comp (f := fun q => (q,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)) (H.slices_ode t ht) s hs
theorem pullback_c1 (fam : LocalFamily F Fy Ft ψ u d l r) (hd : Continuous d) :
    ContDiffOn ℝ 1 (Function.uncurry ψ) strip := by
  let O : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ univ
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have sub : O ⊆ strip := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,trivial⟩
  have hcl : closure O = strip := by simp only [O,strip,spatialInterval,closure_prod_eq,closure_Ioo zero_ne_one,closure_univ]
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let A := fun s t => T (F s (ψ s t) t)
  let B := fun s t => T (deriv (ψ s) t)
  let L := fun p : ℝ × ℝ => (A p.1 p.2).coprod (B p.1 p.2)
  have ha : ContinuousOn (Function.uncurry A) strip := T.continuous.comp_continuousOn (along_graph fam (G := F) (fun _ _ h => h.field_continuous))
  have hb : ContinuousOn (Function.uncurry B) strip := T.continuous.comp_continuousOn (actual_dt_joint fam hd)
  have hL : ContinuousOn L strip := ha.continuousLinearMapCoprod hb
  have hInt (p : ℝ × ℝ) (hp : p ∈ O) : HasFDerivAt (Function.uncurry ψ) (L p) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f₁ := A) (f₂ := B)
    · filter_upwards [ho.mem_nhds hp] with q hq
      exact ((spatial_on_closed fam q.1 q.2 (sub hq).1).hasDerivAt (Icc_mem_nhds hq.1.1 hq.1.2)).hasFDerivAt
    · filter_upwards [ho.mem_nhds hp] with q hq
      obtain ⟨_,_,H⟩ := fam q.2
      exact (Averages.c3_of_hypotheses H _ (sub hq).1).differentiableAt.hasDerivAt.hasFDerivAt
    · exact ((ha.mono sub) p hp).continuousAt (ho.mem_nhds hp)
    · exact ((hb.mono sub) p hp).continuousAt (ho.mem_nhds hp)
  have hU : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hU).2
  refine ⟨by simp, L, contDiffOn_zero.mpr hL, ?_⟩
  intro p hp
  rw [← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv (fun q hq => (hInt q hq).differentiableAt.differentiableWithinAt) ((convex_Ioo (0:ℝ) 1).prod (convex_univ : Convex ℝ (univ : Set ℝ))) ho
  · intro q hq; exact ((solution_joint fam) q (hcl ▸ hq)).mono sub
  · exact ((hL p hp).mono sub).tendsto.congr' (eventually_nhdsWithin_of_forall (fun q hq => (hInt q hq).fderiv.symm))
theorem physical_of_strip {b : ℝ} {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hc : ContDiffOn ℝ 1 (Function.uncurry (solution b x₀ φ)) strip) (hx : ContDiff ℝ 1 x₀)
    (hn : ∀ t, x₀ t - b ≠ 0) (hm : ∀ p ∈ D, TimeBridge.inverseCoord b p.1 x₀ p.2 ∈ spatialInterval) :
    ContDiffOn ℝ 1 (Function.uncurry φ) D := by
  let g := fun p : ℝ × ℝ => (TimeBridge.inverseCoord b p.1 x₀ p.2,p.2)
  have hg : ContDiff ℝ 1 g := by
    unfold g TimeBridge.inverseCoord
    exact ((contDiff_fst.sub contDiff_const).div ((hx.comp contDiff_snd).sub contDiff_const) (fun p => hn p.2)).prodMk contDiff_snd
  apply (hc.comp hg.contDiffOn (fun p hp => ⟨hm p hp,trivial⟩)).congr
  intro p _
  simp [Function.uncurry,g,solution,TimeBridge.inverseCoord,coordinate,div_mul_cancel₀ _ (hn p.2)]
theorem left_physical_c1 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 1 P.x0) (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 1 P.um) :
    ContDiffOn ℝ 1 (Function.uncurry φm) (leftClosed P.x0) := by
  apply physical_of_strip (pullback_c1 (left_physical_hypotheses h hx hA hf hb) hb.continuous_deriv_one) hx
  · exact fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne'
  · intro p hp
    have hL := sub_pos.mpr (h.geometry.interface_inside p.2).1
    exact ⟨div_nonneg (sub_nonneg.mpr hp.1) hL.le, (div_le_one hL).mpr (sub_le_sub_right hp.2 _)⟩
theorem right_physical_c1 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 1 P.x0) (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 1 P.up) :
    ContDiffOn ℝ 1 (Function.uncurry φp) (rightClosed P.x0) := by
  apply physical_of_strip (pullback_c1 (right_physical_hypotheses h hx hA hf hb) hb.continuous_deriv_one) hx
  · exact fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne
  · intro p hp
    have hL := sub_neg.mpr (h.geometry.interface_inside p.2).2
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hp.2) hL.le, (div_le_one_of_neg hL).mpr (sub_le_sub_right hp.1 _)⟩
end DiplomPhysical.Pullback.JointCOne
namespace DiplomPhysical.Pullback.SecondCoefficients
open Set FirstJet JointVariation ParameterDerivativeContract
open scoped ContDiff
def SliceC2 (a : Coeff) (l r : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (fun q : Point => a q.1 q.2.1 q.2.2 0) (Icc l r ×ˢ D)
theorem sliceC2_of_data {a : Coeff} {l r e : ℝ} {D : Set (ℝ × ℝ)} (he : 0 ≤ e)
    (ha : ContDiffOn ℝ 2 (fun q : Point × ℝ => a q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc l r ×ˢ D) ×ˢ Icc 0 e)) : SliceC2 a l r D :=
  ha.comp (f := fun q : Point => (q,(0:ℝ))) (by fun_prop) (fun _ h => ⟨h,le_rfl,he⟩)
theorem field_c2_at {A f : Coeff} {b l r : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 2 x₀) (hmap : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (hA : SliceC2 A l r D) (hf : SliceC2 f l r D) {q : Point} (hq : q ∈ prism l r)
    (hn : A q.2.1 (coordinate b x₀ q.1 q.2.2) q.2.2 0 ≠ 0) :
    ContDiffWithinAt ℝ 2 (fun p : Point => field A f b x₀ p.1 p.2.1 p.2.2) (prism l r) q := by
  let g := fun p : Point => (p.2.1,coordinate b x₀ p.1 p.2.2,p.2.2)
  have hg : ContDiff ℝ 2 g := by unfold g coordinate; fun_prop
  have hm : MapsTo g (prism l r) (Icc l r ×ˢ D) := fun p hp => ⟨hp.2.1,hmap _ hp.1 _⟩
  have hL : ContDiff ℝ 2 (fun p : Point => x₀ p.2.2-b) := by fun_prop
  exact (((hf.comp hg.contDiffOn hm) q hq).neg.div ((hA.comp hg.contDiffOn hm) q hq) hn).mul hL.contDiffAt.contDiffWithinAt
theorem direction_graph_c1 {F : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hc : ContDiffOn ℝ 1 (Function.uncurry ψ) strip)
    (hr : ∀ p ∈ strip, ψ p.1 p.2 ∈ Icc l r)
    (hF : ∀ p ∈ strip, ContDiffWithinAt ℝ 2 (fun q : Point => F q.1 q.2.1 q.2.2) (prism l r) (p.1,ψ p.1 p.2,p.2)) (v : Point) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => fieldDirection F l r v p.1 (ψ p.1 p.2) p.2) strip := by
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 1 g strip := contDiffOn_fst.prodMk (hc.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism l r) := fun p hp => ⟨hp.1,hr p hp,trivial⟩
  have hu : UniqueDiffOn ℝ (prism l r) := uniqueDiffOn_Icc_zero_one.prod ((uniqueDiffOn_Icc hlr).prod uniqueDiffOn_univ)
  intro p hp
  exact ((hF p hp).fderivWithin_right_apply (k := fun _ => v) contDiffWithinAt_const hu (by norm_num) (hm hp)).comp p (hg p hp) hm
theorem left_direction_c1 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC2 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 1 P.um) (v : Point) :
    let F := field P.Am P.fm (-1) P.x0
    let ψ := solution (-1) P.x0 φm
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => fieldDirection F P.stateLo P.stateHi v p.1 (ψ p.1 p.2) p.2) strip := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hψ := JointCOne.pullback_c1 (left_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb) hb.continuous_deriv_one
  have hm := fun s (hs : s ∈ spatialInterval) t => coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs
  apply direction_graph_c1 (state_interval_nondegenerate h) hψ (fun p hp => left_state_range h p.1 p.2 hp.1)
  intro p hp
  exact field_c2_at hx hm hA hf ⟨hp.1,left_state_range h p.1 p.2 hp.1,trivial⟩ (h.sign_m (_,p.2) (hm _ hp.1 _)).ne'
theorem right_direction_c1 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC2 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 1 P.up) (v : Point) :
    let F := field P.Ap P.fp 1 P.x0
    let ψ := solution 1 P.x0 φp
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => fieldDirection F P.stateLo P.stateHi v p.1 (ψ p.1 p.2) p.2) strip := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hψ := JointCOne.pullback_c1 (right_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb) hb.continuous_deriv_one
  have hm := fun s (hs : s ∈ spatialInterval) t => coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs
  apply direction_graph_c1 (state_interval_nondegenerate h) hψ (fun p hp => right_state_range h p.1 p.2 hp.1)
  intro p hp
  exact field_c2_at hx hm hA hf ⟨hp.1,right_state_range h p.1 p.2 hp.1,trivial⟩ (h.sign_p (coordinate 1 P.x0 p.1 p.2,p.2) (hm p.1 hp.1 p.2)).ne
end DiplomPhysical.Pullback.SecondCoefficients
namespace DiplomPhysical.Pullback.VariationTime
open Set Filter MeasureTheory ParameterDerivativeContract FirstJet JointVariation SecondCoefficients
open scoped Topology intervalIntegral ContDiff
structure TimeRegular (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry f) strip
  actual : ∀ s ∈ spatialInterval, ∀ t, DifferentiableAt ℝ (f s) t
  dt : ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) strip
theorem of_witness {f g : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry f) strip)
    (hg : ContinuousOn (Function.uncurry g) strip) (h : ∀ s ∈ spatialInterval, ∀ t, HasDerivAt (f s) (g s t) t) : TimeRegular f :=
  ⟨hc,fun s hs t => (h s hs t).differentiableAt,hg.congr (fun _ hp => (h _ hp.1 _).deriv)⟩
theorem of_strip_c1 {f : ℝ → ℝ → ℝ} (h : ContDiffOn ℝ 1 (Function.uncurry f) strip) : TimeRegular f := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  apply of_witness (g := fun s t => fderivWithin ℝ (Function.uncurry f) strip (s,t) (0,1)) h.continuousOn
  · intro p hp
    exact ((h p hp).continuousWithinAt_fderivWithin hu one_ne_zero hp).clm_apply continuousWithinAt_const
  · intro s hs t
    have H := ((h.differentiableOn one_ne_zero) (s,t) ⟨hs,trivial⟩).hasFDerivWithinAt
    have hc : HasDerivAt (fun z : ℝ => (s,z)) (0,1) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact H.comp_hasDerivAt t hc (Eventually.of_forall (fun z => (show (s,z) ∈ strip from ⟨hs,trivial⟩)))
theorem primitive_time {f : ℝ → ℝ → ℝ} (h : TimeRegular f) : TimeRegular (fun s t => ∫ q in (0:ℝ)..s, f q t) := by
  let c := fun q : ℝ => (projIcc 0 1 zero_le_one q : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1)))
  have hm (q : ℝ) : c q ∈ spatialInterval := (projIcc 0 1 zero_le_one q).property
  have heq {s : ℝ} (hs : s ∈ spatialInterval) (g : ℝ → ℝ) : (∫ q in (0:ℝ)..s, g (c q)) = ∫ q in (0:ℝ)..s, g q := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hs.1] at hq
    simp only [c,projIcc_of_mem zero_le_one (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans hs.2⟩)]
  apply of_witness (f := fun s t => ∫ q in (0:ℝ)..s, f q t) (g := fun s t => ∫ q in (0:ℝ)..s, deriv (f q) t) (strip_primitive h.cont) (strip_primitive h.dt)
  intro s hs t
  have H := DiplomEngine.FirstOrderGeneral.integral_hasDerivAt_of_continuous_partial
    (fun q t => f (c q) t) (fun q t => deriv (f (c q)) t)
    (h.cont.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hm p.1,trivial⟩))
    (h.dt.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hm p.1,trivial⟩))
    (fun q z => (h.actual _ (hm q) z).hasDerivAt) 0 s t
  have eqf : (fun z => ∫ q in (0:ℝ)..s, f (c q) z) = (fun z => ∫ q in (0:ℝ)..s, f q z) := funext (fun z => heq hs (fun q => f q z))
  rw [eqf,heq hs (fun q => deriv (f q) t)] at H
  exact H
theorem variation_time {Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (ha : TimeRegular (fun s t => alpha Fy ψ t s)) (hb : TimeRegular (fun s t => beta Ft ψ t s))
    (hd : ContDiff ℝ 1 d) : TimeRegular (fun s t => variationalSolution Fy Ft ψ t (d t) s) := by
  let E := fun s t => integratingFactor Fy ψ t s
  have hi := primitive_time ha
  have hE : TimeRegular E := by
    apply of_witness (g := fun s t => E s t * deriv (fun z => ∫ q in (0:ℝ)..s, alpha Fy ψ z q) t)
    · exact Real.continuous_exp.comp_continuousOn hi.cont
    · exact (Real.continuous_exp.comp_continuousOn hi.cont).mul hi.dt
    · intro s hs t; exact (hi.actual s hs t).hasDerivAt.exp
  have hn (s t : ℝ) : E s t ≠ 0 := (Real.exp_pos _).ne'
  have hQ : TimeRegular (fun s t => beta Ft ψ t s / E s t) := by
    apply of_witness (f := fun s t => beta Ft ψ t s / E s t) (g := fun s t => (deriv (fun z => beta Ft ψ z s) t * E s t - beta Ft ψ t s * deriv (E s) t) / E s t ^ 2) (hb.cont.div hE.cont (fun p _ => hn p.1 p.2))
      (by
        apply (((hb.dt.mul hE.cont).sub (hb.cont.mul hE.dt)).div (hE.cont.pow 2) (fun p _ => pow_ne_zero _ (hn p.1 p.2))).congr
        intro p _
        simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rfl)
    intro s hs t; exact (hb.actual s hs t).hasDerivAt.div (hE.actual s hs t).hasDerivAt (hn s t)
  let J := fun s t => ∫ q in (0:ℝ)..s, beta Ft ψ t q / E q t
  have hJ : TimeRegular J := primitive_time hQ
  have hsum := (hd.continuous.comp continuous_snd).continuousOn.add hJ.cont
  have hsum' := (hd.continuous_deriv_one.comp continuous_snd).continuousOn.add hJ.dt
  apply of_witness (f := fun s t => variationalSolution Fy Ft ψ t (d t) s) (g := fun s t => deriv (E s) t * (d t + J s t) + E s t * (deriv d t + deriv (J s) t)) (hE.cont.mul hsum) ((hE.dt.mul hsum).add (hE.cont.mul hsum'))
  intro s hs t
  exact (hE.actual s hs t).hasDerivAt.mul (((hd.differentiable one_ne_zero t).hasDerivAt).add (hJ.actual s hs t).hasDerivAt)
theorem second_time {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
    (fam : LocalFamily F Fy Ft ψ u d l r) (ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alpha Fy ψ p.2 p.1) strip)
    (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => beta Ft ψ p.2 p.1) strip) (hd : ContDiff ℝ 1 d) :
    TimeRegular (fun s => deriv (ψ s)) := by
  have hw := variation_time (of_strip_c1 (f := fun s t => alpha Fy ψ t s) ha) (of_strip_c1 (f := fun s t => beta Ft ψ t s) hb) hd
  have he (s : ℝ) (hs : s ∈ spatialInterval) : deriv (ψ s) = (fun t => variationalSolution Fy Ft ψ t (d t) s) := by
    funext t
    obtain ⟨_,_,H⟩ := fam t
    exact (Averages.c3_of_hypotheses H s hs).deriv
  refine ⟨actual_dt_joint fam hd.continuous,fun s hs t => ?_,hw.dt.congr (fun p hp => ?_)⟩
  · rw [he s hs]; exact hw.actual _ hs _
  · rw [he p.1 hp.1]
theorem left_second_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC2 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 2 P.um) :
    TimeRegular (fun s => deriv (solution (-1) P.x0 φm s)) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hb1 := hb.of_le h12
  exact second_time (left_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb1)
    (left_direction_c1 h hx hA hf hb1 (0,1,0)) (left_direction_c1 h hx hA hf hb1 (0,0,1)) (ContDiff.deriv' (n := 1) (hb.of_le (by norm_num)))
theorem right_second_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC2 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 2 P.up) :
    TimeRegular (fun s => deriv (solution 1 P.x0 φp s)) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hb1 := hb.of_le h12
  exact second_time (right_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb1)
    (right_direction_c1 h hx hA hf hb1 (0,1,0)) (right_direction_c1 h hx hA hf hb1 (0,0,1)) (ContDiff.deriv' (n := 1) (hb.of_le (by norm_num)))
end DiplomPhysical.Pullback.VariationTime
