import SingularPerturbation.Core
import SingularPerturbation.HalfLine
import SingularPerturbation.Physical
import SingularPerturbation.Range

open Set Classical MeasureTheory
open scoped Topology intervalIntegral
namespace Diplom
def Omega : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
def OmegaBar : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
def OmegaMinus (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 < x0 p.2} ∩ Omega
def OmegaPlus (x0 : ℝ → ℝ) : Set (ℝ × ℝ) := {p | x0 p.2 < p.1} ∩ Omega
theorem OmegaMinus_subset_Omega (x0 : ℝ → ℝ) : OmegaMinus x0 ⊆ Omega :=
  inter_subset_right
theorem OmegaPlus_subset_Omega (x0 : ℝ → ℝ) : OmegaPlus x0 ⊆ Omega :=
  inter_subset_right
noncomputable def xi (x0 : ℝ → ℝ) (x t ε : ℝ) : ℝ := (x - x0 t) / ε
def TPeriodic (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop := ∀ x t, u x (t + T) = u x t
noncomputable def ux (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => u y t) x
noncomputable def uxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => ux u y t) x
noncomputable def ut (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s => u x s) t
def PDEHoldsOn (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S,
    ε * (uxx u p.1 p.2 - ut u p.1 p.2)
      = A (u p.1 p.2) p.1 p.2 ε * ux u p.1 p.2
        + f (u p.1 p.2) p.1 p.2 ε
noncomputable def pieced (Fminus Fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (u x t ε : ℝ) : ℝ :=
  if x < x0 t then Fminus u x t ε else Fplus u x t ε
structure IsClassicalSolution (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T u
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar
  c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2) Omega
  c2_minus : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (OmegaMinus x0)
  c2_plus : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (OmegaPlus x0)
  eq_minus : PDEHoldsOn A f ε u (OmegaMinus x0)
  eq_plus : PDEHoldsOn A f ε u (OmegaPlus x0)
  bc_minus : ∀ t, u (-1) t = uMinus t
  bc_plus : ∀ t, u 1 t = uPlus t
noncomputable def Ux (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  deriv (fun y => U y t ε) x
noncomputable def Uxx (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  deriv (fun y => Ux U ε y t) x
noncomputable def Ut (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  deriv (fun s => U x s ε) t
structure IsNthOrderAsymptotic (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop where
  periodic : ∀ x t ε, U x (t + T) ε = U x t ε
  continuous : ∃ εc > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) εc,
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ε) OmegaBar
  smooth_minus : ∀ ε, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2 ε) (OmegaMinus x0)
  smooth_plus : ∀ ε, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2 ε) (OmegaPlus x0)
  residual : ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
    ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      |ε * (Uxx U ε p.1 p.2 - Ut U ε p.1 p.2)
        - A (U p.1 p.2 ε) p.1 p.2 ε * Ux U ε p.1 p.2
        - f (U p.1 p.2 ε) p.1 p.2 ε| ≤ Cr * ε ^ n
  boundary : ∃ εb > (0 : ℝ), ∃ Cb > (0 : ℝ),
    ∀ ε ∈ Ioo (0 : ℝ) εb, ∀ t,
      |U (-1) t ε - uMinus t| ≤ Cb * ε ^ (n + 1) ∧
      |U 1 t ε - uPlus t| ≤ Cb * ε ^ (n + 1)
def Theorem1Statement (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∃ u : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
        |u x t - U x t ε| < C * ε ^ (n + 1)
theorem statement_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
namespace DiplomExample
noncomputable def phiMinus (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  u t * Real.exp (-(x + 1) / 4)
noncomputable def phiPlus (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u t - 4) * Real.exp ((x - 1) / 50) + 4
lemma phiMinus_solves_reduced (u : ℝ → ℝ) (x t : ℝ) :
    4 * deriv (fun y : ℝ => phiMinus u y t) x + phiMinus u x t = 0 := by
  have hinner : HasDerivAt (fun y : ℝ => -(y + 1) / 4) (-(1 / 4)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt (fun y : ℝ => -(y + 1)) (-1) x := h1.neg
    simpa only [neg_div] using h2.div_const 4
  have hbase : HasDerivAt (fun y : ℝ => Real.exp (-(y + 1) / 4))
      (Real.exp (-(x + 1) / 4) * (-(1 / 4))) x := hinner.exp
  have hterm : HasDerivAt (fun y : ℝ => u t * Real.exp (-(y + 1) / 4))
      (u t * (Real.exp (-(x + 1) / 4) * (-(1 / 4)))) x :=
    hbase.const_mul (u t)
  rw [show (fun y : ℝ => phiMinus u y t) = fun y => u t * Real.exp (-(y + 1) / 4) from rfl]
  rw [hterm.deriv]
  unfold phiMinus
  ring
lemma phiMinus_boundary (u : ℝ → ℝ) (t : ℝ) : phiMinus u (-1) t = u t := by
  unfold phiMinus
  simp
lemma phiPlus_solves_reduced (u : ℝ → ℝ) (x t : ℝ) :
    -50 * deriv (fun y : ℝ => phiPlus u y t) x + (phiPlus u x t - 4) = 0 := by
  have hinner : HasDerivAt (fun y : ℝ => (y - 1) / 50) (1 / 50) x := by
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using h1.div_const 50
  have hbase : HasDerivAt (fun y : ℝ => Real.exp ((y - 1) / 50))
      (Real.exp ((x - 1) / 50) * (1 / 50)) x := hinner.exp
  have hterm : HasDerivAt (fun y : ℝ => (u t - 4) * Real.exp ((y - 1) / 50))
      ((u t - 4) * (Real.exp ((x - 1) / 50) * (1 / 50))) x :=
    hbase.const_mul (u t - 4)
  have hwhole : HasDerivAt (fun y : ℝ => (u t - 4) * Real.exp ((y - 1) / 50) + 4)
      ((u t - 4) * (Real.exp ((x - 1) / 50) * (1 / 50))) x :=
    hterm.add_const 4
  rw [show (fun y : ℝ => phiPlus u y t) = fun y => (u t - 4) * Real.exp ((y - 1) / 50) + 4
      from rfl]
  rw [hwhole.deriv]
  unfold phiPlus
  ring
lemma phiPlus_boundary (u : ℝ → ℝ) (t : ℝ) : phiPlus u 1 t = u t := by
  unfold phiPlus
  simp
end DiplomExample
noncomputable def exAminus (_ : ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ) : ℝ := 4
noncomputable def exAplus (_ : ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ) : ℝ := -50
noncomputable def exFminus (u : ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ) : ℝ := u
noncomputable def exFplus (u : ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ) : ℝ := u - 4
theorem exReducedSolutions (uMinus x0 : ℝ → ℝ) (T : ℝ)
    (hper : ∀ t, uMinus (t + T) = uMinus t)
    (hpos : ∀ t, 0 < uMinus t) (hlt : ∀ t, uMinus t < 4)
    (hx0 : ∀ t, -1 ≤ x0 t) :
    ReducedSolutions exAminus exAplus exFminus exFplus x0 uMinus (fun _ => 4) T
      (DiplomExample.phiMinus uMinus) (DiplomExample.phiPlus (fun _ => 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    simp only [DiplomExample.phiMinus, hper t]
  · intro x t
    simp [DiplomExample.phiPlus]
  · intro x t
    simpa [exAminus, exFminus] using DiplomExample.phiMinus_solves_reduced uMinus x t
  · intro x t
    have h := DiplomExample.phiPlus_solves_reduced (fun _ => (4 : ℝ)) x t
    have h4 : DiplomExample.phiPlus (fun _ => (4 : ℝ)) x t = 4 := by
      simp [DiplomExample.phiPlus]
    simpa [exAplus, exFplus, h4] using h
  · intro t
    simpa [exFminus] using DiplomExample.phiMinus_boundary uMinus t
  · intro t
    have h := DiplomExample.phiPlus_boundary (fun _ => (4 : ℝ)) t
    simpa using h
  · intro t
    have hexp : Real.exp (-(x0 t + 1) / 4) ≤ 1 := by
      have h1 : Real.exp (-(x0 t + 1) / 4) ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        nlinarith [hx0 t]
      simpa using h1
    have hle : DiplomExample.phiMinus uMinus (x0 t) t ≤ uMinus t := by
      unfold DiplomExample.phiMinus
      calc uMinus t * Real.exp (-(x0 t + 1) / 4) ≤ uMinus t * 1 :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt (hpos t))
        _ = uMinus t := by ring
    have hp4 : DiplomExample.phiPlus (fun _ => (4 : ℝ)) (x0 t) t = 4 := by
      simp [DiplomExample.phiPlus]
    rw [hp4]
    linarith [hlt t]
  · intro x t
    simp [exAminus]
  · intro x t
    simp [exAplus]
noncomputable def FF (A : ℝ → ℝ) (φ u : ℝ) : ℝ := ∫ s in φ..u, A s
structure IsQ0Left (A : ℝ → ℝ) (Q : ℝ → ℝ) (q0 : ℝ) : Prop where
  match0 : Q 0 = q0
  second_order : ∀ ξ, ξ ≤ 0 → HasDerivAt (deriv Q) (A ξ * deriv Q ξ) ξ
  decay : Filter.Tendsto Q Filter.atBot (𝓝 0)
structure IsQ0Right (A : ℝ → ℝ) (Q : ℝ → ℝ) (q0 : ℝ) : Prop where
  match0 : Q 0 = q0
  second_order : ∀ ξ, 0 ≤ ξ → HasDerivAt (deriv Q) (A ξ * deriv Q ξ) ξ
  decay : Filter.Tendsto Q Filter.atTop (𝓝 0)
noncomputable def exQ0Minus (q0 : ℝ) (ξ : ℝ) : ℝ := q0 * Real.exp (4 * ξ)
noncomputable def exQ0Plus (q0 : ℝ) (ξ : ℝ) : ℝ := q0 * Real.exp (-50 * ξ)
lemma exQ0Minus_match (q0 : ℝ) : exQ0Minus q0 0 = q0 := by
  simp [exQ0Minus]
lemma exQ0Plus_match (q0 : ℝ) : exQ0Plus q0 0 = q0 := by
  simp [exQ0Plus]
lemma exQ0Minus_hasDerivAt (q0 ξ : ℝ) : HasDerivAt (exQ0Minus q0) (4 * exQ0Minus q0 ξ) ξ := by
  have h : HasDerivAt (fun y : ℝ => 4 * y) 4 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul 4
  have he : HasDerivAt (fun y : ℝ => Real.exp (4 * y)) (Real.exp (4 * ξ) * 4) ξ := h.exp
  have hm : HasDerivAt (fun y : ℝ => q0 * Real.exp (4 * y))
      (q0 * (Real.exp (4 * ξ) * 4)) ξ := he.const_mul q0
  have hval : q0 * (Real.exp (4 * ξ) * 4) = 4 * (q0 * Real.exp (4 * ξ)) := by ring
  rw [hval] at hm
  show HasDerivAt (fun y : ℝ => q0 * Real.exp (4 * y)) (4 * (q0 * Real.exp (4 * ξ))) ξ
  exact hm
lemma exQ0Plus_hasDerivAt (q0 ξ : ℝ) : HasDerivAt (exQ0Plus q0) (-50 * exQ0Plus q0 ξ) ξ := by
  have h : HasDerivAt (fun y : ℝ => -50 * y) (-50) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-50)
  have he : HasDerivAt (fun y : ℝ => Real.exp (-50 * y)) (Real.exp (-50 * ξ) * (-50)) ξ := h.exp
  have hm : HasDerivAt (fun y : ℝ => q0 * Real.exp (-50 * y))
      (q0 * (Real.exp (-50 * ξ) * (-50))) ξ := he.const_mul q0
  have hval : q0 * (Real.exp (-50 * ξ) * (-50)) = -50 * (q0 * Real.exp (-50 * ξ)) := by ring
  rw [hval] at hm
  show HasDerivAt (fun y : ℝ => q0 * Real.exp (-50 * y)) (-50 * (q0 * Real.exp (-50 * ξ))) ξ
  exact hm
lemma exQ0Minus_deriv (q0 ξ : ℝ) : deriv (exQ0Minus q0) ξ = 4 * exQ0Minus q0 ξ :=
  (exQ0Minus_hasDerivAt q0 ξ).deriv
lemma exQ0Plus_deriv (q0 ξ : ℝ) : deriv (exQ0Plus q0) ξ = -50 * exQ0Plus q0 ξ :=
  (exQ0Plus_hasDerivAt q0 ξ).deriv
theorem exQ0Minus_second (q0 : ℝ) :
    ∀ ξ ≤ 0, HasDerivAt (deriv (exQ0Minus q0)) (4 * deriv (exQ0Minus q0) ξ) ξ := by
  intro ξ _
  have hfun : deriv (exQ0Minus q0) = fun y => 4 * exQ0Minus q0 y :=
    funext (exQ0Minus_deriv q0)
  rw [hfun]
  simpa using (exQ0Minus_hasDerivAt q0 ξ).const_mul 4
theorem exQ0Plus_second (q0 : ℝ) :
    ∀ ξ, HasDerivAt (deriv (exQ0Plus q0)) (-50 * deriv (exQ0Plus q0) ξ) ξ := by
  intro ξ
  have hfun : deriv (exQ0Plus q0) = fun y => -50 * exQ0Plus q0 y :=
    funext (exQ0Plus_deriv q0)
  rw [hfun]
  simpa using (exQ0Plus_hasDerivAt q0 ξ).const_mul (-50)
theorem exQ0Minus_tendsto (q0 : ℝ) : Filter.Tendsto (exQ0Minus q0) Filter.atBot (𝓝 0) := by
  show Filter.Tendsto (fun ξ : ℝ => q0 * Real.exp (4 * ξ)) Filter.atBot (𝓝 0)
  have h4 : Filter.Tendsto (fun ξ : ℝ => 4 * ξ) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot (by norm_num) Filter.tendsto_id
  have he : Filter.Tendsto (fun ξ : ℝ => Real.exp (4 * ξ)) Filter.atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h4
  simpa using he.const_mul q0
theorem exQ0Plus_tendsto (q0 : ℝ) : Filter.Tendsto (exQ0Plus q0) Filter.atTop (𝓝 0) := by
  show Filter.Tendsto (fun ξ : ℝ => q0 * Real.exp (-50 * ξ)) Filter.atTop (𝓝 0)
  have h50 : Filter.Tendsto (fun ξ : ℝ => -50 * ξ) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
  have he : Filter.Tendsto (fun ξ : ℝ => Real.exp (-50 * ξ)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h50
  simpa using he.const_mul q0
theorem exQ0Minus_bound (q0 : ℝ) :
    ∀ ξ ≤ 0, |exQ0Minus q0 ξ| ≤ |q0| * Real.exp (4 * ξ) := by
  intro ξ _
  simp [exQ0Minus, abs_mul]
theorem exQ0Plus_bound (q0 : ℝ) :
    ∀ ξ ≥ 0, |exQ0Plus q0 ξ| ≤ |q0| * Real.exp (-50 * ξ) := by
  intro ξ _
  simp [exQ0Plus, abs_mul]
theorem exQ0Left (q0 : ℝ) : IsQ0Left (fun _ => 4) (exQ0Minus q0) q0 where
  match0 := exQ0Minus_match q0
  second_order := fun ξ hξ => by
    simpa using exQ0Minus_second q0 ξ hξ
  decay := exQ0Minus_tendsto q0
theorem exQ0Right (q0 : ℝ) : IsQ0Right (fun _ => -50) (exQ0Plus q0) q0 where
  match0 := exQ0Plus_match q0
  second_order := fun ξ hξ => by
    simpa using exQ0Plus_second q0 ξ
  decay := exQ0Plus_tendsto q0
theorem q0_second_order_of_first_integral (Q A : ℝ → ℝ) (φ : ℝ)
    (hA : Continuous A)
    (hQ : ∀ ξ, HasDerivAt Q (FF A φ (φ + Q ξ)) ξ) :
    ∀ ξ, HasDerivAt (deriv Q) (A (φ + Q ξ) * deriv Q ξ) ξ := by
  intro ξ
  have hF : HasDerivAt (fun u => FF A φ u) (A (φ + Q ξ)) (φ + Q ξ) := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hA.intervalIntegrable φ (φ + Q ξ))
      (hA.stronglyMeasurableAtFilter volume (𝓝 (φ + Q ξ)))
      hA.continuousAt
    simpa [FF] using h
  have hφ : HasDerivAt (fun u : ℝ => φ + Q u) (FF A φ (φ + Q ξ)) ξ :=
    (hQ ξ).const_add φ
  have h2 : HasDerivAt (fun u => FF A φ (φ + Q u))
      (A (φ + Q ξ) * FF A φ (φ + Q ξ)) ξ := by
    have hc := hF.comp ξ hφ
    simpa [Function.comp_def] using hc
  have hderiv : deriv Q = fun y => FF A φ (φ + Q y) := funext (fun y => (hQ y).deriv)
  rw [hderiv]
  simpa using h2
end Diplom
open Diplom
set_option linter.unusedVariables false
namespace DiplomCounterexample
open Diplom
set_option linter.unusedVariables false
noncomputable def U (x t ε : ℝ) : ℝ := (x^2+x)/2
lemma Ud (x t ε : ℝ) : Ux U ε x t = (2*x+1)/2 := by
  have h := (((hasDerivAt_id x).pow 2).add (hasDerivAt_id x)).div_const 2
  convert h.deriv using 1 <;> simp [Ux, U]
lemma Udd (x t ε : ℝ) : Uxx U ε x t = 1 := by
  have hh : (fun y => Ux U ε y t) = (fun y => (2*y+1)/2) := funext (fun y => Ud y t ε)
  unfold Uxx
  rw [hh]
  have h := (((hasDerivAt_id x).const_mul 2).add_const 1).div_const 2
  simp
theorem admissible : IsNthOrderAsymptotic
    (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
    (pieced (fun u _ _ _ => u) (fun u _ _ _ => u-1) (fun _ => 0))
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 0 U := by
  constructor
  · intros; rfl
  · refine ⟨1, by norm_num, ?_⟩
    intros
    dsimp [U]
    fun_prop
  · intro ε; dsimp [U]; fun_prop
  · intro ε; dsimp [U]; fun_prop
  · refine ⟨1, by norm_num, 10, by norm_num, ?_⟩
    intro ε hε p hp
    have ht : Ut U ε p.1 p.2 = 0 := by simp [Ut,U]
    have hx : -1 < p.1 ∧ p.1 < 1 := by
      rcases hp with hp | hp <;> exact hp.2.1
    have hs : p.1^2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-p.1) (by linarith : 0 ≤ 1+p.1)]
    rcases hp with hp | hp
    · have hneg : p.1 < 0 := hp.1
      simp [Ud,Udd,ht,pieced,U,hneg]
      rw [abs_le]
      constructor <;> nlinarith [hε.1,hε.2,sq_nonneg p.1]
    · have hpos : 0 < p.1 := hp.1
      have hneg : ¬p.1 < 0 := not_lt.mpr hpos.le
      simp [Ud,Udd,ht,pieced,U,hneg]
      rw [abs_le]
      constructor <;> nlinarith [hε.1,hε.2,sq_nonneg p.1]
  · refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro ε hε t
    norm_num [U]
    exact hε.1.le
theorem no_solution_close (ε : ℝ) (hε : 0 < ε) (u : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution
      (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
      (pieced (fun z _ _ _ => z) (fun z _ _ _ => z-1) (fun _ => 0))
      (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 ε u)
    (hc : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, |u x t - U x t ε| < 1/64) : False := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1
  have hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K :=
    hu.continuous.mono (by
      intro p hp
      exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩)
  obtain ⟨p, hp, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show K.Nonempty from ⟨(-1/2,0), by norm_num [K]⟩) hcont
  have hpK : p.1 ∈ Icc (-1 : ℝ) 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := hp
  have hmid := hc (-1/2) (by norm_num) 0
  norm_num [U] at hmid
  have hpmid := hm (show ((-1/2,0) : ℝ × ℝ) ∈ K by norm_num [K])
  have hval : u p.1 p.2 < -1/16 := by
    have h := (abs_lt.mp hmid).2
    dsimp at hpmid
    linarith
  have hxp : -1 < p.1 ∧ p.1 < 0 := by
    constructor
    · rcases eq_or_lt_of_le hpK.1.1 with h | h
      · have hh := hu.bc_minus p.2
        rw [← h] at hval
        simp only [hh] at hval
        norm_num at hval
      · exact h
    · rcases eq_or_lt_of_le hpK.1.2 with h | h
      · have hh := hc 0 (by norm_num) p.2
        norm_num [U] at hh
        rw [h] at hval
        have hh' := (abs_lt.mp hh).1
        linarith
      · exact h
  obtain ⟨t, ht0, ht1, hteq⟩ :
      ∃ t : ℝ, -1 < t ∧ t < 1 ∧ u p.1 t = u p.1 p.2 := by
    rcases eq_or_lt_of_le hpK.2.1 with h | h
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [← h]
      simpa using hu.periodic p.1 (-1)
    · rcases eq_or_lt_of_le hpK.2.2 with h' | h'
      · refine ⟨0, by norm_num, by norm_num, ?_⟩
        rw [h']
        simpa using (hu.periodic p.1 0).symm
      · exact ⟨p.2, h, h', rfl⟩
  let v : ℝ → ℝ := fun x => u x t
  have hvmin : IsLocalMin v p.1 := by
    apply (show IsMinOn v (Icc (-1 : ℝ) 0) p.1 from ?_).isLocalMin
      (Icc_mem_nhds hxp.1 hxp.2)
    intro x hx
    change u p.1 t ≤ u x t
    rw [hteq]
    exact hm (show (x,t) ∈ K from ⟨hx,⟨ht0.le,ht1.le⟩⟩)
  have htmin : IsLocalMin (fun t' => u p.1 t') t := by
    apply (show IsMinOn (fun t' => u p.1 t') (Icc (-1 : ℝ) 1) t from ?_).isLocalMin
      (Icc_mem_nhds ht0 ht1)
    intro t' ht'
    change u p.1 t ≤ u p.1 t'
    rw [hteq]
    exact hm (show (p.1,t') ∈ K from ⟨hpK.1,ht'⟩)
  have hcv : ContDiffOn ℝ 2 v (Ioo (-1 : ℝ) 0) :=
    hu.c2_minus.comp
      (show ContDiffOn ℝ 2 (fun x : ℝ => (x,t)) (Ioo (-1 : ℝ) 0) from by fun_prop)
      (by
        intro x hx
        exact ⟨hx.2,⟨⟨hx.1, by linarith [hx.2]⟩,mem_univ _⟩⟩)
  have hv1 : ∀ᶠ x in 𝓝 p.1, HasDerivAt v (deriv v x) x := by
    filter_upwards [Ioo_mem_nhds hxp.1 hxp.2] with x hx
    exact ((hcv.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hcvd : ContDiffOn ℝ 1 (deriv v) (Ioo (-1 : ℝ) 0) :=
    hcv.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hv2 : HasDerivAt (deriv v) (deriv (deriv v) p.1) p.1 :=
    ((hcvd.contDiffAt (isOpen_Ioo.mem_nhds hxp)).differentiableAt (by norm_num)).hasDerivAt
  have heq := hu.eq_minus (p.1,t)
    (show (p.1,t) ∈ OmegaMinus (fun _ => 0) from
      ⟨hxp.2,⟨⟨hxp.1,by linarith [hxp.2]⟩,mem_univ _⟩⟩)
  simp only [pieced, hxp.2, ite_true, one_mul] at heq
  change ε * (deriv (deriv v) p.1 - deriv (fun t' => u p.1 t') t)
    = deriv v p.1 + u p.1 t at heq
  rw [hvmin.deriv_eq_zero, htmin.deriv_eq_zero] at heq
  have hneg : deriv (deriv v) p.1 < 0 := by
    rw [hteq] at heq
    by_contra h
    have hn : 0 ≤ deriv (deriv v) p.1 := le_of_not_gt h
    have hp := mul_nonneg hε.le hn
    simp only [sub_zero,zero_add] at heq
    linarith
  exact deriv2_nonneg_of_isLocalMin_local hvmin hv1 hv2 hneg
theorem data_conditions : Conditions
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
    (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [SmoothData]
    refine ⟨by fun_prop, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_⟩
    all_goals intros; norm_num
  · intro t
    norm_num
  · refine ⟨(fun _ _ => 0), (fun _ _ => 1), (fun _ => 1/2), ?_, ?_, ?_⟩
    · constructor <;> intros <;> norm_num
    · constructor
      · intro t u hu
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        dsimp at hu ⊢
        linarith [hu.1]
      · intro t u hu
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        dsimp at hu ⊢
        linarith [hu.2]
    · have hH (t p : ℝ) :
          H0 (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1) t p = 1-2*p := by
        simp [H0]
        ring
      constructor
      · intros; rfl
      · intro t; norm_num
      · intro t; rw [hH]; norm_num
      · intro t
        have hh : (fun p => H0 (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1) t p)
              = (fun p => 1-2*p) := funext (hH t)
        rw [hh]
        norm_num [deriv_const_sub, deriv_const_mul_field]
      · intro q hper hin hq
        funext t
        have h := hq t
        rw [hH] at h
        linarith
theorem schema_counterexample : ¬ Theorem1Statement
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
    (fun z _ _ _ => z) (fun z _ _ _ => z-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 0 U := by
  intro h
  obtain ⟨ε0,hε0,C,hC,hall⟩ := h data_conditions admissible
  let ε := min (ε0/2) (1/(128*C))
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεlt : ε < ε0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : C*ε < 1/64 := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right (ε0/2) (1/(128*C))) hC.le
    have heq : C*(1/(128*C))=1/128 := by field_simp
    rw [heq] at hle
    dsimp [ε]
    linarith
  obtain ⟨u,hu,herr⟩ := hall ε ⟨hεpos,hεlt⟩
  apply no_solution_close ε hεpos u hu
  intro x hx t
  have hh := herr x hx t
  simp only [Nat.zero_add,pow_one] at hh
  exact hh.trans hsmall
end DiplomCounterexample
namespace Diplom
lemma FF_self (A : ℝ → ℝ) (φ : ℝ) : FF A φ φ = 0 := by
  simp [FF]
lemma FF_continuous (A : ℝ → ℝ) (φ : ℝ) (hA : Continuous A) : Continuous (FF A φ) := by
  have h : Differentiable ℝ (fun u => ∫ s in φ..u, A s) := fun u =>
    ((hA.integral_hasStrictDerivAt φ u).hasDerivAt).differentiableAt
  exact h.continuous
lemma FF_hasDerivAt (A : ℝ → ℝ) (φ v : ℝ) (hA : Continuous A) :
    HasDerivAt (FF A φ) (A v) v :=
  (hA.integral_hasStrictDerivAt φ v).hasDerivAt
lemma F_pos (A : ℝ → ℝ) (φ q0 : ℝ) (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ∀ u ∈ Ioc φ (φ + q0), 0 < ∫ s in φ..u, A s := by

  have hq0' : (0 : ℝ) < q0 := hq0
  intro u hu
  have hφu : φ < u := hu.1
  have huφ : u ≤ φ + q0 := hu.2
  refine intervalIntegral.integral_pos hφu hA.continuousOn ?_
    ⟨u, ⟨hφu.le, le_rfl⟩, hApos u ⟨hφu.le, huφ⟩⟩
  intro x hx
  exact (hApos x ⟨hx.1.le, hx.2.trans huφ⟩).le
lemma F_ratio_bound (A : ℝ → ℝ) (φ q0 : ℝ) (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Ioc φ (φ + q0), c * (u - φ) ≤ ∫ s in φ..u, A s := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨φ, le_rfl, by linarith⟩ : (Icc φ (φ + q0)).Nonempty) hA.continuousOn
  refine ⟨A x₀, hApos x₀ hx₀, fun u hu => ?_⟩
  have hφu : φ ≤ u := hu.1.le
  have hmono : (∫ x in φ..u, A x₀) ≤ ∫ x in φ..u, A x :=
    intervalIntegral.integral_mono_on hφu intervalIntegrable_const
      (hA.intervalIntegrable φ u) (fun x hx => hmin (a := x) ⟨hx.1, hx.2.trans hu.2⟩)
  have hconst : (∫ x in φ..u, A x₀) = A x₀ * (u - φ) := by
    simp [mul_comm]
  rwa [hconst] at hmono
lemma F_ratio_bound_upper (A : ℝ → ℝ) (φ q0 : ℝ) (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Ioc φ (φ + q0), ∫ s in φ..u, A s ≤ M * (u - φ) := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨φ, le_rfl, by linarith⟩ : (Icc φ (φ + q0)).Nonempty) hA.continuousOn
  refine ⟨A x₀, hApos x₀ hx₀, fun u hu => ?_⟩
  have hφu : φ ≤ u := hu.1.le
  have hmono : (∫ x in φ..u, A x) ≤ ∫ x in φ..u, A x₀ :=
    intervalIntegral.integral_mono_on hφu (hA.intervalIntegrable φ u)
      intervalIntegrable_const (fun x hx => hmax (a := x) ⟨hx.1, hx.2.trans hu.2⟩)
  have hconst : (∫ x in φ..u, A x₀) = A x₀ * (u - φ) := by
    simp [mul_comm]
  rwa [hconst] at hmono
end Diplom
namespace Diplom
noncomputable def Q0coef (A : ℝ → ℝ) (φ q0 t : ℝ) : ℝ :=
  (FF A φ (φ + min t q0))⁻¹
noncomputable def Q0R (A : ℝ → ℝ) (φ q0 q : ℝ) : ℝ :=
  ∫ t in q0..q, Q0coef A φ q0 t
lemma Q0coef_pos {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {t : ℝ} (ht : 0 < t) :
    0 < Q0coef A φ q0 t := by
  have hmin_pos : 0 < min t q0 := lt_min ht hq0
  have hmin_le : min t q0 ≤ q0 := min_le_right t q0
  have hmem : φ + min t q0 ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith⟩
  exact inv_pos.mpr (F_pos A φ q0 hA hq0 hApos _ hmem)
lemma Q0coef_continuousOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ContinuousOn (Q0coef A φ q0) (Ioi 0) := by
  have hmin : Continuous (fun s : ℝ => min s q0) := continuous_id.min continuous_const
  have hG : Continuous (fun s : ℝ => FF A φ (φ + min s q0)) :=
    (FF_continuous A φ hA).comp (continuous_const.add hmin)
  change ContinuousOn (fun s : ℝ => (FF A φ (φ + min s q0))⁻¹) (Ioi 0)
  refine hG.continuousOn.inv₀ (fun t ht => ?_)
  have hpos : (0 : ℝ) < (FF A φ (φ + min t q0))⁻¹ := Q0coef_pos hA hq0 hApos ht
  exact ne_of_gt (inv_pos.mp hpos)
lemma Q0coef_continuousAt {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (Q0coef A φ q0) t :=
  (Q0coef_continuousOn hA hq0 hApos).continuousAt (isOpen_Ioi.mem_nhds ht)
lemma uIcc_subset_Ioi_zero {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    uIcc q₁ q₂ ⊆ Ioi (0 : ℝ) := by
  intro t ht
  have hmin : 0 < min q₁ q₂ := lt_min h₁ h₂
  exact lt_of_lt_of_le hmin ht.1
lemma Q0R_self (A : ℝ → ℝ) (φ q0 : ℝ) : Q0R A φ q0 q0 = 0 := by
  simp [Q0R]
lemma Q0R_hasDerivAt {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (Q0R A φ q0) (Q0coef A φ q0 q) q := by
  have hcontOn := Q0coef_continuousOn (A := A) (φ := φ) (q0 := q0) hA hq0 hApos
  have hint : IntervalIntegrable (Q0coef A φ q0) volume q0 q :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 hq))
  have hmeas : StronglyMeasurableAtFilter (Q0coef A φ q0) (𝓝 q) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => hcontOn.continuousAt (isOpen_Ioi.mem_nhds hx)) q hq
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcontOn.continuousAt (isOpen_Ioi.mem_nhds hq))
lemma Q0R_strictMonoOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₁₂ : q₁ < q₂) :
    Q0R A φ q0 q₁ < Q0R A φ q0 q₂ := by
  have hcontOn := Q0coef_continuousOn (A := A) (φ := φ) (q0 := q0) hA hq0 hApos
  have hint₁₂ : IntervalIntegrable (Q0coef A φ q0) volume q₁ q₂ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero h₁ (h₁.trans h₁₂)))
  have hint₀₁ : IntervalIntegrable (Q0coef A φ q0) volume q0 q₁ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 h₁))
  have hint₀₂ : IntervalIntegrable (Q0coef A φ q0) volume q0 q₂ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 (h₁.trans h₁₂)))
  have hcontIcc : ContinuousOn (Q0coef A φ q0) (Icc q₁ q₂) :=
    hcontOn.mono (fun t ht => lt_of_lt_of_le h₁ ht.1)
  have hpos : 0 < ∫ t in q₁..q₂, Q0coef A φ q0 t :=
    intervalIntegral.integral_pos h₁₂ hcontIcc
      (fun t ht => (Q0coef_pos hA hq0 hApos (lt_trans h₁ ht.1)).le)
      ⟨q₁, ⟨le_rfl, h₁₂.le⟩, Q0coef_pos hA hq0 hApos h₁⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₀₁ hint₁₂
  have hrel : Q0R A φ q0 q₂ = Q0R A φ q0 q₁ + ∫ t in q₁..q₂, Q0coef A φ q0 t := by
    simp only [Q0R]
    linarith [hadd]
  linarith [hpos]
lemma Q0R_monoOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₁₂ : q₁ ≤ q₂) :
    Q0R A φ q0 q₁ ≤ Q0R A φ q0 q₂ := by
  rcases eq_or_lt_of_le h₁₂ with rfl | h
  · exact le_rfl
  · exact (Q0R_strictMonoOn hA hq0 hApos h₁ h).le
end Diplom
namespace Diplom
lemma Q0coef_of_le (A : ℝ → ℝ) (φ q0 : ℝ) {t : ℝ} (ht : t ≤ q0) :
    Q0coef A φ q0 t = (FF A φ (φ + t))⁻¹ := by
  simp [Q0coef, min_eq_left ht]
lemma Q0coef_of_ge (A : ℝ → ℝ) (φ q0 : ℝ) {t : ℝ} (ht : q0 ≤ t) :
    Q0coef A φ q0 t = (FF A φ (φ + q0))⁻¹ := by
  simp [Q0coef, min_eq_right ht]
lemma le_of_mem_uIcc_left {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ uIcc a b) : a ≤ t := by
  have h := ht.1
  rwa [min_eq_left hab] at h
lemma le_of_mem_uIcc_right {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ uIcc a b) : t ≤ b := by
  have h := ht.2
  rwa [max_eq_right hab] at h
lemma Q0R_of_le (A : ℝ → ℝ) (φ q0 : ℝ) {q : ℝ} (hq : q ≤ q0) :
    Q0R A φ q0 q = -∫ t in q..q0, (FF A φ (φ + t))⁻¹ := by
  rw [Q0R, intervalIntegral.integral_symm]
  congr 1
  exact intervalIntegral.integral_congr fun t ht =>
    Q0coef_of_le A φ q0 (le_of_mem_uIcc_right hq ht)
lemma Q0R_of_ge (A : ℝ → ℝ) (φ q0 : ℝ) {q : ℝ} (hq : q0 ≤ q) :
    Q0R A φ q0 q = (q - q0) * (FF A φ (φ + q0))⁻¹ := by
  rw [Q0R]
  have hcongr : (∫ t in q0..q, Q0coef A φ q0 t) = ∫ t in q0..q, (FF A φ (φ + q0))⁻¹ :=
    intervalIntegral.integral_congr fun t ht =>
      Q0coef_of_ge A φ q0 (le_of_mem_uIcc_left hq ht)
  rw [hcongr, intervalIntegral.integral_const]
  simp
lemma Q0R_injOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (h : Q0R A φ q0 q₁ = Q0R A φ q0 q₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Q0R_strictMonoOn hA hq0 hApos h₁ hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Q0R_strictMonoOn hA hq0 hApos h₂ hgt))
lemma Q0R_le_of_ratio {A : ℝ → ℝ} {φ q0 M : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) (hM : 0 < M)
    (hM_le : ∀ u ∈ Ioc φ (φ + q0), FF A φ u ≤ M * (u - φ)) {q : ℝ} (hq : q ∈ Ioc 0 q0) :
    Q0R A φ q0 q ≤ -(1 / M) * Real.log (q0 / q) := by
  obtain ⟨hqpos, hqle⟩ := hq
  rw [Q0R_of_le A φ q0 hqle]
  have hinner_cont : Continuous (fun t : ℝ => FF A φ (φ + t)) :=
    (FF_continuous A φ hA).comp (continuous_const.add continuous_id)
  have hcontOn1 : ContinuousOn (fun t : ℝ => (FF A φ (φ + t))⁻¹) (Ioc 0 q0) := by
    refine hinner_cont.continuousOn.inv₀ (fun t ht => ?_)
    have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ne_of_gt (F_pos A φ q0 hA hq0 hApos _ hmem)
  have hint1 : IntervalIntegrable (fun t : ℝ => (FF A φ (φ + t))⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn1.mono fun t ht =>
      ⟨lt_of_lt_of_le hqpos (le_of_mem_uIcc_left hqle ht), le_of_mem_uIcc_right hqle ht⟩)
  have hcontOn2 : ContinuousOn (fun t : ℝ => (M * t)⁻¹) (Ioi 0) := by
    refine (continuous_const.mul continuous_id).continuousOn.inv₀ (fun t ht => ?_)
    exact ne_of_gt (mul_pos hM ht)
  have hint2 : IntervalIntegrable (fun t : ℝ => (M * t)⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn2.mono (uIcc_subset_Ioi_zero hqpos hq0))
  have hle : (∫ t in q..q0, (M * t)⁻¹) ≤ ∫ t in q..q0, (FF A φ (φ + t))⁻¹ :=
    intervalIntegral.integral_mono_on hqle hint2 hint1 (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hqpos ht.1
      have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith [ht.2]⟩
      have hFFpos : 0 < FF A φ (φ + t) := F_pos A φ q0 hA hq0 hApos _ hmem
      have hle' : FF A φ (φ + t) ≤ M * t := by
        have := hM_le _ hmem
        simpa using this
      exact (inv_le_inv₀ (mul_pos hM ht0) hFFpos).2 hle')
  have hcalc : (∫ t in q..q0, (M * t)⁻¹) = (1 / M) * Real.log (q0 / q) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc q q0 := by
      intro hmem
      have h1 : min q q0 ≤ 0 := hmem.1
      rw [min_eq_left hqle] at h1
      linarith
    have h1 : (∫ t in q..q0, (M * t)⁻¹) = M⁻¹ * ∫ t in q..q0, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by rw [mul_inv_rev]; ring
    rw [h1, integral_inv h0]
    ring
  linarith [hle, hcalc]
lemma Q0R_ge_of_ratio {A : ℝ → ℝ} {φ q0 c : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) (hc : 0 < c)
    (hc_le : ∀ u ∈ Ioc φ (φ + q0), c * (u - φ) ≤ FF A φ u) {q : ℝ} (hq : q ∈ Ioc 0 q0) :
    -(1 / c) * Real.log (q0 / q) ≤ Q0R A φ q0 q := by
  obtain ⟨hqpos, hqle⟩ := hq
  rw [Q0R_of_le A φ q0 hqle]
  have hinner_cont : Continuous (fun t : ℝ => FF A φ (φ + t)) :=
    (FF_continuous A φ hA).comp (continuous_const.add continuous_id)
  have hcontOn1 : ContinuousOn (fun t : ℝ => (FF A φ (φ + t))⁻¹) (Ioc 0 q0) := by
    refine hinner_cont.continuousOn.inv₀ (fun t ht => ?_)
    have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ne_of_gt (F_pos A φ q0 hA hq0 hApos _ hmem)
  have hint1 : IntervalIntegrable (fun t : ℝ => (FF A φ (φ + t))⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn1.mono fun t ht =>
      ⟨lt_of_lt_of_le hqpos (le_of_mem_uIcc_left hqle ht), le_of_mem_uIcc_right hqle ht⟩)
  have hcontOn2 : ContinuousOn (fun t : ℝ => (c * t)⁻¹) (Ioi 0) := by
    refine (continuous_const.mul continuous_id).continuousOn.inv₀ (fun t ht => ?_)
    exact ne_of_gt (mul_pos hc ht)
  have hint2 : IntervalIntegrable (fun t : ℝ => (c * t)⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn2.mono (uIcc_subset_Ioi_zero hqpos hq0))
  have hle : (∫ t in q..q0, (FF A φ (φ + t))⁻¹) ≤ ∫ t in q..q0, (c * t)⁻¹ :=
    intervalIntegral.integral_mono_on hqle hint1 hint2 (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hqpos ht.1
      have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith [ht.2]⟩
      have hFFpos : 0 < FF A φ (φ + t) := F_pos A φ q0 hA hq0 hApos _ hmem
      have hle' : c * t ≤ FF A φ (φ + t) := by
        have := hc_le _ hmem
        simpa using this
      exact (inv_le_inv₀ hFFpos (mul_pos hc ht0)).2 hle')
  have hcalc : (∫ t in q..q0, (c * t)⁻¹) = (1 / c) * Real.log (q0 / q) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc q q0 := by
      intro hmem
      have h1 : min q q0 ≤ 0 := hmem.1
      rw [min_eq_left hqle] at h1
      linarith
    have h1 : (∫ t in q..q0, (c * t)⁻¹) = c⁻¹ * ∫ t in q..q0, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by rw [mul_inv_rev]; ring
    rw [h1, integral_inv h0]
    ring
  linarith [hle, hcalc]
end Diplom
namespace Diplom
lemma Q0R_existsUnique {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) {c M : ℝ} (hc : 0 < c)
    (hc_le : ∀ u ∈ Ioc φ (φ + q0), c * (u - φ) ≤ FF A φ u)
    (hM : 0 < M) (hM_le : ∀ u ∈ Ioc φ (φ + q0), FF A φ u ≤ M * (u - φ)) :
    ∀ y : ℝ, ∃! q : ℝ, 0 < q ∧ Q0R A φ q0 q = y := by
  have hFq0 : 0 < FF A φ (φ + q0) := F_pos A φ q0 hA hq0 hApos _ ⟨by linarith, le_rfl⟩
  intro y
  by_cases hy : 0 ≤ y
  · have hw : 0 < q0 + y * FF A φ (φ + q0) := by
      nlinarith [mul_nonneg hy hFq0.le]
    have hwval : Q0R A φ q0 (q0 + y * FF A φ (φ + q0)) = y := by
      rw [Q0R_of_ge A φ q0 (by nlinarith [mul_nonneg hy hFq0.le])]
      have hsub : q0 + y * FF A φ (φ + q0) - q0 = y * FF A φ (φ + q0) := by ring
      rw [hsub]
      field_simp
    refine ⟨q0 + y * FF A φ (φ + q0), ⟨hw, hwval⟩, fun q hq => ?_⟩
    exact Q0R_injOn hA hq0 hApos hq.1 hw (hq.2.trans hwval.symm)
  · replace hy : y < 0 := lt_of_not_ge hy
    set a : ℝ := q0 * Real.exp (M * y) / 2 with ha
    have hexp_lt : Real.exp (M * y) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    have ha_pos : 0 < a := by
      rw [ha]
      positivity
    have ha_lt : a < q0 := by
      rw [ha]
      have h1 : q0 * Real.exp (M * y) < q0 * 1 := mul_lt_mul_of_pos_left hexp_lt hq0
      linarith
    have hmem_a : a ∈ Ioc 0 q0 := ⟨ha_pos, ha_lt.le⟩
    have hRa : Q0R A φ q0 a ≤ y := by
      have h1 := Q0R_le_of_ratio hA hq0 hApos hM hM_le hmem_a
      have hratio : q0 / a = 2 * Real.exp (-(M * y)) := by
        rw [ha, Real.exp_neg]
        field_simp
      have hlog : -M * y ≤ Real.log (q0 / a) := by
        calc -M * y = Real.log (Real.exp (-(M * y))) := by rw [Real.log_exp]; ring
          _ ≤ Real.log (q0 / a) := by
              apply Real.log_le_log (Real.exp_pos _)
              rw [hratio]
              nlinarith [Real.exp_pos (-(M * y))]
      have h2 : -(1 / M) * Real.log (q0 / a) ≤ y := by
        have h3 : -(1 / M) * Real.log (q0 / a) ≤ -(1 / M) * (-M * y) := by
          have hMpos : (0 : ℝ) < 1 / M := by positivity
          exact mul_le_mul_of_nonpos_left hlog (by linarith)
        have h4 : -(1 / M) * (-M * y) = y := by
          field_simp
        linarith [h3, h4]
      linarith [h1, h2]
    have hcont : ContinuousOn (Q0R A φ q0) (Icc a q0) := fun t ht =>
      ((Q0R_hasDerivAt hA hq0 hApos (lt_of_lt_of_le ha_pos ht.1)).continuousAt).continuousWithinAt
    have hyI : y ∈ Icc (Q0R A φ q0 a) (Q0R A φ q0 q0) :=
      ⟨hRa, by rw [Q0R_self]; linarith⟩
    obtain ⟨q, hqmem, hqval⟩ := intermediate_value_Icc ha_lt.le hcont hyI
    refine ⟨q, ⟨?_, hqval⟩, fun q' hq' => ?_⟩
    · linarith [hqmem.1]
    · exact Q0R_injOn hA hq0 hApos hq'.1 (lt_of_lt_of_le ha_pos hqmem.1) (hq'.2.trans hqval.symm)
end Diplom
namespace Diplom
theorem q0_left_exists (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ∃ Q : ℝ → ℝ,
      Q 0 = q0 ∧
      (∀ ξ, ξ ≤ 0 → HasDerivAt Q (∫ s in φ..(φ + Q ξ), A s) ξ) ∧
      (∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0) ∧
      Filter.Tendsto Q Filter.atBot (𝓝 0) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ, ξ ≤ 0 → |Q ξ| ≤ C * Real.exp (κ * ξ) := by
  obtain ⟨c, hc, hc_le⟩ := F_ratio_bound A φ q0 hA hq0 hApos
  obtain ⟨M, hM, hM_le⟩ := F_ratio_bound_upper A φ q0 hA hq0 hApos
  have hex' : ∀ y : ℝ, ∃ q : ℝ, 0 < q ∧ Q0R A φ q0 q = y := fun y =>
    (Q0R_existsUnique hA hq0 hApos hc hc_le hM hM_le y).exists
  choose Q hQ using hex'
  have hFq0 : 0 < FF A φ (φ + q0) := F_pos A φ q0 hA hq0 hApos _ ⟨by linarith, le_rfl⟩

  have hQ0 : Q 0 = q0 :=
    Q0R_injOn hA hq0 hApos (hQ 0).1 hq0 (by rw [(hQ 0).2, Q0R_self A φ q0])

  have hQle : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 := by
    intro ξ hξ
    by_contra hcon
    have hcon' : q0 < Q ξ := not_le.mp hcon
    have hRpos : 0 < Q0R A φ q0 (Q ξ) := by
      rw [Q0R_of_ge A φ q0 hcon'.le]
      exact mul_pos (by linarith) (inv_pos.mpr hFq0)
    rw [(hQ ξ).2] at hRpos
    linarith

  have hQcont : ∀ ξ, ContinuousAt Q ξ := by
    intro ξ
    have hRξ : Q0R A φ q0 (Q ξ) = ξ := (hQ ξ).2
    have hQpos : 0 < Q ξ := (hQ ξ).1
    rw [Metric.continuousAt_iff]
    intro ε hε
    set e : ℝ := min ε (Q ξ / 2) with he
    have he_pos : 0 < e := lt_min hε (by linarith)
    have he_le : e ≤ ε := min_le_left _ _
    have hsub_pos : 0 < Q ξ - e := by
      have : e ≤ Q ξ / 2 := min_le_right _ _
      linarith
    have hadd_pos : 0 < Q ξ + e := by linarith
    have hlo : Q0R A φ q0 (Q ξ - e) < ξ := by
      have h := Q0R_strictMonoOn (q₁ := Q ξ - e) (q₂ := Q ξ) hA hq0 hApos hsub_pos
        (by linarith)
      rwa [hRξ] at h
    have hhi : ξ < Q0R A φ q0 (Q ξ + e) := by
      have h := Q0R_strictMonoOn (q₁ := Q ξ) (q₂ := Q ξ + e) hA hq0 hApos hQpos
        (by linarith)
      rwa [hRξ] at h
    refine ⟨min (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ), ?_, ?_⟩
    · exact lt_min (by linarith) (by linarith)
    · intro y hy
      have hy1 : Q0R A φ q0 (Q ξ - e) < y := by
        have := (abs_lt.mp hy).1
        have := min_le_left (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ)
        linarith
      have hy2 : y < Q0R A φ q0 (Q ξ + e) := by
        have := (abs_lt.mp hy).2
        have := min_le_right (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ)
        linarith
      have hQypos : 0 < Q y := (hQ y).1
      have hQyR : Q0R A φ q0 (Q y) = y := (hQ y).2
      have hlo' : Q ξ - e < Q y := by
        by_contra hcon
        have hmono : Q0R A φ q0 (Q y) ≤ Q0R A φ q0 (Q ξ - e) :=
          Q0R_monoOn (q₁ := Q y) (q₂ := Q ξ - e) hA hq0 hApos hQypos (not_lt.mp hcon)
        rw [hQyR] at hmono
        linarith
      have hhi' : Q y < Q ξ + e := by
        by_contra hcon
        have hmono : Q0R A φ q0 (Q ξ + e) ≤ Q0R A φ q0 (Q y) :=
          Q0R_monoOn (q₁ := Q ξ + e) (q₂ := Q y) hA hq0 hApos hadd_pos (not_lt.mp hcon)
        rw [hQyR] at hmono
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

  have hderiv : ∀ ξ, ξ ≤ 0 → HasDerivAt Q (∫ s in φ..(φ + Q ξ), A s) ξ := by
    intro ξ hξ
    have hQpos : 0 < Q ξ := (hQ ξ).1
    have hQleξ : Q ξ ≤ q0 := hQle ξ hξ
    have hRderiv : HasDerivAt (Q0R A φ q0) (Q0coef A φ q0 (Q ξ)) (Q ξ) :=
      Q0R_hasDerivAt hA hq0 hApos hQpos
    have hcoef : Q0coef A φ q0 (Q ξ) = (FF A φ (φ + Q ξ))⁻¹ := Q0coef_of_le A φ q0 hQleξ
    have hmem : φ + Q ξ ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith⟩
    have hFpos : 0 < FF A φ (φ + Q ξ) := F_pos A φ q0 hA hq0 hApos _ hmem
    have hf' : HasDerivAt (Q0R A φ q0) ((FF A φ (φ + Q ξ))⁻¹) (Q ξ) := by
      rw [← hcoef]
      exact hRderiv
    have hmain : HasDerivAt Q ((FF A φ (φ + Q ξ))⁻¹)⁻¹ ξ :=
      HasDerivAt.of_local_left_inverse (hQcont ξ) hf' (inv_ne_zero (ne_of_gt hFpos))
        (Filter.Eventually.of_forall fun y => (hQ y).2)
    rw [inv_inv] at hmain
    simpa [FF] using hmain

  have hdecay : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (c * ξ) := by
    intro ξ hξ
    have hQpos : 0 < Q ξ := (hQ ξ).1
    have hmem : Q ξ ∈ Ioc 0 q0 := ⟨hQpos, hQle ξ hξ⟩
    have h1 : -(1 / c) * Real.log (q0 / Q ξ) ≤ Q0R A φ q0 (Q ξ) :=
      Q0R_ge_of_ratio hA hq0 hApos hc hc_le hmem
    rw [(hQ ξ).2] at h1
    have h2 : -c * ξ ≤ Real.log (q0 / Q ξ) := by
      have h3 : -Real.log (q0 / Q ξ) ≤ c * ξ := by
        have h4 := mul_le_mul_of_nonneg_left h1 hc.le
        have h5 : c * (-(1 / c) * Real.log (q0 / Q ξ)) = -Real.log (q0 / Q ξ) := by
          field_simp
        linarith [h4, h5]
      linarith
    have h4 : Real.exp (-c * ξ) ≤ q0 / Q ξ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < q0 / Q ξ)]
      exact Real.exp_le_exp.mpr h2
    have h6 : Real.exp (-c * ξ) * Q ξ ≤ q0 := by
      have h7 := mul_le_mul_of_nonneg_right h4 hQpos.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hQpos)] at h7
    have h8 : Real.exp (c * ξ) * Real.exp (-c * ξ) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    have h9 := mul_le_mul_of_nonneg_left h6 (le_of_lt (Real.exp_pos (c * ξ)))
    have h10 : Real.exp (c * ξ) * (Real.exp (-c * ξ) * Q ξ) = Q ξ := by
      rw [← mul_assoc, h8, one_mul]
    rw [h10] at h9
    calc Q ξ ≤ Real.exp (c * ξ) * q0 := h9
      _ = q0 * Real.exp (c * ξ) := by ring
  refine ⟨Q, hQ0, hderiv, fun ξ hξ => ⟨(hQ ξ).1, hQle ξ hξ⟩, ?_, q0, c, hq0, hc, ?_⟩
  · have hupper : Filter.Tendsto (fun ξ : ℝ => q0 * Real.exp (c * ξ)) Filter.atBot (𝓝 0) := by
      have hcξ : Filter.Tendsto (fun ξ : ℝ => c * ξ) Filter.atBot Filter.atBot :=
        (Filter.tendsto_const_mul_atBot_of_pos hc).2 Filter.tendsto_id
      have hexp : Filter.Tendsto (fun ξ : ℝ => Real.exp (c * ξ)) Filter.atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hcξ
      simpa using hexp.const_mul q0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := Q) (g := fun _ : ℝ => (0 : ℝ))
      (h := fun ξ : ℝ => q0 * Real.exp (c * ξ)) (a := 0)
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atBot (𝓝 0)) hupper
      ?_ ?_
    · exact Filter.Eventually.of_forall fun ξ => (hQ ξ).1.le
    · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with ξ hξ
      exact hdecay ξ hξ
  · intro ξ hξ
    rw [abs_of_pos (hQ ξ).1]
    exact hdecay ξ hξ
end Diplom
namespace Diplom
noncomputable def Abar (A : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  A (φ x t) x t 0
noncomputable def Wcoef (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u => A u x t 0) (φ x t) * deriv (fun y => φ y t) x
    + deriv (fun u => f u x t 0) (φ x t)
noncomputable def Phi (a w : ℝ → ℝ) (x0 x : ℝ) : ℝ :=
  Real.exp (∫ s in x0..x, -(w s / a s))
noncomputable def linSol (a w h : ℝ → ℝ) (x0 x : ℝ) : ℝ :=
  Phi a w x0 x * ∫ s in x0..x, ((h s / a s) / Phi a w x0 s)
lemma Phi_pos (a w : ℝ → ℝ) (x0 x : ℝ) : 0 < Phi a w x0 x :=
  Real.exp_pos _
lemma Phi_ne_zero (a w : ℝ → ℝ) (x0 x : ℝ) : Phi a w x0 x ≠ 0 :=
  ne_of_gt (Phi_pos a w x0 x)
lemma Phi_hasDerivAt (a w : ℝ → ℝ) (x0 : ℝ)
    (ha : Continuous a) (hw : Continuous w) (hane : ∀ x, a x ≠ 0) (x : ℝ) :
    HasDerivAt (Phi a w x0) (-(w x / a x) * Phi a w x0 x) x := by
  have hcont : Continuous fun s : ℝ => -(w s / a s) := (hw.div ha hane).neg
  have hInt : HasDerivAt (fun y : ℝ => ∫ s in x0..y, -(w s / a s)) (-(w x / a x)) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable x0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont.continuousAt
  have hexp := hInt.exp
  unfold Phi
  convert hexp using 1
  ring
lemma GPhi_hasDerivAt (a w h : ℝ → ℝ) (x0 : ℝ)
    (ha : Continuous a) (hw : Continuous w) (hh : Continuous h)
    (hane : ∀ x, a x ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ s in x0..y, ((h s / a s) / Phi a w x0 s))
      ((h x / a x) / Phi a w x0 x) x := by
  have hPhiCont : Continuous (Phi a w x0) :=
    continuous_iff_continuousAt.mpr fun y => (Phi_hasDerivAt a w x0 ha hw hane y).continuousAt
  have hcont : Continuous fun s : ℝ => (h s / a s) / Phi a w x0 s :=
    (hh.div ha hane).div hPhiCont (fun s => Phi_ne_zero a w x0 s)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable x0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
    hcont.continuousAt
theorem linSol_zero (a w h : ℝ → ℝ) (x0 : ℝ) : linSol a w h x0 x0 = 0 := by
  simp [linSol, Phi]
theorem linSol_solves (a w h : ℝ → ℝ) (x0 : ℝ)
    (ha : Continuous a) (hw : Continuous w) (hh : Continuous h) (hane : ∀ x, a x ≠ 0) :
    ∀ x, a x * deriv (linSol a w h x0) x + w x * linSol a w h x0 x = h x := by
  intro x
  have hP : Phi a w x0 x ≠ 0 := Phi_ne_zero a w x0 x
  have hax : a x ≠ 0 := hane x
  have hd : HasDerivAt (linSol a w h x0)
      (-(w x / a x) * Phi a w x0 x * (∫ s in x0..x, ((h s / a s) / Phi a w x0 s))
        + Phi a w x0 x * ((h x / a x) / Phi a w x0 x)) x := by
    unfold linSol
    exact (Phi_hasDerivAt a w x0 ha hw hane x).mul (GPhi_hasDerivAt a w h x0 ha hw hh hane x)
  have hval : deriv (linSol a w h x0) x
      = -(w x / a x) * linSol a w h x0 x + h x / a x := by
    rw [hd.deriv]
    unfold linSol
    field_simp
  rw [hval]
  field_simp
  ring
theorem ubar_solution_exists (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (t x0 : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous h)
    (hane : ∀ x, Abar A φ x t ≠ 0) :
    ∃ u : ℝ → ℝ, u x0 = 0 ∧
      ∀ x, Abar A φ x t * deriv u x + Wcoef A f φ x t * u x = h x :=
  ⟨linSol (fun x => Abar A φ x t) (fun x => Wcoef A f φ x t) h x0,
   linSol_zero _ _ _ x0,
   linSol_solves _ _ _ x0 ha hw hh hane⟩
theorem ubar_solution_bc_minus (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous h)
    (hane : ∀ x, Abar A φ x t ≠ 0) :
    ∃ u : ℝ → ℝ, u (-1) = 0 ∧
      ∀ x, Abar A φ x t * deriv u x + Wcoef A f φ x t * u x = h x :=
  ⟨linSol (fun x => Abar A φ x t) (fun x => Wcoef A f φ x t) h (-1),
   linSol_zero _ _ _ (-1),
   linSol_solves _ _ _ (-1) ha hw hh hane⟩
theorem ubar_solution_bc_plus (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous h)
    (hane : ∀ x, Abar A φ x t ≠ 0) :
    ∃ u : ℝ → ℝ, u 1 = 0 ∧
      ∀ x, Abar A φ x t * deriv u x + Wcoef A f φ x t * u x = h x :=
  ⟨linSol (fun x => Abar A φ x t) (fun x => Wcoef A f φ x t) h 1,
   linSol_zero _ _ _ 1,
   linSol_solves _ _ _ 1 ha hw hh hane⟩
end Diplom
namespace Diplom
noncomputable def Rfun (r : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, r s
noncomputable def Ifun (r Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Rfun r s
noncomputable def Qpart (r Φ : ℝ → ℝ) (ξ : ℝ) : ℝ := Φ ξ * Ifun r Φ ξ
lemma Rfun_hasDerivAt (r : ℝ → ℝ) (hr : Continuous r) (ξ : ℝ) :
    HasDerivAt (Rfun r) (r ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable 0 ξ)
    (hr.stronglyMeasurableAtFilter volume (𝓝 ξ))
    hr.continuousAt
lemma Rfun_continuous (r : ℝ → ℝ) (hr : Continuous r) : Continuous (Rfun r) :=
  intervalIntegral.continuous_primitive (fun a b => hr.intervalIntegrable a b) 0
@[simp] lemma Rfun_zero (r : ℝ → ℝ) : Rfun r 0 = 0 := by
  simp [Rfun]
lemma Ifun_integrand_continuous (r Φ : ℝ → ℝ) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    Continuous fun s : ℝ => (1 / Φ s) * Rfun r s := by
  have hΦcont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  exact (continuous_const.div hΦcont fun s => ne_of_gt (hΦpos s)).mul (Rfun_continuous r hr)
lemma Ifun_hasDerivAt (r Φ : ℝ → ℝ) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (Ifun r Φ) ((1 / Φ ξ) * Rfun r ξ) ξ := by
  have hcont := Ifun_integrand_continuous r Φ hr hΦpos hΦdiff
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ))
    hcont.continuousAt
@[simp] lemma Ifun_zero (r Φ : ℝ → ℝ) : Ifun r Φ 0 = 0 := by
  simp [Ifun]
lemma Qpart_hasDerivAt (r Φ : ℝ → ℝ) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (Qpart r Φ) (deriv Φ ξ * Ifun r Φ ξ + Rfun r ξ) ξ := by
  have h := (hΦdiff ξ).mul (Ifun_hasDerivAt r Φ hr hΦpos hΦdiff ξ)
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
  unfold Qpart
  convert h using 1
  field_simp
lemma deriv_Qpart (r Φ : ℝ → ℝ) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    deriv (Qpart r Φ) ξ = deriv Φ ξ * Ifun r Φ ξ + Rfun r ξ :=
  (Qpart_hasDerivAt r Φ hr hΦpos hΦdiff ξ).deriv
@[simp] lemma Qpart_zero (r Φ : ℝ → ℝ) : Qpart r Φ 0 = 0 := by
  simp [Qpart]
end Diplom
namespace Diplom
theorem Qpart_deriv_deriv (p q r Φ : ℝ → ℝ)
    (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (deriv (Qpart r Φ))
      (p ξ * deriv (Qpart r Φ) ξ + q ξ * Qpart r Φ ξ + r ξ
        + Rfun r ξ * (deriv Φ ξ / Φ ξ - p ξ)) ξ := by
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
  have hfun : deriv (Qpart r Φ) = fun y => deriv Φ y * Ifun r Φ y + Rfun r y :=
    funext fun y => deriv_Qpart r Φ hr hΦpos hΦdiff y
  have hmain : HasDerivAt (deriv (Qpart r Φ))
      ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Ifun r Φ ξ
        + deriv Φ ξ * ((1 / Φ ξ) * Rfun r ξ) + r ξ) ξ := by
    rw [hfun]
    exact ((hΦ ξ).mul (Ifun_hasDerivAt r Φ hr hΦpos hΦdiff ξ)).add
      (Rfun_hasDerivAt r hr ξ)
  convert hmain using 1
  rw [deriv_Qpart r Φ hr hΦpos hΦdiff ξ]
  simp only [Qpart]
  field_simp
  ring
end Diplom
namespace Diplom
lemma deriv_continuous_of_second (p q Φ : ℝ → ℝ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ) :
    Continuous (deriv Φ) :=
  continuous_iff_continuousAt.mpr fun ξ => (hΦ ξ).continuousAt
theorem Qpart_solves (p q r Φ : ℝ → ℝ)
    (_hp : Continuous p) (_hq : Continuous q) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (_hΦdcont : Continuous (deriv Φ))
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (hΦp : ∀ ξ, HasDerivAt Φ (p ξ * Φ ξ) ξ) :
    Qpart r Φ 0 = 0 ∧ deriv (Qpart r Φ) 0 = 0 ∧
      ∀ ξ, HasDerivAt (deriv (Qpart r Φ)) (p ξ * deriv (Qpart r Φ) ξ + q ξ * Qpart r Φ ξ + r ξ) ξ := by
  refine ⟨Qpart_zero r Φ, ?_, ?_⟩
  · rw [deriv_Qpart r Φ hr hΦpos hΦdiff 0]
    simp
  · intro ξ
    have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
    have hzero : Rfun r ξ * (deriv Φ ξ / Φ ξ - p ξ) = 0 := by
      have hd : deriv Φ ξ = p ξ * Φ ξ := (hΦp ξ).deriv
      rw [hd]
      field_simp
      ring
    have h := Qpart_deriv_deriv p q r Φ hr hΦpos hΦdiff hΦ ξ
    rw [hzero, add_zero] at h
    exact h
theorem Qpart_solves_match (p q r Φ : ℝ → ℝ) (c : ℝ)
    (_hp : Continuous p) (_hq : Continuous q) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (_hΦdcont : Continuous (deriv Φ))
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (hΦp : ∀ ξ, HasDerivAt Φ (p ξ * Φ ξ) ξ) :
    ∃ Q : ℝ → ℝ, Q 0 = c ∧
      ∀ ξ, HasDerivAt (deriv Q) (p ξ * deriv Q ξ + q ξ * Q ξ + r ξ) ξ := by
  have hΦ0 : Φ 0 ≠ 0 := ne_of_gt (hΦpos 0)
  refine ⟨fun ξ => Qpart r Φ ξ + c * Φ ξ / Φ 0, ?_, ?_⟩
  · simp only [Qpart_zero, zero_add]
    field_simp
  · intro ξ
    have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
    have hdΦ : deriv Φ ξ = p ξ * Φ ξ := (hΦp ξ).deriv
    have hderiv : deriv (fun y => Qpart r Φ y + c * Φ y / Φ 0)
        = fun y => deriv Φ y * Ifun r Φ y + Rfun r y + c * deriv Φ y / Φ 0 := by
      funext y
      exact ((Qpart_hasDerivAt r Φ hr hΦpos hΦdiff y).add
        (((hΦdiff y).const_mul c).div_const (Φ 0))).deriv
    rw [hderiv]
    have hsecond : HasDerivAt
        (fun y => deriv Φ y * Ifun r Φ y + Rfun r y + c * deriv Φ y / Φ 0)
        ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Ifun r Φ ξ
          + deriv Φ ξ * ((1 / Φ ξ) * Rfun r ξ) + r ξ
          + c * (p ξ * deriv Φ ξ + q ξ * Φ ξ) / Φ 0) ξ := by
      have h1 : HasDerivAt (fun y => deriv Φ y * Ifun r Φ y)
          ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Ifun r Φ ξ
            + deriv Φ ξ * ((1 / Φ ξ) * Rfun r ξ)) ξ :=
        (hΦ ξ).mul (Ifun_hasDerivAt r Φ hr hΦpos hΦdiff ξ)
      have h2 : HasDerivAt (Rfun r) (r ξ) ξ := Rfun_hasDerivAt r hr ξ
      have h3 : HasDerivAt (fun y => c * deriv Φ y / Φ 0)
          (c * (p ξ * deriv Φ ξ + q ξ * Φ ξ) / Φ 0) ξ :=
        ((hΦ ξ).const_mul c).div_const (Φ 0)
      have hsum := (h1.add h2).add h3
      convert hsum using 1
    convert hsecond using 1
    simp only [Qpart]
    rw [hdΦ]
    field_simp
    ring
end Diplom
namespace Diplom
lemma counterexample_hypotheses :
    Continuous (fun _ : ℝ => (0 : ℝ)) ∧ Continuous (fun _ : ℝ => (1 : ℝ)) ∧
    Continuous (deriv Real.exp) ∧ (∀ ξ : ℝ, 0 < Real.exp ξ) := by
  refine ⟨continuous_const, continuous_const, ?_, fun ξ => Real.exp_pos ξ⟩
  rw [Real.deriv_exp]
  exact Real.continuous_exp
theorem Qpart_not_solves_general :
    ¬ HasDerivAt (deriv (Qpart (fun _ : ℝ => (1 : ℝ)) Real.exp))
        ((0 : ℝ) * deriv (Qpart (fun _ : ℝ => (1 : ℝ)) Real.exp) 1
          + 1 * Qpart (fun _ : ℝ => (1 : ℝ)) Real.exp 1 + 1) 1 := by
  intro hbad
  have hgood := Qpart_deriv_deriv (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (1 : ℝ))
    (fun _ : ℝ => (1 : ℝ)) Real.exp
    continuous_const Real.exp_pos
    (fun ξ => by rw [Real.deriv_exp]; exact Real.hasDerivAt_exp ξ)
    (fun ξ => by rw [Real.deriv_exp]; simpa using Real.hasDerivAt_exp ξ) 1
  have huniq := hbad.unique hgood
  have hR : Rfun (fun _ : ℝ => (1 : ℝ)) 1 = 1 := by
    norm_num [Rfun]
  have hE : deriv Real.exp 1 / Real.exp 1 = 1 := by
    rw [Real.deriv_exp]
    field_simp
  rw [hR, hE] at huniq
  norm_num at huniq
end Diplom
namespace Diplom
noncomputable def Pfun (p : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, p s
noncomputable def Efun (p : ℝ → ℝ) (ξ : ℝ) : ℝ := Real.exp (-(Pfun p ξ))
noncomputable def muFun (p Φ : ℝ → ℝ) (ξ : ℝ) : ℝ := Φ ξ ^ 2 * Real.exp (-(Pfun p ξ))
noncomputable def Kfun (p r Φ : ℝ → ℝ) (z : ℝ) : ℝ := Φ z * Efun p z * r z
noncomputable def Sfun (p r Φ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in (0 : ℝ)..s, Kfun p r Φ z
noncomputable def Wfun (p r Φ : ℝ → ℝ) (s : ℝ) : ℝ := (1 / muFun p Φ s) * Sfun p r Φ s
noncomputable def Vfun (p r Φ : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, Wfun p r Φ s
noncomputable def QpartGen (p r Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Φ ξ * ∫ s in (0 : ℝ)..ξ,
    (1 / muFun p Φ s) * ∫ z in (0 : ℝ)..s, Φ z * Real.exp (-(Pfun p z)) * r z
lemma QpartGen_eq (p r Φ : ℝ → ℝ) :
    QpartGen p r Φ = fun ξ => Φ ξ * Vfun p r Φ ξ := by
  funext ξ
  simp only [QpartGen, Vfun, Wfun, Sfun, Kfun, Efun]
end Diplom
namespace Diplom
@[simp] lemma Pfun_zero (p : ℝ → ℝ) : Pfun p 0 = 0 := by
  simp [Pfun]
lemma Pfun_hasDerivAt (p : ℝ → ℝ) (hp : Continuous p) (ξ : ℝ) :
    HasDerivAt (Pfun p) (p ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right
    (hp.intervalIntegrable 0 ξ)
    (hp.stronglyMeasurableAtFilter volume (𝓝 ξ))
    hp.continuousAt
lemma Pfun_continuous (p : ℝ → ℝ) (hp : Continuous p) : Continuous (Pfun p) :=
  intervalIntegral.continuous_primitive (fun a b => hp.intervalIntegrable a b) 0
lemma Efun_pos (p : ℝ → ℝ) (ξ : ℝ) : 0 < Efun p ξ := Real.exp_pos _
lemma Efun_ne_zero (p : ℝ → ℝ) (ξ : ℝ) : Efun p ξ ≠ 0 := ne_of_gt (Efun_pos p ξ)
lemma Efun_zero (p : ℝ → ℝ) : Efun p 0 = 1 := by
  simp [Efun]
lemma Efun_hasDerivAt (p : ℝ → ℝ) (hp : Continuous p) (ξ : ℝ) :
    HasDerivAt (Efun p) (-(p ξ) * Efun p ξ) ξ := by
  have h := (Pfun_hasDerivAt p hp ξ).neg.exp
  unfold Efun
  convert h using 1
  simp only [Pi.neg_apply]
  ring
lemma Efun_continuous (p : ℝ → ℝ) (hp : Continuous p) : Continuous (Efun p) :=
  continuous_iff_continuousAt.mpr fun ξ => (Efun_hasDerivAt p hp ξ).continuousAt
lemma muFun_eq (p Φ : ℝ → ℝ) (ξ : ℝ) :
    muFun p Φ ξ = Φ ξ ^ 2 * Efun p ξ := rfl
lemma muFun_pos (p Φ : ℝ → ℝ) (hΦpos : ∀ ξ, 0 < Φ ξ) (ξ : ℝ) :
    0 < muFun p Φ ξ := by
  unfold muFun
  exact mul_pos (pow_pos (hΦpos ξ) 2) (Real.exp_pos _)
lemma muFun_ne_zero (p Φ : ℝ → ℝ) (hΦpos : ∀ ξ, 0 < Φ ξ) (ξ : ℝ) :
    muFun p Φ ξ ≠ 0 := ne_of_gt (muFun_pos p Φ hΦpos ξ)
lemma muFun_hasDerivAt (p Φ : ℝ → ℝ) (hp : Continuous p)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (muFun p Φ)
      (muFun p Φ ξ * (2 * deriv Φ ξ / Φ ξ - p ξ)) ξ := by
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
  have h := ((hΦdiff ξ).pow 2).mul (Efun_hasDerivAt p hp ξ)
  have hmu : muFun p Φ = fun ξ => Φ ξ ^ 2 * Efun p ξ := by
    funext y
    simp only [muFun, Efun]
  rw [hmu]
  convert h using 1
  simp only [Efun, Pi.pow_apply]
  field_simp
  ring
lemma Kfun_continuous (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    Continuous (Kfun p r Φ) := by
  have hΦcont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  exact ((hΦcont.mul (Efun_continuous p hp)).mul hr)
lemma Sfun_hasDerivAt (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (s : ℝ) :
    HasDerivAt (Sfun p r Φ) (Kfun p r Φ s) s := by
  have hcont := Kfun_continuous p r Φ hp hr hΦdiff
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s))
    hcont.continuousAt
@[simp] lemma Sfun_zero (p r Φ : ℝ → ℝ) : Sfun p r Φ 0 = 0 := by
  simp [Sfun]
lemma Sfun_continuous (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) : Continuous (Sfun p r Φ) :=
  intervalIntegral.continuous_primitive
    (fun a b => (Kfun_continuous p r Φ hp hr hΦdiff).intervalIntegrable a b) 0
end Diplom
namespace Diplom
lemma Wfun_eq_div (p r Φ : ℝ → ℝ) (hΦpos : ∀ ξ, 0 < Φ ξ) :
    Wfun p r Φ = fun y => Sfun p r Φ y / muFun p Φ y := by
  funext y
  have hy : muFun p Φ y ≠ 0 := muFun_ne_zero p Φ hΦpos y
  simp only [Wfun]
  field_simp
lemma Wfun_continuous (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) : Continuous (Wfun p r Φ) := by
  have hMcont : Continuous (muFun p Φ) :=
    continuous_iff_continuousAt.mpr fun y =>
      (muFun_hasDerivAt p Φ hp hΦpos hΦdiff y).continuousAt
  exact continuous_const.div hMcont (fun y => muFun_ne_zero p Φ hΦpos y) |>.mul
    (Sfun_continuous p r Φ hp hr hΦdiff)
lemma Wfun_hasDerivAt (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (s : ℝ) :
    HasDerivAt (Wfun p r Φ)
      (r s / Φ s - (2 * deriv Φ s / Φ s - p s) * Wfun p r Φ s) s := by
  have hΦne : Φ s ≠ 0 := ne_of_gt (hΦpos s)
  have hMne : muFun p Φ s ≠ 0 := muFun_ne_zero p Φ hΦpos s
  have hEne : Efun p s ≠ 0 := Efun_ne_zero p s
  have hW : Wfun p r Φ = fun y => Sfun p r Φ y / muFun p Φ y :=
    Wfun_eq_div p r Φ hΦpos
  rw [hW]
  have hdiv := (Sfun_hasDerivAt p r Φ hp hr hΦdiff s).div
    (muFun_hasDerivAt p Φ hp hΦpos hΦdiff s) hMne
  convert hdiv using 1
  simp only [Kfun, Efun, muFun]
  field_simp
@[simp] lemma Wfun_zero (p r Φ : ℝ → ℝ) : Wfun p r Φ 0 = 0 := by
  simp [Wfun]
lemma Vfun_hasDerivAt (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (Vfun p r Φ) (Wfun p r Φ ξ) ξ := by
  have hcont := Wfun_continuous p r Φ hp hr hΦpos hΦdiff
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ))
    hcont.continuousAt
@[simp] lemma Vfun_zero (p r Φ : ℝ → ℝ) : Vfun p r Φ 0 = 0 := by
  simp [Vfun]
lemma Vfun_continuous (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) : Continuous (Vfun p r Φ) :=
  intervalIntegral.continuous_primitive
    (fun a b => (Wfun_continuous p r Φ hp hr hΦpos hΦdiff).intervalIntegrable a b) 0
lemma QpartGen_hasDerivAt (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    HasDerivAt (QpartGen p r Φ)
      (deriv Φ ξ * Vfun p r Φ ξ + Φ ξ * Wfun p r Φ ξ) ξ := by
  rw [QpartGen_eq]
  exact (hΦdiff ξ).mul (Vfun_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ)
lemma deriv_QpartGen (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) (ξ : ℝ) :
    deriv (QpartGen p r Φ) ξ = deriv Φ ξ * Vfun p r Φ ξ + Φ ξ * Wfun p r Φ ξ :=
  (QpartGen_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ).deriv
@[simp] lemma QpartGen_zero (p r Φ : ℝ → ℝ) : QpartGen p r Φ 0 = 0 := by
  simp [QpartGen, muFun, Pfun]
lemma deriv_QpartGen_zero (p r Φ : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    deriv (QpartGen p r Φ) 0 = 0 := by
  rw [deriv_QpartGen p r Φ hp hr hΦpos hΦdiff 0]
  simp
end Diplom
namespace Diplom
theorem QpartGen_solves (p q r Φ : ℝ → ℝ)
    (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ) :
    QpartGen p r Φ 0 = 0 ∧ deriv (QpartGen p r Φ) 0 = 0 ∧
      ∀ ξ, HasDerivAt (deriv (QpartGen p r Φ))
        (p ξ * deriv (QpartGen p r Φ) ξ + q ξ * QpartGen p r Φ ξ + r ξ) ξ := by
  refine ⟨QpartGen_zero p r Φ, deriv_QpartGen_zero p r Φ hp hr hΦpos hΦdiff, ?_⟩
  intro ξ
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
  have hfun : deriv (QpartGen p r Φ)
      = fun y => deriv Φ y * Vfun p r Φ y + Φ y * Wfun p r Φ y :=
    funext fun y => deriv_QpartGen p r Φ hp hr hΦpos hΦdiff y
  have hmain : HasDerivAt (deriv (QpartGen p r Φ))
      ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Vfun p r Φ ξ
        + deriv Φ ξ * Wfun p r Φ ξ
        + (deriv Φ ξ * Wfun p r Φ ξ
            + Φ ξ * (r ξ / Φ ξ - (2 * deriv Φ ξ / Φ ξ - p ξ) * Wfun p r Φ ξ))) ξ := by
    rw [hfun]
    exact ((hΦ ξ).mul (Vfun_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ)).add
      ((hΦdiff ξ).mul (Wfun_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ))
  convert hmain using 1
  rw [deriv_QpartGen p r Φ hp hr hΦpos hΦdiff ξ]
  simp only [QpartGen_eq]
  field_simp
  ring
theorem QpartGen_solves_match (p q r Φ : ℝ → ℝ) (c : ℝ)
    (hp : Continuous p) (hr : Continuous r)
    (hΦpos : ∀ ξ, 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ) :
    ∃ Q : ℝ → ℝ, Q 0 = c ∧
      ∀ ξ, HasDerivAt (deriv Q) (p ξ * deriv Q ξ + q ξ * Q ξ + r ξ) ξ := by
  have hΦ0 : Φ 0 ≠ 0 := ne_of_gt (hΦpos 0)
  refine ⟨fun ξ => QpartGen p r Φ ξ + c * Φ ξ / Φ 0, ?_, ?_⟩
  · simp only [QpartGen_zero, zero_add]
    field_simp
  · intro ξ
    have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ)
    have hderiv : deriv (fun y => QpartGen p r Φ y + c * Φ y / Φ 0)
        = fun y => deriv Φ y * Vfun p r Φ y + Φ y * Wfun p r Φ y
            + c * deriv Φ y / Φ 0 := by
      funext y
      exact ((QpartGen_hasDerivAt p r Φ hp hr hΦpos hΦdiff y).add
        (((hΦdiff y).const_mul c).div_const (Φ 0))).deriv
    rw [hderiv]
    have hsecond : HasDerivAt
        (fun y => deriv Φ y * Vfun p r Φ y + Φ y * Wfun p r Φ y + c * deriv Φ y / Φ 0)
        ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Vfun p r Φ ξ
          + deriv Φ ξ * Wfun p r Φ ξ
          + (deriv Φ ξ * Wfun p r Φ ξ
              + Φ ξ * (r ξ / Φ ξ - (2 * deriv Φ ξ / Φ ξ - p ξ) * Wfun p r Φ ξ))
          + c * (p ξ * deriv Φ ξ + q ξ * Φ ξ) / Φ 0) ξ := by
      have h1 : HasDerivAt
          (fun y => deriv Φ y * Vfun p r Φ y + Φ y * Wfun p r Φ y)
          ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * Vfun p r Φ ξ
            + deriv Φ ξ * Wfun p r Φ ξ
            + (deriv Φ ξ * Wfun p r Φ ξ
                + Φ ξ * (r ξ / Φ ξ - (2 * deriv Φ ξ / Φ ξ - p ξ) * Wfun p r Φ ξ))) ξ :=
        ((hΦ ξ).mul (Vfun_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ)).add
          ((hΦdiff ξ).mul (Wfun_hasDerivAt p r Φ hp hr hΦpos hΦdiff ξ))
      have h2 : HasDerivAt (fun y => c * deriv Φ y / Φ 0)
          (c * (p ξ * deriv Φ ξ + q ξ * Φ ξ) / Φ 0) ξ :=
        ((hΦ ξ).const_mul c).div_const (Φ 0)
      exact h1.add h2
    convert hsecond using 1
    simp only [QpartGen_eq]
    field_simp
    ring
end Diplom
namespace Diplom
noncomputable def pLayer (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ : ℝ) (Q : ℝ → ℝ)
    (ξ : ℝ) : ℝ :=
  A (φ₀ + Q ξ) x₀ t 0
noncomputable def qLayer (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ : ℝ) (Q : ℝ → ℝ)
    (ξ : ℝ) : ℝ :=
  deriv (fun u => A u x₀ t 0) (φ₀ + Q ξ) * deriv Q ξ
theorem pLayer_hasDerivAt (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ : ℝ) (Q : ℝ → ℝ)
    (hAu : ∀ ξ, HasDerivAt (fun u => A u x₀ t 0)
      (deriv (fun u => A u x₀ t 0) (φ₀ + Q ξ)) (φ₀ + Q ξ))
    (hQd : ∀ ξ, HasDerivAt Q (deriv Q ξ) ξ) :
    ∀ ξ, HasDerivAt (pLayer A x₀ t φ₀ Q) (qLayer A x₀ t φ₀ Q ξ) ξ := by
  intro ξ
  have hinner : HasDerivAt (fun u : ℝ => φ₀ + Q u) (deriv Q ξ) ξ :=
    (hQd ξ).const_add φ₀
  have hmain : HasDerivAt ((fun u => A u x₀ t 0) ∘ fun u : ℝ => φ₀ + Q u)
      (deriv (fun u => A u x₀ t 0) (φ₀ + Q ξ) * deriv Q ξ) ξ :=
    (hAu ξ).comp ξ hinner
  show HasDerivAt (fun u : ℝ => A (φ₀ + Q u) x₀ t 0)
      (deriv (fun u => A u x₀ t 0) (φ₀ + Q ξ) * deriv Q ξ) ξ
  simpa [Function.comp_def] using hmain
theorem Phi_solves_hom (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ : ℝ) (Q : ℝ → ℝ)
    (hAcont : Continuous (fun s => A s x₀ t 0))
    (hQ : ∀ ξ, HasDerivAt Q (∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0) ξ) :
    ∀ ξ, HasDerivAt (deriv Q) (pLayer A x₀ t φ₀ Q ξ * deriv Q ξ) ξ := by
  have hF : ∀ v : ℝ, HasDerivAt (fun u => ∫ s in φ₀..u, A s x₀ t 0) (A v x₀ t 0) v :=
    fun v => (hAcont.integral_hasStrictDerivAt φ₀ v).hasDerivAt

  have hfun : deriv Q = fun u => ∫ s in φ₀..(φ₀ + Q u), A s x₀ t 0 := by
    funext u
    exact (hQ u).deriv

  intro ξ
  have hval : deriv Q ξ = ∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0 := (hQ ξ).deriv
  have hinner : HasDerivAt (fun u : ℝ => φ₀ + Q u) (∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0) ξ :=
    (hQ ξ).const_add φ₀
  have hmain : HasDerivAt (fun u : ℝ => ∫ s in φ₀..(φ₀ + Q u), A s x₀ t 0)
      (A (φ₀ + Q ξ) x₀ t 0 * ∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0) ξ := by
    have h := (hF (φ₀ + Q ξ)).comp ξ hinner
    simpa [Function.comp_def] using h
  rw [hval, hfun]
  show HasDerivAt (fun u : ℝ => ∫ s in φ₀..(φ₀ + Q u), A s x₀ t 0)
      (A (φ₀ + Q ξ) x₀ t 0 * ∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0) ξ
  exact hmain
theorem Qk_homogeneous (p q Φ : ℝ → ℝ)
    (hp : ∀ ξ, HasDerivAt Φ (p ξ * Φ ξ) ξ)
    (hpq : ∀ ξ, HasDerivAt p (q ξ) ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ := by
  intro ξ
  have hfun : deriv Φ = fun y => p y * Φ y := by
    funext y
    exact (hp y).deriv
  have hd : deriv Φ ξ = p ξ * Φ ξ := (hp ξ).deriv
  have hmain : HasDerivAt (fun y => p y * Φ y) (q ξ * Φ ξ + p ξ * (p ξ * Φ ξ)) ξ :=
    (hpq ξ).mul (hp ξ)
  rw [hd, hfun]
  convert hmain using 1
  ring
theorem Qk_exists (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ c : ℝ) (Q Qh : ℝ → ℝ)
    (hAcont : Continuous (fun ξ => pLayer A x₀ t φ₀ Q ξ))
    (hQh : Continuous Qh)
    (hΦpos : ∀ ξ, 0 < deriv Q ξ)
    (hΦdiff : ∀ ξ, HasDerivAt (deriv Q) (deriv (deriv Q) ξ) ξ)
    (hhom : ∀ ξ, HasDerivAt (deriv (deriv Q))
      (pLayer A x₀ t φ₀ Q ξ * deriv (deriv Q) ξ + qLayer A x₀ t φ₀ Q ξ * deriv Q ξ) ξ) :
    ∃ R : ℝ → ℝ, R 0 = c ∧
      ∀ ξ, HasDerivAt (deriv R)
        (pLayer A x₀ t φ₀ Q ξ * deriv R ξ + qLayer A x₀ t φ₀ Q ξ * R ξ + Qh ξ) ξ :=
  QpartGen_solves_match (pLayer A x₀ t φ₀ Q) (qLayer A x₀ t φ₀ Q) Qh (deriv Q) c
    hAcont hQh hΦpos hΦdiff hhom
theorem Qk_exists_of_layer (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ t φ₀ c : ℝ) (Q Qh : ℝ → ℝ)
    (hAcont : Continuous (fun s => A s x₀ t 0))
    (hAu : ∀ v, HasDerivAt (fun u => A u x₀ t 0) (deriv (fun u => A u x₀ t 0) v) v)
    (hQ : ∀ ξ, HasDerivAt Q (∫ s in φ₀..(φ₀ + Q ξ), A s x₀ t 0) ξ)
    (hQd : ∀ ξ, HasDerivAt Q (deriv Q ξ) ξ)
    (hQh : Continuous Qh)
    (hΦpos : ∀ ξ, 0 < deriv Q ξ)
    (hΦdiff : ∀ ξ, HasDerivAt (deriv Q) (deriv (deriv Q) ξ) ξ) :
    ∃ R : ℝ → ℝ, R 0 = c ∧
      ∀ ξ, HasDerivAt (deriv R)
        (pLayer A x₀ t φ₀ Q ξ * deriv R ξ + qLayer A x₀ t φ₀ Q ξ * R ξ + Qh ξ) ξ := by
  have hp : ∀ ξ, HasDerivAt (deriv Q) (pLayer A x₀ t φ₀ Q ξ * deriv Q ξ) ξ :=
    Phi_solves_hom A x₀ t φ₀ Q hAcont hQ
  have hpq : ∀ ξ, HasDerivAt (pLayer A x₀ t φ₀ Q) (qLayer A x₀ t φ₀ Q ξ) ξ :=
    pLayer_hasDerivAt A x₀ t φ₀ Q (fun ξ => hAu (φ₀ + Q ξ)) hQd
  have hhom : ∀ ξ, HasDerivAt (deriv (deriv Q))
      (pLayer A x₀ t φ₀ Q ξ * deriv (deriv Q) ξ + qLayer A x₀ t φ₀ Q ξ * deriv Q ξ) ξ :=
    Qk_homogeneous (pLayer A x₀ t φ₀ Q) (qLayer A x₀ t φ₀ Q) (deriv Q) hp hpq hΦdiff
  have hcont : Continuous (fun ξ => pLayer A x₀ t φ₀ Q ξ) := by
    have hQc : Continuous Q := by
      rw [continuous_iff_continuousAt]
      exact fun ξ => (hQd ξ).continuousAt
    simpa [pLayer, Function.comp_def] using hAcont.comp (continuous_const.add hQc)
  exact Qk_exists A x₀ t φ₀ c Q Qh hcont hQh hΦpos hΦdiff hhom
end Diplom
namespace Diplom
set_option linter.unusedVariables false in
theorem Phi_bound (A : ℝ → ℝ) (φ q0 M κ : ℝ) (Q : ℝ → ℝ)
    (hq0 : 0 < q0) (hM : 0 < M) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hFle : ∀ v, φ < v → v ≤ φ + q0 → ∫ s in φ..v, A s ≤ M * (v - φ)) :
    ∀ ξ, ξ ≤ 0 → deriv Q ξ ≤ M * q0 * Real.exp (κ * ξ) := by
  intro ξ hξ
  obtain ⟨hQp, hQl⟩ := hQpos ξ hξ
  have h2 : ∫ s in φ..(φ + Q ξ), A s ≤ M * ((φ + Q ξ) - φ) :=
    hFle (φ + Q ξ) (by linarith) (by linarith)
  have h3 : M * ((φ + Q ξ) - φ) = M * Q ξ := by ring
  have h4 : M * Q ξ ≤ M * q0 * Real.exp (κ * ξ) := by
    have := mul_le_mul_of_nonneg_left (hQbound ξ hξ) hM.le
    calc M * Q ξ ≤ M * (q0 * Real.exp (κ * ξ)) := this
      _ = M * q0 * Real.exp (κ * ξ) := by ring
  rw [hF ξ hξ]
  linarith
set_option linter.unusedVariables false in
theorem Phi_nonneg_of_continuousOn (A : ℝ → ℝ) (φ q0 κ : ℝ) (Q : ℝ → ℝ)
    (hq0 : 0 < q0) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hQcont : ContinuousOn Q (Iic 0)) :
    ∀ ξ, ξ ≤ 0 → 0 ≤ deriv Q ξ := by
  intro ξ₀ hξ₀
  by_contra hcon
  rw [not_le] at hcon
  have key : ∀ ξ₁, ξ₁ ≤ ξ₀ → Q ξ₀ ≤ Q ξ₁ := by
    intro ξ₁ hξ₁
    by_contra hlt
    rw [not_le] at hlt
    set c : ℝ := Q ξ₀ with hcdef
    set S : Set ℝ := Icc ξ₁ ξ₀ ∩ Q ⁻¹' {c} with hSdef
    have hSclosed : IsClosed S := by
      have hc' : IsClosed (Iic (0 : ℝ) ∩ Q ⁻¹' {c}) :=
        hQcont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_singleton
      have hsub : S = Icc ξ₁ ξ₀ ∩ (Iic (0 : ℝ) ∩ Q ⁻¹' {c}) := by
        rw [hSdef]
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, le_trans h2 hξ₀, h3⟩
        · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      rw [hsub]
      exact isClosed_Icc.inter hc'
    have hSne : S.Nonempty := by
      refine ⟨ξ₀, ?_⟩
      rw [hSdef]
      exact ⟨⟨hξ₁, le_rfl⟩, rfl⟩
    have hSbdd : BddBelow S := by
      refine ⟨ξ₁, ?_⟩
      rintro x hx
      rw [hSdef] at hx
      exact hx.1.1
    have hmS : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hmIcc : sInf S ∈ Icc ξ₁ ξ₀ := hmS.1
    have hmval : Q (sInf S) = c := hmS.2
    have hm_gt : ξ₁ < sInf S := by
      rcases lt_or_eq_of_le hmIcc.1 with h | h
      · exact h
      · exfalso
        have hQe : Q ξ₁ = Q ξ₀ := by rw [h, hmval, hcdef]
        linarith
    have hbelow : ∀ x, ξ₁ ≤ x → x < sInf S → Q x < c := by
      intro x hx1 hxm
      have hxle : x ≤ ξ₀ := le_trans hxm.le hmIcc.2
      rcases lt_trichotomy (Q x) c with h | h | h
      · exact h
      · exfalso
        have hxS : x ∈ S := by
          rw [hSdef]
          exact ⟨⟨hx1, hxle⟩, h⟩
        have := csInf_le hSbdd hxS
        linarith
      · exfalso
        have hcont : ContinuousOn Q (Icc ξ₁ x) :=
          hQcont.mono (fun y hy => le_trans hy.2 (le_trans hxle hξ₀))
        have hmem : c ∈ Icc (Q ξ₁) (Q x) := ⟨hlt.le, h.le⟩
        obtain ⟨z, hzI, hzv⟩ := intermediate_value_Icc hx1 hcont hmem
        have hzS : z ∈ S := by
          rw [hSdef]
          exact ⟨⟨hzI.1, le_trans hzI.2 hxle⟩, hzv⟩
        have := csInf_le hSbdd hzS
        linarith [hzI.2]
    have hm0 : sInf S ≤ 0 := le_trans hmIcc.2 hξ₀
    have hdm : deriv Q (sInf S) = deriv Q ξ₀ := by
      rw [hF (sInf S) hm0, hF ξ₀ hξ₀, hmval, hcdef]
    have hnegm : deriv Q (sInf S) < 0 := by rw [hdm]; exact hcon
    have hdiff : DifferentiableAt ℝ Q (sInf S) :=
      differentiableAt_of_deriv_ne_zero (ne_of_lt hnegm)
    have hslope : Filter.Tendsto (slope Q (sInf S)) (𝓝[<] (sInf S))
        (𝓝 (deriv Q (sInf S))) :=
      hdiff.hasDerivAt.tendsto_slope.mono_left
        (nhdsWithin_mono (sInf S) (fun x hx => ne_of_lt hx))
    have hev : ∀ᶠ x in 𝓝[<] (sInf S), 0 ≤ slope Q (sInf S) x := by
      have h1 : ∀ᶠ x in 𝓝[<] (sInf S), x ∈ Iio (sInf S) := self_mem_nhdsWithin
      have h2 : ∀ᶠ x in 𝓝[<] (sInf S), x ∈ Ioi ξ₁ :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hm_gt)
      filter_upwards [h1, h2] with x hx1 hx2
      have hQlt : Q x < Q (sInf S) := by
        have := hbelow x hx2.le hx1
        rwa [← hmval] at this
      have hnum : Q x - Q (sInf S) < 0 := sub_neg.mpr hQlt
      have hden : x - sInf S < 0 := sub_neg.mpr hx1
      rw [slope_def_field]
      exact (div_pos_of_neg_of_neg hnum hden).le
    have := ge_of_tendsto hslope hev
    linarith
  have hpos0 : 0 < Q ξ₀ := (hQpos ξ₀ hξ₀).1
  have htend : Filter.Tendsto (fun ξ : ℝ => q0 * Real.exp (κ * ξ)) Filter.atBot (𝓝 0) := by
    have hexp : Filter.Tendsto (fun ξ : ℝ => Real.exp (κ * ξ)) Filter.atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((Filter.tendsto_const_mul_atBot_of_pos hκ).2 Filter.tendsto_id)
    simpa using hexp.const_mul q0
  have hev2 : ∀ᶠ ξ : ℝ in Filter.atBot, q0 * Real.exp (κ * ξ) < Q ξ₀ :=
    (tendsto_order.1 htend).2 (Q ξ₀) hpos0
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hev2
  have h5 : Q ξ₀ ≤ Q (min a ξ₀) := key (min a ξ₀) (min_le_right _ _)
  have h6 : Q (min a ξ₀) ≤ q0 * Real.exp (κ * (min a ξ₀)) :=
    hQbound (min a ξ₀) (le_trans (min_le_right _ _) hξ₀)
  have h7 : q0 * Real.exp (κ * (min a ξ₀)) < Q ξ₀ :=
    ha (min a ξ₀) (min_le_left _ _)
  linarith
theorem Phi_abs_bound (A : ℝ → ℝ) (φ q0 M κ : ℝ) (Q : ℝ → ℝ)
    (hq0 : 0 < q0) (hM : 0 < M) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hFle : ∀ v, φ < v → v ≤ φ + q0 → ∫ s in φ..v, A s ≤ M * (v - φ))
    (hΦnonneg : ∀ ξ, ξ ≤ 0 → 0 ≤ deriv Q ξ) :
    ∀ ξ, ξ ≤ 0 → |deriv Q ξ| ≤ M * q0 * Real.exp (κ * ξ) := by
  intro ξ hξ
  have hup := Phi_bound A φ q0 M κ Q hq0 hM hκ hQpos hQbound hF hFle ξ hξ
  rw [abs_of_nonneg (hΦnonneg ξ hξ)]
  exact hup
theorem Phi_bound_abs (A : ℝ → ℝ) (φ q0 M κ : ℝ) (Q : ℝ → ℝ)
    (hq0 : 0 < q0) (hM : 0 < M) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hFle : ∀ v, φ < v → v ≤ φ + q0 → ∫ s in φ..v, A s ≤ M * (v - φ))
    (hQcont : ContinuousOn Q (Iic 0)) :
    ∀ ξ, ξ ≤ 0 → |deriv Q ξ| ≤ M * q0 * Real.exp (κ * ξ) :=
  Phi_abs_bound A φ q0 M κ Q hq0 hM hκ hQpos hQbound hF hFle
    (Phi_nonneg_of_continuousOn A φ q0 κ Q hq0 hκ hQpos hQbound hF hQcont)
theorem hom_decay (Φ : ℝ → ℝ) (c κ C : ℝ)
    (hκ : 0 < κ) (hC : 0 < C)
    (hΦ0 : Φ 0 ≠ 0)
    (hΦbound : ∀ ξ, ξ ≤ 0 → |Φ ξ| ≤ C * Real.exp (κ * ξ)) :
    Filter.Tendsto (fun ξ => c * Φ ξ / Φ 0) Filter.atBot (𝓝 0) := by
  set f : ℝ → ℝ := fun ξ => c * Φ ξ / Φ 0 with hf
  set g : ℝ → ℝ := fun ξ => if ξ ≤ 0 then f ξ else 0 with hg
  have hΦ0pos : 0 < |Φ 0| := abs_pos.mpr hΦ0
  have hexpT : Filter.Tendsto (fun ξ : ℝ => Real.exp (κ * ξ)) Filter.atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Filter.tendsto_const_mul_atBot_of_pos hκ).2 Filter.tendsto_id)
  have hpt : ∀ ξ, ‖g ξ‖ ≤ (|c| * C / |Φ 0|) * Real.exp (κ * ξ) := by
    intro ξ
    by_cases h : ξ ≤ 0
    · have hbnd : |Φ ξ| ≤ C * Real.exp (κ * ξ) := hΦbound ξ h
      have h1 : |f ξ| ≤ (|c| * C / |Φ 0|) * Real.exp (κ * ξ) := by
        have h2 : |f ξ| = |c| * |Φ ξ| / |Φ 0| := by
          simp only [hf, abs_div, abs_mul]
        rw [h2, div_le_iff₀ hΦ0pos]
        have h3 : |c| * |Φ ξ| ≤ |c| * (C * Real.exp (κ * ξ)) :=
          mul_le_mul_of_nonneg_left hbnd (abs_nonneg c)
        calc |c| * |Φ ξ| ≤ |c| * (C * Real.exp (κ * ξ)) := h3
          _ = (|c| * C / |Φ 0|) * Real.exp (κ * ξ) * |Φ 0| := by
              field_simp
      simpa [hg, h, Real.norm_eq_abs] using h1
    · have hzero : g ξ = 0 := by simp [hg, h]
      rw [hzero, norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hbound : Filter.Tendsto (fun ξ : ℝ => (|c| * C / |Φ 0|) * Real.exp (κ * ξ))
      Filter.atBot (𝓝 0) := by
    simpa using hexpT.const_mul (|c| * C / |Φ 0|)
  have hgt : Filter.Tendsto g Filter.atBot (𝓝 0) := squeeze_zero_norm hpt hbound
  have heq : g =ᶠ[Filter.atBot] f := by
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with ξ hξ
    simp [hg, hξ]
  exact Filter.Tendsto.congr' heq hgt
theorem Qk_decay_homogeneous (A : ℝ → ℝ) (φ q0 M κ : ℝ) (Q : ℝ → ℝ) (c : ℝ)
    (hq0 : 0 < q0) (hM : 0 < M) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hFle : ∀ v, φ < v → v ≤ φ + q0 → ∫ s in φ..v, A s ≤ M * (v - φ))
    (hQcont : ContinuousOn Q (Iic 0))
    (hΦ0 : deriv Q 0 ≠ 0) :
    Filter.Tendsto (fun ξ => c * deriv Q ξ / deriv Q 0) Filter.atBot (𝓝 0) :=
  hom_decay (deriv Q) c κ (M * q0) hκ (mul_pos hM hq0) hΦ0
    (Phi_bound_abs A φ q0 M κ Q hq0 hM hκ hQpos hQbound hF hFle hQcont)
theorem Qk_decay_homogeneous_of_nonneg (A : ℝ → ℝ) (φ q0 M κ : ℝ) (Q : ℝ → ℝ) (c : ℝ)
    (hq0 : 0 < q0) (hM : 0 < M) (hκ : 0 < κ)
    (hQpos : ∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0)
    (hQbound : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (κ * ξ))
    (hF : ∀ ξ, ξ ≤ 0 → deriv Q ξ = ∫ s in φ..(φ + Q ξ), A s)
    (hFle : ∀ v, φ < v → v ≤ φ + q0 → ∫ s in φ..v, A s ≤ M * (v - φ))
    (hΦnonneg : ∀ ξ, ξ ≤ 0 → 0 ≤ deriv Q ξ)
    (hΦ0 : deriv Q 0 ≠ 0) :
    Filter.Tendsto (fun ξ => c * deriv Q ξ / deriv Q 0) Filter.atBot (𝓝 0) :=
  hom_decay (deriv Q) c κ (M * q0) hκ (mul_pos hM hq0) hΦ0
    (Phi_abs_bound A φ q0 M κ Q hq0 hM hκ hQpos hQbound hF hFle hΦnonneg)
end Diplom
namespace Diplom
noncomputable def Inner (Qh : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in Set.Iic s, Qh z
noncomputable def IfunL (Φ Qh : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Inner Qh s
noncomputable def QpartL (Φ Qh : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Φ ξ * ∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Inner Qh s
lemma QpartL_eq (Φ Qh : ℝ → ℝ) : QpartL Φ Qh = fun ξ => Φ ξ * IfunL Φ Qh ξ := rfl
lemma Inner_eq_add_interval (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume) (t : ℝ) :
    Inner Qh t = (∫ z in Set.Iic (0 : ℝ), Qh z) + ∫ z in (0 : ℝ)..t, Qh z := by
  rcases lt_or_ge t 0 with ht | ht
  · have hIt : IntegrableOn Qh (Set.Iic t) volume := hInt.mono_set (Set.Iic_subset_Iic.2 ht.le)
    have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := Qh) (a := t) (b := 0)
      hIt hInt
    have hsymm : (∫ z in (0 : ℝ)..t, Qh z) = -(∫ z in t..(0 : ℝ), Qh z) := by
      rw [intervalIntegral.integral_symm]
    rw [Inner, hsymm]
    linarith
  · have hIoc : IntegrableOn Qh (Set.Ioc (0 : ℝ) t) volume := by
      have h' := hQh.intervalIntegrable (μ := volume) 0 t
      rw [IntervalIntegrable] at h'
      exact h'.1
    have hset : Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) t = Set.Iic t :=
      Set.Iic_union_Ioc_eq_Iic ht
    calc Inner Qh t = ∫ z in Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) t, Qh z := by rw [Inner, hset]
      _ = (∫ z in Set.Iic (0 : ℝ), Qh z) + ∫ z in Set.Ioc (0 : ℝ) t, Qh z :=
            setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hInt hIoc
      _ = (∫ z in Set.Iic (0 : ℝ), Qh z) + ∫ z in (0 : ℝ)..t, Qh z := by
            rw [intervalIntegral.integral_of_le ht]
lemma Inner_continuous (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume) : Continuous (Inner Qh) := by
  have hfun : Inner Qh = fun t => (∫ z in Set.Iic (0 : ℝ), Qh z) + ∫ z in (0 : ℝ)..t, Qh z :=
    funext fun t => Inner_eq_add_interval Qh hQh hInt t
  rw [hfun]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (μ := volume) (f := Qh)
      (fun a b => hQh.intervalIntegrable a b) 0)
lemma Inner_hasDerivAt_all (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume) (s : ℝ) :
    HasDerivAt (Inner Qh) (Qh s) s := by
  have hfun : Inner Qh = fun t => (∫ z in Set.Iic (0 : ℝ), Qh z) + ∫ z in (0 : ℝ)..t, Qh z :=
    funext fun t => Inner_eq_add_interval Qh hQh hInt t
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right (hQh.intervalIntegrable 0 s)
    (hQh.stronglyMeasurableAtFilter volume (𝓝 s)) hQh.continuousAt).const_add _
theorem Inner_hasDerivAt (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume) :
    ∀ s, s ≤ 0 → HasDerivAt (Inner Qh) (Qh s) s :=
  fun s _ => Inner_hasDerivAt_all Qh hQh hInt s
lemma QpartL_zero (Φ Qh : ℝ → ℝ) : QpartL Φ Qh 0 = 0 := by
  simp [QpartL]
lemma abs_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ Set.uIcc a b) : |x| ≤ max |a| |b| := by
  rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_le]
    exact ⟨le_trans (le_trans (neg_le_neg (le_max_left |a| |b|)) (neg_abs_le a)) h1,
      le_trans (le_trans h2 (le_abs_self b)) (le_max_right |a| |b|)⟩
  · rw [abs_le]
    exact ⟨le_trans (le_trans (neg_le_neg (le_max_right |a| |b|)) (neg_abs_le b)) h1,
      le_trans (le_trans h2 (le_abs_self a)) (le_max_left |a| |b|)⟩
lemma uIcc_zero_subset_Iio {ξ δ : ℝ} (hξ : ξ < 0) (hδ : 0 < δ) :
    Set.uIcc (0 : ℝ) ξ ⊆ Set.Iio δ := by
  intro x hx
  rcases Set.mem_uIcc.mp hx with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact lt_of_lt_of_le (lt_of_le_of_lt h2 hξ) hδ.le
  · exact lt_of_le_of_lt h2 hδ
lemma uIcc_zero_subset_ball {ξ δ : ℝ} (hξ : |ξ| < δ) :
    Set.uIcc (0 : ℝ) ξ ⊆ Metric.ball (0 : ℝ) δ := by
  intro y hy
  have hyle : |y| ≤ |ξ| := by
    have h' := abs_le_of_mem_uIcc hy
    rwa [abs_zero, max_eq_right (abs_nonneg ξ)] at h'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hyle hξ
lemma pos_of_abs_lt {Φ : ℝ → ℝ} {δ y : ℝ}
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ) (hδball : ∀ y, |y| < δ → 0 < Φ y) (hy : y < δ) :
    0 < Φ y := by
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact hΦpos y hy0.le
  · exact hδball y (by rwa [abs_of_nonneg hy0])
lemma integrand_continuousOn_Iic (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) (Set.Iic 0) := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hInner : Continuous (Inner Qh) := Inner_continuous Qh hQh hInt
  exact (continuousOn_const.div hΦcont.continuousOn
    (fun y hy => ne_of_gt (hΦpos y hy))).mul hInner.continuousOn
lemma integrand_continuousOn_pos (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) {y : ℝ | Φ y ≠ 0} := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hInner : Continuous (Inner Qh) := Inner_continuous Qh hQh hInt
  exact (continuousOn_const.div hΦcont.continuousOn (fun y hy => hy)).mul hInner.continuousOn
lemma integrand_continuousOn_Iio (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) (Set.Iio δ) :=
  (integrand_continuousOn_pos Φ Qh hQh hInt hΦdiff).mono
    (fun _ hy => ne_of_gt (pos_of_abs_lt hΦpos hδball hy))
lemma integrand_continuousOn_ball (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) (Metric.ball (0 : ℝ) δ) :=
  (integrand_continuousOn_pos Φ Qh hQh hInt hΦdiff).mono
    (fun y hy => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact ne_of_gt (hδball y hy))
lemma IfunL_hasDerivAt_of_open (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (ξ : ℝ) (hΦξ : Φ ξ ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hsub : Set.uIcc 0 ξ ⊆ U)
    (hcont : ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) U) :
    HasDerivAt (IfunL Φ Qh) ((1 / Φ ξ) * Inner Qh ξ) ξ := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hInner : Continuous (Inner Qh) := Inner_continuous Qh hQh hInt
  have hci : ContinuousAt (fun s : ℝ => (1 / Φ s) * Inner Qh s) ξ :=
    (continuousAt_const.div hΦcont.continuousAt hΦξ).mul hInner.continuousAt
  have hξU : ξ ∈ U := hsub Set.right_mem_uIcc
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => (1 / Φ s) * Inner Qh s) (𝓝 ξ) volume :=
    hcont.stronglyMeasurableAtFilter hU ξ hξU
  have hii : IntervalIntegrable (fun s : ℝ => (1 / Φ s) * Inner Qh s) volume 0 ξ :=
    (hcont.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hii hmeas hci
lemma QpartL_hasDerivAt_of_open (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (ξ : ℝ) (hΦξ : Φ ξ ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hsub : Set.uIcc 0 ξ ⊆ U)
    (hcont : ContinuousOn (fun s : ℝ => (1 / Φ s) * Inner Qh s) U) :
    HasDerivAt (QpartL Φ Qh) (deriv Φ ξ * IfunL Φ Qh ξ + Inner Qh ξ) ξ := by
  have hI := IfunL_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ hΦξ U hU hsub hcont
  have hmul := (hΦdiff ξ).mul hI
  rw [QpartL_eq]
  convert hmul using 1
  field_simp
lemma exists_pos_ball (Φ : ℝ → ℝ) (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (h0 : 0 < Φ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y| < δ → 0 < Φ y := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < Φ y := hΦcont.continuousAt (isOpen_Ioi.mem_nhds h0)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  exact ⟨δ, hδ, fun y hy => hb y (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hy)⟩
lemma QpartL_hasDerivAt_of_lt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδ : 0 < δ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : ξ < 0) :
    HasDerivAt (QpartL Φ Qh) (deriv Φ ξ * IfunL Φ Qh ξ + Inner Qh ξ) ξ :=
  QpartL_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ (ne_of_gt (hΦpos ξ hξ.le))
    (Set.Iio δ) isOpen_Iio (uIcc_zero_subset_Iio hξ hδ)
    (integrand_continuousOn_Iio Φ Qh hQh hInt hΦdiff δ hΦpos hδball)
lemma QpartL_hasDerivAt_of_abs_lt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : |ξ| < δ) :
    HasDerivAt (QpartL Φ Qh) (deriv Φ ξ * IfunL Φ Qh ξ + Inner Qh ξ) ξ :=
  QpartL_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ (ne_of_gt (hδball ξ hξ))
    (Metric.ball (0 : ℝ) δ) Metric.isOpen_ball (uIcc_zero_subset_ball hξ)
    (integrand_continuousOn_ball Φ Qh hQh hInt hΦdiff δ hδball)
lemma deriv_QpartL_of_abs_lt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : |ξ| < δ) :
    deriv (QpartL Φ Qh) ξ = deriv Φ ξ * IfunL Φ Qh ξ + Inner Qh ξ :=
  (QpartL_hasDerivAt_of_abs_lt Φ Qh hQh hInt hΦdiff δ hδball ξ hξ).deriv
lemma deriv_QpartL_eventually (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδ : 0 < δ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ∀ ξ, ξ ≤ 0 →
      deriv (QpartL Φ Qh) =ᶠ[𝓝 ξ] fun y => deriv Φ y * IfunL Φ Qh y + Inner Qh y := by
  intro ξ hξ
  rcases lt_or_eq_of_le hξ with hlt | heq
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ξ (by linarith : (0 : ℝ) < -ξ)) ?_
    intro y hy
    have hy' : y < 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      linarith [hy.1]
    exact (QpartL_hasDerivAt_of_lt Φ Qh hQh hInt hΦpos hΦdiff δ hδ hδball y hy').deriv
  · rw [heq]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) ?_
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact deriv_QpartL_of_abs_lt Φ Qh hQh hInt hΦdiff δ hδball y hy
theorem QpartL_deriv_deriv (p q Qh Φ : ℝ → ℝ)
    (hQh : Continuous Qh) (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (ξ : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (deriv (QpartL Φ Qh))
      (p ξ * deriv (QpartL Φ Qh) ξ + q ξ * QpartL Φ Qh ξ + Qh ξ
        + Inner Qh ξ * (deriv Φ ξ / Φ ξ - p ξ)) ξ := by
  obtain ⟨δ, hδ, hδball⟩ := exists_pos_ball Φ hΦdiff (hΦpos 0 le_rfl)
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ hξ)
  have hI : HasDerivAt (IfunL Φ Qh) ((1 / Φ ξ) * Inner Qh ξ) ξ := by
    rcases lt_or_eq_of_le hξ with hlt | heq
    · exact IfunL_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ hΦne (Set.Iio δ) isOpen_Iio
        (uIcc_zero_subset_Iio hlt hδ)
        (integrand_continuousOn_Iio Φ Qh hQh hInt hΦdiff δ hΦpos hδball)
    · subst heq
      exact IfunL_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff 0 hΦne (Metric.ball (0 : ℝ) δ)
        Metric.isOpen_ball (uIcc_zero_subset_ball (by simpa using hδ))
        (integrand_continuousOn_ball Φ Qh hQh hInt hΦdiff δ hδball)
  have hInner := Inner_hasDerivAt_all Qh hQh hInt ξ
  have hsecond : HasDerivAt
      (fun y => deriv Φ y * IfunL Φ Qh y + Inner Qh y)
      ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * IfunL Φ Qh ξ
        + deriv Φ ξ * ((1 / Φ ξ) * Inner Qh ξ) + Qh ξ) ξ :=
    ((hΦ ξ).mul hI).add hInner
  have hev := deriv_QpartL_eventually Φ Qh hQh hInt hΦpos hΦdiff δ hδ hδball ξ hξ
  have hmain := hsecond.congr_of_eventuallyEq hev
  have hderiv : deriv (QpartL Φ Qh) ξ = deriv Φ ξ * IfunL Φ Qh ξ + Inner Qh ξ :=
    hev.eq_of_nhds
  convert hmain using 1
  rw [hderiv, QpartL_eq]
  set I := IfunL Φ Qh ξ
  field_simp
  ring
theorem QpartL_solves (p q Qh Φ : ℝ → ℝ)
    (_hp : Continuous p) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Iic (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (hΦp : ∀ ξ, HasDerivAt Φ (p ξ * Φ ξ) ξ) :
    QpartL Φ Qh 0 = 0 ∧
      ∀ ξ, ξ ≤ 0 → HasDerivAt (deriv (QpartL Φ Qh))
        (p ξ * deriv (QpartL Φ Qh) ξ + q ξ * QpartL Φ Qh ξ + Qh ξ) ξ := by
  refine ⟨QpartL_zero Φ Qh, fun ξ hξ => ?_⟩
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ hξ)
  have hzero : Inner Qh ξ * (deriv Φ ξ / Φ ξ - p ξ) = 0 := by
    have hd : deriv Φ ξ = p ξ * Φ ξ := (hΦp ξ).deriv
    rw [hd]
    field_simp
    ring
  have h := QpartL_deriv_deriv p q Qh Φ hQh hInt hΦpos hΦdiff hΦ ξ hξ
  rw [hzero, add_zero] at h
  exact h
lemma integral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hc, integral_exp]
  simp [smul_eq_mul, div_eq_inv_mul]
theorem QpartL_decay (Φ Qh : ℝ → ℝ) (κ lam c1 c2 Ch : ℝ)
    (hκ : 0 < κ) (hκlam : κ < lam) (hc1 : 0 < c1) (hc2 : 0 < c2) (hCh : 0 < Ch)
    (hΦlower : ∀ ξ, ξ ≤ 0 → c1 * Real.exp (κ * ξ) ≤ Φ ξ)
    (hΦupper : ∀ ξ, ξ ≤ 0 → Φ ξ ≤ c2 * Real.exp (κ * ξ))
    (hQh : ∀ z, z ≤ 0 → |Qh z| ≤ Ch * Real.exp (lam * z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ξ ≤ 0 → |QpartL Φ Qh ξ| ≤ C * Real.exp (κ * ξ) := by
  have hlam : 0 < lam := lt_trans hκ hκlam
  have hc : 0 < lam - κ := by linarith
  have hΦpos : ∀ ξ, ξ ≤ 0 → 0 < Φ ξ := fun ξ hξ =>
    lt_of_lt_of_le (by positivity) (hΦlower ξ hξ)

  have hInner : ∀ s, s ≤ 0 → |Inner Qh s| ≤ Ch / lam * Real.exp (lam * s) := by
    intro s hs
    have hExpInt : IntegrableOn (fun z => Ch * Real.exp (lam * z)) (Set.Iic s) volume :=
      (integrableOn_exp_mul_Iic hlam s).const_mul Ch
    have hb : ∀ᵐ z ∂(volume.restrict (Set.Iic s)), ‖Qh z‖ ≤ Ch * Real.exp (lam * z) := by
      rw [ae_restrict_iff' measurableSet_Iic]
      exact Filter.Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs]
        exact hQh z (le_trans hz hs)
    have h1 : |Inner Qh s| ≤ ∫ z in Set.Iic s, Ch * Real.exp (lam * z) := by
      have h := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Set.Iic s))
        (f := Qh) (g := fun z => Ch * Real.exp (lam * z)) hExpInt hb
      simpa [Inner, Real.norm_eq_abs] using h
    rw [integral_const_mul, integral_exp_mul_Iic hlam s] at h1
    calc |Inner Qh s| ≤ Ch * (Real.exp (lam * s) / lam) := h1
      _ = Ch / lam * Real.exp (lam * s) := by ring

  have hOuter : ∀ ξ, ξ ≤ 0 → |∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Inner Qh s|
      ≤ Ch / (lam * c1 * (lam - κ)) := by
    intro ξ hξ
    have hsymm : (∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Inner Qh s)
        = -(∫ s in ξ..(0 : ℝ), (1 / Φ s) * Inner Qh s) := by
      rw [intervalIntegral.integral_symm]
    rw [hsymm, abs_neg]
    have hpt : ∀ s ∈ Set.Ioc ξ 0, ‖(1 / Φ s) * Inner Qh s‖
        ≤ Ch / (lam * c1) * Real.exp ((lam - κ) * s) := by
      intro s hs
      have hs0 : s ≤ 0 := hs.2
      have hΦs : 0 < Φ s := hΦpos s hs0
      have hcpos : 0 < c1 * Real.exp (κ * s) := by positivity
      have hle1 : 1 / Φ s ≤ 1 / (c1 * Real.exp (κ * s)) :=
        one_div_le_one_div_of_le hcpos (hΦlower s hs0)
      have h2 : |Inner Qh s| ≤ Ch / lam * Real.exp (lam * s) := hInner s hs0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Φ s)]
      calc 1 / Φ s * |Inner Qh s|
          ≤ (1 / (c1 * Real.exp (κ * s))) * (Ch / lam * Real.exp (lam * s)) :=
            mul_le_mul hle1 h2 (abs_nonneg _) (by positivity)
        _ = Ch / (lam * c1) * Real.exp ((lam - κ) * s) := by
            rw [show (lam - κ) * s = lam * s - κ * s by ring, Real.exp_sub]
            field_simp
    have hintg : IntervalIntegrable (fun s : ℝ => Ch / (lam * c1) * Real.exp ((lam - κ) * s))
        volume ξ 0 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hres := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun s : ℝ => (1 / Φ s) * Inner Qh s)
      (g := fun s : ℝ => Ch / (lam * c1) * Real.exp ((lam - κ) * s)) hξ
      (Filter.Eventually.of_forall fun s hs => hpt s hs) hintg
    rw [Real.norm_eq_abs] at hres
    refine hres.trans ?_
    have hval : (∫ s in ξ..(0 : ℝ), Ch / (lam * c1) * Real.exp ((lam - κ) * s))
        = Ch / (lam * c1) * ((1 - Real.exp ((lam - κ) * ξ)) / (lam - κ)) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_real hc.ne' ξ 0]
      norm_num
    rw [hval]
    have hexp_nn : (0 : ℝ) ≤ Real.exp ((lam - κ) * ξ) := (Real.exp_pos _).le
    have hle : (1 - Real.exp ((lam - κ) * ξ)) / (lam - κ) ≤ 1 / (lam - κ) := by
      rw [sub_div]
      exact sub_le_self _ (by positivity)
    calc Ch / (lam * c1) * ((1 - Real.exp ((lam - κ) * ξ)) / (lam - κ))
        ≤ Ch / (lam * c1) * (1 / (lam - κ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Ch / (lam * c1 * (lam - κ)) := by
          field_simp

  refine ⟨c2 * Ch / (lam * c1 * (lam - κ)), by positivity, ?_⟩
  intro ξ hξ
  have hΦξ : 0 < Φ ξ := hΦpos ξ hξ
  have hout := hOuter ξ hξ
  calc |QpartL Φ Qh ξ| = Φ ξ * |∫ s in (0 : ℝ)..ξ, (1 / Φ s) * Inner Qh s| := by
        rw [QpartL, abs_mul, abs_of_pos hΦξ]
    _ ≤ (c2 * Real.exp (κ * ξ)) * (Ch / (lam * c1 * (lam - κ))) :=
        mul_le_mul (hΦupper ξ hξ) hout (abs_nonneg _) (by positivity)
    _ = c2 * Ch / (lam * c1 * (lam - κ)) * Real.exp (κ * ξ) := by ring
theorem QpartL_decay_tendsto (Φ Qh : ℝ → ℝ) (κ lam c1 c2 Ch : ℝ)
    (hκ : 0 < κ) (hκlam : κ < lam) (hc1 : 0 < c1) (hc2 : 0 < c2) (hCh : 0 < Ch)
    (hΦlower : ∀ ξ, ξ ≤ 0 → c1 * Real.exp (κ * ξ) ≤ Φ ξ)
    (hΦupper : ∀ ξ, ξ ≤ 0 → Φ ξ ≤ c2 * Real.exp (κ * ξ))
    (hQh : ∀ z, z ≤ 0 → |Qh z| ≤ Ch * Real.exp (lam * z)) :
    Filter.Tendsto (QpartL Φ Qh) Filter.atBot (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := QpartL_decay Φ Qh κ lam c1 c2 Ch hκ hκlam hc1 hc2 hCh
    hΦlower hΦupper hQh
  have hexp : Filter.Tendsto (fun ξ : ℝ => Real.exp (κ * ξ)) Filter.atBot (𝓝 0) := by
    have hmul : Filter.Tendsto (fun ξ : ℝ => κ * ξ) Filter.atBot Filter.atBot :=
      Filter.tendsto_const_mul_atBot_of_pos hκ |>.mpr Filter.tendsto_id
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hmul
  have hlim : Filter.Tendsto (fun ξ : ℝ => C * Real.exp (κ * ξ)) Filter.atBot (𝓝 0) := by
    simpa using hexp.const_mul C
  have habs : Filter.Tendsto (fun ξ : ℝ => |QpartL Φ Qh ξ|) Filter.atBot (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun ξ => abs_nonneg _)
      (Filter.eventually_le_atBot 0 |>.mono fun ξ hξ => hbound ξ hξ) hlim
  have hnorm : Filter.Tendsto (fun ξ : ℝ => ‖QpartL Φ Qh ξ‖) Filter.atBot (𝓝 0) := by
    simpa [Real.norm_eq_abs] using habs
  rwa [tendsto_zero_iff_norm_tendsto_zero]
theorem QpartL_decay_lam_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ξ, ξ ≤ 0 →
      |QpartL Real.exp (fun z => Real.exp (2 * z)) ξ| ≤ C * Real.exp (2 * ξ) := by
  rintro ⟨C, hC, hbound⟩
  have hInner : ∀ s, Inner (fun z : ℝ => Real.exp (2 * z)) s = Real.exp (2 * s) / 2 := by
    intro s
    rw [Inner, integral_exp_mul_Iic (by norm_num) s]
  have hIfun : ∀ ξ, IfunL Real.exp (fun z : ℝ => Real.exp (2 * z)) ξ
      = (Real.exp ξ - 1) / 2 := by
    intro ξ
    have hfun : ∀ s, (1 / Real.exp s) * Inner (fun z : ℝ => Real.exp (2 * z)) s
        = Real.exp s / 2 := by
      intro s
      have h1 : Real.exp (-s) * Real.exp (2 * s) = Real.exp s := by
        rw [← Real.exp_add]
        ring_nf
      rw [hInner s, one_div, ← Real.exp_neg, ← mul_div_assoc, h1]
    simp only [IfunL, hfun]
    rw [intervalIntegral.integral_div, integral_exp]
    norm_num
  have hQ : ∀ ξ, QpartL Real.exp (fun z : ℝ => Real.exp (2 * z)) ξ
      = (Real.exp (2 * ξ) - Real.exp ξ) / 2 := by
    intro ξ
    rw [QpartL_eq]
    simp only [hIfun]
    have hm : Real.exp ξ * Real.exp ξ = Real.exp (2 * ξ) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← hm]
    ring
  set ξ : ℝ := -Real.log (2 * C + 2) with hξdef
  have hC2 : 0 < 2 * C + 2 := by linarith
  have hξ : ξ ≤ 0 := by
    rw [hξdef]
    exact neg_nonpos.mpr (Real.log_nonneg (by linarith))
  have habs : |(Real.exp (2 * ξ) - Real.exp ξ) / 2| = (Real.exp ξ - Real.exp (2 * ξ)) / 2 := by
    have hlt : Real.exp (2 * ξ) ≤ Real.exp ξ := Real.exp_le_exp.mpr (by linarith only [hξ])
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos (by linarith)]
    ring
  have hfac : (Real.exp ξ - Real.exp (2 * ξ)) / 2
      = Real.exp (2 * ξ) * ((Real.exp (-ξ) - 1) / 2) := by
    have h1 : Real.exp (2 * ξ) * Real.exp (-ξ) = Real.exp ξ := by
      rw [← Real.exp_add]
      ring_nf
    rw [← h1]
    ring
  have hdiv : (Real.exp (-ξ) - 1) / 2 ≤ C := by
    have hpos : (0 : ℝ) < Real.exp (2 * ξ) := Real.exp_pos _
    have h := hbound ξ hξ
    rw [hQ, habs, hfac, mul_comm C (Real.exp (2 * ξ))] at h
    exact le_of_mul_le_mul_left h hpos
  have hlog : Real.exp (-ξ) = 2 * C + 2 := by
    rw [hξdef, neg_neg, Real.exp_log hC2]
  rw [hlog] at hdiv
  linarith
theorem QpartL_not_solves_general :
    ¬ HasDerivAt (deriv (QpartL Real.exp (fun z : ℝ => Real.exp z)))
        ((0 : ℝ) * deriv (QpartL Real.exp (fun z : ℝ => Real.exp z)) (-1)
          + 1 * QpartL Real.exp (fun z : ℝ => Real.exp z) (-1) + Real.exp (-1)) (-1) := by
  intro hbad
  have hInner : ∀ s, Inner (fun z : ℝ => Real.exp z) s = Real.exp s := by
    intro s
    rw [Inner, integral_exp_Iic]
  have hIfun : ∀ ξ, IfunL Real.exp (fun z : ℝ => Real.exp z) ξ = ξ := by
    intro ξ
    have hfun : ∀ s, (1 / Real.exp s) * Inner (fun z : ℝ => Real.exp z) s = 1 := by
      intro s
      rw [hInner s, one_div, inv_mul_cancel₀ (Real.exp_ne_zero s)]
    simp only [IfunL, hfun]
    rw [integral_one]
    ring
  have hQ : ∀ ξ, QpartL Real.exp (fun z : ℝ => Real.exp z) ξ = Real.exp ξ * ξ := by
    intro ξ
    rw [QpartL_eq]
    simp only [hIfun]
  have hΦdiff : ∀ ξ : ℝ, HasDerivAt Real.exp (deriv Real.exp ξ) ξ := by
    intro ξ
    rw [Real.deriv_exp]
    exact Real.hasDerivAt_exp ξ
  have hstep : deriv (QpartL Real.exp (fun z : ℝ => Real.exp z)) (-1)
      = deriv Real.exp (-1) * IfunL Real.exp (fun z : ℝ => Real.exp z) (-1)
        + Inner (fun z : ℝ => Real.exp z) (-1) :=
    deriv_QpartL_of_abs_lt (Φ := Real.exp) (Qh := fun z : ℝ => Real.exp z)
      (hQh := Real.continuous_exp) (hInt := integrableOn_exp_Iic 0) (hΦdiff := hΦdiff)
      (δ := (2 : ℝ)) (hδball := fun y _ => Real.exp_pos y) (ξ := -1)
      (hξ := by norm_num)
  have hderiv : deriv (QpartL Real.exp (fun z : ℝ => Real.exp z)) (-1) = 0 := by
    rw [hstep, Real.deriv_exp, hIfun, hInner]
    ring
  have hev := deriv_QpartL_eventually Real.exp (fun z : ℝ => Real.exp z) Real.continuous_exp
    (integrableOn_exp_Iic 0) (fun ξ _ => Real.exp_pos ξ) hΦdiff 2 two_pos
    (fun y _ => Real.exp_pos y) (-1) (by norm_num)
  have hsecond : HasDerivAt
      (fun y : ℝ => deriv Real.exp y * IfunL Real.exp (fun z : ℝ => Real.exp z) y
        + Inner (fun z : ℝ => Real.exp z) y) (Real.exp (-1)) (-1) := by
    have hfun : (fun y : ℝ => deriv Real.exp y * IfunL Real.exp (fun z : ℝ => Real.exp z) y
        + Inner (fun z : ℝ => Real.exp z) y) = fun y => Real.exp y * y + Real.exp y := by
      funext y
      rw [Real.deriv_exp, hIfun, hInner]
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y * y)
        (Real.exp (-1) * (-1) + Real.exp (-1) * 1) (-1) := by
      have h := (Real.hasDerivAt_exp (-1)).mul (hasDerivAt_id (-1))
      convert h using 1
      · ext y
        simp [Pi.mul_apply]
      · simp only [id_eq]
    have h2 : HasDerivAt Real.exp (Real.exp (-1)) (-1) := Real.hasDerivAt_exp (-1)
    convert h1.add h2 using 1
    ring
  have hgood := hsecond.congr_of_eventuallyEq hev
  have huniq := hbad.unique hgood
  rw [hderiv, hQ] at huniq
  have hzero : Real.exp (-1) = 0 := by linarith
  exact Real.exp_ne_zero (-1) hzero
end Diplom
namespace Diplom
inductive Side
  | minus
  | plus
  deriving DecidableEq, Repr
noncomputable def Uside (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * (ubar k x t + Q k (x / ε) t)
noncomputable def UsideOf (s : Side) (ubarM ubarP QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (ε x t : ℝ) : ℝ :=
  match s with
  | Side.minus => Uside ubarM QM n ε x t
  | Side.plus => Uside ubarP QP n ε x t
theorem UsideOf_minus (ubarM ubarP QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (ε x t : ℝ) :
    UsideOf Side.minus ubarM ubarP QM QP n ε x t = Uside ubarM QM n ε x t := rfl
theorem UsideOf_plus (ubarM ubarP QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (ε x t : ℝ) :
    UsideOf Side.plus ubarM ubarP QM QP n ε x t = Uside ubarP QP n ε x t := rfl
noncomputable def Un (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  if x < x0 t then Uside ubarM QM n ε (x - x0 t) t else Uside ubarP QP n ε (x - x0 t) t
theorem Un_eq_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t) :
    Un ubarM ubarP QM QP n x0 ε x t = Uside ubarM QM n ε (x - x0 t) t := by
  simp only [Un, ite_eq_left hx]
theorem Un_eq_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : ¬ x < x0 t) :
    Un ubarM ubarP QM QP n x0 ε x t = Uside ubarP QP n ε (x - x0 t) t := by
  simp only [Un, ite_eq_right hx]
theorem Uside_periodic (ubar Q : ℕ → ℝ → ℝ → ℝ) (T : ℝ)
    (hub : ∀ k x t, ubar k x (t + T) = ubar k x t)
    (hQ : ∀ k ξ t, Q k ξ (t + T) = Q k ξ t) :
    ∀ n ε x t, Uside ubar Q n ε x (t + T) = Uside ubar Q n ε x t := by
  intro n ε x t
  exact Finset.sum_congr rfl (fun k _ => by rw [hub k x t, hQ k (x / ε) t])
theorem Un_periodic (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (T : ℝ)
    (hubM : ∀ k x t, ubarM k x (t + T) = ubarM k x t)
    (hubP : ∀ k x t, ubarP k x (t + T) = ubarP k x t)
    (hQM : ∀ k ξ t, QM k ξ (t + T) = QM k ξ t)
    (hQP : ∀ k ξ t, QP k ξ (t + T) = QP k ξ t)
    (hx0 : ∀ t, x0 (t + T) = x0 t) :
    ∀ n ε x t,
      Un ubarM ubarP QM QP n x0 ε x (t + T) = Un ubarM ubarP QM QP n x0 ε x t := by
  intro n ε x t
  unfold Un
  rw [hx0 t]
  by_cases h : x < x0 t
  · rw [ite_eq_left h, ite_eq_left h]
    exact Uside_periodic ubarM QM T hubM hQM n ε (x - x0 t) t
  · rw [ite_eq_right h, ite_eq_right h]
    exact Uside_periodic ubarP QP T hubP hQP n ε (x - x0 t) t
noncomputable def Pseries (p : ℕ → ℝ → ℝ) (n : ℕ) (ε t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * p k t
theorem Uside_zero_eq_Pseries (ubar Q : ℕ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ)
    (hmatch : ∀ k t, Q k 0 t + ubar k 0 t = p k t) (ε t : ℝ) :
    Uside ubar Q n ε 0 t = Pseries p n ε t := by
  unfold Uside Pseries
  exact Finset.sum_congr rfl
    (fun k _ => by rw [zero_div, add_comm (ubar k 0 t), hmatch k t])
structure IsPaperNthApprox (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) where

  phiM : ℝ → ℝ → ℝ

  phiP : ℝ → ℝ → ℝ

  reduced : ReducedSolutions Aminus Aplus fminus fplus x0 uMinus uPlus T phiM phiP

  ubarM : ℕ → ℝ → ℝ → ℝ

  ubarP : ℕ → ℝ → ℝ → ℝ

  QM : ℕ → ℝ → ℝ → ℝ

  QP : ℕ → ℝ → ℝ → ℝ

  p : ℕ → ℝ → ℝ

  assembly : ∀ x t ε, U x t ε = Un ubarM ubarP QM QP n x0 ε x t

  match_minus : ∀ k t, QM k 0 t + ubarM k (x0 t) t = p k t

  match_plus : ∀ k t, QP k 0 t + ubarP k (x0 t) t = p k t

  periodic : ∀ x t ε, U x (t + T) ε = U x t ε
def isPaperNthApprox_witness (uMinus uPlus : ℝ → ℝ) (T : ℝ)
    (hperM : ∀ t, uMinus (t + T) = uMinus t)
    (hperP : ∀ t, uPlus (t + T) = uPlus t)
    (hlt : ∀ t, uMinus t < uPlus t) :
    IsPaperNthApprox (fun _ _ _ _ => (1 : ℝ)) (fun _ _ _ _ => (-1 : ℝ))
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ => 0) uMinus uPlus T 0 (fun _ _ _ => 0) :=
  { phiM := fun _ t => uMinus t
    phiP := fun _ t => uPlus t
    reduced :=
      { periodic_m := fun _ t => hperM t
        periodic_p := fun _ t => hperP t
        eq_m := by intro x t; simp
        eq_p := by intro x t; simp
        bc_m := by intro t; rfl
        bc_p := by intro t; rfl
        order := fun t => hlt t
        sign_m := by intro x t; norm_num
        sign_p := by intro x t; norm_num }
    ubarM := fun _ _ _ => 0
    ubarP := fun _ _ _ => 0
    QM := fun _ _ _ => 0
    QP := fun _ _ _ => 0
    p := fun _ _ => 0
    assembly := by intro x t ε; simp [Un, Uside]
    match_minus := by intro k t; simp
    match_plus := by intro k t; simp
    periodic := by intro x t ε; simp }
theorem isPaperNthApprox_nonempty (uMinus uPlus : ℝ → ℝ) (T : ℝ)
    (hperM : ∀ t, uMinus (t + T) = uMinus t)
    (hperP : ∀ t, uPlus (t + T) = uPlus t)
    (hlt : ∀ t, uMinus t < uPlus t) :
    Nonempty (IsPaperNthApprox (fun _ _ _ _ => (1 : ℝ)) (fun _ _ _ _ => (-1 : ℝ))
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ => 0) uMinus uPlus T 0 (fun _ _ _ => 0)) :=
  ⟨isPaperNthApprox_witness uMinus uPlus T hperM hperP hlt⟩
def Theorem1Target (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsPaperNthApprox Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∃ u : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t,
        |u x t - U x t ε| < C * ε ^ (n + 1)
theorem theorem1Target_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1Target Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
end Diplom
namespace Diplom
noncomputable def pRec (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ)
    (p0 Hk : ℝ → ℝ) (t : ℝ) : ℝ :=
  - Hk t / deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t)
theorem pRec_solves (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ)
    (p0 Hk : ℝ → ℝ)
    (hne : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t) ≠ 0) :
    ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t)
        * pRec Aminus Aplus x0 φm φp p0 Hk t + Hk t = 0 := by
  intro t
  unfold pRec
  have h := hne t
  field_simp
  ring
theorem pRec_periodic (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ)
    (p0 Hk : ℝ → ℝ) (T : ℝ)
    (hHp : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp (t + T) p) (p0 (t + T))
      = deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t))
    (hHk : ∀ t, Hk (t + T) = Hk t) :
    ∀ t, pRec Aminus Aplus x0 φm φp p0 Hk (t + T)
      = pRec Aminus Aplus x0 φm φp p0 Hk t := by
  intro t
  unfold pRec
  rw [hHp t, hHk t]
theorem Hseries_first_order (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ) (p0 p1 H1 : ℝ → ℝ)
    (hroot : ∀ t, H0 Aminus Aplus x0 φm φp t (p0 t) = 0)
    (hrec : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t) * p1 t + H1 t = 0) :
    ∀ t ε, H0 Aminus Aplus x0 φm φp t (p0 t)
      + ε * (deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t) * p1 t + H1 t) = 0 := by
  intro t ε
  rw [hroot t, hrec t]
  ring
structure IsLayerLevel (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (φm φp : ℝ → ℝ → ℝ) (uMinus uPlus : ℝ → ℝ) (T : ℝ) (p0 H1 : ℝ → ℝ) : Prop where
  trans : Transversality Aminus Aplus x0 φm φp T p0
  ne : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t) ≠ 0
  first_order : ∀ t, deriv (fun p => H0 Aminus Aplus x0 φm φp t p) (p0 t)
      * pRec Aminus Aplus x0 φm φp p0 H1 t + H1 t = 0
end Diplom
namespace Diplom
theorem H0_deriv_eq (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (φm φp : ℝ → ℝ → ℝ) (t p : ℝ)
    (hAp : Continuous (fun q => Aplus q (x0 t) t 0))
    (hAm : Continuous (fun q => Aminus q (x0 t) t 0)) :
    deriv (fun q => H0 Aminus Aplus x0 φm φp t q) p
      = Aplus p (x0 t) t 0 - Aminus p (x0 t) t 0 := by
  have h1 : HasDerivAt (fun q => ∫ s in (φp (x0 t) t)..q, Aplus s (x0 t) t 0)
      (Aplus p (x0 t) t 0) p :=
    intervalIntegral.integral_hasDerivAt_right
      (hAp.intervalIntegrable (φp (x0 t) t) p)
      (hAp.stronglyMeasurableAtFilter volume (𝓝 p)) hAp.continuousAt
  have h2 : HasDerivAt (fun q => ∫ s in (φm (x0 t) t)..q, Aminus s (x0 t) t 0)
      (Aminus p (x0 t) t 0) p :=
    intervalIntegral.integral_hasDerivAt_right
      (hAm.intervalIntegrable (φm (x0 t) t) p)
      (hAm.stronglyMeasurableAtFilter volume (𝓝 p)) hAm.continuousAt
  have h := h1.sub h2
  rw [show (fun q => H0 Aminus Aplus x0 φm φp t q)
      = ((fun q => ∫ s in (φp (x0 t) t)..q, Aplus s (x0 t) t 0)
          - fun q => ∫ s in (φm (x0 t) t)..q, Aminus s (x0 t) t 0) from rfl]
  exact h.deriv
theorem H0p_neg (Aminus Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (φm φp : ℝ → ℝ → ℝ) (p0 : ℝ → ℝ) (t : ℝ)
    (hAp : Continuous (fun q => Aplus q (x0 t) t 0))
    (hAm : Continuous (fun q => Aminus q (x0 t) t 0))
    (hsp : Aplus (p0 t) (x0 t) t 0 < 0)
    (hsm : 0 < Aminus (p0 t) (x0 t) t 0) :
    deriv (fun q => H0 Aminus Aplus x0 φm φp t q) (p0 t) < 0 := by
  rw [H0_deriv_eq Aminus Aplus x0 φm φp t (p0 t) hAp hAm]
  linarith
end Diplom
namespace Diplom
noncomputable def Hcoef (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (deriv (fun ρ => QP k ρ t) 0
      + (if k = 0 then 0 else deriv (fun x => ubarP (k - 1) x t) (x0 t)))
    - (deriv (fun ρ => QM k ρ t) 0
      + (if k = 0 then 0 else deriv (fun x => ubarM (k - 1) x t) (x0 t)))
theorem Hcoef_zero (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (t : ℝ) :
    Hcoef ubarM ubarP QM QP x0 0 t
      = deriv (fun ρ => QP 0 ρ t) 0 - deriv (fun ρ => QM 0 ρ t) 0 := by
  simp [Hcoef]
theorem Hcoef_succ (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    Hcoef ubarM ubarP QM QP x0 (k + 1) t
      = (deriv (fun ρ => QP (k + 1) ρ t) 0 + deriv (fun x => ubarP k x t) (x0 t))
        - (deriv (fun ρ => QM (k + 1) ρ t) 0 + deriv (fun x => ubarM k x t) (x0 t)) := by
  simp [Hcoef]
theorem Hcoef_periodic (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (T : ℝ)
    (hQM : ∀ k ρ t, QM k ρ (t + T) = QM k ρ t)
    (hQP : ∀ k ρ t, QP k ρ (t + T) = QP k ρ t)
    (hubM : ∀ k x t, ubarM k x (t + T) = ubarM k x t)
    (hubP : ∀ k x t, ubarP k x (t + T) = ubarP k x t)
    (hx0 : ∀ t, x0 (t + T) = x0 t) :
    ∀ k t, Hcoef ubarM ubarP QM QP x0 k (t + T) = Hcoef ubarM ubarP QM QP x0 k t := by
  intro k t
  unfold Hcoef
  have h1 : (fun ρ => QP k ρ (t + T)) = fun ρ => QP k ρ t := funext (fun ρ => hQP k ρ t)
  have h2 : (fun ρ => QM k ρ (t + T)) = fun ρ => QM k ρ t := funext (fun ρ => hQM k ρ t)
  rw [h1, h2, hx0 t]
  by_cases hk : k = 0
  · subst hk; simp
  · have h3 : (fun x => ubarP (k - 1) x (t + T)) = fun x => ubarP (k - 1) x t :=
      funext (fun x => hubP (k - 1) x t)
    have h4 : (fun x => ubarM (k - 1) x (t + T)) = fun x => ubarM (k - 1) x t :=
      funext (fun x => hubM (k - 1) x t)
    rw [h3, h4]
end Diplom
namespace Diplom
structure IsPaperNthApproxFull (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApprox Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  Qdecay : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ k ≤ n, ∀ ξ t, |QM k ξ t| ≤ C * Real.exp (-(κ * |ξ|)) ∧
      |QP k ξ t| ≤ C * Real.exp (-(κ * |ξ|))

  smooth_minus : ∀ ε, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2 ε) (OmegaMinus x0)

  smooth_plus : ∀ ε, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2 ε) (OmegaPlus x0)

  continuous : ∃ εc > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) εc,
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ε) OmegaBar

  residual : ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
    ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      |ε * (Uxx U ε p.1 p.2 - Ut U ε p.1 p.2)
        - pieced Aminus Aplus x0 (U p.1 p.2 ε) p.1 p.2 ε * Ux U ε p.1 p.2
        - pieced fminus fplus x0 (U p.1 p.2 ε) p.1 p.2 ε| ≤ Cr * ε ^ n

  boundary : ∃ εb > (0 : ℝ), ∃ Cb > (0 : ℝ),
    ∀ ε ∈ Ioo (0 : ℝ) εb, ∀ t,
      |U (-1) t ε - uMinus t| ≤ Cb * ε ^ (n + 1) ∧
      |U 1 t ε - uPlus t| ≤ Cb * ε ^ (n + 1)
theorem IsPaperNthApproxFull.toIsNthOrder
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U :=
  { periodic := h.periodic
    continuous := h.continuous
    smooth_minus := h.smooth_minus
    smooth_plus := h.smooth_plus
    residual := h.residual
    boundary := h.boundary }
def Theorem1TargetFull (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsPaperNthApproxFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∃ u : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t,
        |u x t - U x t ε| < C * ε ^ (n + 1)
theorem theorem1Target_full_of_target
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1Target Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
    Theorem1TargetFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  fun h hcond hfull => h hcond hfull.toIsPaperNthApprox
theorem theorem1Statement_implies_targetFull
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
    Theorem1TargetFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  fun h hcond hfull => h hcond hfull.toIsNthOrder
theorem theorem1TargetFull_shape
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1TargetFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
end Diplom
namespace Diplom
noncomputable def UbarLay (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (k : ℕ)
    (x t : ℝ) : ℝ :=
  ubar k (x - x0 t) t
noncomputable def QLay (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε : ℝ) (k : ℕ)
    (x t : ℝ) : ℝ :=
  Q k ((x - x0 t) / ε) t
noncomputable def UsideLay (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * (UbarLay ubar x0 k x t + QLay Q x0 ε k x t)
theorem UsideLay_eq_Uside (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) :
    UsideLay ubar Q n x0 ε x t = Uside ubar Q n ε (x - x0 t) t := rfl
theorem Un_eq_ite_UsideLay (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    Un ubarM ubarP QM QP n x0 ε x t
      = if x < x0 t then UsideLay ubarM QM n x0 ε x t
        else UsideLay ubarP QP n x0 ε x t := by
  simp only [Un, UsideLay_eq_Uside]
theorem partial_hasFDerivAt_fst (Q : ℝ → ℝ → ℝ)
    (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q q.1 q.2)) (v : ℝ × ℝ) :
    HasFDerivAt (fun ξ => Q ξ v.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun ξ => Q ξ v.2) v.1)) v.1 := by
  have hc : ContDiff ℝ 2 (fun ξ : ℝ => Q ξ v.2) :=
    hQ.comp (contDiff_prodMk_left (𝕜 := ℝ) (n := 2) (f₀ := v.2))
  exact hasDerivAt_iff_hasFDerivAt.mp (hc.hasStrictDerivAt (by norm_num)).hasDerivAt
theorem partial_hasFDerivAt_snd (Q : ℝ → ℝ → ℝ)
    (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q q.1 q.2)) (v : ℝ × ℝ) :
    HasFDerivAt (fun s => Q v.1 s)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => Q v.1 s) v.2)) v.2 := by
  have hc : ContDiff ℝ 2 (fun s : ℝ => Q v.1 s) :=
    hQ.comp (contDiff_prodMk_right (𝕜 := ℝ) (n := 2) (e₀ := v.1))
  exact hasDerivAt_iff_hasFDerivAt.mp (hc.hasStrictDerivAt (by norm_num)).hasDerivAt
theorem partial_deriv_continuous_fst (Q : ℝ → ℝ → ℝ)
    (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q q.1 q.2)) :
    Continuous (fun v : ℝ × ℝ => deriv (fun ξ => Q ξ v.2) v.1) := by
  have hQf : ContDiff ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2)) :=
    (contDiff_succ_iff_fderiv (𝕜 := ℝ) (f := fun q : ℝ × ℝ => Q q.1 q.2)
      (n := 1)).mp hQ |>.2.2
  have hcont : Continuous (fun v : ℝ × ℝ =>
      (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) (1, 0)) :=
    hQf.continuous.clm_apply continuous_const
  have key : ∀ v : ℝ × ℝ, deriv (fun ξ => Q ξ v.2) v.1
      = (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) (1, 0) := by
    intro v
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => Q q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) v :=
      (hQ.hasStrictFDerivAt (by norm_num)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ => (s, v.2)) (1, 0) v.1 :=
      (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
    have h := hfd.comp_hasDerivAt v.1 hcurve
    exact h.deriv
  simp only [key]
  exact hcont
theorem partial_deriv_continuous_snd (Q : ℝ → ℝ → ℝ)
    (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q q.1 q.2)) :
    Continuous (fun v : ℝ × ℝ => deriv (fun s => Q v.1 s) v.2) := by
  have hQf : ContDiff ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2)) :=
    (contDiff_succ_iff_fderiv (𝕜 := ℝ) (f := fun q : ℝ × ℝ => Q q.1 q.2)
      (n := 1)).mp hQ |>.2.2
  have hcont : Continuous (fun v : ℝ × ℝ =>
      (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) (0, 1)) :=
    hQf.continuous.clm_apply continuous_const
  have key : ∀ v : ℝ × ℝ, deriv (fun s => Q v.1 s) v.2
      = (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) (0, 1) := by
    intro v
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => Q q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => Q q.1 q.2) v) v :=
      (hQ.hasStrictFDerivAt (by norm_num)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ => (v.1, s)) (0, 1) v.2 :=
      (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
    have h := hfd.comp_hasDerivAt v.2 hcurve
    exact h.deriv
  simp only [key]
  exact hcont
theorem toSpanSingleton_continuous (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (g v)) := by
  have h : (fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (g v))
      = fun v => g v • (ContinuousLinearMap.id ℝ ℝ) := by
    funext v
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  rw [h]
  exact hg.smul continuous_const
theorem chain_t_curry (Q : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    HasDerivAt (fun s => Q ((x - x0 s) / ε) s)
      (deriv (fun ξ => Q ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
        + deriv (fun s => Q ((x - x0 t) / ε) s) t) t := by
  have hξ : ∀ᶠ (v : ℝ × ℝ) in 𝓝 ((x - x0 t) / ε, t),
      HasFDerivAt (fun ξ => Q ξ v.2)
        ((Function.uncurry (fun a b => ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun ξ => Q ξ b) a))) v) v.1 := by
    filter_upwards with v
    simpa [Function.uncurry] using partial_hasFDerivAt_fst Q hQ v
  have hs : ∀ᶠ (v : ℝ × ℝ) in 𝓝 ((x - x0 t) / ε, t),
      HasFDerivAt (fun s => Q v.1 s)
        ((Function.uncurry (fun a b => ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun s => Q a s) b))) v) v.2 := by
    filter_upwards with v
    simpa [Function.uncurry] using partial_hasFDerivAt_snd Q hQ v
  have cξ : ContinuousAt ((Function.uncurry (fun a b =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun ξ => Q ξ b) a))) :
      ℝ × ℝ → (ℝ →L[ℝ] ℝ)) ((x - x0 t) / ε, t) := by
    apply (toSpanSingleton_continuous _ (partial_deriv_continuous_fst Q hQ)).continuousAt
  have cs : ContinuousAt ((Function.uncurry (fun a b =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => Q a s) b))) :
      ℝ × ℝ → (ℝ →L[ℝ] ℝ)) ((x - x0 t) / ε, t) := by
    apply (toSpanSingleton_continuous _ (partial_deriv_continuous_snd Q hQ)).continuousAt
  have hmain := hasStrictFDerivAt_uncurry_coprod
    (u := ((x - x0 t) / ε, t)) (f := Q)
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun ξ => Q ξ b) a))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => Q a s) b))
    hξ hs cξ cs
  set l' := ((Function.uncurry (fun a b => ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun ξ => Q ξ b) a))) ((x - x0 t) / ε, t)).coprod
    ((Function.uncurry (fun a b => ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun s => Q a s) b))) ((x - x0 t) / ε, t)) with hl'
  have hcurve : HasDerivAt (fun s : ℝ => ((x - x0 s) / ε, s))
      (-(deriv x0 t) / ε, (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - x0 s) (-(deriv x0 t)) t := by
      simpa using hx0.const_sub x
    exact (h1.div_const ε).prodMk (hasDerivAt_id t)
  have hcomp := HasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => ((x - x0 s) / ε, s)) (x := t) hmain.hasFDerivAt hcurve
  have hval : l' (-(deriv x0 t) / ε, (1 : ℝ))
      = deriv (fun ξ => Q ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
        + deriv (fun s => Q ((x - x0 t) / ε) s) t := by
    rw [hl', ContinuousLinearMap.coprod_apply]
    simp only [Function.uncurry, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hcomp' : HasDerivAt ((Function.uncurry Q) ∘ fun s : ℝ => ((x - x0 s) / ε, s))
      (l' (-(deriv x0 t) / ε, (1 : ℝ))) t := hcomp
  rw [← hval]
  exact hcomp'
theorem UbarLay_hasDerivAt_x (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (k : ℕ)
    (x t d : ℝ) (hd : HasDerivAt (fun z => ubar k z t) d (x - x0 t)) :
    HasDerivAt (fun y => UbarLay ubar x0 k y t) d x := by
  have hlin : HasDerivAt (fun y : ℝ => y - x0 t) 1 x :=
    (hasDerivAt_id x).sub_const (x0 t)
  simpa [UbarLay, Function.comp_def, mul_comm] using hd.comp x hlin
theorem QLay_hasDerivAt_x (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε : ℝ) (k : ℕ)
    (x t d : ℝ) (hd : HasDerivAt (fun ξ => Q k ξ t) d ((x - x0 t) / ε)) :
    HasDerivAt (fun y => QLay Q x0 ε k y t) (d / ε) x := by
  have hlin : HasDerivAt (fun y : ℝ => (y - x0 t) / ε) (1 / ε) x := by
    have h : HasDerivAt (fun y : ℝ => y - x0 t) 1 x :=
      (hasDerivAt_id x).sub_const (x0 t)
    simpa using h.div_const ε
  simpa [QLay, Function.comp_def, div_eq_mul_inv, one_div, mul_comm, mul_left_comm,
    mul_assoc] using hd.comp x hlin
theorem UbarLay_deriv_x_fun (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (k : ℕ) (t : ℝ)
    (hdiff : Differentiable ℝ (fun z => ubar k z t)) :
    (fun y => deriv (fun z => UbarLay ubar x0 k z t) y)
      = fun y => deriv (fun z => ubar k z t) (y - x0 t) := by
  funext y
  exact (UbarLay_hasDerivAt_x ubar x0 k y t _
    (hdiff (y - x0 t)).hasDerivAt).deriv
theorem QLay_deriv_x_fun (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε : ℝ) (k : ℕ)
    (t : ℝ) (hdiff : Differentiable ℝ (fun ξ => Q k ξ t)) :
    (fun y => deriv (fun z => QLay Q x0 ε k z t) y)
      = fun y => deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε := by
  funext y
  exact (QLay_hasDerivAt_x Q x0 ε k y t _
    (hdiff ((y - x0 t) / ε)).hasDerivAt).deriv
theorem UbarLay_hasDerivAt_deriv_x (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (k : ℕ)
    (x t d2 : ℝ) (hdiff : Differentiable ℝ (fun z => ubar k z t))
    (hd2 : HasDerivAt (fun z => deriv (fun z' => ubar k z' t) z) d2 (x - x0 t)) :
    HasDerivAt (fun y => deriv (fun z => UbarLay ubar x0 k z t) y) d2 x := by
  rw [UbarLay_deriv_x_fun ubar x0 k t hdiff]
  have hlin : HasDerivAt (fun y : ℝ => y - x0 t) 1 x :=
    (hasDerivAt_id x).sub_const (x0 t)
  simpa [Function.comp_def, mul_comm] using hd2.comp x hlin
theorem QLay_hasDerivAt_deriv_x (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε : ℝ) (k : ℕ)
    (x t d2 : ℝ) (hdiff : Differentiable ℝ (fun ξ => Q k ξ t))
    (hd2 : HasDerivAt (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) d2
      ((x - x0 t) / ε)) :
    HasDerivAt (fun y => deriv (fun z => QLay Q x0 ε k z t) y) (d2 / ε ^ 2) x := by
  rw [QLay_deriv_x_fun Q x0 ε k t hdiff]
  have hlin : HasDerivAt (fun y : ℝ => (y - x0 t) / ε) (1 / ε) x := by
    have h : HasDerivAt (fun y : ℝ => y - x0 t) 1 x :=
      (hasDerivAt_id x).sub_const (x0 t)
    simpa using h.div_const ε
  have h := (hd2.comp x hlin).div_const ε
  simpa [Function.comp_def, div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc,
    pow_two] using h
theorem UsideLay_deriv_x_fun (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε t : ℝ) (hub : ∀ k, Differentiable ℝ (fun z => ubar k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => Q k ξ t)) :
    (fun y => deriv (fun z => UsideLay ubar Q n x0 ε z t) y)
      = fun y => ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
            + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε) := by
  funext y
  have hall : ∀ k ∈ Finset.range (n + 1), HasDerivAt
      (fun y' => ε ^ k * (UbarLay ubar x0 k y' t + QLay Q x0 ε k y' t))
      (ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
        + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε)) y := by
    intro k _
    have h1 := UbarLay_hasDerivAt_x ubar x0 k y t _
      (hub k (y - x0 t)).hasDerivAt
    have h2 := QLay_hasDerivAt_x Q x0 ε k y t _
      (hQ k ((y - x0 t) / ε)).hasDerivAt
    exact (h1.add h2).const_mul (ε ^ k)
  have hsum := HasDerivAt.sum (u := Finset.range (n + 1))
    (A := fun k y' => ε ^ k * (UbarLay ubar x0 k y' t + QLay Q x0 ε k y' t))
    (A' := fun k => ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
      + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε)) hall
  have hfin : HasDerivAt (fun y' => UsideLay ubar Q n x0 ε y' t)
      (∑ k ∈ Finset.range (n + 1), ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
        + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε)) y := by
    convert hsum using 1
    funext y'
    simp [UsideLay, Finset.sum_apply]
  exact hfin.deriv
theorem UsideLay_deriv_x (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) (hub : ∀ k, Differentiable ℝ (fun z => ubar k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => Q k ξ t)) :
    deriv (fun y => UsideLay ubar Q n x0 ε y t) x
      = ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (deriv (fun z => ubar k z t) (x - x0 t)
            + deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) / ε) := by
  simpa using congrFun (UsideLay_deriv_x_fun ubar Q n x0 ε t hub hQ) x
theorem UsideLay_hasDerivAt_deriv_x (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubar k z t))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => Q k ξ t))
    (hub2 : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun z => deriv (fun z' => ubar k z' t) z)
        (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)) (x - x0 t))
    (hQ2 : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ)
        (deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε))
        ((x - x0 t) / ε)) :
    HasDerivAt (fun y => deriv (fun z => UsideLay ubar Q n x0 ε z t) y)
      (∑ k ∈ Finset.range (n + 1), ε ^ k *
        (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)
          + deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2)) x := by
  rw [UsideLay_deriv_x_fun ubar Q n x0 ε t hub1 hQ1]
  have hall : ∀ k ∈ Finset.range (n + 1), HasDerivAt
      (fun y => ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
        + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε))
      (ε ^ k * (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)
        + deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2)) x := by
    intro k hk
    have h1 : HasDerivAt (fun y => deriv (fun z => ubar k z t) (y - x0 t))
        (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)) x := by
      rw [← UbarLay_deriv_x_fun ubar x0 k t (hub1 k)]
      exact UbarLay_hasDerivAt_deriv_x ubar x0 k x t _ (hub1 k) (hub2 k hk)
    have h2 : HasDerivAt (fun y => deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε)
        (deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2) x := by
      rw [← QLay_deriv_x_fun Q x0 ε k t (hQ1 k)]
      exact QLay_hasDerivAt_deriv_x Q x0 ε k x t _ (hQ1 k) (hQ2 k hk)
    exact (h1.add h2).const_mul (ε ^ k)
  have hsum := HasDerivAt.sum (u := Finset.range (n + 1))
    (A := fun k y => ε ^ k * (deriv (fun z => ubar k z t) (y - x0 t)
      + deriv (fun ξ => Q k ξ t) ((y - x0 t) / ε) / ε))
    (A' := fun k => ε ^ k * (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)
      + deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2)) hall
  convert hsum using 1
  funext y
  simp [Finset.sum_apply]
theorem UsideLay_deriv2_x (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubar k z t))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => Q k ξ t))
    (hub2 : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun z => deriv (fun z' => ubar k z' t) z)
        (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)) (x - x0 t))
    (hQ2 : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ)
        (deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε))
        ((x - x0 t) / ε)) :
    deriv (fun y => deriv (fun z => UsideLay ubar Q n x0 ε z t) y) x
      = ∑ k ∈ Finset.range (n + 1), ε ^ k *
        (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)
          + deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2) :=
  (UsideLay_hasDerivAt_deriv_x ubar Q n x0 ε x t hub1 hQ1 hub2 hQ2).deriv
theorem UbarLay_hasDerivAt_t (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (k : ℕ)
    (x t : ℝ) (hub : ContDiff ℝ 2 (fun q : ℝ × ℝ => ubar k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    HasDerivAt (fun s => UbarLay ubar x0 k x s)
      (deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
        + deriv (fun s => ubar k (x - x0 t) s) t) t := by
  have h := chain_t_curry (ubar k) x0 1 x t hub hx0
  simpa [UbarLay, div_one] using h
theorem QLay_hasDerivAt_t (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ε : ℝ) (k : ℕ)
    (x t : ℝ) (hQ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Q k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    HasDerivAt (fun s => QLay Q x0 ε k x s)
      (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
        + deriv (fun s => Q k ((x - x0 t) / ε) s) t) t := by
  simpa [QLay] using chain_t_curry (Q k) x0 ε x t hQ hx0
theorem UsideLay_hasDerivAt_t (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubar k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => Q k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    HasDerivAt (fun s => UsideLay ubar Q n x0 ε x s)
      (∑ k ∈ Finset.range (n + 1), ε ^ k *
        ((deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
            + deriv (fun s => ubar k (x - x0 t) s) t)
          + (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
            + deriv (fun s => Q k ((x - x0 t) / ε) s) t))) t := by
  have hall : ∀ k ∈ Finset.range (n + 1), HasDerivAt
      (fun s => ε ^ k * (UbarLay ubar x0 k x s + QLay Q x0 ε k x s))
      (ε ^ k * ((deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
          + deriv (fun s => ubar k (x - x0 t) s) t)
        + (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
          + deriv (fun s => Q k ((x - x0 t) / ε) s) t))) t := by
    intro k _
    have h1 := UbarLay_hasDerivAt_t ubar x0 k x t (hub k) hx0
    have h2 := QLay_hasDerivAt_t Q x0 ε k x t (hQ k) hx0
    exact (h1.add h2).const_mul (ε ^ k)
  have hsum := HasDerivAt.sum (u := Finset.range (n + 1))
    (A := fun k s => ε ^ k * (UbarLay ubar x0 k x s + QLay Q x0 ε k x s))
    (A' := fun k => ε ^ k * ((deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
        + deriv (fun s => ubar k (x - x0 t) s) t)
      + (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
        + deriv (fun s => Q k ((x - x0 t) / ε) s) t))) hall
  convert hsum using 1
  funext s
  simp [UsideLay, Finset.sum_apply]
theorem UsideLay_deriv_t (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubar k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => Q k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    deriv (fun s => UsideLay ubar Q n x0 ε x s) t
      = ∑ k ∈ Finset.range (n + 1), ε ^ k *
        ((deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
            + deriv (fun s => ubar k (x - x0 t) s) t)
          + (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
            + deriv (fun s => Q k ((x - x0 t) / ε) s) t)) :=
  (UsideLay_hasDerivAt_t ubar Q n x0 ε x t hub hQ hx0).deriv
end Diplom
namespace Diplom
noncomputable def UsideLayDx (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * (deriv (fun z => ubar k z t) (x - x0 t)
    + deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) / ε)
noncomputable def UsideLayDxx (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k *
    (deriv (fun z => deriv (fun z' => ubar k z' t) z) (x - x0 t)
      + deriv (fun ξ => deriv (fun ξ' => Q k ξ' t) ξ) ((x - x0 t) / ε) / ε ^ 2)
noncomputable def UsideLayDt (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k *
    ((deriv (fun z => ubar k z t) (x - x0 t) * (-(deriv x0 t))
        + deriv (fun s => ubar k (x - x0 t) s) t)
      + (deriv (fun ξ => Q k ξ t) ((x - x0 t) / ε) * (-(deriv x0 t) / ε)
        + deriv (fun s => Q k ((x - x0 t) / ε) s) t))
theorem Un_deriv_x_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x < x0 t) (hub : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t)) :
    deriv (fun y => Un ubarM ubarP QM QP n x0 ε y t) x
      = UsideLayDx ubarM QM n x0 ε x t := by
  have hnb : ∀ᶠ y in 𝓝 x, y < x0 t :=
    (isOpen_lt continuous_id continuous_const).mem_nhds hx
  have heq : (fun y => Un ubarM ubarP QM QP n x0 ε y t)
      =ᶠ[𝓝 x] fun y => UsideLay ubarM QM n x0 ε y t := by
    filter_upwards [hnb] with y hy
    rw [Un_eq_ite_UsideLay, ite_eq_left hy]
  rw [heq.deriv_eq]
  exact UsideLay_deriv_x ubarM QM n x0 ε x t hub hQ
theorem Un_deriv_x_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x0 t < x) (hub : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t)) :
    deriv (fun y => Un ubarM ubarP QM QP n x0 ε y t) x
      = UsideLayDx ubarP QP n x0 ε x t := by
  have hnb : ∀ᶠ y in 𝓝 x, x0 t < y :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hx
  have heq : (fun y => Un ubarM ubarP QM QP n x0 ε y t)
      =ᶠ[𝓝 x] fun y => UsideLay ubarP QP n x0 ε y t := by
    filter_upwards [hnb] with y hy
    rw [Un_eq_ite_UsideLay, ite_eq_right (not_lt.mpr (le_of_lt hy))]
  rw [heq.deriv_eq]
  exact UsideLay_deriv_x ubarP QP n x0 ε x t hub hQ
theorem Un_deriv2_x_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x < x0 t) (hub1 : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarM k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QM k ξ' t) ξ)) :
    deriv (fun y => deriv (fun z => Un ubarM ubarP QM QP n x0 ε z t) y) x
      = UsideLayDxx ubarM QM n x0 ε x t := by
  have hnb : ∀ᶠ y in 𝓝 x, y < x0 t :=
    (isOpen_lt continuous_id continuous_const).mem_nhds hx
  have heq : (fun y => deriv (fun z => Un ubarM ubarP QM QP n x0 ε z t) y)
      =ᶠ[𝓝 x] fun y => deriv (fun z => UsideLay ubarM QM n x0 ε z t) y := by
    filter_upwards [hnb] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hy] with z hz
    have hz' : z < x0 t := hz
    rw [Un_eq_ite_UsideLay, ite_eq_left hz']
  rw [heq.deriv_eq]
  exact UsideLay_deriv2_x ubarM QM n x0 ε x t hub1 hQ1
    (fun k _ => (hub2 k (x - x0 t)).hasDerivAt)
    (fun k _ => (hQ2 k ((x - x0 t) / ε)).hasDerivAt)
theorem Un_deriv2_x_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x0 t < x) (hub1 : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarP k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QP k ξ' t) ξ)) :
    deriv (fun y => deriv (fun z => Un ubarM ubarP QM QP n x0 ε z t) y) x
      = UsideLayDxx ubarP QP n x0 ε x t := by
  have hnb : ∀ᶠ y in 𝓝 x, x0 t < y :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hx
  have heq : (fun y => deriv (fun z => Un ubarM ubarP QM QP n x0 ε z t) y)
      =ᶠ[𝓝 x] fun y => deriv (fun z => UsideLay ubarP QP n x0 ε z t) y := by
    filter_upwards [hnb] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hy] with z hz
    have hz' : x0 t < z := hz
    rw [Un_eq_ite_UsideLay, ite_eq_right (not_lt.mpr (le_of_lt hz'))]
  rw [heq.deriv_eq]
  exact UsideLay_deriv2_x ubarP QP n x0 ε x t hub1 hQ1
    (fun k _ => (hub2 k (x - x0 t)).hasDerivAt)
    (fun k _ => (hQ2 k ((x - x0 t) / ε)).hasDerivAt)
theorem Un_deriv_t_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x < x0 t) (hx0 : HasDerivAt x0 (deriv x0 t) t)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarM k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QM k q.1 q.2)) :
    deriv (fun s => Un ubarM ubarP QM QP n x0 ε x s) t
      = UsideLayDt ubarM QM n x0 ε x t := by
  have hmem : {s : ℝ | x < x0 s} ∈ 𝓝 t :=
    hx0.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx)
  have heq : (fun s => Un ubarM ubarP QM QP n x0 ε x s)
      =ᶠ[𝓝 t] fun s => UsideLay ubarM QM n x0 ε x s := by
    filter_upwards [hmem] with s hs
    rw [Un_eq_ite_UsideLay, ite_eq_left hs]
  rw [heq.deriv_eq]
  exact UsideLay_deriv_t ubarM QM n x0 ε x t hub hQ hx0
theorem Un_deriv_t_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hx : x0 t < x) (hx0 : HasDerivAt x0 (deriv x0 t) t)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarP k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QP k q.1 q.2)) :
    deriv (fun s => Un ubarM ubarP QM QP n x0 ε x s) t
      = UsideLayDt ubarP QP n x0 ε x t := by
  have hmem : {s : ℝ | x0 s < x} ∈ 𝓝 t :=
    hx0.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx)
  have heq : (fun s => Un ubarM ubarP QM QP n x0 ε x s)
      =ᶠ[𝓝 t] fun s => UsideLay ubarP QP n x0 ε x s := by
    filter_upwards [hmem] with s hs
    rw [Un_eq_ite_UsideLay, ite_eq_right (not_lt.mpr (le_of_lt hs))]
  rw [heq.deriv_eq]
  exact UsideLay_deriv_t ubarP QP n x0 ε x t hub hQ hx0
noncomputable def ResidualSide (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  ε * (Uxx U ε x t - Ut U ε x t) - A (U x t ε) x t ε * Ux U ε x t
    - f (U x t ε) x t ε
theorem ResidualSide_congr (A f : ℝ → ℝ → ℝ → ℝ → ℝ) {U V : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x t ε, U x t ε = V x t ε) (ε x t : ℝ) :
    ResidualSide A f U ε x t = ResidualSide A f V ε x t := by
  have hUV : U = V := funext fun x => funext fun t => funext fun ε => h x t ε
  rw [hUV]
theorem Ux_un_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t)
    (hub : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t)) :
    Ux (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDx ubarM QM n x0 ε x t := by
  simp only [Ux]
  exact Un_deriv_x_left ubarM ubarP QM QP n x0 ε x t hx hub hQ
theorem Ux_un_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x0 t < x)
    (hub : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hQ : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t)) :
    Ux (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDx ubarP QP n x0 ε x t := by
  simp only [Ux]
  exact Un_deriv_x_right ubarM ubarP QM QP n x0 ε x t hx hub hQ
theorem Uxx_un_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarM k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QM k ξ' t) ξ)) :
    Uxx (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDxx ubarM QM n x0 ε x t := by
  simp only [Uxx, Ux]
  exact Un_deriv2_x_left ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2
theorem Uxx_un_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x0 t < x)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarP k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QP k ξ' t) ξ)) :
    Uxx (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDxx ubarP QP n x0 ε x t := by
  simp only [Uxx, Ux]
  exact Un_deriv2_x_right ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2
theorem Ut_un_left (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t)
    (hx0 : HasDerivAt x0 (deriv x0 t) t)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarM k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QM k q.1 q.2)) :
    Ut (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDt ubarM QM n x0 ε x t := by
  simp only [Ut]
  exact Un_deriv_t_left ubarM ubarP QM QP n x0 ε x t hx hx0 hub hQ
theorem Ut_un_right (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x0 t < x)
    (hx0 : HasDerivAt x0 (deriv x0 t) t)
    (hub : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarP k q.1 q.2))
    (hQ : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QP k q.1 q.2)) :
    Ut (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = UsideLayDt ubarP QP n x0 ε x t := by
  simp only [Ut]
  exact Un_deriv_t_right ubarM ubarP QM QP n x0 ε x t hx hx0 hub hQ
theorem ResidualSide_un_left (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarM k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QM k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarM k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QM k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide A f (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = ε * (UsideLayDxx ubarM QM n x0 ε x t - UsideLayDt ubarM QM n x0 ε x t)
        - A (Un ubarM ubarP QM QP n x0 ε x t) x t ε
            * UsideLayDx ubarM QM n x0 ε x t
        - f (Un ubarM ubarP QM QP n x0 ε x t) x t ε := by
  unfold ResidualSide
  rw [Ux_un_left ubarM ubarP QM QP n x0 ε x t hx hub1 hQ1,
    Uxx_un_left ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2,
    Ut_un_left ubarM ubarP QM QP n x0 ε x t hx hx0 hubC hQC]
theorem ResidualSide_un_right (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x0 t < x)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarP k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QP k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarP k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QP k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide A f (fun x t ε => Un ubarM ubarP QM QP n x0 ε x t) ε x t
      = ε * (UsideLayDxx ubarP QP n x0 ε x t - UsideLayDt ubarP QP n x0 ε x t)
        - A (Un ubarM ubarP QM QP n x0 ε x t) x t ε
            * UsideLayDx ubarP QP n x0 ε x t
        - f (Un ubarM ubarP QM QP n x0 ε x t) x t ε := by
  unfold ResidualSide
  rw [Ux_un_right ubarM ubarP QM QP n x0 ε x t hx hub1 hQ1,
    Uxx_un_right ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2,
    Ut_un_right ubarM ubarP QM QP n x0 ε x t hx hx0 hubC hQC]
theorem ResidualSide_of_assembly_left (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ)
    (hU : ∀ x t ε, U x t ε = Un ubarM ubarP QM QP n x0 ε x t)
    (hx : x < x0 t)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarM k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarM k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QM k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QM k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarM k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QM k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide A f U ε x t
      = ε * (UsideLayDxx ubarM QM n x0 ε x t - UsideLayDt ubarM QM n x0 ε x t)
        - A (Un ubarM ubarP QM QP n x0 ε x t) x t ε
            * UsideLayDx ubarM QM n x0 ε x t
        - f (Un ubarM ubarP QM QP n x0 ε x t) x t ε := by
  rw [ResidualSide_congr A f hU ε x t]
  exact ResidualSide_un_left A f ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2
    hubC hQC hx0
theorem ResidualSide_of_assembly_right (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ)
    (hU : ∀ x t ε, U x t ε = Un ubarM ubarP QM QP n x0 ε x t)
    (hx : x0 t < x)
    (hub1 : ∀ k, Differentiable ℝ (fun z => ubarP k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => ubarP k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => QP k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => QP k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => ubarP k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => QP k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide A f U ε x t
      = ε * (UsideLayDxx ubarP QP n x0 ε x t - UsideLayDt ubarP QP n x0 ε x t)
        - A (Un ubarM ubarP QM QP n x0 ε x t) x t ε
            * UsideLayDx ubarP QP n x0 ε x t
        - f (Un ubarM ubarP QM QP n x0 ε x t) x t ε := by
  rw [ResidualSide_congr A f hU ε x t]
  exact ResidualSide_un_right A f ubarM ubarP QM QP n x0 ε x t hx hub1 hub2 hQ1 hQ2
    hubC hQC hx0
end Diplom
namespace Diplom
noncomputable def AbarM (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  Aminus (phiM x t) x t 0
noncomputable def AbarP (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  Aplus (phiP x t) x t 0
noncomputable def AbarUM (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun u => Aminus u x t 0) (phiM x t)
noncomputable def AbarUP (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun u => Aplus u x t 0) (phiP x t)
noncomputable def WM (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phiM : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  AbarUM Aminus phiM x t * deriv (fun y => phiM y t) x
    + deriv (fun u => fminus u x t 0) (phiM x t)
noncomputable def WP (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phiP : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  AbarUP Aplus phiP x t * deriv (fun y => phiP y t) x
    + deriv (fun u => fplus u x t 0) (phiP x t)
noncomputable def regOpM (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phiM : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  AbarM Aminus phiM x t * deriv (fun y => v y t) x
    + WM Aminus fminus phiM x t * v x t
noncomputable def regOpP (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phiP : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  AbarP Aplus phiP x t * deriv (fun y => v y t) x
    + WP Aplus fplus phiP x t * v x t
noncomputable def PhiM (QM : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => QM 0 z t) ξ
noncomputable def PhiP (QP : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => QP 0 z t) ξ
noncomputable def tildeAM (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QM : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  Aminus (phiM (x0 t) t + QM 0 ξ t) (x0 t) t 0
noncomputable def tildeAP (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QP : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  Aplus (phiP (x0 t) t + QP 0 ξ t) (x0 t) t 0
noncomputable def tildeAUM (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QM : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun u => Aminus u (x0 t) t 0) (phiM (x0 t) t + QM 0 ξ t)
noncomputable def tildeAUP (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QP : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun u => Aplus u (x0 t) t 0) (phiP (x0 t) t + QP 0 ξ t)
noncomputable def layerOp0M (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QM : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => QM 0 z' t) z) ξ
    - tildeAM Aminus phiM x0 QM ξ t * deriv (fun z => QM 0 z t) ξ
noncomputable def layerOp0P (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QP : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => QP 0 z' t) z) ξ
    - tildeAP Aplus phiP x0 QP ξ t * deriv (fun z => QP 0 z t) ξ
noncomputable def layerOpM (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QM : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => QM k z' t) z) ξ
    - tildeAM Aminus phiM x0 QM ξ t * deriv (fun z => QM k z t) ξ
    - tildeAUM Aminus phiM x0 QM ξ t * PhiM QM ξ t * QM k ξ t
noncomputable def layerOpP (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (QP : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => QP k z' t) z) ξ
    - tildeAP Aplus phiP x0 QP ξ t * deriv (fun z => QP k z t) ξ
    - tildeAUP Aplus phiP x0 QP ξ t * PhiP QP ξ t * QP k ξ t
structure IsPaperNthApproxEq (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxFull Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  hbookM : ℕ → ℝ → ℝ → ℝ

  hbookP : ℕ → ℝ → ℝ → ℝ

  QhbookM : ℕ → ℝ → ℝ → ℝ

  QhbookP : ℕ → ℝ → ℝ → ℝ

  reg_eq_m : ∀ k, 1 ≤ k → k ≤ n → ∀ x t,
    regOpM Aminus fminus phiM (ubarM k) x t = hbookM k x t

  reg_eq_p : ∀ k, 1 ≤ k → k ≤ n → ∀ x t,
    regOpP Aplus fplus phiP (ubarP k) x t = hbookP k x t

  Q0_eq_m : ∀ ξ t, layerOp0M Aminus phiM x0 QM ξ t = 0

  Q0_eq_p : ∀ ξ t, layerOp0P Aplus phiP x0 QP ξ t = 0

  Qk_eq_m : ∀ k, 1 ≤ k → k ≤ n → ∀ ξ t,
    layerOpM Aminus phiM x0 QM k ξ t = QhbookM k ξ t

  Qk_eq_p : ∀ k, 1 ≤ k → k ≤ n → ∀ ξ t,
    layerOpP Aplus phiP x0 QP k ξ t = QhbookP k ξ t
theorem IsPaperNthApproxEq.toIsNthOrder (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U :=
  h.toIsPaperNthApproxFull.toIsNthOrder
theorem IsPaperNthApproxEq.residual_left
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ε x t : ℝ) (hx : x < x0 t)
    (hub1 : ∀ k, Differentiable ℝ (fun z => h.ubarM k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => h.ubarM k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => h.QM k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => h.QM k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => h.ubarM k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => h.QM k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide Aminus fminus U ε x t
      = ε * (UsideLayDxx h.ubarM h.QM n x0 ε x t
          - UsideLayDt h.ubarM h.QM n x0 ε x t)
        - Aminus (Un h.ubarM h.ubarP h.QM h.QP n x0 ε x t) x t ε
            * UsideLayDx h.ubarM h.QM n x0 ε x t
        - fminus (Un h.ubarM h.ubarP h.QM h.QP n x0 ε x t) x t ε :=
  ResidualSide_of_assembly_left Aminus fminus h.ubarM h.ubarP h.QM h.QP n x0 U ε x t
    h.assembly hx hub1 hub2 hQ1 hQ2 hubC hQC hx0
theorem IsPaperNthApproxEq.residual_right
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ε x t : ℝ) (hx : x0 t < x)
    (hub1 : ∀ k, Differentiable ℝ (fun z => h.ubarP k z t))
    (hub2 : ∀ k, Differentiable ℝ (fun z => deriv (fun z' => h.ubarP k z' t) z))
    (hQ1 : ∀ k, Differentiable ℝ (fun ξ => h.QP k ξ t))
    (hQ2 : ∀ k, Differentiable ℝ (fun ξ => deriv (fun ξ' => h.QP k ξ' t) ξ))
    (hubC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => h.ubarP k q.1 q.2))
    (hQC : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => h.QP k q.1 q.2))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide Aplus fplus U ε x t
      = ε * (UsideLayDxx h.ubarP h.QP n x0 ε x t
          - UsideLayDt h.ubarP h.QP n x0 ε x t)
        - Aplus (Un h.ubarM h.ubarP h.QM h.QP n x0 ε x t) x t ε
            * UsideLayDx h.ubarP h.QP n x0 ε x t
        - fplus (Un h.ubarM h.ubarP h.QM h.QP n x0 ε x t) x t ε :=
  ResidualSide_of_assembly_right Aplus fplus h.ubarM h.ubarP h.QM h.QP n x0 U ε x t
    h.assembly hx hub1 hub2 hQ1 hQ2 hubC hQC hx0
end Diplom
namespace Diplom
noncomputable def epsSliceA (A : ℝ → ℝ → ℝ → ℝ → ℝ) (u x t : ℝ) : ℝ → ℝ :=
  fun e => A u x t e
noncomputable def epsSliceF (f : ℝ → ℝ → ℝ → ℝ → ℝ) (u x t : ℝ) : ℝ → ℝ :=
  fun e => f u x t e
noncomputable def epsCoeffA (A : ℝ → ℝ → ℝ → ℝ → ℝ) (j : ℕ) (u x t : ℝ) : ℝ :=
  iteratedDeriv j (epsSliceA A u x t) 0
noncomputable def epsCoeffF (f : ℝ → ℝ → ℝ → ℝ → ℝ) (j : ℕ) (u x t : ℝ) : ℝ :=
  iteratedDeriv j (epsSliceF f u x t) 0
theorem taylor_eps_bound (g : ℝ → ℝ) (n : ℕ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hg : ContDiff ℝ (n + 1) g)
    (hC : ∀ y ∈ Icc 0 ε0, |iteratedDerivWithin (n + 1) g (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |g ε - ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * iteratedDeriv j g 0|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have hmain := taylor_mean_remainder_bound (f := g) (a := 0) (b := ε0)
    (C := C) (x := ε) (n := n) (le_of_lt hε0) hg.contDiffOn hε hC
  rw [Real.norm_eq_abs] at hmain
  have hsum : taylorWithinEval g n (Icc 0 ε0) 0 ε =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * iteratedDeriv j g 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := by
      simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
    have hcont : ContDiffAt ℝ j g 0 :=
      (hg.contDiffAt).of_le (by exact_mod_cast Nat.le_trans hjn (Nat.le_succ n))
    have hwithin : iteratedDerivWithin j g (Icc 0 ε0) 0 = iteratedDeriv j g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hε0) hcont
        (by simp [le_of_lt hε0])
    rw [hwithin, sub_zero, smul_eq_mul]
  rw [hsum] at hmain
  simpa using hmain
theorem Aeps_taylor (A : ℝ → ℝ → ℝ → ℝ → ℝ) (u x t : ℝ) (n : ℕ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hA : ContDiff ℝ (n + 1) (epsSliceA A u x t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (epsSliceA A u x t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |A u x t ε - ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * epsCoeffA A j u x t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) := by
  simpa [epsSliceA, epsCoeffA] using
    taylor_eps_bound (epsSliceA A u x t) n hε0 hA hC hε
theorem Feps_taylor (f : ℝ → ℝ → ℝ → ℝ → ℝ) (u x t : ℝ) (n : ℕ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hf : ContDiff ℝ (n + 1) (epsSliceF f u x t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (epsSliceF f u x t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |f u x t ε - ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * epsCoeffF f j u x t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) := by
  simpa [epsSliceF, epsCoeffF] using
    taylor_eps_bound (epsSliceF f u x t) n hε0 hf hC hε
theorem Aeps_taylor_uniform (A : ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hA : ∀ u x t, ContDiff ℝ (n + 1) (epsSliceA A u x t))
    (hC : ∀ u x t y, y ∈ Icc 0 ε0 →
      |iteratedDerivWithin (n + 1) (epsSliceA A u x t) (Icc 0 ε0) y| ≤ C)
    {u x t ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |A u x t ε - ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * epsCoeffA A j u x t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) :=
  Aeps_taylor A u x t n hε0 (hA u x t) (fun y hy => hC u x t y hy) hε
theorem Feps_taylor_uniform (f : ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hf : ∀ u x t, ContDiff ℝ (n + 1) (epsSliceF f u x t))
    (hC : ∀ u x t y, y ∈ Icc 0 ε0 →
      |iteratedDerivWithin (n + 1) (epsSliceF f u x t) (Icc 0 ε0) y| ≤ C)
    {u x t ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |f u x t ε - ∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j * epsCoeffF f j u x t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) :=
  Feps_taylor f u x t n hε0 (hf u x t) (fun y hy => hC u x t y hy) hε
end Diplom
namespace Diplom
noncomputable def PaperQ0 (Q0 : ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ)
    (ε ξ t : ℝ) : ℝ :=
  Q0 ξ t (Pseries p n ε t)
noncomputable def PaperUside (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k *
    (ubar k x t
      + if k = 0 then PaperQ0 Q0 p n ε (xi x0 x t ε) t
        else Qk k (xi x0 x t ε) t ε)
noncomputable def PaperUn (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (Q0M Q0P : ℝ → ℝ → ℝ → ℝ) (QkM QkP : ℕ → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  if x < x0 t then PaperUside ubarM Q0M QkM p n x0 ε x t
  else PaperUside ubarP Q0P QkP p n x0 ε x t
theorem PaperUn_eq_ite (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (Q0M Q0P : ℝ → ℝ → ℝ → ℝ) (QkM QkP : ℕ → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    PaperUn ubarM ubarP Q0M Q0P QkM QkP p n x0 ε x t
      = if x < x0 t then PaperUside ubarM Q0M QkM p n x0 ε x t
        else PaperUside ubarP Q0P QkP p n x0 ε x t := rfl
theorem PaperUside_eq_Uside_shift (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ)
    (hQ0 : ∀ ξ t pv, Q0 ξ t pv = Q 0 ξ t)
    (hQk : ∀ k, 1 ≤ k → ∀ ξ t e, Qk k ξ t e = Q k ξ t) :
    PaperUside ubar Q0 Qk p n x0 ε x t
      = Uside (fun k y t => ubar k (y + x0 t) t) Q n ε (x - x0 t) t := by
  unfold PaperUside Uside
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp [PaperQ0, hQ0, xi]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    simp only [hk0, ↓reduceIte, hQk k hk1, xi]
    ring_nf
end Diplom
namespace Diplom
noncomputable def paperLayerSlice (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (ξ t : ℝ) : ℝ → ℝ :=
  fun e => ∑ k ∈ Finset.range (n + 1),
    if k = 0 then Q0 ξ t (Pseries p n e t) else e ^ k * Qk k ξ t e
noncomputable def PaperQint (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ * iteratedDeriv k (paperLayerSlice Q0 Qk p n ξ t) 0
noncomputable def PaperUint (ubar : ℕ → ℝ → ℝ → ℝ)
    (Qint : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ε ^ k * (ubar k x t + Qint k (xi x0 x t ε) t)
theorem PaperUside_decomp (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ε x t : ℝ) :
    PaperUside ubar Q0 Qk p n x0 ε x t
      = (∑ k ∈ Finset.range (n + 1), ε ^ k * ubar k x t)
        + paperLayerSlice Q0 Qk p n (xi x0 x t ε) t ε := by
  unfold PaperUside paperLayerSlice
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, pow_zero, one_mul, PaperQ0]
  · simp only [hk0, ↓reduceIte]
    ring
theorem PaperUint_decomp (ubar : ℕ → ℝ → ℝ → ℝ) (Qint : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    PaperUint ubar Qint n x0 ε x t
      = (∑ k ∈ Finset.range (n + 1), ε ^ k * ubar k x t)
        + ∑ k ∈ Finset.range (n + 1), ε ^ k * Qint k (xi x0 x t ε) t := by
  unfold PaperUint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
theorem paperLayerSlice_taylor (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (ξ t : ℝ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hslice : ContDiff ℝ (n + 1) (paperLayerSlice Q0 Qk p n ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (paperLayerSlice Q0 Qk p n ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Icc 0 ε0) :
    |paperLayerSlice Q0 Qk p n ξ t ε
        - ∑ k ∈ Finset.range (n + 1), ε ^ k * PaperQint Q0 Qk p n k ξ t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have h := taylor_eps_bound (paperLayerSlice Q0 Qk p n ξ t) n hε0 hslice hC hε
  have hsum : (∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * ε ^ j *
          iteratedDeriv j (paperLayerSlice Q0 Qk p n ξ t) 0)
      = ∑ k ∈ Finset.range (n + 1), ε ^ k * PaperQint Q0 Qk p n k ξ t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold PaperQint
    ring
  rwa [hsum] at h
theorem PaperUside_renorm_bound (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (x t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    {ε : ℝ}
    (hslice : ContDiff ℝ (n + 1) (paperLayerSlice Q0 Qk p n (xi x0 x t ε) t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (paperLayerSlice Q0 Qk p n (xi x0 x t ε) t)
        (Icc 0 ε0) y| ≤ C)
    (hε : ε ∈ Icc 0 ε0) :
    |PaperUside ubar Q0 Qk p n x0 ε x t
        - PaperUint ubar (PaperQint Q0 Qk p n) n x0 ε x t|
      ≤ C * ε ^ (n + 1) / (Nat.factorial n : ℝ) := by
  rw [PaperUside_decomp, PaperUint_decomp]
  have h := paperLayerSlice_taylor Q0 Qk p n (xi x0 x t ε) t hε0 hslice hC hε

  have hcancel :
      ((∑ k ∈ Finset.range (n + 1), ε ^ k * ubar k x t)
          + paperLayerSlice Q0 Qk p n (xi x0 x t ε) t ε)
        - ((∑ k ∈ Finset.range (n + 1), ε ^ k * ubar k x t)
          + ∑ k ∈ Finset.range (n + 1),
              ε ^ k * PaperQint Q0 Qk p n k (xi x0 x t ε) t)
      = paperLayerSlice Q0 Qk p n (xi x0 x t ε) t ε
        - ∑ k ∈ Finset.range (n + 1),
            ε ^ k * PaperQint Q0 Qk p n k (xi x0 x t ε) t := by
    ring
  rw [hcancel]
  exact h
end Diplom
namespace Diplom
noncomputable def paperCurve (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) : ℝ → ℝ :=
  fun s => PaperUside ubar Q0 Qk p n x0 s (x0 t + s * ξ) t
noncomputable def Acurve (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ → ℝ :=
  fun s => A (paperCurve ubar Q0 Qk p n x0 ξ t s) (x0 t + s * ξ) t s
noncomputable def Fcurve (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ → ℝ :=
  fun s => f (paperCurve ubar Q0 Qk p n x0 ξ t s) (x0 t + s * ξ) t s
noncomputable def AcurveCoeff (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ * iteratedDeriv k (Acurve A ubar Q0 Qk p n x0 ξ t) 0
noncomputable def FcurveCoeff (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ * iteratedDeriv k (Fcurve f ubar Q0 Qk p n x0 ξ t) 0
theorem Acurve_taylor (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hc : ContDiff ℝ (n + 1) (Acurve A ubar Q0 Qk p n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (Acurve A ubar Q0 Qk p n x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {s : ℝ} (hs : s ∈ Icc 0 ε0) :
    |Acurve A ubar Q0 Qk p n x0 ξ t s
        - ∑ k ∈ Finset.range (n + 1),
            s ^ k * AcurveCoeff A ubar Q0 Qk p n x0 k ξ t|
      ≤ C * s ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have h := taylor_eps_bound (Acurve A ubar Q0 Qk p n x0 ξ t) n hε0 hc hC hs
  have hsum : (∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * s ^ j *
          iteratedDeriv j (Acurve A ubar Q0 Qk p n x0 ξ t) 0)
      = ∑ k ∈ Finset.range (n + 1),
          s ^ k * AcurveCoeff A ubar Q0 Qk p n x0 k ξ t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold AcurveCoeff
    ring
  rwa [hsum] at h
theorem Fcurve_taylor (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ → ℝ) (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hc : ContDiff ℝ (n + 1) (Fcurve f ubar Q0 Qk p n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (Fcurve f ubar Q0 Qk p n x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {s : ℝ} (hs : s ∈ Icc 0 ε0) :
    |Fcurve f ubar Q0 Qk p n x0 ξ t s
        - ∑ k ∈ Finset.range (n + 1),
            s ^ k * FcurveCoeff f ubar Q0 Qk p n x0 k ξ t|
      ≤ C * s ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have h := taylor_eps_bound (Fcurve f ubar Q0 Qk p n x0 ξ t) n hε0 hc hC hs
  have hsum : (∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * s ^ j *
          iteratedDeriv j (Fcurve f ubar Q0 Qk p n x0 ξ t) 0)
      = ∑ k ∈ Finset.range (n + 1),
          s ^ k * FcurveCoeff f ubar Q0 Qk p n x0 k ξ t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold FcurveCoeff
    ring
  rwa [hsum] at h
end Diplom
namespace Diplom
noncomputable def paperVxi (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) : ℝ :=
  deriv (fun ξ' => PaperUside ubar Q0 Qk p n x0 ε (x0 t + ε * ξ') t) ξ
noncomputable def paperVxixi (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) : ℝ :=
  deriv (fun ξ' =>
    deriv (fun ξ'' => PaperUside ubar Q0 Qk p n x0 ε (x0 t + ε * ξ'') t) ξ') ξ
noncomputable def paperVt (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) : ℝ :=
  deriv (fun s => PaperUside ubar Q0 Qk p n x0 ε (x0 t + ε * ξ) s) t
noncomputable def paperG (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) : ℝ :=
  paperVxixi ubar Q0 Qk p n x0 ξ t ε
    - A (paperCurve ubar Q0 Qk p n x0 ξ t ε) (x0 t + ε * ξ) t ε
        * paperVxi ubar Q0 Qk p n x0 ξ t ε
    - ε ^ 2 * paperVt ubar Q0 Qk p n x0 ξ t ε
    - ε * f (paperCurve ubar Q0 Qk p n x0 ξ t ε) (x0 t + ε * ξ) t ε
theorem paperVxi_eq (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) (hε : ε ≠ 0)
    (hd : DifferentiableAt ℝ
      (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ)) :
    paperVxi ubar Q0 Qk p n x0 ξ t ε
      = ε * deriv (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ) := by
  unfold paperVxi
  have hinner : HasDerivAt (fun ξ' : ℝ => x0 t + ε * ξ') ε ξ := by
    have h1 : HasDerivAt (fun ξ' : ℝ => ε * ξ') ε ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ε
    exact h1.const_add (x0 t)
  have hU : HasDerivAt (fun y => PaperUside ubar Q0 Qk p n x0 ε y t)
      (deriv (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ))
      (x0 t + ε * ξ) := hd.hasDerivAt
  have hcomp := hU.comp ξ hinner
  simpa [Function.comp_def, mul_comm] using hcomp.deriv
theorem paperVxixi_eq (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) (hε : ε ≠ 0)
    (hd : ∀ y, DifferentiableAt ℝ
      (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
    (hd2 : DifferentiableAt ℝ
      (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
      (x0 t + ε * ξ)) :
    paperVxixi ubar Q0 Qk p n x0 ξ t ε
      = ε ^ 2 * deriv (fun y =>
          deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y) (x0 t + ε * ξ) := by
  unfold paperVxixi
  have hfun : (fun ξ' => deriv (fun ξ'' => PaperUside ubar Q0 Qk p n x0 ε (x0 t + ε * ξ'') t) ξ')
      = fun ξ' => ε * deriv (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ') := by
    funext ξ'
    exact paperVxi_eq ubar Q0 Qk p n x0 ξ' t ε hε (hd _)
  rw [hfun]
  have hinner : HasDerivAt (fun ξ' : ℝ => x0 t + ε * ξ') ε ξ := by
    have h1 : HasDerivAt (fun ξ' : ℝ => ε * ξ') ε ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ε
    exact h1.const_add (x0 t)
  have hD : HasDerivAt (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
      (deriv (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
        (x0 t + ε * ξ)) (x0 t + ε * ξ) := hd2.hasDerivAt
  have hcomp := (hD.comp ξ hinner).const_mul ε
  have hv : deriv (fun ξ' => ε *
      deriv (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ')) ξ
      = ε * (deriv (fun y =>
          deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
        (x0 t + ε * ξ) * ε) := by
    simpa [Function.comp_def] using hcomp.deriv
  rw [hv]
  ring
theorem ResidualSide_paperG (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) (hε : ε ≠ 0)
    (hd : ∀ y, DifferentiableAt ℝ
      (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
    (hd2 : DifferentiableAt ℝ
      (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
      (x0 t + ε * ξ)) :
    ResidualSide A f (fun x t e => PaperUside ubar Q0 Qk p n x0 e x t)
        ε (x0 t + ε * ξ) t
      = paperG A f ubar Q0 Qk p n x0 ξ t ε / ε := by
  have hUx : Ux (fun x t e => PaperUside ubar Q0 Qk p n x0 e x t) ε (x0 t + ε * ξ) t
      = paperVxi ubar Q0 Qk p n x0 ξ t ε / ε := by
    unfold Ux
    change deriv (fun y => PaperUside ubar Q0 Qk p n x0 ε y t) (x0 t + ε * ξ)
        = paperVxi ubar Q0 Qk p n x0 ξ t ε / ε
    rw [paperVxi_eq ubar Q0 Qk p n x0 ξ t ε hε (hd _)]
    field_simp
  have hUxx : Uxx (fun x t e => PaperUside ubar Q0 Qk p n x0 e x t) ε (x0 t + ε * ξ) t
      = paperVxixi ubar Q0 Qk p n x0 ξ t ε / ε ^ 2 := by
    unfold Uxx Ux
    change deriv (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
        (x0 t + ε * ξ) = paperVxixi ubar Q0 Qk p n x0 ξ t ε / ε ^ 2
    rw [paperVxixi_eq ubar Q0 Qk p n x0 ξ t ε hε hd hd2]
    field_simp
  have hUt : Ut (fun x t e => PaperUside ubar Q0 Qk p n x0 e x t) ε (x0 t + ε * ξ) t
      = paperVt ubar Q0 Qk p n x0 ξ t ε := rfl
  unfold ResidualSide paperG
  rw [hUx, hUxx, hUt]
  unfold paperCurve
  field_simp
  ring_nf
theorem paperG_residual_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ (n + 1) (paperG A f ubar Q0 Qk p n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (paperG A f ubar Q0 Qk p n x0 ξ t)
        (Icc 0 ε0) y| ≤ C)
    (hcancel : ∀ k, k ≤ n → iteratedDeriv k (paperG A f ubar Q0 Qk p n x0 ξ t) 0 = 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd : ∀ y, DifferentiableAt ℝ
      (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
    (hd2 : DifferentiableAt ℝ
      (fun y => deriv (fun y' => PaperUside ubar Q0 Qk p n x0 ε y' t) y)
      (x0 t + ε * ξ)) :
    |ResidualSide A f (fun x t e => PaperUside ubar Q0 Qk p n x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C * ε ^ n / (Nat.factorial n : ℝ) := by
  rw [ResidualSide_paperG A f ubar Q0 Qk p n x0 ξ t ε (ne_of_gt hε.1) hd hd2]
  have hmain := taylor_eps_bound (paperG A f ubar Q0 Qk p n x0 ξ t) n hε0 hG hC
    (show ε ∈ Icc 0 ε0 from ⟨le_of_lt hε.1, le_of_lt hε.2⟩)
  have hsum0 : (∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ))⁻¹ * ε ^ k *
          iteratedDeriv k (paperG A f ubar Q0 Qk p n x0 ξ t) 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := by
      simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk
    rw [hcancel k hkn]
    ring
  rw [hsum0, sub_zero] at hmain

  rw [abs_div, abs_of_pos hε.1]
  calc |paperG A f ubar Q0 Qk p n x0 ξ t ε| / ε
      ≤ (C * ε ^ (n + 1) / (Nat.factorial n : ℝ)) / ε := by
        gcongr
        exact le_of_lt hε.1
    _ = C * ε ^ n / (Nat.factorial n : ℝ) := by
        field_simp [hε.1.ne']
        ring
end Diplom
namespace Diplom
theorem paperVxi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) :
    paperVxi ubar Q0 Qk p n x0 ξ t 0 = 0 := by
  unfold paperVxi
  have h : (fun ξ' => PaperUside ubar Q0 Qk p n x0 0 (x0 t + 0 * ξ') t)
      = fun _ => PaperUside ubar Q0 Qk p n x0 0 (x0 t) t := by
    funext ξ'
    simp
  rw [h, deriv_const]
theorem paperVxixi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) :
    paperVxixi ubar Q0 Qk p n x0 ξ t 0 = 0 := by
  unfold paperVxixi
  have hconst : (fun ξ'' => PaperUside ubar Q0 Qk p n x0 0 (x0 t + 0 * ξ'') t)
      = fun _ => PaperUside ubar Q0 Qk p n x0 0 (x0 t) t := by
    funext ξ''
    simp
  have h : (fun ξ' => deriv (fun ξ'' => PaperUside ubar Q0 Qk p n x0 0 (x0 t + 0 * ξ'') t) ξ')
      = fun _ => (0 : ℝ) := by
    funext ξ'
    rw [hconst, deriv_const]
  rw [h, deriv_const]
theorem paperG_zero (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q0 : ℝ → ℝ → ℝ → ℝ)
    (Qk : ℕ → ℝ → ℝ → ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) :
    paperG A f ubar Q0 Qk p n x0 ξ t 0 = 0 := by
  unfold paperG
  rw [paperVxi_zero, paperVxixi_zero]
  simp
end Diplom
namespace Diplom
noncomputable def UintFun (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)
noncomputable def Uxi (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ) : ℝ :=
  deriv (fun ξ' => UintFun ubar Q n x0 ξ' t ε) ξ
noncomputable def Uxixi (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ) : ℝ :=
  deriv (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ') ξ
noncomputable def Ut2 (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ) : ℝ :=
  deriv (fun s => UintFun ubar Q n x0 ξ s ε) t
noncomputable def G2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) : ℝ :=
  Uxixi ubar Q n x0 ξ t ε
    - A (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε * Uxi ubar Q n x0 ξ t ε
    + ε * deriv x0 t * Uxi ubar Q n x0 ξ t ε
    - ε ^ 2 * Ut2 ubar Q n x0 ξ t ε
    - ε * f (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε
theorem PaperUint_apply (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (x t : ℝ) :
    PaperUint ubar Q n x0 ε x t = UintFun ubar Q n x0 ((x - x0 t) / ε) t ε := by
  unfold PaperUint UintFun xi
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : x0 t + ε * ((x - x0 t) / ε) = x := by field_simp; ring
  rw [hx]
theorem PaperUint_deriv_x (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (x t : ℝ)
    (hd : DifferentiableAt ℝ (fun ξ' => UintFun ubar Q n x0 ξ' t ε)
      ((x - x0 t) / ε)) :
    deriv (fun y => PaperUint ubar Q n x0 ε y t) x
      = Uxi ubar Q n x0 ((x - x0 t) / ε) t ε / ε := by
  have hfun : (fun y => PaperUint ubar Q n x0 ε y t)
      = fun y => UintFun ubar Q n x0 ((y - x0 t) / ε) t ε := by
    funext y
    exact PaperUint_apply ubar Q n x0 hε y t
  rw [hfun]
  have hinner : HasDerivAt (fun y : ℝ => (y - x0 t) / ε) (1 / ε) x := by
    have h : HasDerivAt (fun y : ℝ => y - x0 t) 1 x := (hasDerivAt_id x).sub_const (x0 t)
    simpa using h.div_const ε
  have hF : HasDerivAt (fun ξ' => UintFun ubar Q n x0 ξ' t ε)
      (deriv (fun ξ' => UintFun ubar Q n x0 ξ' t ε) ((x - x0 t) / ε))
      ((x - x0 t) / ε) := hd.hasDerivAt
  have hcomp := hF.comp x hinner
  have hv : deriv (fun y => UintFun ubar Q n x0 ((y - x0 t) / ε) t ε) x
      = deriv (fun ξ' => UintFun ubar Q n x0 ξ' t ε) ((x - x0 t) / ε) * (1 / ε) := by
    simpa [Function.comp_def] using hcomp.deriv
  rw [hv]
  unfold Uxi
  field_simp
theorem PaperUint_deriv2_x (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (x t : ℝ)
    (hd1 : ∀ ξ, DifferentiableAt ℝ (fun ξ' => UintFun ubar Q n x0 ξ' t ε) ξ)
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ') ((x - x0 t) / ε)) :
    deriv (fun y => deriv (fun y' => PaperUint ubar Q n x0 ε y' t) y) x
      = Uxixi ubar Q n x0 ((x - x0 t) / ε) t ε / ε ^ 2 := by
  have hfun : (fun y => deriv (fun y' => PaperUint ubar Q n x0 ε y' t) y)
      = fun y => Uxi ubar Q n x0 ((y - x0 t) / ε) t ε / ε := by
    funext y
    exact PaperUint_deriv_x ubar Q n x0 hε y t (hd1 _)
  rw [hfun]
  unfold Uxi
  have hinner : HasDerivAt (fun y : ℝ => (y - x0 t) / ε) (1 / ε) x := by
    have h : HasDerivAt (fun y : ℝ => y - x0 t) 1 x := (hasDerivAt_id x).sub_const (x0 t)
    simpa using h.div_const ε
  have hF : HasDerivAt (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
      (deriv (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
        ((x - x0 t) / ε)) ((x - x0 t) / ε) := hd2.hasDerivAt
  have hcomp := (hF.comp x hinner).div_const ε
  have hv : deriv (fun y =>
      deriv (fun ξ' => UintFun ubar Q n x0 ξ' t ε) ((y - x0 t) / ε) / ε) x
      = (deriv (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
          ((x - x0 t) / ε) * (1 / ε)) / ε := by
    simpa [Function.comp_def] using hcomp.deriv
  rw [hv]
  unfold Uxixi
  field_simp
theorem PaperUint_deriv_t (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (x t : ℝ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q n x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    deriv (fun s => PaperUint ubar Q n x0 ε x s) t
      = Ut2 ubar Q n x0 ((x - x0 t) / ε) t ε
        - (deriv x0 t / ε) * Uxi ubar Q n x0 ((x - x0 t) / ε) t ε := by
  have hfun : (fun s => PaperUint ubar Q n x0 ε x s)
      = fun s => UintFun ubar Q n x0 ((x - x0 s) / ε) s ε := by
    funext s
    exact PaperUint_apply ubar Q n x0 hε x s
  rw [hfun]
  have h := chain_t_curry (fun ξ s => UintFun ubar Q n x0 ξ s ε) x0 ε x t hCont hx0
  have hv : deriv (fun s => UintFun ubar Q n x0 ((x - x0 s) / ε) s ε) t
      = deriv (fun ξ => UintFun ubar Q n x0 ξ t ε) ((x - x0 t) / ε)
          * (-(deriv x0 t) / ε)
        + deriv (fun s => UintFun ubar Q n x0 ((x - x0 t) / ε) s ε) t := h.deriv
  rw [hv]
  unfold Uxi Ut2
  ring
theorem ResidualSide_PaperUint_G2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t ε : ℝ) (hε : ε ≠ 0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q n x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ResidualSide A f (fun x t e => PaperUint ubar Q n x0 e x t)
        ε (x0 t + ε * ξ) t
      = G2 A f ubar Q n x0 ξ t ε / ε := by
  have hx : (x0 t + ε * ξ - x0 t) / ε = ξ := by field_simp; ring
  have hUx : Ux (fun x t e => PaperUint ubar Q n x0 e x t) ε (x0 t + ε * ξ) t
      = Uxi ubar Q n x0 ξ t ε / ε := by
    unfold Ux
    change deriv (fun y => PaperUint ubar Q n x0 ε y t) (x0 t + ε * ξ)
        = Uxi ubar Q n x0 ξ t ε / ε
    rw [PaperUint_deriv_x ubar Q n x0 hε (x0 t + ε * ξ) t (by rw [hx]; exact hd1 _), hx]
  have hUxx : Uxx (fun x t e => PaperUint ubar Q n x0 e x t) ε (x0 t + ε * ξ) t
      = Uxixi ubar Q n x0 ξ t ε / ε ^ 2 := by
    unfold Uxx Ux
    change deriv (fun y => deriv (fun y' => PaperUint ubar Q n x0 ε y' t) y) (x0 t + ε * ξ)
        = Uxixi ubar Q n x0 ξ t ε / ε ^ 2
    rw [PaperUint_deriv2_x ubar Q n x0 hε (x0 t + ε * ξ) t hd1 (by rw [hx]; exact hd2), hx]
  have hUt : Ut (fun x t e => PaperUint ubar Q n x0 e x t) ε (x0 t + ε * ξ) t
      = Ut2 ubar Q n x0 ξ t ε - (deriv x0 t / ε) * Uxi ubar Q n x0 ξ t ε := by
    unfold Ut
    change deriv (fun s => PaperUint ubar Q n x0 ε (x0 t + ε * ξ) s) t = _
    rw [PaperUint_deriv_t ubar Q n x0 hε (x0 t + ε * ξ) t hCont hx0]
    rw [hx]
  have hval : PaperUint ubar Q n x0 ε (x0 t + ε * ξ) t
      = UintFun ubar Q n x0 ξ t ε := by
    rw [PaperUint_apply ubar Q n x0 hε (x0 t + ε * ξ) t, hx]
  unfold ResidualSide G2
  rw [hUx, hUxx, hUt]
  beta_reduce
  rw [hval]
  field_simp
  ring
theorem G2_residual_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ (n + 1) (G2 A f ubar Q n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (G2 A f ubar Q n x0 ξ t) (Icc 0 ε0) y| ≤ C)
    (hcancel : ∀ k, k ≤ n → iteratedDeriv k (G2 A f ubar Q n x0 ξ t) 0 = 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q n x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide A f (fun x t e => PaperUint ubar Q n x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C * ε ^ n / (Nat.factorial n : ℝ) := by
  rw [ResidualSide_PaperUint_G2 A f ubar Q n x0 ξ t ε (ne_of_gt hε.1) hd1 hd2 hCont hx0]
  have hmain := taylor_eps_bound (G2 A f ubar Q n x0 ξ t) n hε0 hG hC
    (show ε ∈ Icc 0 ε0 from ⟨le_of_lt hε.1, le_of_lt hε.2⟩)
  have hsum0 : (∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ))⁻¹ * ε ^ k *
          iteratedDeriv k (G2 A f ubar Q n x0 ξ t) 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := by
      simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk
    rw [hcancel k hkn]
    ring
  rw [hsum0, sub_zero] at hmain
  rw [abs_div, abs_of_pos hε.1]
  calc |G2 A f ubar Q n x0 ξ t ε| / ε
      ≤ (C * ε ^ (n + 1) / (Nat.factorial n : ℝ)) / ε := by
        gcongr
        exact le_of_lt hε.1
    _ = C * ε ^ n / (Nat.factorial n : ℝ) := by
        field_simp [ne_of_gt hε.1]
        ring
end Diplom
namespace Diplom
theorem UintFun_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) :
    UintFun ubar Q n x0 ξ t 0 = ubar 0 (x0 t) t + Q 0 ξ t := by
  unfold UintFun
  rw [Finset.sum_eq_single (0 : ℕ)]
  · simp
  · intro k _ hk0
    simp [zero_pow (Nat.pos_of_ne_zero hk0).ne']
  · intro h
    simp at h
theorem Uxi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hQ : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y) :
    Uxi ubar Q n x0 ξ t 0 = deriv (fun z => Q 0 z t) ξ := by
  unfold Uxi
  have hfun : (fun ξ' => UintFun ubar Q n x0 ξ' t 0)
      = fun ξ' => ubar 0 (x0 t) t + Q 0 ξ' t := by
    funext ξ'
    exact UintFun_zero ubar Q n x0 ξ' t
  rw [hfun]
  simp
theorem Uxixi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hQ : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y) :
    Uxixi ubar Q n x0 ξ t 0 = deriv (fun z => deriv (fun z' => Q 0 z' t) z) ξ := by
  unfold Uxixi
  have hfun : (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t 0) ξ')
      = fun ξ' => deriv (fun z => Q 0 z t) ξ' := by
    funext ξ'
    exact Uxi_zero ubar Q n x0 ξ' t hQ
  rw [hfun]
theorem G2_zero (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (phiM : ℝ → ℝ → ℝ) (ξ t : ℝ)
    (hQ : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y)
    (hphi : ubar 0 (x0 t) t = phiM (x0 t) t)
    (hQ0eq : layerOp0M Aminus phiM x0 Q ξ t = 0) :
    G2 Aminus f ubar Q n x0 ξ t 0 = 0 := by
  unfold G2
  rw [Uxi_zero ubar Q n x0 ξ t hQ, Uxixi_zero ubar Q n x0 ξ t hQ]
  have hU0 : UintFun ubar Q n x0 ξ t 0 = phiM (x0 t) t + Q 0 ξ t := by
    rw [UintFun_zero, hphi]
  rw [hU0]
  simp
  simpa [layerOp0M, tildeAM] using hQ0eq
theorem ResidualSide_n0_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (phiM : ℝ → ℝ → ℝ) (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ 1 (G2 A f ubar Q 0 x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 1 (G2 A f ubar Q 0 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    (hQε0 : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y)
    (hphi : ubar 0 (x0 t) t = phiM (x0 t) t)
    (hQ0eq : layerOp0M A phiM x0 Q ξ t = 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun ubar Q 0 x0 ξ'' t ε) ξ')
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun ubar Q 0 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q 0 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide A f (fun x t e => PaperUint ubar Q 0 x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C := by
  have hc : ∀ k, k ≤ 0 → iteratedDeriv k (G2 A f ubar Q 0 x0 ξ t) 0 = 0 := by
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa using G2_zero A f ubar Q 0 x0 phiM ξ t hQε0 hphi hQ0eq
  have h := G2_residual_bound A f ubar Q 0 x0 ξ t hε0 hG hC hc hε hd1 hd2 hCont hx0
  simpa [Nat.factorial_zero, pow_zero] using h
end Diplom
namespace Diplom
noncomputable def Acurve2 (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ → ℝ :=
  fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
noncomputable def Fcurve2 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ → ℝ :=
  fun s => f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
noncomputable def AcurveCoeff2 (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ * iteratedDeriv k (Acurve2 A ubar Q n x0 ξ t) 0
noncomputable def FcurveCoeff2 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (k : ℕ) (ξ t : ℝ) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ * iteratedDeriv k (Fcurve2 f ubar Q n x0 ξ t) 0
theorem Acurve2_taylor (A : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hc : ContDiff ℝ (n + 1) (Acurve2 A ubar Q n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (Acurve2 A ubar Q n x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {s : ℝ} (hs : s ∈ Icc 0 ε0) :
    |Acurve2 A ubar Q n x0 ξ t s
        - ∑ k ∈ Finset.range (n + 1),
            s ^ k * AcurveCoeff2 A ubar Q n x0 k ξ t|
      ≤ C * s ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have h := taylor_eps_bound (Acurve2 A ubar Q n x0 ξ t) n hε0 hc hC hs
  have hsum : (∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * s ^ j *
          iteratedDeriv j (Acurve2 A ubar Q n x0 ξ t) 0)
      = ∑ k ∈ Finset.range (n + 1),
          s ^ k * AcurveCoeff2 A ubar Q n x0 k ξ t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold AcurveCoeff2
    ring
  rwa [hsum] at h
theorem Fcurve2_taylor (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hc : ContDiff ℝ (n + 1) (Fcurve2 f ubar Q n x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin (n + 1) (Fcurve2 f ubar Q n x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {s : ℝ} (hs : s ∈ Icc 0 ε0) :
    |Fcurve2 f ubar Q n x0 ξ t s
        - ∑ k ∈ Finset.range (n + 1),
            s ^ k * FcurveCoeff2 f ubar Q n x0 k ξ t|
      ≤ C * s ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have h := taylor_eps_bound (Fcurve2 f ubar Q n x0 ξ t) n hε0 hc hC hs
  have hsum : (∑ j ∈ Finset.range (n + 1),
        ((Nat.factorial j : ℝ))⁻¹ * s ^ j *
          iteratedDeriv j (Fcurve2 f ubar Q n x0 ξ t) 0)
      = ∑ k ∈ Finset.range (n + 1),
          s ^ k * FcurveCoeff2 f ubar Q n x0 k ξ t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold FcurveCoeff2
    ring
  rwa [hsum] at h
end Diplom
namespace Diplom
noncomputable def k1V0 (phi : ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) : ℝ :=
  phi (x0 t) t + Q 0 ξ t
noncomputable def k1Phix (phi : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y => phi y t) (x0 t)
noncomputable def k1Phixx (phi : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y => deriv (fun y' => phi y' t) y) (x0 t)
noncomputable def k1V1reg (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  ξ * k1Phix phi x0 t + ubar 1 (x0 t) t
noncomputable def k1V1 (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1V1reg phi ubar x0 ξ t + Q 1 ξ t
noncomputable def k1Uxi0 (Q : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => Q 0 z t) ξ
noncomputable def k1Uxi1 (phi : ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Phix phi x0 t + deriv (fun z => Q 1 z t) ξ
noncomputable def k1Uxixi1 (phi : ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Phixx phi x0 t + deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ
noncomputable def k1A0 (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  A (k1V0 phi Q x0 ξ t) (x0 t) t 0
noncomputable def k1dAu (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun u => A u (x0 t) t 0) (k1V0 phi Q x0 ξ t)
noncomputable def k1dAx (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun x => A (k1V0 phi Q x0 ξ t) x t 0) (x0 t)
noncomputable def k1dAe (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun e => A (k1V0 phi Q x0 ξ t) (x0 t) t e) 0
noncomputable def k1f0 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  f (k1V0 phi Q x0 ξ t) (x0 t) t 0
noncomputable def k1Known (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Phixx phi x0 t
    - ((k1dAu A phi Q x0 ξ t * k1V1reg phi ubar x0 ξ t
          + k1dAx A phi Q x0 ξ t * ξ + k1dAe A phi Q x0 ξ t)
        * k1Uxi0 Q ξ t
      + k1A0 A phi Q x0 ξ t * k1Phix phi x0 t)
    - k1f0 f phi Q x0 ξ t
noncomputable def k1QhDef (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  - k1Known A f phi ubar Q x0 ξ t
noncomputable def k1LayerOp (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ
    - k1A0 A phi Q x0 ξ t * deriv (fun z => Q 1 z t) ξ
    - k1dAu A phi Q x0 ξ t * k1Uxi0 Q ξ t * Q 1 ξ t
noncomputable def k1G2eps (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Uxixi1 phi Q x0 ξ t
    - ((k1dAu A phi Q x0 ξ t * k1V1 phi ubar Q x0 ξ t
          + k1dAx A phi Q x0 ξ t * ξ + k1dAe A phi Q x0 ξ t)
        * k1Uxi0 Q ξ t
      + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t)
    - k1f0 f phi Q x0 ξ t
theorem k1G2eps_eq (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1G2eps A f phi ubar Q x0 ξ t
      = k1LayerOp A phi Q x0 ξ t + k1Known A f phi ubar Q x0 ξ t := by
  unfold k1G2eps k1LayerOp k1Known k1Uxixi1 k1Uxi1 k1V1 k1V1reg
  ring
theorem layerOpM_k1 (Aminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiM : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) :
    layerOpM Aminus phiM x0 Q 1 ξ t = k1LayerOp Aminus phiM Q x0 ξ t := by
  unfold layerOpM k1LayerOp k1A0 k1dAu k1Uxi0 k1V0 tildeAM tildeAUM PhiM
  ring
theorem layerOpP_k1 (Aplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phiP : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) :
    layerOpP Aplus phiP x0 Q 1 ξ t = k1LayerOp Aplus phiP Q x0 ξ t := by
  unfold layerOpP k1LayerOp k1A0 k1dAu k1Uxi0 k1V0 tildeAP tildeAUP PhiP
  ring
structure IsPaperNthApproxEq2 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  ubar0M : ∀ x t, ubarM 0 x t = phiM x t

  ubar0P : ∀ x t, ubarP 0 x t = phiP x t

  Qh1_agreesM : ∀ ξ t, QhbookM 1 ξ t = k1QhDef Aminus fminus phiM ubarM QM x0 ξ t

  Qh1_agreesP : ∀ ξ t, QhbookP 1 ξ t = k1QhDef Aplus fplus phiP ubarP QP x0 ξ t
theorem k1_cancel_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps Aminus fminus h.phiM h.ubarM h.QM x0 ξ t = 0 := by
  have hloc : k1LayerOp Aminus h.phiM h.QM x0 ξ t
      = k1QhDef Aminus fminus h.phiM h.ubarM h.QM x0 ξ t := by
    rw [← layerOpM_k1]
    exact (h.Qk_eq_m 1 le_rfl hn ξ t).trans (h.Qh1_agreesM ξ t)
  rw [k1G2eps_eq, hloc]
  unfold k1QhDef
  ring
theorem k1_cancel_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps Aplus fplus h.phiP h.ubarP h.QP x0 ξ t = 0 := by
  have hloc : k1LayerOp Aplus h.phiP h.QP x0 ξ t
      = k1QhDef Aplus fplus h.phiP h.ubarP h.QP x0 ξ t := by
    rw [← layerOpP_k1]
    exact (h.Qk_eq_p 1 le_rfl hn ξ t).trans (h.Qh1_agreesP ξ t)
  rw [k1G2eps_eq, hloc]
  unfold k1QhDef
  ring
def k1Bridge (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) : Prop :=
  iteratedDeriv 1 (G2 A f ubar Q n x0 ξ t) 0 = k1G2eps A f phi ubar Q x0 ξ t
end Diplom
namespace Diplom
noncomputable def k1Aderiv (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1dAu A phi Q x0 ξ t * k1V1 phi ubar Q x0 ξ t
    + k1dAx A phi Q x0 ξ t * ξ + k1dAe A phi Q x0 ξ t
noncomputable def k1Known2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Known A f phi ubar Q x0 ξ t + deriv x0 t * k1Uxi0 Q ξ t
noncomputable def k1QhDef2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  - k1Known2 A f phi ubar Q x0 ξ t
noncomputable def k1G2eps2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1G2eps A f phi ubar Q x0 ξ t + deriv x0 t * k1Uxi0 Q ξ t
theorem k1G2eps2_eq (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1G2eps2 A f phi ubar Q x0 ξ t
      = k1LayerOp A phi Q x0 ξ t + k1Known2 A f phi ubar Q x0 ξ t := by
  unfold k1G2eps2
  rw [k1G2eps_eq]
  unfold k1Known2
  ring
theorem k1_bridge2_of_derivs (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (phi : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hdQ0 : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y)
    (hUxi1 : HasDerivAt (fun s => Uxi ubar Q n x0 ξ t s)
      (k1Uxi1 phi Q x0 ξ t) 0)
    (hUxixi1 : HasDerivAt (fun s => Uxixi ubar Q n x0 ξ t s)
      (k1Uxixi1 phi Q x0 ξ t) 0)
    (hA : HasDerivAt (fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv A phi ubar Q x0 ξ t) 0)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 ubar Q n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 A f ubar Q n x0 ξ t) 0
      = k1G2eps2 A f phi ubar Q x0 ξ t := by
  have hV0 : UintFun ubar Q n x0 ξ t 0 = k1V0 phi Q x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [hphi (x0 t) t]
  have hA0 : A (UintFun ubar Q n x0 ξ t 0) (x0 t) t 0
      = k1A0 A phi Q x0 ξ t := by
    unfold k1A0
    rw [hV0]
  have hUxi0 : Uxi ubar Q n x0 ξ t 0 = k1Uxi0 Q ξ t := by
    rw [Uxi_zero ubar Q n x0 ξ t hdQ0]
    unfold k1Uxi0
    rfl
  have hf0 : f (UintFun ubar Q n x0 ξ t 0) (x0 t) t 0
      = k1f0 f phi Q x0 ξ t := by
    unfold k1f0
    rw [hV0]
  have hAprod : HasDerivAt
      (fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
        * Uxi ubar Q n x0 ξ t s)
      (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
        + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t) 0 := by
    have h := hA.mul hUxi1
    have hfun : ((fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        * fun s => Uxi ubar Q n x0 ξ t s)
        = fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
            * Uxi ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hUxi0, hA0] using h
  have hline : HasDerivAt (fun s : ℝ => s * deriv x0 t) (deriv x0 t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deriv x0 t)
  have hAline : HasDerivAt
      (fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s)
      (deriv x0 t * k1Uxi0 Q ξ t) 0 := by
    have h := hline.mul hUxi1
    have hfun : ((fun s : ℝ => s * deriv x0 t) * fun s => Uxi ubar Q n x0 ξ t s)
        = fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hUxi0] using h
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    have h := hasDerivAt_pow 2 (0 : ℝ)
    simpa using h
  have hUtTerm : HasDerivAt (fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s) 0 0 := by
    have h := hpow.mul hUt.hasDerivAt
    have hfun : ((fun s : ℝ => s ^ 2) * fun s => Ut2 ubar Q n x0 ξ t s)
        = fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa using h
  have hFterm : HasDerivAt
      (fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1f0 f phi Q x0 ξ t) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul hF.hasDerivAt
    have hfun : (id * fun s => f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        = fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hf0] using h
  have hG : HasDerivAt (fun s => G2 A f ubar Q n x0 ξ t s)
      (k1Uxixi1 phi Q x0 ξ t
        - (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
            + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t)
        + deriv x0 t * k1Uxi0 Q ξ t
        - 0 - k1f0 f phi Q x0 ξ t) 0 := by
    have h := (((hUxixi1.sub hAprod).add hAline).sub hUtTerm).sub hFterm
    have hfun : (((((fun s => Uxixi ubar Q n x0 ξ t s)
          - fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
              * Uxi ubar Q n x0 ξ t s)
          + fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s)
          - fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s)
        - fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        = fun s => G2 A f ubar Q n x0 ξ t s := by
      funext s
      unfold G2
      rfl
    rw [hfun] at h
    simpa using h
  have hval : (k1Uxixi1 phi Q x0 ξ t
        - (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
            + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t)
        + deriv x0 t * k1Uxi0 Q ξ t
        - 0 - k1f0 f phi Q x0 ξ t)
      = k1G2eps2 A f phi ubar Q x0 ξ t := by
    unfold k1G2eps2 k1G2eps k1Aderiv
    ring
  rw [hval] at hG
  simpa [iteratedDeriv_one] using hG.deriv
structure IsPaperNthApproxEq3 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  ubar0M : ∀ x t, ubarM 0 x t = phiM x t

  ubar0P : ∀ x t, ubarP 0 x t = phiP x t

  Qh1v3M : ∀ ξ t, QhbookM 1 ξ t = k1QhDef2 Aminus fminus phiM ubarM QM x0 ξ t

  Qh1v3P : ∀ ξ t, QhbookP 1 ξ t = k1QhDef2 Aplus fplus phiP ubarP QP x0 ξ t
theorem k1_cancel2_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq3 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps2 Aminus fminus h.phiM h.ubarM h.QM x0 ξ t = 0 := by
  have hloc : k1LayerOp Aminus h.phiM h.QM x0 ξ t
      = k1QhDef2 Aminus fminus h.phiM h.ubarM h.QM x0 ξ t := by
    rw [← layerOpM_k1]
    exact (h.Qk_eq_m 1 le_rfl hn ξ t).trans (h.Qh1v3M ξ t)
  rw [k1G2eps2_eq, hloc]
  unfold k1QhDef2
  ring
theorem k1_cancel2_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq3 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps2 Aplus fplus h.phiP h.ubarP h.QP x0 ξ t = 0 := by
  have hloc : k1LayerOp Aplus h.phiP h.QP x0 ξ t
      = k1QhDef2 Aplus fplus h.phiP h.ubarP h.QP x0 ξ t := by
    rw [← layerOpP_k1]
    exact (h.Qk_eq_p 1 le_rfl hn ξ t).trans (h.Qh1v3P ξ t)
  rw [k1G2eps2_eq, hloc]
  unfold k1QhDef2
  ring
theorem k1_hcancel2_of_derivs (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq3 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hdQ0 : ∀ y, DifferentiableAt ℝ (fun z => h.QM 0 z t) y)
    (hUxi1 : HasDerivAt (fun s => Uxi h.ubarM h.QM n x0 ξ t s)
      (k1Uxi1 h.phiM h.QM x0 ξ t) 0)
    (hUxixi1 : HasDerivAt (fun s => Uxixi h.ubarM h.QM n x0 ξ t s)
      (k1Uxixi1 h.phiM h.QM x0 ξ t) 0)
    (hA : HasDerivAt
      (fun s => Aminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv Aminus h.phiM h.ubarM h.QM x0 ξ t) 0)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aminus fminus h.ubarM h.QM n x0 ξ t) 0 = 0 := by
  rw [k1_bridge2_of_derivs Aminus fminus h.ubarM h.QM n h.phiM x0 ξ t
    h.ubar0M hdQ0 hUxi1 hUxixi1 hA hUt hF]
  exact k1_cancel2_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h ξ t
end Diplom
namespace Diplom
private theorem hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  exact hf.add hg
theorem Uxi_eq_sum (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y) :
    Uxi ubar Q n x0 ξ t ε
      = ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ)
            + deriv (fun z => Q k z t) ξ) := by
  unfold Uxi UintFun
  refine (HasDerivAt.fun_sum (fun k _ => ?_)).deriv
  have hin : HasDerivAt (fun ξ' : ℝ => x0 t + ε * ξ') ε ξ := by
    have h1 : HasDerivAt (fun ξ' : ℝ => ε * ξ') ε ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ε
    exact h1.const_add (x0 t)
  have h1 : HasDerivAt (fun ξ' => ubar k (x0 t + ε * ξ') t)
      (ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ)) ξ := by
    have h := (hd k (x0 t + ε * ξ)).hasDerivAt.comp ξ hin
    simpa [Function.comp_def, mul_comm] using h
  have h2 : HasDerivAt (fun ξ' => Q k ξ' t) (deriv (fun z => Q k z t) ξ) ξ :=
    (hdQ k ξ).hasDerivAt
  have h3 : HasDerivAt (fun ξ' => ubar k (x0 t + ε * ξ') t + Q k ξ' t)
      (ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ) ξ := by
    exact hasDerivAt_add_fun h1 h2
  exact h3.const_mul (ε ^ k)
theorem Uxixi_eq_sum (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t ε : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y) :
    Uxixi ubar Q n x0 ξ t ε
      = ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (ε ^ 2 * deriv (fun y =>
              deriv (fun y' => ubar k y' t) y) (x0 t + ε * ξ)
            + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) := by
  unfold Uxixi
  have hfun : (fun ξ' => deriv (fun ξ'' => UintFun ubar Q n x0 ξ'' t ε) ξ')
      = fun ξ' => ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ')
            + deriv (fun z => Q k z t) ξ') := by
    funext ξ'
    exact Uxi_eq_sum ubar Q n x0 ξ' t ε hd hdQ
  rw [hfun]
  refine (HasDerivAt.fun_sum (fun k _ => ?_)).deriv
  have hin : HasDerivAt (fun ξ' : ℝ => x0 t + ε * ξ') ε ξ := by
    have h1 : HasDerivAt (fun ξ' : ℝ => ε * ξ') ε ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ε
    exact h1.const_add (x0 t)
  have hD : HasDerivAt (fun ξ' => deriv (fun y => ubar k y t) (x0 t + ε * ξ'))
      (ε * deriv (fun y => deriv (fun y' => ubar k y' t) y) (x0 t + ε * ξ)) ξ := by
    have h := (hd2 k (x0 t + ε * ξ)).hasDerivAt.comp ξ hin
    simpa [Function.comp_def, mul_comm] using h
  have hq : HasDerivAt (fun z => deriv (fun z' => Q k z' t) z)
      (deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) ξ :=
    (hdQ2 k ξ).hasDerivAt
  have h1 : HasDerivAt
      (fun ξ' => ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ'))
      (ε * (ε * deriv (fun y => deriv (fun y' => ubar k y' t) y) (x0 t + ε * ξ))) ξ := by
    simpa [mul_assoc] using hD.const_mul ε
  have h2 : HasDerivAt
      (fun ξ' => ε * deriv (fun y => ubar k y t) (x0 t + ε * ξ')
        + deriv (fun z => Q k z t) ξ')
      (ε * (ε * deriv (fun y => deriv (fun y' => ubar k y' t) y) (x0 t + ε * ξ))
        + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) ξ := by
    exact hasDerivAt_add_fun h1 hq
  convert h2.const_mul (ε ^ k) using 1
  ring
end Diplom
namespace Diplom
private theorem hasDerivAt_mul_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := by
  exact hf.mul hg
noncomputable def k1Uxixi1' (Q : ℕ → ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ
theorem HasDerivAt_Uxi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (ξ t : ℝ)
    (hn : 1 ≤ n)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y) :
    HasDerivAt (fun s => Uxi ubar Q n x0 ξ t s)
      (k1Uxi1 phi Q x0 ξ t) 0 := by
  have hfun : (fun s => Uxi ubar Q n x0 ξ t s)
      = fun s => ∑ k ∈ Finset.range (n + 1),
          s ^ k * (s * deriv (fun y => ubar k y t) (x0 t + s * ξ)
            + deriv (fun z => Q k z t) ξ) := by
    funext s
    exact Uxi_eq_sum ubar Q n x0 ξ t s hd hdQ
  rw [hfun]
  let v : ℕ → ℝ := fun k =>
    k * (0 : ℝ) ^ (k - 1) * deriv (fun z => Q k z t) ξ
      + 0 ^ k * deriv (fun y => ubar k y t) (x0 t)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun s => s ^ k * (s * deriv (fun y => ubar k y t) (x0 t + s * ξ)
          + deriv (fun z => Q k z t) ξ)) (v k) 0 := by
    intro k _
    have hpow : HasDerivAt (fun s : ℝ => s ^ k) (k * (0 : ℝ) ^ (k - 1)) 0 :=
      hasDerivAt_pow k 0
    have hD : HasDerivAt (fun s => deriv (fun y => ubar k y t) (x0 t + s * ξ))
        (ξ * deriv (fun y => deriv (fun y' => ubar k y' t) y) (x0 t)) 0 := by
      have hin : HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * ξ) ξ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ξ
        exact h1.const_add (x0 t)
      have hf' : HasDerivAt (fun y' => deriv (fun y'' => ubar k y'' t) y')
          (deriv (fun y' => deriv (fun y'' => ubar k y'' t) y') (x0 t))
          (x0 t + 0 * ξ) := by
        simpa using (hd2 k (x0 t)).hasDerivAt
      have := hf'.comp 0 hin
      simpa [Function.comp_def, mul_comm] using this
    have hmul : HasDerivAt
        (fun s => s * deriv (fun y => ubar k y t) (x0 t + s * ξ))
        ((1 : ℝ) * deriv (fun y => ubar k y t) (x0 t)) 0 := by
      have h := hasDerivAt_mul_fun (hasDerivAt_id (0 : ℝ)) hD
      simpa [id, one_mul, zero_mul, add_zero] using h
    have hc : HasDerivAt (fun _ : ℝ => deriv (fun z => Q k z t) ξ) 0 0 :=
      hasDerivAt_const _ _
    have hG : HasDerivAt
        (fun s => s * deriv (fun y => ubar k y t) (x0 t + s * ξ)
          + deriv (fun z => Q k z t) ξ)
        (deriv (fun y => ubar k y t) (x0 t)) 0 := by
      have h := hasDerivAt_add_fun hmul hc
      simpa [one_mul, add_zero] using h
    have hT := hasDerivAt_mul_fun hpow hG
    simpa [v, zero_mul, zero_add] using hT
  have hsum := HasDerivAt.fun_sum hterm
  have hveq : (∑ k ∈ Finset.range (n + 1), v k) = k1Uxi1 phi Q x0 ξ t := by
    rw [Finset.sum_range_succ']
    have e2 : (∑ k ∈ Finset.range n, v (k + 1))
        = v 1 + ∑ k ∈ Finset.range (n - 1), v (k + 2) := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1]
      have h := Finset.sum_range_succ' (fun k => v (k + 1)) (n - 1)
      rw [h]
      exact add_comm _ _
    rw [e2]
    have hrest : (∑ k ∈ Finset.range (n - 1), v (k + 2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [v]
    rw [hrest, add_zero]
    have hv0 : v 0 = deriv (fun y => ubar 0 y t) (x0 t) := by simp [v]
    have hv1 : v 1 = deriv (fun z => Q 1 z t) ξ := by simp [v]
    rw [hv0, hv1]
    unfold k1Uxi1 k1Phix
    rw [show deriv (fun y => ubar 0 y t) (x0 t) = deriv (fun y => phi y t) (x0 t) from by
      congr 1
      funext y
      exact hphi y t]
    ring
  simpa [hveq] using hsum
end Diplom
namespace Diplom
theorem k1Uxixi1_eq (phi : ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) :
    k1Uxixi1 phi Q x0 ξ t = k1Phixx phi x0 t + k1Uxixi1' Q ξ t := by
  unfold k1Uxixi1 k1Uxixi1'
  rfl
theorem HasDerivAt_Uxixi_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) (hn : 1 ≤ n)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y) :
    HasDerivAt (fun s => Uxixi ubar Q n x0 ξ t s) (k1Uxixi1' Q ξ t) 0 := by
  have hfun : (fun s => Uxixi ubar Q n x0 ξ t s)
      = fun s => ∑ k ∈ Finset.range (n + 1),
          s ^ k * (s ^ 2 * deriv (fun y =>
              deriv (fun y' => ubar k y' t) y) (x0 t + s * ξ)
            + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) := by
    funext s
    exact Uxixi_eq_sum ubar Q n x0 ξ t s hd hdQ hd2 hdQ2
  rw [hfun]
  let v : ℕ → ℝ := fun k =>
    k * (0 : ℝ) ^ (k - 1) * deriv (fun z => deriv (fun z' => Q k z' t) z) ξ
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun s => s ^ k * (s ^ 2 * deriv (fun y =>
          deriv (fun y' => ubar k y' t) y) (x0 t + s * ξ)
        + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) (v k) 0 := by
    intro k _
    have hpow : HasDerivAt (fun s : ℝ => s ^ k) (k * (0 : ℝ) ^ (k - 1)) 0 :=
      hasDerivAt_pow k 0
    have hD2 : HasDerivAt (fun s => deriv (fun y => deriv (fun y' => ubar k y' t) y)
        (x0 t + s * ξ))
        (ξ * deriv (fun y => deriv (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
          (x0 t)) 0 := by
      have hin : HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * ξ) ξ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ξ
        exact h1.const_add (x0 t)
      have hf' : HasDerivAt (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y')
          (deriv (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') (x0 t))
          (x0 t + 0 * ξ) := by
        simpa using (hd3 k (x0 t)).hasDerivAt
      have := hf'.comp 0 hin
      simpa [Function.comp_def, mul_comm] using this
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      have h := hasDerivAt_pow 2 (0 : ℝ)
      simpa using h
    have hmul : HasDerivAt (fun s => s ^ 2 * deriv (fun y => deriv (fun y' => ubar k y' t) y)
        (x0 t + s * ξ)) 0 0 := by
      have h := hasDerivAt_mul_fun hsq hD2
      simpa [zero_mul, mul_zero, add_zero] using h
    have hc : HasDerivAt (fun _ : ℝ => deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0 0 :=
      hasDerivAt_const _ _
    have hH : HasDerivAt (fun s => s ^ 2 * deriv (fun y => deriv (fun y' => ubar k y' t) y)
        (x0 t + s * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0 0 := by
      have h := hasDerivAt_add_fun hmul hc
      simpa using h
    have hT := hasDerivAt_mul_fun hpow hH
    simpa [v, zero_mul, zero_add] using hT
  have hsum := HasDerivAt.fun_sum hterm
  have hveq : (∑ k ∈ Finset.range (n + 1), v k) = k1Uxixi1' Q ξ t := by
    rw [Finset.sum_range_succ']
    have hv0 : v 0 = 0 := by simp [v]
    rw [hv0, add_zero]
    have e2 : (∑ k ∈ Finset.range n, v (k + 1))
        = (∑ k ∈ Finset.range (n - 1), v (k + 2)) + v 1 := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1]
      exact Finset.sum_range_succ' (fun k => v (k + 1)) (n - 1)
    rw [e2]
    have hrest : (∑ k ∈ Finset.range (n - 1), v (k + 2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [v]
    rw [hrest, zero_add]
    have hv1 : v 1 = k1Uxixi1' Q ξ t := by simp [v, k1Uxixi1']
    exact hv1
  simpa [hveq] using hsum
noncomputable def k1Known3 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1Known2 A f phi ubar Q x0 ξ t - k1Phixx phi x0 t
noncomputable def k1QhDef3 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  - k1Known3 A f phi ubar Q x0 ξ t
noncomputable def k1G2eps3 (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  k1G2eps2 A f phi ubar Q x0 ξ t - k1Phixx phi x0 t
theorem k1G2eps3_eq (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1G2eps3 A f phi ubar Q x0 ξ t
      = k1LayerOp A phi Q x0 ξ t + k1Known3 A f phi ubar Q x0 ξ t := by
  unfold k1G2eps3 k1Known3
  rw [k1G2eps2_eq]
  ring
theorem k1_bridge3_of_derivs (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (phi : ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) (hn : 1 ≤ n)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y)
    (hA : HasDerivAt (fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv A phi ubar Q x0 ξ t) 0)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 ubar Q n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 A f ubar Q n x0 ξ t) 0
      = k1G2eps3 A f phi ubar Q x0 ξ t := by
  have hUxi1 : HasDerivAt (fun s => Uxi ubar Q n x0 ξ t s)
      (k1Uxi1 phi Q x0 ξ t) 0 :=
    HasDerivAt_Uxi_zero ubar Q n x0 phi ξ t hn hphi hd hdQ hd2
  have hUxixi1 : HasDerivAt (fun s => Uxixi ubar Q n x0 ξ t s)
      (k1Uxixi1' Q ξ t) 0 :=
    HasDerivAt_Uxixi_zero ubar Q n x0 ξ t hn hd hdQ hd2 hdQ2 hd3
  have hV0 : UintFun ubar Q n x0 ξ t 0 = k1V0 phi Q x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [hphi (x0 t) t]
  have hA0 : A (UintFun ubar Q n x0 ξ t 0) (x0 t) t 0
      = k1A0 A phi Q x0 ξ t := by
    unfold k1A0
    rw [hV0]
  have hUxi0 : Uxi ubar Q n x0 ξ t 0 = k1Uxi0 Q ξ t := by
    rw [Uxi_zero ubar Q n x0 ξ t (fun y => hdQ 0 y)]
    unfold k1Uxi0
    rfl
  have hf0 : f (UintFun ubar Q n x0 ξ t 0) (x0 t) t 0
      = k1f0 f phi Q x0 ξ t := by
    unfold k1f0
    rw [hV0]
  have hAprod : HasDerivAt
      (fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
        * Uxi ubar Q n x0 ξ t s)
      (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
        + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t) 0 := by
    have h := hA.mul hUxi1
    have hfun : ((fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        * fun s => Uxi ubar Q n x0 ξ t s)
        = fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
            * Uxi ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hUxi0, hA0] using h
  have hline : HasDerivAt (fun s : ℝ => s * deriv x0 t) (deriv x0 t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deriv x0 t)
  have hAline : HasDerivAt
      (fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s)
      (deriv x0 t * k1Uxi0 Q ξ t) 0 := by
    have h := hline.mul hUxi1
    have hfun : ((fun s : ℝ => s * deriv x0 t) * fun s => Uxi ubar Q n x0 ξ t s)
        = fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hUxi0] using h
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    have h := hasDerivAt_pow 2 (0 : ℝ)
    simpa using h
  have hUtTerm : HasDerivAt (fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s) 0 0 := by
    have h := hpow.mul hUt.hasDerivAt
    have hfun : ((fun s : ℝ => s ^ 2) * fun s => Ut2 ubar Q n x0 ξ t s)
        = fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa using h
  have hFterm : HasDerivAt
      (fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1f0 f phi Q x0 ξ t) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul hF.hasDerivAt
    have hfun : (id * fun s => f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        = fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s := by
      funext s
      rfl
    rw [hfun] at h
    simpa [hf0] using h
  have hG : HasDerivAt (fun s => G2 A f ubar Q n x0 ξ t s)
      (k1Uxixi1' Q ξ t
        - (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
            + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t)
        + deriv x0 t * k1Uxi0 Q ξ t
        - 0 - k1f0 f phi Q x0 ξ t) 0 := by
    have h := (((hUxixi1.sub hAprod).add hAline).sub hUtTerm).sub hFterm
    have hfun : (((((fun s => Uxixi ubar Q n x0 ξ t s)
          - fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s
              * Uxi ubar Q n x0 ξ t s)
          + fun s => s * deriv x0 t * Uxi ubar Q n x0 ξ t s)
          - fun s => s ^ 2 * Ut2 ubar Q n x0 ξ t s)
        - fun s => s * f (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s)
        = fun s => G2 A f ubar Q n x0 ξ t s := by
      funext s
      unfold G2
      rfl
    rw [hfun] at h
    simpa using h
  have hval : (k1Uxixi1' Q ξ t
        - (k1Aderiv A phi ubar Q x0 ξ t * k1Uxi0 Q ξ t
            + k1A0 A phi Q x0 ξ t * k1Uxi1 phi Q x0 ξ t)
        + deriv x0 t * k1Uxi0 Q ξ t
        - 0 - k1f0 f phi Q x0 ξ t)
      = k1G2eps3 A f phi ubar Q x0 ξ t := by
    unfold k1G2eps3 k1G2eps2 k1G2eps k1Aderiv
    rw [k1Uxixi1_eq phi Q x0 ξ t]
    ring
  rw [hval] at hG
  simpa [iteratedDeriv_one] using hG.deriv
structure IsPaperNthApproxEq4 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq Aminus Aplus fminus fplus x0 uMinus uPlus T n U where
  ubar0M : ∀ x t, ubarM 0 x t = phiM x t
  ubar0P : ∀ x t, ubarP 0 x t = phiP x t
  Qh1v4M : ∀ ξ t, QhbookM 1 ξ t = k1QhDef3 Aminus fminus phiM ubarM QM x0 ξ t
  Qh1v4P : ∀ ξ t, QhbookP 1 ξ t = k1QhDef3 Aplus fplus phiP ubarP QP x0 ξ t
theorem k1_cancel3_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps3 Aminus fminus h.phiM h.ubarM h.QM x0 ξ t = 0 := by
  have hloc : k1LayerOp Aminus h.phiM h.QM x0 ξ t
      = k1QhDef3 Aminus fminus h.phiM h.ubarM h.QM x0 ξ t := by
    rw [← layerOpM_k1]
    exact (h.Qk_eq_m 1 le_rfl hn ξ t).trans (h.Qh1v4M ξ t)
  rw [k1G2eps3_eq, hloc]
  unfold k1QhDef3
  ring
theorem k1_cancel3_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    k1G2eps3 Aplus fplus h.phiP h.ubarP h.QP x0 ξ t = 0 := by
  have hloc : k1LayerOp Aplus h.phiP h.QP x0 ξ t
      = k1QhDef3 Aplus fplus h.phiP h.ubarP h.QP x0 ξ t := by
    rw [← layerOpP_k1]
    exact (h.Qk_eq_p 1 le_rfl hn ξ t).trans (h.Qh1v4P ξ t)
  rw [k1G2eps3_eq, hloc]
  unfold k1QhDef3
  ring
theorem k1_hcancel3_of_derivs (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hA : HasDerivAt
      (fun s => Aminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv Aminus h.phiM h.ubarM h.QM x0 ξ t) 0)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aminus fminus h.ubarM h.QM n x0 ξ t) 0 = 0 := by
  rw [k1_bridge3_of_derivs Aminus fminus h.ubarM h.QM n h.phiM x0 ξ t
    hn h.ubar0M hd hdQ hd2 hdQ2 hd3 hA hUt hF]
  exact k1_cancel3_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h ξ t
end Diplom
namespace Diplom
structure IsPaperNthApproxEq5 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  hAM : ∀ ξ t, HasDerivAt
    (fun s => Aminus (UintFun ubarM QM n x0 ξ t s) (x0 t + s * ξ) t s)
    (k1Aderiv Aminus phiM ubarM QM x0 ξ t) 0

  hAP : ∀ ξ t, HasDerivAt
    (fun s => Aplus (UintFun ubarP QP n x0 ξ t s) (x0 t + s * ξ) t s)
    (k1Aderiv Aplus phiP ubarP QP x0 ξ t) 0
theorem k1_hcancel5_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq5 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aminus fminus h.ubarM h.QM n x0 ξ t) 0 = 0 :=
  k1_hcancel3_of_derivs Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h.toIsPaperNthApproxEq4 ξ t
    hd hdQ hd2 hdQ2 hd3 (h.hAM ξ t) hUt hF
theorem k1_hcancel5_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq5 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarP k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QP k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarP k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QP k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarP k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarP h.QP n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fplus (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aplus fplus h.ubarP h.QP n x0 ξ t) 0 = 0 := by
  have hA : HasDerivAt
      (fun s => Aplus (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv Aplus h.phiP h.ubarP h.QP x0 ξ t) 0 := h.hAP ξ t
  have hloc := k1_cancel3_plus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h.toIsPaperNthApproxEq4 ξ t

  rw [k1_bridge3_of_derivs Aplus fplus h.ubarP h.QP n h.phiP x0 ξ t
    hn h.ubar0P hd hdQ hd2 hdQ2 hd3 hA hUt hF]
  exact hloc
end Diplom
namespace Diplom
theorem hA_of_fderiv (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) (U0 U' dAu dAx dAe : ℝ)
    (hU0 : U 0 = U0)
    (hU : HasDerivAt U U' 0)
    (hL : ∀ u' x' e', (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (u', x', e')
      = dAu * u' + dAx * x' + dAe * e')
    (hF : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      L (U0, x0 t, 0)) :
    HasDerivAt (fun s => A (U s) (x0 t + s * ξ) t s)
      (dAu * U' + dAx * ξ + dAe) 0 := by
  have hx : HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * ξ) ξ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ξ
    exact h1.const_add (x0 t)
  have hi : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have hc : HasDerivAt (fun s : ℝ => (U s, x0 t + s * ξ, s)) (U', ξ, 1) 0 :=
    hU.prodMk (hx.prodMk hi)
  have hF' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      L (U 0, x0 t, 0) := by
    simpa [hU0] using hF
  have hF'' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      L (U 0, x0 t + 0 * ξ, 0) := by
    simpa using hF'
  have hcomp := hF''.comp_hasDerivAt 0 hc
  have hval : (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (U', ξ, 1) = dAu * U' + dAx * ξ + dAe := by
    rw [hL]
    simp
  simpa [Function.comp_def, hval] using hcomp
end Diplom
namespace Diplom
noncomputable def k1ACLM (dAu dAx dAe : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ dAu).coprod
    ((ContinuousLinearMap.toSpanSingleton ℝ dAx).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ dAe))
theorem k1ACLM_apply (dAu dAx dAe u' x' e' : ℝ) :
    k1ACLM dAu dAx dAe (u', x', e') = dAu * u' + dAx * x' + dAe * e' := by
  unfold k1ACLM
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply]
  simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring
theorem HasDerivAt_UintFun_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (ξ t : ℝ) (hn : 1 ≤ n)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y) :
    HasDerivAt (fun s => UintFun ubar Q n x0 ξ t s)
      (k1V1 phi ubar Q x0 ξ t) 0 := by
  have hfun : (fun s => UintFun ubar Q n x0 ξ t s)
      = fun s => ∑ k ∈ Finset.range (n + 1),
          s ^ k * (ubar k (x0 t + s * ξ) t + Q k ξ t) := by
    funext s
    unfold UintFun
    rfl
  rw [hfun]
  let v : ℕ → ℝ := fun k =>
    k * (0 : ℝ) ^ (k - 1) * (ubar k (x0 t) t + Q k ξ t)
      + 0 ^ k * (ξ * deriv (fun y => ubar k y t) (x0 t))
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun s => s ^ k * (ubar k (x0 t + s * ξ) t + Q k ξ t)) (v k) 0 := by
    intro k _
    have hpow : HasDerivAt (fun s : ℝ => s ^ k) (k * (0 : ℝ) ^ (k - 1)) 0 :=
      hasDerivAt_pow k 0
    have hin : HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s * ξ) ξ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ξ
      exact h1.const_add (x0 t)
    have hu : HasDerivAt (fun s => ubar k (x0 t + s * ξ) t)
        (ξ * deriv (fun y => ubar k y t) (x0 t)) 0 := by
      have hf' : HasDerivAt (fun y => ubar k y t)
          (deriv (fun y => ubar k y t) (x0 t)) (x0 t + 0 * ξ) := by
        simpa using (hd k (x0 t)).hasDerivAt
      have := hf'.comp 0 hin
      simpa [Function.comp_def, mul_comm] using this
    have hq : HasDerivAt (fun _ : ℝ => Q k ξ t) 0 0 := hasDerivAt_const _ _
    have hG : HasDerivAt (fun s => ubar k (x0 t + s * ξ) t + Q k ξ t)
        (ξ * deriv (fun y => ubar k y t) (x0 t)) 0 := by
      have := hasDerivAt_add_fun hu hq
      simpa using this
    have hT := hasDerivAt_mul_fun hpow hG
    simpa [v, zero_mul, zero_add] using hT
  have hsum := HasDerivAt.fun_sum hterm
  have hveq : (∑ k ∈ Finset.range (n + 1), v k) = k1V1 phi ubar Q x0 ξ t := by
    rw [Finset.sum_range_succ']
    have e2 : (∑ k ∈ Finset.range n, v (k + 1))
        = (∑ k ∈ Finset.range (n - 1), v (k + 2)) + v 1 := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1]
      exact Finset.sum_range_succ' (fun k => v (k + 1)) (n - 1)
    rw [e2]
    have hv0 : v 0 = ξ * deriv (fun y => ubar 0 y t) (x0 t) := by simp [v]
    have hv1 : v 1 = ubar 1 (x0 t) t + Q 1 ξ t := by simp [v]
    have hrest : (∑ k ∈ Finset.range (n - 1), v (k + 2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [v]
    rw [hrest, zero_add]
    rw [hv0, hv1]
    unfold k1V1 k1V1reg k1Phix
    rw [show deriv (fun y => ubar 0 y t) (x0 t) = deriv (fun y => phi y t) (x0 t) from by
      congr 1
      funext y
      exact hphi y t]
    ring
  simpa [hveq] using hsum
theorem hA_of_fderivCLM (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) (U0 U' dAu dAx dAe : ℝ)
    (hU0 : U 0 = U0)
    (hU : HasDerivAt U U' 0)
    (hF : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      (k1ACLM dAu dAx dAe) (U0, x0 t, 0)) :
    HasDerivAt (fun s => A (U s) (x0 t + s * ξ) t s)
      (dAu * U' + dAx * ξ + dAe) 0 := by
  refine hA_of_fderiv A U x0 ξ t U0 U' dAu dAx dAe hU0 hU ?_ hF
  intro u' x' e'
  exact k1ACLM_apply dAu dAx dAe u' x' e'
structure IsPaperNthApproxEq6 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  hFderivM : ∀ ξ t,
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aminus q.1 q.2.1 t q.2.2)
      (k1ACLM (k1dAu Aminus phiM QM x0 ξ t) (k1dAx Aminus phiM QM x0 ξ t)
        (k1dAe Aminus phiM QM x0 ξ t))
      (k1V0 phiM QM x0 ξ t, x0 t, 0)

  hFderivP : ∀ ξ t,
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aplus q.1 q.2.1 t q.2.2)
      (k1ACLM (k1dAu Aplus phiP QP x0 ξ t) (k1dAx Aplus phiP QP x0 ξ t)
        (k1dAe Aplus phiP QP x0 ξ t))
      (k1V0 phiP QP x0 ξ t, x0 t, 0)
theorem hA_minus_of_eq6 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y) :
    HasDerivAt
      (fun s => Aminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv Aminus h.phiM h.ubarM h.QM x0 ξ t) 0 := by
  have hU0 : UintFun h.ubarM h.QM n x0 ξ t 0 = k1V0 h.phiM h.QM x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [h.ubar0M (x0 t) t]
  have hU' : HasDerivAt (fun s => UintFun h.ubarM h.QM n x0 ξ t s)
      (k1V1 h.phiM h.ubarM h.QM x0 ξ t) 0 :=
    HasDerivAt_UintFun_zero h.ubarM h.QM n x0 h.phiM ξ t hn h.ubar0M hd hdQ
  have hA := hA_of_fderivCLM Aminus (fun s => UintFun h.ubarM h.QM n x0 ξ t s)
    x0 ξ t (k1V0 h.phiM h.QM x0 ξ t) (k1V1 h.phiM h.ubarM h.QM x0 ξ t)
    (k1dAu Aminus h.phiM h.QM x0 ξ t) (k1dAx Aminus h.phiM h.QM x0 ξ t)
    (k1dAe Aminus h.phiM h.QM x0 ξ t) hU0 hU' (h.hFderivM ξ t)
  simpa [k1Aderiv] using hA
theorem hA_plus_of_eq6 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarP k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QP k z t) y) :
    HasDerivAt
      (fun s => Aplus (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) t s)
      (k1Aderiv Aplus h.phiP h.ubarP h.QP x0 ξ t) 0 := by
  have hU0 : UintFun h.ubarP h.QP n x0 ξ t 0 = k1V0 h.phiP h.QP x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [h.ubar0P (x0 t) t]
  have hU' : HasDerivAt (fun s => UintFun h.ubarP h.QP n x0 ξ t s)
      (k1V1 h.phiP h.ubarP h.QP x0 ξ t) 0 :=
    HasDerivAt_UintFun_zero h.ubarP h.QP n x0 h.phiP ξ t hn h.ubar0P hd hdQ
  have hA := hA_of_fderivCLM Aplus (fun s => UintFun h.ubarP h.QP n x0 ξ t s)
    x0 ξ t (k1V0 h.phiP h.QP x0 ξ t) (k1V1 h.phiP h.ubarP h.QP x0 ξ t)
    (k1dAu Aplus h.phiP h.QP x0 ξ t) (k1dAx Aplus h.phiP h.QP x0 ξ t)
    (k1dAe Aplus h.phiP h.QP x0 ξ t) hU0 hU' (h.hFderivP ξ t)
  simpa [k1Aderiv] using hA
theorem k1_hcancel6_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aminus fminus h.ubarM h.QM n x0 ξ t) 0 = 0 := by
  have hA := hA_minus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h ξ t hd hdQ
  exact k1_hcancel3_of_derivs Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    h.toIsPaperNthApproxEq4 ξ t hd hdQ hd2 hdQ2 hd3 hA hUt hF
end Diplom
namespace Diplom
theorem hasFDerivAt_binary (B : ℝ → ℝ → ℝ) (x0 e0 : ℝ)
    (hx : ∀ x e, DifferentiableAt ℝ (fun x' => B x' e) x)
    (he : ∀ x e, DifferentiableAt ℝ (fun e' => B x e') e)
    (hcx : Continuous (fun p : ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => B x' p.2) p.1)))
    (hce : Continuous (fun p : ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => B p.1 e') p.2))) :
    HasFDerivAt (fun p : ℝ × ℝ => B p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => B x' e0) x0)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => B x0 e') e0))) (x0, e0) := by
  let f₁ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun x e =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => B x' e) x)
  let f₂ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun x e =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => B x e') e)
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := B)
    (f₁ := f₁) (f₂ := f₂)
    (by
      refine Filter.Eventually.of_forall fun p => ?_
      exact ((hx p.1 p.2).hasDerivAt).hasFDerivAt)
    (by
      refine Filter.Eventually.of_forall fun p => ?_
      exact ((he p.1 p.2).hasDerivAt).hasFDerivAt)
    (by
      show ContinuousAt (fun p : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => B x' p.2) p.1)) (x0, e0)
      exact hcx.continuousAt)
    (by
      show ContinuousAt (fun p : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => B p.1 e') p.2)) (x0, e0)
      exact hce.continuousAt)
  exact h.hasFDerivAt
theorem hasFDerivAt_ternary (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t v0 x0 e0 : ℝ)
    (hdu : ∀ u x e, DifferentiableAt ℝ (fun u' => A u' x t e) u)
    (hdx : ∀ u x e, DifferentiableAt ℝ (fun x' => A u x' t e) x)
    (hde : ∀ u x e, DifferentiableAt ℝ (fun e' => A u x t e') e)
    (hcu : Continuous (fun q : ℝ × ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' q.2.1 t q.2.2) q.1)))
    (hcx : Continuous (fun q : ℝ × ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => A q.1 x' t q.2.2) q.2.1)))
    (hce : Continuous (fun q : ℝ × ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A q.1 q.2.1 t e') q.2.2)))
    (hcf₂ : Continuous (fun q : ℝ × ℝ × ℝ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => A q.1 x' t q.2.2) q.2.1)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A q.1 q.2.1 t e') q.2.2)))) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' x0 t e0) v0)).coprod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => A v0 x' t e0) x0)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A v0 x0 t e') e0))))
      (v0, x0, e0) := by
  let G : ℝ → (ℝ × ℝ) → ℝ := fun u p => A u p.1 t p.2
  let f₁ : ℝ → (ℝ × ℝ) → (ℝ →L[ℝ] ℝ) := fun u p =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' p.1 t p.2) u)
  let f₂ : ℝ → (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ) := fun u p =>
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => A u x' t p.2) p.1)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A u p.1 t e') p.2))
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := G)
    (f₁ := f₁) (f₂ := f₂)
    (by
      refine Filter.Eventually.of_forall fun q => ?_
      exact ((hdu q.1 q.2.1 q.2.2).hasDerivAt).hasFDerivAt)
    (by
      refine Filter.Eventually.of_forall fun q => ?_

      have hb := hasFDerivAt_binary (fun x e => A q.1 x t e) q.2.1 q.2.2
        (fun x e => hdx q.1 x e) (fun x e => hde q.1 x e)
        (hcx.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
        (hce.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      show HasFDerivAt (fun p : ℝ × ℝ => A q.1 p.1 t p.2) (f₂ q.1 q.2) q.2
      exact hb)
    (by
      show ContinuousAt (fun q : ℝ × ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' q.2.1 t q.2.2) q.1))
        (v0, x0, e0)
      exact hcu.continuousAt)
    (by
      show ContinuousAt (fun q : ℝ × ℝ × ℝ =>
        (ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun x' => A q.1 x' t q.2.2) q.2.1)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ
            (deriv (fun e' => A q.1 q.2.1 t e') q.2.2))) (v0, x0, e0)
      exact hcf₂.continuousAt)
  exact h.hasFDerivAt
end Diplom
namespace Diplom
structure IsPaperNthApproxEq7 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq4 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where
  hduM : ∀ u x e t', DifferentiableAt ℝ (fun u' => Aminus u' x t' e) u
  hdxM : ∀ u x e t', DifferentiableAt ℝ (fun x' => Aminus u x' t' e) x
  hdeM : ∀ u x e t', DifferentiableAt ℝ (fun e' => Aminus u x t' e') e
  hcuM : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => Aminus u' q.2.1 t' q.2.2) q.1))
  hcxM : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => Aminus q.1 x' t' q.2.2) q.2.1))
  hceM : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => Aminus q.1 q.2.1 t' e') q.2.2))
  hcf2M : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => Aminus q.1 x' t' q.2.2) q.2.1)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => Aminus q.1 q.2.1 t' e') q.2.2)))
  hduP : ∀ u x e t', DifferentiableAt ℝ (fun u' => Aplus u' x t' e) u
  hdxP : ∀ u x e t', DifferentiableAt ℝ (fun x' => Aplus u x' t' e) x
  hdeP : ∀ u x e t', DifferentiableAt ℝ (fun e' => Aplus u x t' e') e
  hcuP : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => Aplus u' q.2.1 t' q.2.2) q.1))
  hcxP : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => Aplus q.1 x' t' q.2.2) q.2.1))
  hceP : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => Aplus q.1 q.2.1 t' e') q.2.2))
  hcf2P : ∀ t', Continuous (fun q : ℝ × ℝ × ℝ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun x' => Aplus q.1 x' t' q.2.2) q.2.1)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => Aplus q.1 q.2.1 t' e') q.2.2)))
theorem hFderivM_of_eq7 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aminus q.1 q.2.1 t q.2.2)
      (k1ACLM (k1dAu Aminus h.phiM h.QM x0 ξ t) (k1dAx Aminus h.phiM h.QM x0 ξ t)
        (k1dAe Aminus h.phiM h.QM x0 ξ t))
      (k1V0 h.phiM h.QM x0 ξ t, x0 t, 0) := by
  have hF := hasFDerivAt_ternary Aminus t (k1V0 h.phiM h.QM x0 ξ t) (x0 t) 0
    (fun u x e => h.hduM u x e t) (fun u x e => h.hdxM u x e t)
    (fun u x e => h.hdeM u x e t) (h.hcuM t) (h.hcxM t) (h.hceM t) (h.hcf2M t)
  simpa [k1ACLM, k1dAu, k1dAx, k1dAe] using hF
theorem hFderivP_of_eq7 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aplus q.1 q.2.1 t q.2.2)
      (k1ACLM (k1dAu Aplus h.phiP h.QP x0 ξ t) (k1dAx Aplus h.phiP h.QP x0 ξ t)
        (k1dAe Aplus h.phiP h.QP x0 ξ t))
      (k1V0 h.phiP h.QP x0 ξ t, x0 t, 0) := by
  have hF := hasFDerivAt_ternary Aplus t (k1V0 h.phiP h.QP x0 ξ t) (x0 t) 0
    (fun u x e => h.hduP u x e t) (fun u x e => h.hdxP u x e t)
    (fun u x e => h.hdeP u x e t) (h.hcuP t) (h.hcxP t) (h.hceP t) (h.hcf2P t)
  simpa [k1ACLM, k1dAu, k1dAx, k1dAe] using hF
def eq6_of_eq7 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    IsPaperNthApproxEq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  { h.toIsPaperNthApproxEq4 with
    hFderivM := fun ξ t => hFderivM_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h ξ t
    hFderivP := fun ξ t => hFderivP_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h ξ t }
theorem k1_hcancel7_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aminus fminus h.ubarM h.QM n x0 ξ t) 0 = 0 :=
  k1_hcancel6_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h) ξ t
    hd hdQ hd2 hdQ2 hd3 hUt hF
theorem k1_hcancel7_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 1 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarP k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QP k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarP k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QP k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarP k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarP h.QP n x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fplus (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) t s) 0) :
    iteratedDeriv 1 (G2 Aplus fplus h.ubarP h.QP n x0 ξ t) 0 = 0 := by
  have hA := hA_plus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h) ξ t hd hdQ
  rw [k1_bridge3_of_derivs Aplus fplus h.ubarP h.QP n h.phiP x0 ξ t
    hn h.ubar0P hd hdQ hd2 hdQ2 hd3 hA hUt hF]
  exact k1_cancel3_plus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    h.toIsPaperNthApproxEq4 ξ t
end Diplom
namespace Diplom
theorem k1_residual_bound (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U)
    (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ 2 (G2 Aminus fminus h.ubarM h.QM 1 x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 2 (G2 Aminus fminus h.ubarM h.QM 1 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hUt : DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM 1 x0 ξ t s) 0)
    (hF : DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM 1 x0 ξ t s) (x0 t + s * ξ) t s) 0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarM h.QM 1 x0 ξ'' t ε) ξ')
    (hd2g : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarM h.QM 1 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarM h.QM 1 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide Aminus fminus (fun x t e => PaperUint h.ubarM h.QM 1 x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C * ε ^ 1 / (Nat.factorial 1 : ℝ) := by
  have hcancel : ∀ k, k ≤ 1 →
      iteratedDeriv k (G2 Aminus fminus h.ubarM h.QM 1 x0 ξ t) 0 = 0 := by
    intro k hk
    interval_cases k
    · rw [iteratedDeriv_zero]
      exact G2_zero Aminus fminus h.ubarM h.QM 1 x0 h.phiM ξ t (fun y => hdQ 0 y)
        (h.ubar0M (x0 t) t) (h.Q0_eq_m ξ t)
    · exact k1_hcancel7_minus Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U
        le_rfl h ξ t hd hdQ hd2 hdQ2 hd3 hUt hF
  exact G2_residual_bound Aminus fminus h.ubarM h.QM 1 x0 ξ t hε0 hG hC hcancel hε
    hd1 hd2g hCont hx0
end Diplom
namespace Diplom
theorem k1_residual_bound_uniform_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U)
    (t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ∀ ξ, ContDiff ℝ 2 (G2 Aminus fminus h.ubarM h.QM 1 x0 ξ t))
    (hC : ∀ ξ, ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 2 (G2 Aminus fminus h.ubarM h.QM 1 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarM k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QM k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarM k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QM k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarM k y''' t) y'') y') y)
    (hUt : ∀ ξ, DifferentiableAt ℝ (fun s => Ut2 h.ubarM h.QM 1 x0 ξ t s) 0)
    (hF : ∀ ξ, DifferentiableAt ℝ
      (fun s => fminus (UintFun h.ubarM h.QM 1 x0 ξ t s) (x0 t + s * ξ) t s) 0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarM h.QM 1 x0 ξ'' t ε) ξ')
    (hd2g : ∀ ξ, DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarM h.QM 1 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarM h.QM 1 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ∀ ξ, |ResidualSide Aminus fminus (fun x t e => PaperUint h.ubarM h.QM 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε ^ 1 / (Nat.factorial 1 : ℝ) := by
  intro ξ
  exact k1_residual_bound Aminus Aplus fminus fplus x0 uMinus uPlus T U h ξ t hε0
    (hG ξ) (hC ξ) hε hd hdQ hd2 hdQ2 hd3 (hUt ξ) (hF ξ) hd1 (hd2g ξ) hCont hx0
theorem k1_residual_bound_uniform_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U)
    (t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ∀ ξ, ContDiff ℝ 2 (G2 Aplus fplus h.ubarP h.QP 1 x0 ξ t))
    (hC : ∀ ξ, ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 2 (G2 Aplus fplus h.ubarP h.QP 1 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => h.ubarP k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => h.QP k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => h.ubarP k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => h.QP k z'' t) z') y)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => h.ubarP k y''' t) y'') y') y)
    (hUt : ∀ ξ, DifferentiableAt ℝ (fun s => Ut2 h.ubarP h.QP 1 x0 ξ t s) 0)
    (hF : ∀ ξ, DifferentiableAt ℝ
      (fun s => fplus (UintFun h.ubarP h.QP 1 x0 ξ t s) (x0 t + s * ξ) t s) 0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarP h.QP 1 x0 ξ'' t ε) ξ')
    (hd2g : ∀ ξ, DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarP h.QP 1 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarP h.QP 1 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ∀ ξ, |ResidualSide Aplus fplus (fun x t e => PaperUint h.ubarP h.QP 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε ^ 1 / (Nat.factorial 1 : ℝ) := by
  intro ξ

  have hcancel : ∀ k, k ≤ 1 →
      iteratedDeriv k (G2 Aplus fplus h.ubarP h.QP 1 x0 ξ t) 0 = 0 := by
    intro k hk
    interval_cases k
    · rw [iteratedDeriv_zero]
      exact G2_zero Aplus fplus h.ubarP h.QP 1 x0 h.phiP ξ t (fun y => hdQ 0 y)
        (h.ubar0P (x0 t) t) (h.Q0_eq_p ξ t)
    · exact k1_hcancel7_plus Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U
        le_rfl h ξ t hd hdQ hd2 hdQ2 hd3 (hUt ξ) (hF ξ)
  exact G2_residual_bound Aplus fplus h.ubarP h.QP 1 x0 ξ t hε0 (hG ξ) (hC ξ) hcancel hε
    hd1 (hd2g ξ) hCont hx0
end Diplom
theorem residual_field_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    {ε C : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) (hp : p ∈ OmegaMinus x0)
    (hbound : |ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε) :
    |ε * (Uxx (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
          - Ut (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2)
        - pieced Aminus Aplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
          * Ux (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - pieced fminus fplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε|
      ≤ C * ε := by
  have hlt : p.1 < x0 p.2 := hp.1
  have hξ : x0 p.2 + ε * ((p.1 - x0 p.2) / ε) = p.1 := by
    field_simp
    ring
  have hA : pieced Aminus Aplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = Aminus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε := by
    simp [pieced, hlt]
  have hf : pieced fminus fplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = fminus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε := by
    simp [pieced, hlt]
  rw [hA, hf]
  have hres : ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
      ε p.1 p.2
      = ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2 := by
    rw [hξ]
  have hexpr : ε * (Uxx (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - Ut (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2)
        - Aminus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
          * Ux (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - fminus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε p.1 p.2 := by
    unfold ResidualSide
    rfl
  rw [hexpr, hres]
  exact hbound
theorem residual_field_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    {ε C : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) (hp : p ∈ OmegaPlus x0)
    (hbound : |ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε) :
    |ε * (Uxx (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
          - Ut (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2)
        - pieced Aminus Aplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
          * Ux (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - pieced fminus fplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε|
      ≤ C * ε := by
  have hgt : x0 p.2 < p.1 := hp.1
  have hξ : x0 p.2 + ε * ((p.1 - x0 p.2) / ε) = p.1 := by
    field_simp
    ring
  have hA : pieced Aminus Aplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = Aplus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε := by
    simp [pieced, not_lt.mpr (le_of_lt hgt)]
  have hf : pieced fminus fplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = fplus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε := by
    simp [pieced, not_lt.mpr (le_of_lt hgt)]
  rw [hA, hf]
  have hres : ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
      ε p.1 p.2
      = ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2 := by
    rw [hξ]
  have hexpr : ε * (Uxx (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - Ut (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2)
        - Aplus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
          * Ux (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
        - fplus (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
      = ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε p.1 p.2 := by
    unfold ResidualSide
    rfl
  rw [hexpr, hres]
  exact hbound
namespace Diplom
theorem k1_residual_field_uint (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    {ε0 C : ℝ} (hε0 : 0 < ε0) (hCpos : 0 < C)
    (hm : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ,
      |ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε)
    (hp : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ,
      |ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε) :
    ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
        |ε * (Uxx (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
              - Ut (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2)
            - pieced Aminus Aplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε
              * Ux (fun x t e => PaperUint ubar Q 1 x0 e x t) ε p.1 p.2
            - pieced fminus fplus x0 (PaperUint ubar Q 1 x0 ε p.1 p.2) p.1 p.2 ε|
          ≤ Cr * ε := by
  refine ⟨ε0, hε0, C + 1, by linarith, ?_⟩
  intro ε hε p hp'
  have hεne : ε ≠ 0 := ne_of_gt hε.1
  have hle : C * ε ≤ (C + 1) * ε := by
    have h1 : (C + 1) * ε = C * ε + ε := by ring
    rw [h1]
    exact le_add_of_nonneg_right (le_of_lt hε.1)
  rcases hp' with hp' | hp'
  · have hb : |ResidualSide Aminus fminus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε :=
      hm ε hε p.2 ((p.1 - x0 p.2) / ε)
    exact le_trans (residual_field_minus Aminus Aplus fminus fplus x0 ubar Q hεne p hp' hb) hle
  · have hb : |ResidualSide Aplus fplus (fun x t e => PaperUint ubar Q 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε :=
      hp ε hε p.2 ((p.1 - x0 p.2) / ε)
    exact le_trans (residual_field_plus Aminus Aplus fminus fplus x0 ubar Q hεne p hp' hb) hle
end Diplom
namespace Diplom
noncomputable def Upiece (x0 : ℝ → ℝ) (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  if x < x0 t then PaperUint ubarM QM 1 x0 ε x t else PaperUint ubarP QP 1 x0 ε x t
theorem Upiece_eq_left_eventually {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} {t ε x : ℝ} (hx : x < x0 t) :
    (fun y => Upiece x0 ubarM ubarP QM QP y t ε)
      =ᶠ[𝓝 x] (fun y => PaperUint ubarM QM 1 x0 ε y t) := by
  have hδ : 0 < x0 t - x := sub_pos.mpr hx
  filter_upwards [Ioo_mem_nhds (show x - (x0 t - x) < x by linarith)
      (show x < x + (x0 t - x) by linarith)] with y hy
  have hyx : y < x0 t := by linarith [hy.2]
  simp [Upiece, hyx]
theorem Upiece_eq_right_eventually {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} {t ε x : ℝ} (hx : x0 t < x) :
    (fun y => Upiece x0 ubarM ubarP QM QP y t ε)
      =ᶠ[𝓝 x] (fun y => PaperUint ubarP QP 1 x0 ε y t) := by
  have hδ : 0 < x - x0 t := sub_pos.mpr hx
  filter_upwards [Ioo_mem_nhds (show x - (x - x0 t) < x by linarith)
      (show x < x + (x - x0 t) by linarith)] with y hy
  have hyx : ¬ y < x0 t := by linarith [hy.1]
  simp [Upiece, hyx]
theorem Ux_piece_left {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : p.1 < x0 p.2) :
    Ux (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Ux (fun x t e => PaperUint ubarM QM 1 x0 e x t) ε p.1 p.2 := by
  unfold Ux
  exact (Upiece_eq_left_eventually (t := p.2) (ε := ε) hx).deriv_eq
theorem Ux_piece_right {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : x0 p.2 < p.1) :
    Ux (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Ux (fun x t e => PaperUint ubarP QP 1 x0 e x t) ε p.1 p.2 := by
  unfold Ux
  exact (Upiece_eq_right_eventually (t := p.2) (ε := ε) hx).deriv_eq
theorem Uxx_piece_left {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : p.1 < x0 p.2) :
    Uxx (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Uxx (fun x t e => PaperUint ubarM QM 1 x0 e x t) ε p.1 p.2 := by
  unfold Uxx Ux
  exact ((Upiece_eq_left_eventually (t := p.2) (ε := ε) hx).deriv).deriv_eq
theorem Uxx_piece_right {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : x0 p.2 < p.1) :
    Uxx (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Uxx (fun x t e => PaperUint ubarP QP 1 x0 e x t) ε p.1 p.2 := by
  unfold Uxx Ux
  exact ((Upiece_eq_right_eventually (t := p.2) (ε := ε) hx).deriv).deriv_eq
theorem Ut_piece_left {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : p.1 < x0 p.2)
    (hcont : ContinuousAt x0 p.2) :
    Ut (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Ut (fun x t e => PaperUint ubarM QM 1 x0 e x t) ε p.1 p.2 := by
  unfold Ut
  have hev : (fun s => Upiece x0 ubarM ubarP QM QP p.1 s ε)
      =ᶠ[𝓝 p.2] (fun s => PaperUint ubarM QM 1 x0 ε p.1 s) := by
    have h : ∀ᶠ s in 𝓝 p.2, p.1 < x0 s :=
      hcont.tendsto.eventually (isOpen_Ioi.mem_nhds (show x0 p.2 ∈ Set.Ioi p.1 from hx))
    filter_upwards [h] with s hs
    simp [Upiece, hs]
  exact hev.deriv_eq
theorem Ut_piece_right {x0 : ℝ → ℝ} {ubarM ubarP : ℕ → ℝ → ℝ → ℝ}
    {QM QP : ℕ → ℝ → ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (hx : x0 p.2 < p.1)
    (hcont : ContinuousAt x0 p.2) :
    Ut (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
      = Ut (fun x t e => PaperUint ubarP QP 1 x0 e x t) ε p.1 p.2 := by
  unfold Ut
  have hev : (fun s => Upiece x0 ubarM ubarP QM QP p.1 s ε)
      =ᶠ[𝓝 p.2] (fun s => PaperUint ubarP QP 1 x0 ε p.1 s) := by
    have h : ∀ᶠ s in 𝓝 p.2, x0 s < p.1 :=
      hcont.tendsto.eventually (isOpen_Iio.mem_nhds (show x0 p.2 ∈ Set.Iio p.1 from hx))
    filter_upwards [h] with s hs
    have hns : ¬ p.1 < x0 s := not_lt.mpr (le_of_lt hs)
    simp [Upiece, hns]
  exact hev.deriv_eq
end Diplom
theorem k1_residual_field_piecewise (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    {ε0 C : ℝ} (hε0 : 0 < ε0) (hCpos : 0 < C)
    (hm : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ,
      |ResidualSide Aminus fminus (fun x t e => PaperUint ubarM QM 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε)
    (hp : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ,
      |ResidualSide Aplus fplus (fun x t e => PaperUint ubarP QP 1 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε)
    (hx0c : ∀ t, ContinuousAt x0 t) :
    ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
        |ε * (Uxx (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
              - Ut (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2)
            - pieced Aminus Aplus x0 (Upiece x0 ubarM ubarP QM QP p.1 p.2 ε) p.1 p.2 ε
              * Ux (fun x t e => Upiece x0 ubarM ubarP QM QP x t e) ε p.1 p.2
            - pieced fminus fplus x0 (Upiece x0 ubarM ubarP QM QP p.1 p.2 ε) p.1 p.2 ε|
          ≤ Cr * ε := by
  refine ⟨ε0, hε0, C + 1, by linarith, ?_⟩
  intro ε hε p hp'
  have hεne : ε ≠ 0 := ne_of_gt hε.1
  have hle : C * ε ≤ (C + 1) * ε := by
    have h1 : (C + 1) * ε = C * ε + ε := by ring
    rw [h1]
    exact le_add_of_nonneg_right (le_of_lt hε.1)
  rcases hp' with hp' | hp'
  · have hlt : p.1 < x0 p.2 := hp'.1
    have hUx := Ux_piece_left (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hlt
    have hUxx := Uxx_piece_left (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hlt
    have hUt := Ut_piece_left (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hlt (hx0c p.2)
    have hU : Upiece x0 ubarM ubarP QM QP p.1 p.2 ε
        = PaperUint ubarM QM 1 x0 ε p.1 p.2 := by simp [Upiece, hlt]
    have hb : |ResidualSide Aminus fminus (fun x t e => PaperUint ubarM QM 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε :=
      hm ε hε p.2 ((p.1 - x0 p.2) / ε)
    have hfield := residual_field_minus Aminus Aplus fminus fplus x0 ubarM QM hεne p hp' hb
    simpa [hUx, hUxx, hUt, hU] using le_trans hfield hle
  · have hgt : x0 p.2 < p.1 := hp'.1
    have hUx := Ux_piece_right (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hgt
    have hUxx := Uxx_piece_right (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hgt
    have hUt := Ut_piece_right (ubarM := ubarM) (ubarP := ubarP) (QM := QM) (QP := QP) ε hgt (hx0c p.2)
    have hU : Upiece x0 ubarM ubarP QM QP p.1 p.2 ε
        = PaperUint ubarP QP 1 x0 ε p.1 p.2 := by
      have hns : ¬ p.1 < x0 p.2 := not_lt.mpr (le_of_lt hgt)
      simp [Upiece, hns]
    have hb : |ResidualSide Aplus fplus (fun x t e => PaperUint ubarP QP 1 x0 e x t)
        ε (x0 p.2 + ε * ((p.1 - x0 p.2) / ε)) p.2| ≤ C * ε :=
      hp ε hε p.2 ((p.1 - x0 p.2) / ε)
    have hfield := residual_field_plus Aminus Aplus fminus fplus x0 ubarP QP hεne p hp' hb
    simpa [hUx, hUxx, hUt, hU] using le_trans hfield hle
namespace Diplom
structure K1HypMinus (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (ε0 C : ℝ) : Prop where
  hG : ∀ t ξ, ContDiff ℝ 2 (G2 Aminus fminus ubar Q 1 x0 ξ t)
  hC : ∀ t ξ, ∀ y ∈ Icc 0 ε0,
    |iteratedDerivWithin 2 (G2 Aminus fminus ubar Q 1 x0 ξ t) (Icc 0 ε0) y| ≤ C
  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y
  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y
  hd2 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => ubar k y'' t) y') y
  hdQ2 : ∀ t k y, DifferentiableAt ℝ
    (fun z' => deriv (fun z'' => Q k z'' t) z') y
  hd3 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y
  hUt : ∀ t ξ, DifferentiableAt ℝ (fun s => Ut2 ubar Q 1 x0 ξ t s) 0
  hF : ∀ t ξ, DifferentiableAt ℝ
    (fun s => fminus (UintFun ubar Q 1 x0 ξ t s) (x0 t + s * ξ) t s) 0
  hd1 : ∀ t ε ξ', DifferentiableAt ℝ
    (fun ξ'' => UintFun ubar Q 1 x0 ξ'' t ε) ξ'
  hd2g : ∀ t ε ξ, DifferentiableAt ℝ
    (fun ξ' => deriv (fun ξ'' => UintFun ubar Q 1 x0 ξ'' t ε) ξ') ξ
  hCont : ∀ (t : ℝ) ε, ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q 1 x0 q.1 q.2 ε)
  hx0 : ∀ t, HasDerivAt x0 (deriv x0 t) t
structure K1HypPlus (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (ε0 C : ℝ) : Prop where
  hG : ∀ t ξ, ContDiff ℝ 2 (G2 Aplus fplus ubar Q 1 x0 ξ t)
  hC : ∀ t ξ, ∀ y ∈ Icc 0 ε0,
    |iteratedDerivWithin 2 (G2 Aplus fplus ubar Q 1 x0 ξ t) (Icc 0 ε0) y| ≤ C
  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y
  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y
  hd2 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => ubar k y'' t) y') y
  hdQ2 : ∀ t k y, DifferentiableAt ℝ
    (fun z' => deriv (fun z'' => Q k z'' t) z') y
  hd3 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y
  hUt : ∀ t ξ, DifferentiableAt ℝ (fun s => Ut2 ubar Q 1 x0 ξ t s) 0
  hF : ∀ t ξ, DifferentiableAt ℝ
    (fun s => fplus (UintFun ubar Q 1 x0 ξ t s) (x0 t + s * ξ) t s) 0
  hd1 : ∀ t ε ξ', DifferentiableAt ℝ
    (fun ξ'' => UintFun ubar Q 1 x0 ξ'' t ε) ξ'
  hd2g : ∀ t ε ξ, DifferentiableAt ℝ
    (fun ξ' => deriv (fun ξ'' => UintFun ubar Q 1 x0 ξ'' t ε) ξ') ξ
  hCont : ∀ (t : ℝ) ε, ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun ubar Q 1 x0 q.1 q.2 ε)
  hx0 : ∀ t, HasDerivAt x0 (deriv x0 t) t
theorem k1_residual_field_piecewise_uniform (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U)
    {ε0 C : ℝ} (hε0 : 0 < ε0) (hCpos : 0 < C)
    (hm : K1HypMinus Aminus fminus x0 h.ubarM h.QM ε0 C)
    (hp : K1HypPlus Aplus fplus x0 h.ubarP h.QP ε0 C) :
    ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
        |ε * (Uxx (fun x t e => Upiece x0 h.ubarM h.ubarP h.QM h.QP x t e) ε p.1 p.2
              - Ut (fun x t e => Upiece x0 h.ubarM h.ubarP h.QM h.QP x t e) ε p.1 p.2)
            - pieced Aminus Aplus x0 (Upiece x0 h.ubarM h.ubarP h.QM h.QP p.1 p.2 ε) p.1 p.2 ε
              * Ux (fun x t e => Upiece x0 h.ubarM h.ubarP h.QM h.QP x t e) ε p.1 p.2
            - pieced fminus fplus x0 (Upiece x0 h.ubarM h.ubarP h.QM h.QP p.1 p.2 ε) p.1 p.2 ε|
          ≤ Cr * ε := by
  refine k1_residual_field_piecewise Aminus Aplus fminus fplus x0 h.ubarM h.ubarP h.QM h.QP
    hε0 hCpos ?_ ?_ (fun t => (hm.hx0 t).continuousAt)
  · intro ε hε t ξ
    have hb := k1_residual_bound_uniform_minus Aminus Aplus fminus fplus x0 uMinus uPlus T U h t hε0
      (fun ξ' => hm.hG t ξ') (fun ξ' => hm.hC t ξ') hε
      (fun k y => hm.hd t k y) (fun k y => hm.hdQ t k y)
      (fun k y => hm.hd2 t k y) (fun k y => hm.hdQ2 t k y) (fun k y => hm.hd3 t k y)
      (fun ξ' => hm.hUt t ξ') (fun ξ' => hm.hF t ξ')
      (fun ξ' => hm.hd1 t ε ξ') (fun ξ' => hm.hd2g t ε ξ') (hm.hCont t ε) (hm.hx0 t)
    simpa using hb ξ
  · intro ε hε t ξ
    have hb := k1_residual_bound_uniform_plus Aminus Aplus fminus fplus x0 uMinus uPlus T U h t hε0
      (fun ξ' => hp.hG t ξ') (fun ξ' => hp.hC t ξ') hε
      (fun k y => hp.hd t k y) (fun k y => hp.hdQ t k y)
      (fun k y => hp.hd2 t k y) (fun k y => hp.hdQ2 t k y) (fun k y => hp.hd3 t k y)
      (fun ξ' => hp.hUt t ξ') (fun ξ' => hp.hF t ξ')
      (fun ξ' => hp.hd1 t ε ξ') (fun ξ' => hp.hd2g t ε ξ') (hp.hCont t ε) (hp.hx0 t)
    simpa using hb ξ
end Diplom
namespace Diplom
theorem UsideLay_eq_PaperUint_shift (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    UsideLay ubar Q n x0 ε x t
      = PaperUint (fun k y t => ubar k (y - x0 t) t) Q n x0 ε x t := by
  unfold UsideLay PaperUint UbarLay QLay xi
  refine Finset.sum_congr rfl fun k _ => ?_
  rfl
theorem Un_eq_PaperUint_shift_piecewise (ubarM ubarP QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    Un ubarM ubarP QM QP n x0 ε x t
      = if x < x0 t
        then PaperUint (fun k y t => ubarM k (y - x0 t) t) QM n x0 ε x t
        else PaperUint (fun k y t => ubarP k (y - x0 t) t) QP n x0 ε x t := by
  unfold Un
  by_cases hx : x < x0 t
  · rw [ite_eq_left hx, ite_eq_left hx, ← UsideLay_eq_Uside, UsideLay_eq_PaperUint_shift]
  · rw [ite_eq_right hx, ite_eq_right hx, ← UsideLay_eq_Uside, UsideLay_eq_PaperUint_shift]
theorem UsideLay_sub_PaperUint (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) :
    UsideLay ubar Q n x0 ε x t - PaperUint ubar Q n x0 ε x t
      = ∑ k ∈ Finset.range (n + 1),
          ε ^ k * (ubar k (x - x0 t) t - ubar k x t) := by
  unfold UsideLay PaperUint UbarLay QLay xi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
end Diplom
namespace Diplom
noncomputable def Un2 (ubarM ubarP : ℕ → ℝ → ℝ → ℝ) (QM QP : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  if x < x0 t then PaperUint ubarM QM n x0 ε x t else PaperUint ubarP QP n x0 ε x t
theorem Un2_one_eq_Upiece (x0 : ℝ → ℝ) (ubarM ubarP : ℕ → ℝ → ℝ → ℝ)
    (QM QP : ℕ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    Un2 ubarM ubarP QM QP 1 x0 ε x t = Upiece x0 ubarM ubarP QM QP x t ε := by
  unfold Un2 Upiece
  rfl
abbrev IsPaperNthApproxEq8 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Type :=
  IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U
theorem k1_residual_field_Un2 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq8 Aminus Aplus fminus fplus x0 uMinus uPlus T 1 U)
    {ε0 C : ℝ} (hε0 : 0 < ε0) (hCpos : 0 < C)
    (hm : K1HypMinus Aminus fminus x0 h.ubarM h.QM ε0 C)
    (hp : K1HypPlus Aplus fplus x0 h.ubarP h.QP ε0 C) :
    ∃ εr > (0 : ℝ), ∃ Cr > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) εr, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
        |ε * (Uxx (fun x t e => Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 e x t) ε p.1 p.2
              - Ut (fun x t e => Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 e x t) ε p.1 p.2)
            - pieced Aminus Aplus x0 (Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 ε p.1 p.2) p.1 p.2 ε
              * Ux (fun x t e => Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 e x t) ε p.1 p.2
            - pieced fminus fplus x0 (Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 ε p.1 p.2) p.1 p.2 ε|
          ≤ Cr * ε := by
  have hfield := k1_residual_field_piecewise_uniform Aminus Aplus fminus fplus
    x0 uMinus uPlus T U h hε0 hCpos hm hp
  have hfun : (fun x t e => Upiece x0 h.ubarM h.ubarP h.QM h.QP x t e)
      = fun x t e => Un2 h.ubarM h.ubarP h.QM h.QP 1 x0 e x t := by
    funext x t e
    exact (Un2_one_eq_Upiece x0 h.ubarM h.ubarP h.QM h.QP x t e).symm
  rw [← hfun]
  exact hfield
end Diplom
namespace Diplom
structure IsPaperNthApproxUn2 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) where

  phiM : ℝ → ℝ → ℝ

  phiP : ℝ → ℝ → ℝ

  reduced : ReducedSolutions Aminus Aplus fminus fplus x0 uMinus uPlus T phiM phiP

  ubarM : ℕ → ℝ → ℝ → ℝ

  ubarP : ℕ → ℝ → ℝ → ℝ

  QM : ℕ → ℝ → ℝ → ℝ

  QP : ℕ → ℝ → ℝ → ℝ

  p : ℕ → ℝ → ℝ

  assembly2 : ∀ x t ε, U x t ε = Un2 ubarM ubarP QM QP n x0 ε x t

  match_minus : ∀ k t, QM k 0 t + ubarM k (x0 t) t = p k t

  match_plus : ∀ k t, QP k 0 t + ubarP k (x0 t) t = p k t

  periodic : ∀ x t ε, U x (t + T) ε = U x t ε
def Theorem1TargetUn2 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  ∀ U : ℝ → ℝ → ℝ → ℝ,
    IsPaperNthApproxUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ u : ℝ → ℝ → ℝ,
        IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε u ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
          |u x t - U x t ε| < C * ε ^ (n + 1)
theorem theorem1TargetUn2_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Theorem1TargetUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n → True :=
  fun _ => trivial
def Theorem1TargetUn2_1 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  Theorem1TargetUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T 1
end Diplom
namespace Diplom
open scoped Topology
def Theorem1CoreSimple (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop :=
  ∀ U : ℝ → ℝ → ℝ → ℝ,
    IsPaperNthApproxUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ u : ℝ → ℝ → ℝ,
        IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε u ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
          |u x t - U x t ε| < C * ε ^ (n + 1)
theorem theorem1TargetUn2_of_coreSimple
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (hcore : Theorem1CoreSimple Aminus Aplus fminus fplus x0 uMinus uPlus T n) :
    Theorem1TargetUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n := by
  intro _hcond U hasym
  exact hcore U hasym
theorem coreSimple_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Theorem1CoreSimple Aminus Aplus fminus fplus x0 uMinus uPlus T n →
      (∀ U, IsPaperNthApproxUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
        ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          ∃ u : ℝ → ℝ → ℝ,
            IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
              x0 uMinus uPlus T ε u ∧
            ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
              |u x t - U x t ε| < C * ε ^ (n + 1)) :=
  fun h => h
end Diplom
namespace Diplom
open scoped Topology
def C21OnB (f : ℝ → ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) s
def HasOneSidedXDerivsB (f : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) : Prop :=
  ∀ t, (∃ dl, HasDerivWithinAt (fun x => f x t) dl (Iio (x0 t)) (x0 t)) ∧
       (∃ dr, HasDerivWithinAt (fun x => f x t) dr (Ioi (x0 t)) (x0 t))
noncomputable def xDerivLeftB (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y => f y t) (Iio x) x
noncomputable def xDerivRightB (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y => f y t) (Ioi x) x
noncomputable def LinOpB (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * (uxx u x t - ut u x t) - a x t * ux u x t - b x t * u x t
noncomputable def NOpB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * (uxx w x t - ut w x t)
    - A (w x t) x t ε * ux w x t - f (w x t) x t ε
structure IsUpperSolutionB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (β : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T β
  continuous : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) OmegaBar
  c21 : C21OnB β (OmegaMinus x0 ∪ OmegaPlus x0)
  onesided : HasOneSidedXDerivsB β x0
  operator : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, NOpB A f ε β p.1 p.2 ≤ 0
  boundary : ∀ t, uMinus t ≤ β (-1) t ∧ uPlus t ≤ β 1 t
  jump : ∀ t, xDerivRightB β (x0 t) t - xDerivLeftB β (x0 t) t ≤ 0
structure IsLowerSolutionB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (α : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T α
  continuous : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) OmegaBar
  c21 : C21OnB α (OmegaMinus x0 ∪ OmegaPlus x0)
  onesided : HasOneSidedXDerivsB α x0
  operator : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, 0 ≤ NOpB A f ε α p.1 p.2
  boundary : ∀ t, α (-1) t ≤ uMinus t ∧ α 1 t ≤ uPlus t
  jump : ∀ t, 0 ≤ xDerivRightB α (x0 t) t - xDerivLeftB α (x0 t) t
structure IsOrderedBarrierPairB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (α β : ℝ → ℝ → ℝ) : Prop where
  lower : IsLowerSolutionB A f x0 uMinus uPlus T ε α
  upper : IsUpperSolutionB A f x0 uMinus uPlus T ε β
  ordered : ∀ p ∈ OmegaBar, α p.1 p.2 ≤ β p.1 p.2
theorem abs_sub_lt_of_squeezeB (u α β U : ℝ → ℝ → ℝ) (K : ℝ)
    (hαu : ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2)
    (huβ : ∀ p ∈ OmegaBar, u p.1 p.2 ≤ β p.1 p.2)
    (hα : ∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2| < K)
    (hβ : ∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2| < K) :
    ∀ p ∈ OmegaBar, |u p.1 p.2 - U p.1 p.2| < K := by
  intro p hp
  have h1 : α p.1 p.2 ≤ u p.1 p.2 := hαu p hp
  have h2 : u p.1 p.2 ≤ β p.1 p.2 := huβ p hp
  have h3 := hα p hp
  have h4 := hβ p hp
  rw [abs_lt] at h3 h4 ⊢
  obtain ⟨h3a, h3b⟩ := h3
  obtain ⟨h4a, h4b⟩ := h4
  constructor <;> linarith
def Theorem1CoreB (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₁,
    ∃ u α β : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      IsOrderedBarrierPairB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      (∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
      (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1)) ∧
      (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1))
theorem theorem1TargetUn2_of_coreB
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (hcore : ∀ U, Theorem1CoreB Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem1TargetUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n := by
  intro _hcond U _hasym
  obtain ⟨ε₁, hε₁, C, hC, hbody⟩ := hcore U
  refine ⟨ε₁, hε₁, C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, hu, _hpair, hsqueeze, hα, hβ⟩ := hbody ε hε
  refine ⟨u, hu, ?_⟩
  intro x hx t
  have hbar : (x, t) ∈ OmegaBar := ⟨hx, trivial⟩
  exact abs_sub_lt_of_squeezeB u α β (fun x t => U x t ε) (C * ε ^ (n + 1))
    (fun p hp => (hsqueeze p hp).1) (fun p hp => (hsqueeze p hp).2) hα hβ (x, t) hbar
end Diplom
namespace Diplom
open scoped Topology
noncomputable def bumpB (x : ℝ) : ℝ := 1 - x ^ 2
theorem bumpB_deriv (x : ℝ) : deriv bumpB x = -(2 * x) := by
  unfold bumpB
  rw [deriv_const_sub, deriv_fun_pow differentiableAt_id]
  norm_num
theorem bumpB_hasDerivAt (x : ℝ) : HasDerivAt bumpB (-(2 * x)) x := by
  have hd : DifferentiableAt ℝ bumpB x := by
    unfold bumpB
    fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  exact bumpB_deriv x
theorem bumpB_deriv2 (x : ℝ) : deriv (fun y => deriv bumpB y) x = -2 := by
  have hfun : (fun y => deriv bumpB y) = fun y => -(2 * y) := funext bumpB_deriv
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (-fun y : ℝ => 2 * y) (-2) x := h1.neg
  have hfun2 : (-fun y : ℝ => 2 * y) = fun y => -(2 * y) := by
    funext y
    simp
  rw [hfun2] at h2
  exact h2.deriv
theorem bumpB_bc : bumpB (-1) = 0 ∧ bumpB 1 = 0 := by
  constructor <;> simp [bumpB]
theorem bumpB_nonneg_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ bumpB x := by
  simp only [bumpB]
  nlinarith [hx.1, hx.2]
theorem bumpB_le_one (x : ℝ) : bumpB x ≤ 1 := by
  simp only [bumpB]
  nlinarith [sq_nonneg x]
theorem c21OnB_smul (c : ℝ) (x0 : ℝ → ℝ) :
    C21OnB (fun x _ => c * bumpB x) (OmegaMinus x0 ∪ OmegaPlus x0) := by
  unfold C21OnB bumpB
  fun_prop
theorem continuousOn_smul_bumpB (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => c * bumpB p.1) OmegaBar := by
  have hbump : Continuous (fun p : ℝ × ℝ => bumpB p.1) := by
    have hfun : (fun p : ℝ × ℝ => bumpB p.1) = fun p => 1 - p.1 ^ 2 := by
      funext p
      simp only [bumpB]
    rw [hfun]
    fun_prop
  exact (continuous_const.mul hbump).continuousOn
theorem hasOneSidedXDerivsB_smul_bump (c : ℝ) (x0 : ℝ → ℝ) :
    HasOneSidedXDerivsB (fun x _ => c * bumpB x) x0 := by
  intro t
  have hd : HasDerivAt (fun x => c * bumpB x) (c * (-(2 * x0 t))) (x0 t) :=
    (bumpB_hasDerivAt (x0 t)).const_mul c
  constructor
  · exact ⟨c * (-(2 * x0 t)), hd.hasDerivWithinAt (s := Set.Iio (x0 t))⟩
  · exact ⟨c * (-(2 * x0 t)), hd.hasDerivWithinAt (s := Set.Ioi (x0 t))⟩
theorem xDerivsB_smul_bump (c : ℝ) (x0 : ℝ → ℝ) (t : ℝ) :
    xDerivRightB (fun x _ => c * bumpB x) (x0 t) t = c * (-(2 * x0 t))
      ∧ xDerivLeftB (fun x _ => c * bumpB x) (x0 t) t = c * (-(2 * x0 t)) := by
  have hd : HasDerivAt (fun x => c * bumpB x) (c * (-(2 * x0 t))) (x0 t) :=
    (bumpB_hasDerivAt (x0 t)).const_mul c
  constructor
  · unfold xDerivRightB
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t))
  · unfold xDerivLeftB
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))
theorem smul_ux (c : ℝ) (y t : ℝ) : ux (fun x _ => c * bumpB x) y t = c * (-(2 * y)) := by
  unfold ux
  have hfun : (fun z : ℝ => (fun x _ => c * bumpB x) z t) = fun z => c * bumpB z := rfl
  rw [hfun]
  exact ((bumpB_hasDerivAt y).const_mul c).deriv
theorem smul_ut (c : ℝ) (x t : ℝ) : ut (fun x _ => c * bumpB x) x t = 0 := by
  unfold ut
  have hfun : (fun s : ℝ => (fun x _ => c * bumpB x) x s) = fun _ => c * bumpB x := rfl
  rw [hfun, deriv_const]
theorem smul_uxx (c : ℝ) (x t : ℝ) : uxx (fun x _ => c * bumpB x) x t = c * (-2) := by
  unfold uxx
  have hfun : (fun y => ux (fun x _ => c * bumpB x) y t) = fun y => c * (-(2 * y)) := by
    funext y
    exact smul_ux c y t
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
    have h := h1.neg
    have hfun2 : (-fun y : ℝ => 2 * y) = fun y => -(2 * y) := by
      funext y
      simp
    rw [hfun2] at h
    exact h
  have h3 : HasDerivAt (fun y => c * (-(2 * y))) (c * (-2)) x := h2.const_mul c
  exact h3.deriv
theorem smul_linOp (ε c x t : ℝ) :
    LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x _ => c * bumpB x) x t
      = -(c * (2 * ε)) := by
  unfold LinOpB
  rw [smul_uxx, smul_ut, smul_ux]
  ring
theorem NOpB_zero_zero_eq_LinOpB (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    NOpB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) ε u x t
      = LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u x t := by
  unfold NOpB LinOpB
  ring
theorem theorem1CoreB_zeroOp (x0 : ℝ → ℝ) (T : ℝ) :
    Theorem1CoreB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ)) := by
  have hP : pieced (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) x0
      = fun _ _ _ _ => (0 : ℝ) := by
    funext u x t e
    simp [pieced]
  refine ⟨1, one_pos, 2, two_pos, ?_⟩
  intro ε hε
  have hεpos : 0 < ε := hε.1
  refine ⟨(fun _ _ => (0 : ℝ)), (fun x _ => -ε * bumpB x),
    (fun x _ => ε * bumpB x), ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuous_const.continuousOn
    · unfold ContDiffOn; fun_prop
    · unfold ContDiffOn; fun_prop
    · unfold ContDiffOn; fun_prop
    · intro p hp
      simp [hP, ux, ut, uxx]
    · intro p hp
      simp [hP, ux, ut, uxx]
    · intro t; rfl
    · intro t; rfl
  ·
    refine ⟨?_, ?_, ?_⟩
    ·
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x t; rfl
      · exact continuousOn_smul_bumpB (-ε)
      · exact c21OnB_smul (-ε) x0
      · exact hasOneSidedXDerivsB_smul_bump (-ε) x0
      · intro p hp
        rw [hP, NOpB_zero_zero_eq_LinOpB, smul_linOp]
        nlinarith [hεpos]
      · intro t
        constructor
        · show -ε * bumpB (-1) ≤ (0 : ℝ)
          rw [bumpB_bc.1]; norm_num
        · show -ε * bumpB 1 ≤ (0 : ℝ)
          rw [bumpB_bc.2]; norm_num
      · intro t
        rw [(xDerivsB_smul_bump (-ε) x0 t).1, (xDerivsB_smul_bump (-ε) x0 t).2]
        norm_num
    ·
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x t; rfl
      · exact continuousOn_smul_bumpB ε
      · exact c21OnB_smul ε x0
      · exact hasOneSidedXDerivsB_smul_bump ε x0
      · intro p hp
        rw [hP, NOpB_zero_zero_eq_LinOpB, smul_linOp]
        nlinarith [hεpos]
      · intro t
        constructor
        · show (0 : ℝ) ≤ ε * bumpB (-1)
          rw [bumpB_bc.1]; norm_num
        · show (0 : ℝ) ≤ ε * bumpB 1
          rw [bumpB_bc.2]; norm_num
      · intro t
        rw [(xDerivsB_smul_bump ε x0 t).1, (xDerivsB_smul_bump ε x0 t).2]
        norm_num
    ·
      intro p hp
      have hnn : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
      show -ε * bumpB p.1 ≤ ε * bumpB p.1
      nlinarith
  ·
    intro p hp
    have hnn : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    constructor
    · show -ε * bumpB p.1 ≤ (0 : ℝ)
      nlinarith
    · show (0 : ℝ) ≤ ε * bumpB p.1
      nlinarith
  ·
    intro p hp
    have h1 : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    have h2 : bumpB p.1 ≤ 1 := bumpB_le_one p.1
    show |(-ε) * bumpB p.1 - (0 : ℝ)| < 2 * ε ^ (0 + 1)
    rw [pow_one, sub_zero]
    have hval : (-ε) * bumpB p.1 = -(ε * bumpB p.1) := by ring
    rw [hval, abs_neg, abs_of_nonneg (mul_nonneg hεpos.le h1)]
    nlinarith
  ·
    intro p hp
    have h1 : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    have h2 : bumpB p.1 ≤ 1 := bumpB_le_one p.1
    show |ε * bumpB p.1 - (0 : ℝ)| < 2 * ε ^ (0 + 1)
    rw [pow_one, sub_zero, abs_of_nonneg (mul_nonneg hεpos.le h1)]
    nlinarith
end Diplom
namespace Diplom
open scoped Topology
def IBRegionB : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < p.2}
structure IsIBSolutionB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2)
    {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ p.2}
  c21 : C21OnB v (IBRegionB ∩ (OmegaMinus x0 ∪ OmegaPlus x0))
  eq : ∀ p ∈ IBRegionB ∩ (OmegaMinus x0 ∪ OmegaPlus x0),
    ε * (uxx v p.1 p.2 - ut v p.1 p.2)
      = A (v p.1 p.2) p.1 p.2 ε * ux v p.1 p.2
        + f (v p.1 p.2) p.1 p.2 ε
  bc : ∀ t, 0 < t → v (-1) t = uMinus t ∧ v 1 t = uPlus t
  ic : ∀ x ∈ Icc (-1 : ℝ) 1, v x 0 = u0 x
def ConvergesUniformlyToB (v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ t₀, ∀ t ≥ t₀, ∀ x ∈ Icc (-1 : ℝ) 1, |v x t - w x t| < η
def Theorem2StatementB (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) → v = uε) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
def Theorem2StatementOnOmegaB (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem theorem2StatementB_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem2StatementB Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
theorem theorem2StatementOnOmegaB_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem2StatementOnOmegaB Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
end Diplom
namespace Diplom
open scoped Topology
def LocalUniquenessCoreOnOmegaB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2
def AttractionCoreB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (_U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
def BarrierPairCoreB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ α β : ℝ → ℝ → ℝ, IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β
def ConvergenceCoreB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∀ α β : ℝ → ℝ → ℝ, IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β →
    ∀ u0 : ℝ → ℝ,
      (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
      ∃ v : ℝ → ℝ → ℝ,
        IsIBSolutionB A f x0 uMinus uPlus u0 ε v ∧ ConvergesUniformlyToB v uε
theorem attractionCoreB_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpair : BarrierPairCoreB A f x0 uMinus uPlus T)
    (hconv : ConvergenceCoreB A f x0 uMinus uPlus T) :
    AttractionCoreB A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, hpair'⟩ := hpair
  obtain ⟨ε₂, hε₂, hconv'⟩ := hconv
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨α, β, hbar⟩ := hpair' ε hε₁' uε huε
  exact ⟨α, β, hbar, hconv' ε hε₂' uε huε α β hbar⟩
def Theorem2CoreOnOmegaB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem theorem2CoreOnOmegaB_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCoreOnOmegaB A f x0 uMinus uPlus T n U)
    (hattr : AttractionCoreB A f x0 uMinus uPlus T n U) :
    Theorem2CoreOnOmegaB A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, huniq'⟩ := huniq
  obtain ⟨ε₂, hε₂, hattr'⟩ := hattr
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε hnear
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  exact ⟨fun v hv hvn => huniq' ε hε₁' uε huε hnear v hv hvn,
    hattr' ε hε₂' uε huε⟩
theorem theorem2StatementOnOmegaB_of_core
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem2CoreOnOmegaB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmegaB Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := hcore
  exact ⟨ε₀, hε₀, hbody⟩
theorem theorem2StatementOnOmegaB_of_parts
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCoreOnOmegaB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U)
    (hpair : BarrierPairCoreB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T)
    (hconv : ConvergenceCoreB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T) :
    Theorem2StatementOnOmegaB Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  theorem2StatementOnOmegaB_of_core Aminus Aplus fminus fplus x0 uMinus uPlus T n U
    (theorem2CoreOnOmegaB_of_parts (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U huniq
      (attractionCoreB_of_parts (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T n U hpair hconv))
theorem theorem2StatementOnOmegaB_of_statementB
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2StatementB Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmegaB Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro hcond hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := h hcond hasym
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear
  obtain ⟨huniq, hattr⟩ := hbody ε hε uε huε hnear
  refine ⟨?_, hattr⟩
  intro v hv hvn p hp
  have heq : v = uε := huniq v hv hvn
  rw [heq]
end Diplom
namespace Diplom
open scoped Topology
theorem exists_orderedBarrierPairB_zeroOp (x0 : ℝ → ℝ) (T ε : ℝ) (hε : 0 < ε) :
    IsOrderedBarrierPairB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε
      (fun x _ => -ε * bumpB x) (fun x _ => ε * bumpB x) := by
  refine ⟨?_, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_smul_bumpB (-ε)
    · exact c21OnB_smul (-ε) x0
    · exact hasOneSidedXDerivsB_smul_bump (-ε) x0
    · intro p hp
      rw [NOpB_zero_zero_eq_LinOpB, smul_linOp]
      nlinarith [hε]
    · intro t
      constructor
      · show -ε * bumpB (-1) ≤ (0 : ℝ)
        rw [bumpB_bc.1]; norm_num
      · show -ε * bumpB 1 ≤ (0 : ℝ)
        rw [bumpB_bc.2]; norm_num
    · intro t
      rw [(xDerivsB_smul_bump (-ε) x0 t).1, (xDerivsB_smul_bump (-ε) x0 t).2]
      linarith
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_smul_bumpB ε
    · exact c21OnB_smul ε x0
    · exact hasOneSidedXDerivsB_smul_bump ε x0
    · intro p hp
      rw [NOpB_zero_zero_eq_LinOpB, smul_linOp]
      nlinarith [hε]
    · intro t
      constructor
      · show (0 : ℝ) ≤ ε * bumpB (-1)
        rw [bumpB_bc.1]; norm_num
      · show (0 : ℝ) ≤ ε * bumpB 1
        rw [bumpB_bc.2]; norm_num
    · intro t
      rw [(xDerivsB_smul_bump ε x0 t).1, (xDerivsB_smul_bump ε x0 t).2]
      linarith
  ·
    intro p hp
    have hnn : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    show -ε * bumpB p.1 ≤ ε * bumpB p.1
    nlinarith
theorem barrierPairCoreB_zeroOp (x0 : ℝ → ℝ) (T : ℝ) :
    BarrierPairCoreB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε uε _
  exact ⟨_, _, exists_orderedBarrierPairB_zeroOp x0 T ε hε.1⟩
def TwoDomainMaxPrincipleSplitB (a b : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ w, C21OnB w (OmegaMinus x0) → C21OnB w (OmegaPlus x0) → TPeriodic T w →
    ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar →
    (∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ OmegaMinus x0, LinOpB a b ε w p.1 p.2 ≤ 0) →
    (∀ p ∈ OmegaPlus x0, LinOpB a b ε w p.1 p.2 ≤ 0) →
    (∀ t, xDerivRightB w (x0 t) t - xDerivLeftB w (x0 t) t ≤ 0) →
    ∀ p ∈ Omega, 0 ≤ w p.1 p.2
theorem omegaMinus_isOpen_of_continuousB (x0 : ℝ → ℝ) (hx0 : Continuous x0) :
    IsOpen (OmegaMinus x0) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 - x0 p.2) :=
    continuous_fst.sub (hx0.comp continuous_snd)
  have heq : {p : ℝ × ℝ | p.1 < x0 p.2}
      = (fun p : ℝ × ℝ => p.1 - x0 p.2) ⁻¹' Set.Iio (0 : ℝ) := by
    ext p
    change p.1 < x0 p.2 ↔ p.1 - x0 p.2 < 0
    constructor <;> intro h <;> linarith
  refine IsOpen.inter ?_ (isOpen_Ioo.prod isOpen_univ)
  rw [heq]
  exact isOpen_Iio.preimage hcont
theorem omegaPlus_isOpen_of_continuousB (x0 : ℝ → ℝ) (hx0 : Continuous x0) :
    IsOpen (OmegaPlus x0) := by
  have hcont : Continuous (fun p : ℝ × ℝ => x0 p.2 - p.1) :=
    (hx0.comp continuous_snd).sub continuous_fst
  have heq : {p : ℝ × ℝ | x0 p.2 < p.1}
      = (fun p : ℝ × ℝ => x0 p.2 - p.1) ⁻¹' Set.Iio (0 : ℝ) := by
    ext p
    change x0 p.2 < p.1 ↔ x0 p.2 - p.1 < 0
    constructor <;> intro h <;> linarith
  refine IsOpen.inter ?_ (isOpen_Ioo.prod isOpen_univ)
  rw [heq]
  exact isOpen_Iio.preimage hcont
theorem jump_zero_of_contDiffOn_oneB {w : ℝ → ℝ → ℝ} {x0 : ℝ → ℝ} (t : ℝ)
    (hx0mem : x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hw1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) Omega) :
    xDerivRightB w (x0 t) t - xDerivLeftB w (x0 t) t = 0 := by
  have hp : ((x0 t), t) ∈ Omega := ⟨hx0mem, trivial⟩
  have hΩ : Omega ∈ 𝓝 (((x0 t), t)) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hCd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) ((x0 t), t) :=
    hw1.contDiffAt hΩ
  have hg : ContDiffAt ℝ 1 (fun y : ℝ => (y, t)) (x0 t) := by fun_prop
  have hsect : ContDiffAt ℝ 1 (fun y => w y t) (x0 t) := by
    have hfun : ((fun p : ℝ × ℝ => w p.1 p.2) ∘ fun y : ℝ => (y, t)) = fun y => w y t := by
      funext y
      rfl
    rw [← hfun]
    exact hCd.comp (x0 t) hg
  have hd : DifferentiableAt ℝ (fun y => w y t) (x0 t) :=
    hsect.differentiableAt (by norm_num)
  unfold xDerivRightB xDerivLeftB
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t)),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))]
  ring
theorem classical_linOp_zeroB {x0 : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T ε : ℝ}
    (hu : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε u) :
    ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 := by
  intro p hp
  have heq : ε * (uxx u p.1 p.2 - ut u p.1 p.2) = 0 := by
    rcases hp with h | h
    · have := hu.eq_minus p h
      simpa using this
    · have := hu.eq_plus p h
      simpa using this
  unfold LinOpB
  rw [heq]
  ring
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem ut_subB (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableAt ℝ (fun s => u x s) t)
    (hv : DifferentiableAt ℝ (fun s => v x s) t) :
    ut (fun x t => u x t - v x t) x t = ut u x t - ut v x t := by
  unfold ut
  exact deriv_fun_sub hu hv
theorem ux_subB (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableAt ℝ (fun y => u y t) x)
    (hv : DifferentiableAt ℝ (fun y => v y t) x) :
    ux (fun x t => u x t - v x t) x t = ux u x t - ux v x t := by
  unfold ux
  exact deriv_fun_sub hu hv
theorem contDiffAt_section_tB (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    ContDiffAt ℝ 2 (fun s => u x s) t := by
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => ((x : ℝ), s)) t := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun s : ℝ => ((x : ℝ), s)) = fun s => u x s := by
    funext s
    rfl
  rw [← hfun]
  exact h.comp t hg
theorem contDiffAt_section_xB (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    ContDiffAt ℝ 2 (fun y => u y t) x := by
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => (y, t)) x := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun y : ℝ => (y, t)) = fun y => u y t := by
    funext y
    rfl
  rw [← hfun]
  exact h.comp x hg
theorem ut_sub_of_contDiffAtB (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    ut (fun x t => u x t - v x t) x t = ut u x t - ut v x t := by
  have hu' : DifferentiableAt ℝ (fun s => u x s) t :=
    (contDiffAt_section_tB u hu).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun s => v x s) t :=
    (contDiffAt_section_tB v hv).differentiableAt (by norm_num)
  exact ut_subB u v x t hu' hv'
theorem ux_sub_of_contDiffAtB (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    ux (fun x t => u x t - v x t) x t = ux u x t - ux v x t := by
  have hu' : DifferentiableAt ℝ (fun y => u y t) x :=
    (contDiffAt_section_xB u hu).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun y => v y t) x :=
    (contDiffAt_section_xB v hv).differentiableAt (by norm_num)
  exact ux_subB u v x t hu' hv'
theorem uxx_sub_of_contDiffAtB (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    uxx (fun x t => u x t - v x t) x t = uxx u x t - uxx v x t := by
  have hu' : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_xB u hu
  have hv' : ContDiffAt ℝ 2 (fun y => v y t) x := contDiffAt_section_xB v hv
  have h := iteratedDeriv_sub (n := 2) (x := x) hu' hv'
  have key : ∀ (f : ℝ → ℝ) (y : ℝ),
      deriv (fun y' => deriv f y') y = iteratedDeriv 2 f y := by
    intro f y
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have e2 : uxx u x t = iteratedDeriv 2 (fun y => u y t) x := by
    unfold uxx ux
    exact key (fun y => u y t) x
  have e3 : uxx v x t = iteratedDeriv 2 (fun y => v y t) x := by
    unfold uxx ux
    exact key (fun y => v y t) x
  have e1 : uxx (fun x t => u x t - v x t) x t
      = iteratedDeriv 2 (fun y => (fun x t => u x t - v x t) y t) x := by
    unfold uxx ux
    exact key (fun y => (fun x t => u x t - v x t) y t) x
  rw [e1, e2, e3]
  have hfun : (fun y => (fun x t => u x t - v x t) y t)
      = (fun y => u y t - v y t) := by
    funext y
    rfl
  rw [hfun]
  exact h
theorem linOp_sub_of_contDiffAtB (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    LinOpB a b ε (fun x t => u x t - v x t) x t
      = LinOpB a b ε u x t - LinOpB a b ε v x t := by
  unfold LinOpB
  rw [ut_sub_of_contDiffAtB u v hu hv,
    uxx_sub_of_contDiffAtB u v hu hv,
    ux_sub_of_contDiffAtB u v hu hv]
  ring
theorem linOp_neg_of_contDiffAtB (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    LinOpB a b ε (fun x t => -u x t) x t = -LinOpB a b ε u x t := by
  unfold LinOpB
  have hu't : DifferentiableAt ℝ (fun s => u x s) t :=
    (contDiffAt_section_tB u hu).differentiableAt (by norm_num)
  have hu'x : DifferentiableAt ℝ (fun y => u y t) x :=
    (contDiffAt_section_xB u hu).differentiableAt (by norm_num)
  have hut : ut (fun x t => -u x t) x t = -ut u x t := by
    unfold ut
    rw [show (fun s : ℝ => (fun x t => -u x t) x s) = fun s => -u x s from rfl]
    exact (hu't.hasDerivAt.neg).deriv
  have hux : ux (fun x t => -u x t) x t = -ux u x t := by
    unfold ux
    rw [show (fun y : ℝ => (fun x t => -u x t) y t) = fun y => -u y t from rfl]
    exact (hu'x.hasDerivAt.neg).deriv
  have huxx : uxx (fun x t => -u x t) x t = -uxx u x t := by
    have hu' : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_xB u hu
    have h := iteratedDeriv_neg (2 : ℕ) (fun y => u y t) x
    have key : ∀ (f : ℝ → ℝ) (y : ℝ),
        deriv (fun y' => deriv f y') y = iteratedDeriv 2 f y := by
      intro f y
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have e2 : uxx (fun x t => -u x t) x t
        = iteratedDeriv 2 (fun y => -u y t) x := by
      unfold uxx ux
      exact key (fun y => -u y t) x
    have e3 : uxx u x t = iteratedDeriv 2 (fun y => u y t) x := by
      unfold uxx ux
      exact key (fun y => u y t) x
    rw [e2, e3]
    exact h
  rw [hut, hux, huxx]
  ring
theorem pointwiseUniqueOnOmega_zeroOpB (x0 : ℝ → ℝ) (T ε : ℝ)
    (hx0 : Continuous x0) (hx0mem : ∀ t, x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hMP : TwoDomainMaxPrincipleSplitB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε)
    (u v : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε u)
    (hv : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε v) :
    ∀ p ∈ Omega, v p.1 p.2 = u p.1 p.2 := by
  have hOpenM := omegaMinus_isOpen_of_continuousB x0 hx0
  have hOpenP := omegaPlus_isOpen_of_continuousB x0 hx0

  set w : ℝ → ℝ → ℝ := fun x t => u x t - v x t with hwdef

  have h21m : C21OnB w (OmegaMinus x0) := by
    unfold C21OnB
    exact hu.c2_minus.sub hv.c2_minus
  have h21p : C21OnB w (OmegaPlus x0) := by
    unfold C21OnB
    exact hu.c2_plus.sub hv.c2_plus
  have hper : TPeriodic T w := by
    intro x t
    have h1 := hu.periodic x t
    have h2 := hv.periodic x t
    simp only [hwdef]
    rw [h1, h2]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar := by
    have hbase : ContinuousOn
        ((fun p : ℝ × ℝ => u p.1 p.2) - (fun p : ℝ × ℝ => v p.1 p.2)) OmegaBar :=
      hu.continuous.sub hv.continuous
    exact ContinuousOn.congr hbase (fun p _ => by simp only [hwdef, Pi.sub_apply])
  have hbc0 : ∀ t, w (-1) t = 0 ∧ w 1 t = 0 := by
    intro t
    constructor
    · simp only [hwdef]
      rw [hu.bc_minus t, hv.bc_minus t]
      ring
    · simp only [hwdef]
      rw [hu.bc_plus t, hv.bc_plus t]
      ring
  have hbc : ∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t := by
    intro t
    constructor
    · rw [hbc0 t |>.1]
    · rw [hbc0 t |>.2]
  have hbcN : ∀ t, 0 ≤ (fun x t => -w x t) (-1) t ∧ 0 ≤ (fun x t => -w x t) 1 t := by
    intro t
    constructor
    · show 0 ≤ -w (-1) t
      rw [hbc0 t |>.1]
      norm_num
    · show 0 ≤ -w 1 t
      rw [hbc0 t |>.2]
      norm_num

  have hLm : ∀ p ∈ OmegaMinus x0, LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 ≤ 0 := by
    intro p hp
    have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
      hu.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
    have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
      hv.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
    have hsub := linOp_sub_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
    have hzU : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
      classical_linOp_zeroB (T := T) hu p (Or.inl hp)
    have hzV : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
      classical_linOp_zeroB (T := T) hv p (Or.inl hp)
    simp only [hwdef]
    rw [hsub, hzU, hzV]
    norm_num
  have hLp : ∀ p ∈ OmegaPlus x0, LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 ≤ 0 := by
    intro p hp
    have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
      hu.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
    have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
      hv.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
    have hsub := linOp_sub_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
    have hzU : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
      classical_linOp_zeroB (T := T) hu p (Or.inr hp)
    have hzV : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
      classical_linOp_zeroB (T := T) hv p (Or.inr hp)
    simp only [hwdef]
    rw [hsub, hzU, hzV]
    norm_num

  have hw1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) Omega := hu.c1.sub hv.c1
  have hjump : ∀ t, xDerivRightB w (x0 t) t - xDerivLeftB w (x0 t) t ≤ 0 := by
    intro t
    rw [jump_zero_of_contDiffOn_oneB t (hx0mem t) hw1]

  have hpos : ∀ p ∈ Omega, 0 ≤ w p.1 p.2 :=
    hMP w h21m h21p hper hcont hbc hLm hLp hjump

  have h21m' : C21OnB (fun x t => -w x t) (OmegaMinus x0) := by
    unfold C21OnB
    exact h21m.neg
  have h21p' : C21OnB (fun x t => -w x t) (OmegaPlus x0) := by
    unfold C21OnB
    exact h21p.neg
  have hper' : TPeriodic T (fun x t => -w x t) := by
    intro x t
    have h1 := hper x t
    simp only at h1 ⊢
    rw [h1]
  have hcont' : ContinuousOn (fun p : ℝ × ℝ => (fun x t => -w x t) p.1 p.2) OmegaBar :=
    hcont.neg
  have hLm' : ∀ p ∈ OmegaMinus x0,
      LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x t => -w x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hwAt : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => w q.1 q.2) (p.1, p.2) :=
      h21m.contDiffAt (hOpenM.mem_nhds hp)
    have h := linOp_neg_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w hwAt
    have hz : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by
      have hle := hLm p hp
      have hle0 : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by

        have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
          hu.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
        have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
          hv.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
        have hsub := linOp_sub_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
        have hzU : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
          classical_linOp_zeroB (T := T) hu p (Or.inl hp)
        have hzV : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
          classical_linOp_zeroB (T := T) hv p (Or.inl hp)
        simp only [hwdef]
        rw [hsub, hzU, hzV]
        norm_num
      exact hle0
    rw [h, hz]
    norm_num
  have hLp' : ∀ p ∈ OmegaPlus x0,
      LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x t => -w x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hwAt : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => w q.1 q.2) (p.1, p.2) :=
      h21p.contDiffAt (hOpenP.mem_nhds hp)
    have h := linOp_neg_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w hwAt
    have hz : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by
      have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
        hu.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
      have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
        hv.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
      have hsub := linOp_sub_of_contDiffAtB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
      have hzU : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
        classical_linOp_zeroB (T := T) hu p (Or.inr hp)
      have hzV : LinOpB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
        classical_linOp_zeroB (T := T) hv p (Or.inr hp)
      simp only [hwdef]
      rw [hsub, hzU, hzV]
      norm_num
    rw [h, hz]
    norm_num
  have hw1' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (fun x t => -w x t) p.1 p.2) Omega := by
    simpa using hw1.neg
  have hjump' : ∀ t, xDerivRightB (fun x t => -w x t) (x0 t) t
      - xDerivLeftB (fun x t => -w x t) (x0 t) t ≤ 0 := by
    intro t
    rw [jump_zero_of_contDiffOn_oneB t (hx0mem t) hw1']
  have hneg : ∀ p ∈ Omega, 0 ≤ (fun x t => -w x t) p.1 p.2 :=
    hMP (fun x t => -w x t) h21m' h21p' hper' hcont' hbcN hLm' hLp' hjump'

  intro p hp
  have h1 : 0 ≤ w p.1 p.2 := hpos p hp
  have h2 : 0 ≤ -w p.1 p.2 := hneg p hp
  have hz : w p.1 p.2 = 0 := by linarith
  simp only [hwdef] at hz
  linarith
theorem localUniquenessCoreOnOmegaB_zeroOp_of_MP (x0 : ℝ → ℝ) (T : ℝ)
    (hx0 : Continuous x0) (hx0mem : ∀ t, x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hMP : ∀ ε, ε ∈ Ioo (0 : ℝ) 1 →
      TwoDomainMaxPrincipleSplitB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε) :
    LocalUniquenessCoreOnOmegaB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε uε huε _hnear v hv _hvn
  exact pointwiseUniqueOnOmega_zeroOpB x0 T ε hx0 hx0mem (hMP ε hε) uε v huε hv
theorem theorem2CoreOnOmegaB_zeroOp_of_convergence (x0 : ℝ → ℝ) (T : ℝ)
    (hx0 : Continuous x0) (hx0mem : ∀ t, x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hMP : ∀ ε, ε ∈ Ioo (0 : ℝ) 1 →
      TwoDomainMaxPrincipleSplitB (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε)
    (hconv : ConvergenceCoreB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T) :
    Theorem2CoreOnOmegaB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ)) :=
  theorem2CoreOnOmegaB_of_parts (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
    x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ))
    (localUniquenessCoreOnOmegaB_zeroOp_of_MP x0 T hx0 hx0mem hMP)
    (attractionCoreB_of_parts (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ))
      (barrierPairCoreB_zeroOp x0 T) hconv)
end Diplom
namespace Diplom
open scoped Topology
theorem exists_orderedBarrierPairB_zeroOp_pow (x0 : ℝ → ℝ) (T ε : ℝ) (n : ℕ)
    (hε : 0 < ε) :
    IsOrderedBarrierPairB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε
      (fun x _ => -(ε ^ (n + 1)) * bumpB x) (fun x _ => ε ^ (n + 1) * bumpB x) := by
  have hc : 0 < ε ^ (n + 1) := pow_pos hε _
  refine ⟨?_, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_smul_bumpB (-(ε ^ (n + 1)))
    · exact c21OnB_smul (-(ε ^ (n + 1))) x0
    · exact hasOneSidedXDerivsB_smul_bump (-(ε ^ (n + 1))) x0
    · intro p hp
      rw [NOpB_zero_zero_eq_LinOpB, smul_linOp]
      nlinarith [hε, hc]
    · intro t
      constructor
      · show -(ε ^ (n + 1)) * bumpB (-1) ≤ (0 : ℝ)
        rw [bumpB_bc.1]; norm_num
      · show -(ε ^ (n + 1)) * bumpB 1 ≤ (0 : ℝ)
        rw [bumpB_bc.2]; norm_num
    · intro t
      rw [(xDerivsB_smul_bump (-(ε ^ (n + 1))) x0 t).1,
        (xDerivsB_smul_bump (-(ε ^ (n + 1))) x0 t).2]
      linarith
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_smul_bumpB (ε ^ (n + 1))
    · exact c21OnB_smul (ε ^ (n + 1)) x0
    · exact hasOneSidedXDerivsB_smul_bump (ε ^ (n + 1)) x0
    · intro p hp
      rw [NOpB_zero_zero_eq_LinOpB, smul_linOp]
      nlinarith [hε, hc]
    · intro t
      constructor
      · show (0 : ℝ) ≤ ε ^ (n + 1) * bumpB (-1)
        rw [bumpB_bc.1]; norm_num
      · show (0 : ℝ) ≤ ε ^ (n + 1) * bumpB 1
        rw [bumpB_bc.2]; norm_num
    · intro t
      rw [(xDerivsB_smul_bump (ε ^ (n + 1)) x0 t).1,
        (xDerivsB_smul_bump (ε ^ (n + 1)) x0 t).2]
      linarith
  ·
    intro p hp
    have hnn : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    show -(ε ^ (n + 1)) * bumpB p.1 ≤ ε ^ (n + 1) * bumpB p.1
    nlinarith [hc, hnn]
theorem theorem1CoreB_zeroOp_gen (x0 : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Theorem1CoreB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T n (fun _ _ _ => (0 : ℝ)) := by
  have hP : pieced (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) x0
      = fun _ _ _ _ => (0 : ℝ) := by
    funext u x t e
    simp [pieced]
  refine ⟨1, one_pos, 2, two_pos, ?_⟩
  intro ε hε
  have hεpos : 0 < ε := hε.1
  have hc : 0 < ε ^ (n + 1) := pow_pos hεpos _
  refine ⟨(fun _ _ => (0 : ℝ)), (fun x _ => -(ε ^ (n + 1)) * bumpB x),
    (fun x _ => ε ^ (n + 1) * bumpB x), ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuous_const.continuousOn
    · unfold ContDiffOn; fun_prop
    · unfold ContDiffOn; fun_prop
    · unfold ContDiffOn; fun_prop
    · intro p hp
      simp [hP, ux, ut, uxx]
    · intro p hp
      simp [hP, ux, ut, uxx]
    · intro t; rfl
    · intro t; rfl
  ·
    rw [hP]
    exact exists_orderedBarrierPairB_zeroOp_pow x0 T ε n hεpos
  ·
    intro p hp
    have hnn : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    constructor
    · show -(ε ^ (n + 1)) * bumpB p.1 ≤ (0 : ℝ)
      nlinarith [hc, hnn]
    · show (0 : ℝ) ≤ ε ^ (n + 1) * bumpB p.1
      nlinarith [hc, hnn]
  ·
    intro p hp
    have h1 : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    have h2 : bumpB p.1 ≤ 1 := bumpB_le_one p.1
    show |(-(ε ^ (n + 1))) * bumpB p.1 - (0 : ℝ)| < 2 * ε ^ (n + 1)
    rw [sub_zero]
    have hval : (-(ε ^ (n + 1))) * bumpB p.1 = -((ε ^ (n + 1)) * bumpB p.1) := by ring
    rw [hval, abs_neg, abs_of_nonneg (mul_nonneg hc.le h1)]
    nlinarith [hc, h2]
  ·
    intro p hp
    have h1 : 0 ≤ bumpB p.1 := bumpB_nonneg_Icc hp.1
    have h2 : bumpB p.1 ≤ 1 := bumpB_le_one p.1
    show |ε ^ (n + 1) * bumpB p.1 - (0 : ℝ)| < 2 * ε ^ (n + 1)
    rw [sub_zero, abs_of_nonneg (mul_nonneg hc.le h1)]
    nlinarith [hc, h2]
theorem theorem1CoreB_zeroOp_one (x0 : ℝ → ℝ) (T : ℝ) :
    Theorem1CoreB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 1 (fun _ _ _ => (0 : ℝ)) :=
  theorem1CoreB_zeroOp_gen x0 T 1
end Diplom
namespace Diplom
open scoped Topology
def HasPaperBarrierShape (U : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (n : ℕ) (d : ℝ)
    (α β : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ d ∧
  (∀ p ∈ OmegaBar, α p.1 p.2 = U p.1 p.2 ε - ε ^ (n + 1) * d * bumpB p.1) ∧
  (∀ p ∈ OmegaBar, β p.1 p.2 = U p.1 p.2 ε + ε ^ (n + 1) * d * bumpB p.1)
def BarrierPairPaperB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ d : ℝ, 0 ≤ d ∧ ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β ∧
      HasPaperBarrierShape U ε n d α β
theorem barrierPairPaperB_zeroOp_one (x0 : ℝ → ℝ) (T : ℝ) :
    BarrierPairPaperB (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 1 (fun _ _ _ => (0 : ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε uε _
  have hεpos : 0 < ε := hε.1
  refine ⟨1, zero_le_one, (fun x _ => -(ε ^ (1 + 1)) * bumpB x),
    (fun x _ => ε ^ (1 + 1) * bumpB x), ?_, ?_⟩
  · exact exists_orderedBarrierPairB_zeroOp_pow x0 T ε 1 hεpos
  · refine ⟨zero_le_one, ?_, ?_⟩
    · intro p hp
      show -(ε ^ (1 + 1)) * bumpB p.1
        = (0 : ℝ) - ε ^ (1 + 1) * 1 * bumpB p.1
      ring
    · intro p hp
      show ε ^ (1 + 1) * bumpB p.1
        = (0 : ℝ) + ε ^ (1 + 1) * 1 * bumpB p.1
      ring
def AttractionCorePaperB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ d : ℝ, 0 ≤ d ∧ ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB A f x0 uMinus uPlus T ε α β ∧
      HasPaperBarrierShape U ε n d α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem attractionCorePaperB_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpair : BarrierPairPaperB A f x0 uMinus uPlus T n U)
    (hconv : ConvergenceCoreB A f x0 uMinus uPlus T) :
    AttractionCorePaperB A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, hpair'⟩ := hpair
  obtain ⟨ε₂, hε₂, hconv'⟩ := hconv
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨d, hd, α, β, hbar, hshape⟩ := hpair' ε hε₁' uε huε
  exact ⟨d, hd, α, β, hbar, hshape, hconv' ε hε₂' uε huε α β hbar⟩
theorem attractionCoreB_of_paperB (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : AttractionCorePaperB A f x0 uMinus uPlus T n U) :
    AttractionCoreB A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₀, hε₀, hbody⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε
  obtain ⟨_d, _hd, α, β, hbar, _hshape, hconv⟩ := hbody ε hε uε huε
  exact ⟨α, β, hbar, hconv⟩
def Theorem2StatementOnOmegaPaperB (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ d : ℝ, 0 ≤ d ∧ ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPairB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      HasPaperBarrierShape U ε n d α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionB (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem theorem2StatementOnOmegaB_of_paper
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2StatementOnOmegaPaperB Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmegaB Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro hcond hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := h hcond hasym
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear
  obtain ⟨huniq, _d, _hd, α, β, hbar, _hshape, hconv⟩ := hbody ε hε uε huε hnear
  exact ⟨huniq, α, β, hbar, hconv⟩
end Diplom
namespace DiplomP6x
open Filter Topology
open scoped Topology
noncomputable def bvpSol (ε x : ℝ) : ℝ :=
  (Real.exp ((-(1 / ε)) * x) - Real.exp (-(2 / ε)) * Real.exp ((1 / ε) * x))
    / (1 - Real.exp (-(2 / ε)))
noncomputable def layerApprox (ε x : ℝ) : ℝ := Real.exp ((-(1 / ε)) * x)
theorem layerApprox_zero (ε : ℝ) : layerApprox ε 0 = 1 := by
  unfold layerApprox
  simp
theorem layerApprox_pos (ε x : ℝ) : 0 < layerApprox ε x := by
  unfold layerApprox
  exact Real.exp_pos _
theorem bvpSol_denom_ne (ε : ℝ) (hε : 0 < ε) :
    1 - Real.exp (-(2 / ε)) ≠ 0 := by
  have hlt : Real.exp (-(2 / ε)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 2 / ε := by positivity
    linarith
  linarith
theorem bvpSol_zero (ε : ℝ) (hε : 0 < ε) : bvpSol ε 0 = 1 := by
  unfold bvpSol
  have hlt : Real.exp (-(2 / ε)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 2 / ε := by positivity
    linarith
  have hD : 1 - Real.exp (-(2 / ε)) ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp
theorem bvpSol_one (ε : ℝ) (hε : 0 < ε) : bvpSol ε 1 = 0 := by
  unfold bvpSol
  rw [show (-(1 / ε)) * 1 = -(1 / ε) by ring, show (1 / ε) * 1 = (1 / ε) by ring]
  have hmul : Real.exp (-(2 / ε)) * Real.exp (1 / ε) = Real.exp (-(1 / ε)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hmul]
  have hD : (1 - Real.exp (-(2 / ε))) ≠ 0 := bvpSol_denom_ne ε hε
  field_simp
  ring
theorem exp_lin_deriv (c x : ℝ) :
    deriv (fun x : ℝ => Real.exp (c * x)) x = c * Real.exp (c * x) := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (c * x)) (c * Real.exp (c * x)) x := by
    have := ((hasDerivAt_id x).const_mul c).exp
    simpa [mul_comm] using this
  exact h.deriv
theorem bvpSol_ode (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    ε ^ 2 * deriv (deriv (bvpSol ε)) x = bvpSol ε x := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hD : (1 - Real.exp (-(2 / ε))) ≠ 0 := bvpSol_denom_ne ε hε
  have hE1 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => Real.exp ((-(1 / ε)) * x))
      ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y)) y := by
    intro y
    have h := ((hasDerivAt_id y).const_mul (-(1 / ε))).exp
    simpa [mul_comm] using h
  have hE2 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => Real.exp ((1 / ε) * x))
      ((1 / ε) * Real.exp ((1 / ε) * y)) y := by
    intro y
    have h := ((hasDerivAt_id y).const_mul (1 / ε)).exp
    simpa [mul_comm] using h
  have hd1 : deriv (bvpSol ε)
      = fun y => ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y)
          - Real.exp (-(2 / ε)) * ((1 / ε) * Real.exp ((1 / ε) * y)))
        / (1 - Real.exp (-(2 / ε))) := by
    funext y
    have hsub : HasDerivAt (fun x : ℝ => Real.exp ((-(1 / ε)) * x)
        - Real.exp (-(2 / ε)) * Real.exp ((1 / ε) * x))
        ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y)
          - Real.exp (-(2 / ε)) * ((1 / ε) * Real.exp ((1 / ε) * y))) y :=
      (hE1 y).sub ((hE2 y).const_mul (Real.exp (-(2 / ε))))
    have hdiv := hsub.div_const (1 - Real.exp (-(2 / ε)))
    have hfun : bvpSol ε = fun x => (Real.exp ((-(1 / ε)) * x)
        - Real.exp (-(2 / ε)) * Real.exp ((1 / ε) * x)) / (1 - Real.exp (-(2 / ε))) := rfl
    rw [hfun]
    exact hdiv.deriv
  have hd2 : deriv (deriv (bvpSol ε))
      = fun y => ((-(1 / ε)) * ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y))
          - Real.exp (-(2 / ε)) * ((1 / ε) * ((1 / ε) * Real.exp ((1 / ε) * y))))
        / (1 - Real.exp (-(2 / ε))) := by
    rw [hd1]
    funext y
    have hA : HasDerivAt (fun x : ℝ => (-(1 / ε)) * Real.exp ((-(1 / ε)) * x))
        ((-(1 / ε)) * ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y))) y :=
      (hE1 y).const_mul (-(1 / ε))
    have hB : HasDerivAt (fun x : ℝ => Real.exp (-(2 / ε)) * ((1 / ε) * Real.exp ((1 / ε) * x)))
        (Real.exp (-(2 / ε)) * ((1 / ε) * ((1 / ε) * Real.exp ((1 / ε) * y)))) y :=
      ((hE2 y).const_mul (1 / ε)).const_mul (Real.exp (-(2 / ε)))
    have hsub : HasDerivAt (fun x : ℝ => (-(1 / ε)) * Real.exp ((-(1 / ε)) * x)
        - Real.exp (-(2 / ε)) * ((1 / ε) * Real.exp ((1 / ε) * x)))
        ((-(1 / ε)) * ((-(1 / ε)) * Real.exp ((-(1 / ε)) * y))
          - Real.exp (-(2 / ε)) * ((1 / ε) * ((1 / ε) * Real.exp ((1 / ε) * y)))) y := hA.sub hB
    have hdiv := hsub.div_const (1 - Real.exp (-(2 / ε)))
    exact hdiv.deriv
  rw [hd2]
  unfold bvpSol
  field_simp [hD, hε0]
theorem bvpSol_sub_layer (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    bvpSol ε x - layerApprox ε x
      = Real.exp (-(2 / ε)) * (layerApprox ε x - Real.exp ((1 / ε) * x))
        / (1 - Real.exp (-(2 / ε))) := by
  unfold bvpSol layerApprox
  have hD : (1 - Real.exp (-(2 / ε))) ≠ 0 := bvpSol_denom_ne ε hε
  field_simp [hD]
  ring
theorem bvpSol_layer_approx (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |bvpSol ε x - layerApprox ε x| ≤ 4 * (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1) := by
  have hFpos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1) ≤ 1 / 2 := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hpow : Tendsto (fun ε : ℝ => ε ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (n + 1))) :=
      hid.pow (n + 1)
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    rw [h0] at hpow
    have hc : Tendsto (fun ε : ℝ => (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := hpow.const_mul ((Nat.factorial (n + 1) : ℝ))
      simpa using this
    exact hc.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε h2 hmem
  intro x hx
  have hε : 0 < ε := hmem
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hpos1 : 0 < 1 / ε := by positivity

  have htw : (2 : ℝ) / ε = 2 * (1 / ε) := by ring
  have hexp_le : Real.exp (-(2 / ε)) ≤ (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1) := by
    refine le_trans ?_ (exp_neg_inv_le_factorial_mul (n + 1) ε hε)
    apply Real.exp_le_exp.mpr
    rw [htw]
    nlinarith [hpos1]
  have hDge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(2 / ε)) := by linarith
  have hDpos : 0 < 1 - Real.exp (-(2 / ε)) := by linarith
  rw [bvpSol_sub_layer ε hε x]

  have hLle : layerApprox ε x ≤ Real.exp ((1 / ε) * x) := by
    unfold layerApprox
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hx0 hpos1.le
    linarith
  have hdiff : 0 ≤ Real.exp ((1 / ε) * x) - layerApprox ε x := by linarith
  have habs : |Real.exp (-(2 / ε)) * (layerApprox ε x - Real.exp ((1 / ε) * x))
        / (1 - Real.exp (-(2 / ε)))|
      = Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)
        / (1 - Real.exp (-(2 / ε))) := by
    rw [abs_div, abs_of_pos hDpos]
    have hneg : Real.exp (-(2 / ε)) * (layerApprox ε x - Real.exp ((1 / ε) * x))
        = -(Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)) := by ring
    rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hdiff)]
  rw [habs]

  have hE2le : Real.exp (-(2 / ε)) * Real.exp ((1 / ε) * x) ≤ Real.exp (-(1 / ε)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [htw]
    have hxle : (1 / ε) * x ≤ 1 / ε := by
      simpa using mul_le_mul_of_nonneg_left hx1 hpos1.le
    nlinarith [hxle]
  have hnum : Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)
      ≤ Real.exp (-(1 / ε)) := by
    have hLpos : 0 < layerApprox ε x := layerApprox_pos ε x
    have hle : Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)
        ≤ Real.exp (-(2 / ε)) * Real.exp ((1 / ε) * x) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    exact le_trans hle hE2le

  have hquot : Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)
        / (1 - Real.exp (-(2 / ε))) ≤ 2 * ((Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1)) := by
    have hdiv1 : Real.exp (-(2 / ε)) * (Real.exp ((1 / ε) * x) - layerApprox ε x)
          / (1 - Real.exp (-(2 / ε)))
        ≤ Real.exp (-(1 / ε)) / (1 - Real.exp (-(2 / ε))) :=
      div_le_div_of_nonneg_right hnum hDpos.le
    have hinv : 1 / (1 - Real.exp (-(2 / ε))) ≤ 2 := by
      have h2 : 1 / (1 - Real.exp (-(2 / ε))) ≤ 1 / (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hDge
      have h3 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      linarith [h2, h3.le]
    have hexp_le' : Real.exp (-(1 / ε)) ≤ (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1) :=
      exp_neg_inv_le_factorial_mul (n + 1) ε hε
    have hnonneg : 0 ≤ Real.exp (-(1 / ε)) := (Real.exp_pos _).le
    have hstep : Real.exp (-(1 / ε)) / (1 - Real.exp (-(2 / ε)))
        ≤ ((Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1)) * 2 := by
      calc Real.exp (-(1 / ε)) / (1 - Real.exp (-(2 / ε)))
          = Real.exp (-(1 / ε)) * (1 / (1 - Real.exp (-(2 / ε)))) := by ring
        _ ≤ ((Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1)) * 2 := by
            apply mul_le_mul hexp_le' hinv (div_pos zero_lt_one hDpos).le
              (mul_nonneg hFpos.le (pow_pos hε _).le)
    linarith [hdiv1, hstep]

  have hfour : 2 * ((Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1))
      ≤ 4 * (Nat.factorial (n + 1) : ℝ) * ε ^ (n + 1) := by
    nlinarith [pow_pos hε (n + 1), hFpos]
  linarith [hquot, hfour]
def Theorem1Instance1D (n : ℕ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |bvpSol ε x - layerApprox ε x| < C * ε ^ (n + 1)
theorem theorem1Instance1D_bvp (n : ℕ) : Theorem1Instance1D n := by
  have h := bvpSol_layer_approx n
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at h
  obtain ⟨ε₀, hε₀, hb⟩ := h
  have hFpos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  refine ⟨ε₀, hε₀, 4 * (Nat.factorial (n + 1) : ℝ) + 1, by positivity, ?_⟩
  intro ε hε x hx
  have h1 := hb (x := ε) hε x hx
  have hpos : 0 < ε ^ (n + 1) := pow_pos hε.1 _
  nlinarith
end DiplomP6x
namespace DiplomP6y
open Filter Topology
open scoped Topology
noncomputable def orbit (lam phi y0 t : ℝ) : ℝ := phi + (y0 - phi) * Real.exp (-lam * t)
theorem orbit_init (lam phi y0 : ℝ) : orbit lam phi y0 0 = y0 := by
  unfold orbit
  simp
theorem exp_neg_mul_deriv (lam t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam)) t := by
  have hlin : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  exact hlin.exp
theorem orbit_ode (lam phi y0 : ℝ) (t : ℝ) :
    HasDerivAt (orbit lam phi y0) (-lam * (orbit lam phi y0 t - phi)) t := by
  have h := (exp_neg_mul_deriv lam t).const_mul (y0 - phi)
  have hsum := h.const_add phi
  have hfun : orbit lam phi y0 = fun t : ℝ => phi + (y0 - phi) * Real.exp (-lam * t) := rfl
  rw [hfun]
  convert hsum using 1
  ring
theorem orbit_sub_phi (lam phi y0 t : ℝ) :
    orbit lam phi y0 t - phi = (y0 - phi) * Real.exp (-lam * t) := by
  unfold orbit
  ring
theorem orbit_tendsto (lam phi y0 : ℝ) (hlam : 0 < lam) :
    Tendsto (fun t => orbit lam phi y0 t) atTop (𝓝 phi) := by
  have hlin : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hlam).mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa [Function.comp_def, neg_mul, mul_comm] using hcomp
  have h2 : Tendsto (fun t : ℝ => (y0 - phi) * Real.exp (-lam * t)) atTop (𝓝 ((y0 - phi) * 0)) :=
    hexp.const_mul (y0 - phi)
  have h3 : Tendsto (fun t : ℝ => phi + (y0 - phi) * Real.exp (-lam * t)) atTop
      (𝓝 (phi + (y0 - phi) * 0)) := tendsto_const_nhds.add h2
  have hfun : orbit lam phi y0 = fun t : ℝ => phi + (y0 - phi) * Real.exp (-lam * t) := rfl
  rw [hfun]
  simpa using h3
theorem ode_unique (lam phi : ℝ) (hlam : lam ≠ 0)
    (y z : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (-lam * (y t - phi)) t)
    (hz : ∀ t, HasDerivAt z (-lam * (z t - phi)) t)
    (h0 : y 0 = z 0) : ∀ t : ℝ, 0 ≤ t → y t = z t := by
  set v : ℝ → ℝ := fun t => y t - z t with hv
  have hv_deriv : ∀ t, HasDerivAt v (-lam * v t) t := by
    intro t
    have hsub := (hy t).sub (hz t)
    have hval : -lam * (y t - phi) - -lam * (z t - phi) = -lam * v t := by
      simp [hv]
      ring
    rw [hval] at hsub
    exact hsub
  have hw_deriv : ∀ t, deriv (fun t : ℝ => Real.exp (lam * t) * v t) t = 0 := by
    intro t
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (lam * t)) (Real.exp (lam * t) * lam) t := by
      have hlin : HasDerivAt (fun t : ℝ => lam * t) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      exact hlin.exp
    have h := hexp.mul (hv_deriv t)
    have hval : Real.exp (lam * t) * lam * v t + Real.exp (lam * t) * (-lam * v t) = 0 := by ring
    have h' : deriv (fun t : ℝ => Real.exp (lam * t) * v t) t
        = Real.exp (lam * t) * lam * v t + Real.exp (lam * t) * (-lam * v t) := by
      convert h.deriv using 1
    rw [h', hval]
  intro t ht
  have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) t,
      DifferentiableAt ℝ (fun s : ℝ => Real.exp (lam * s) * v s) x := by
    intro x _
    have hexp : DifferentiableAt ℝ (fun s : ℝ => Real.exp (lam * s)) x := by fun_prop
    exact hexp.mul (hv_deriv x).differentiableAt
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) t) := convex_Icc 0 t
  have hineq := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) t)
    (f := fun s : ℝ => Real.exp (lam * s) * v s) (x := 0) (y := t) (C := 0)
    hdiff (fun x hx => by rw [hw_deriv x]; simp) hconv ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have hzero : ‖Real.exp (lam * t) * v t - Real.exp (lam * 0) * v 0‖ = 0 := by
    have hle : ‖Real.exp (lam * t) * v t - Real.exp (lam * 0) * v 0‖ ≤ 0 := by
      simpa using hineq
    exact le_antisymm hle (norm_nonneg _)
  rw [norm_eq_zero] at hzero
  have hw0 : v 0 = 0 := by
    simp [hv, h0]
  have hzero' : Real.exp (lam * t) * v t = 0 := by
    have h1 : Real.exp (lam * 0) = (1 : ℝ) := by simp
    rw [h1, one_mul, hw0, sub_zero] at hzero
    exact hzero
  have hexp_ne : Real.exp (lam * t) ≠ 0 := (Real.exp_pos _).ne'
  have hvz : v t = 0 := by
    rcases mul_eq_zero.mp hzero' with h | h
    · exact absurd h hexp_ne
    · exact h
  simp only [hv] at hvz
  linarith
theorem eq_orbit_of_solution (lam phi : ℝ) (hlam : lam ≠ 0)
    (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (-lam * (y t - phi)) t) :
    ∀ t : ℝ, 0 ≤ t → y t = orbit lam phi (y 0) t := by
  have h0 : y 0 = orbit lam phi (y 0) 0 := by
    rw [orbit_init]
  exact ode_unique lam phi hlam y (orbit lam phi (y 0)) hy (orbit_ode lam phi (y 0)) h0
def IsPeriodicT (T : ℝ) (u : ℝ → ℝ) : Prop := ∀ t, u (t + T) = u t
theorem periodic_solution_const (lam phi T : ℝ) (hlam : 0 < lam) (hT : 0 < T)
    (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (-lam * (y t - phi)) t)
    (hper : IsPeriodicT T y) : ∀ t : ℝ, 0 ≤ t → y t = phi := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hy_eq : ∀ t : ℝ, 0 ≤ t → y t = orbit lam phi (y 0) t :=
    eq_orbit_of_solution lam phi hlam0 y hy
  have hT0 : y T = y 0 := by
    simpa using hper 0
  have hy_T : y T = orbit lam phi (y 0) T := hy_eq T hT.le
  have h1 : phi + (y 0 - phi) * Real.exp (-lam * T) = y 0 := by
    have h2 : y T = phi + (y 0 - phi) * Real.exp (-lam * T) := hy_T
    rw [hT0] at h2
    linarith
  have hkey : (y 0 - phi) * Real.exp (-lam * T) = (y 0 - phi) * 1 := by linarith
  have hexp_lt : Real.exp (-lam * T) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hexp_ne : Real.exp (-lam * T) ≠ 1 := ne_of_lt hexp_lt
  have hy0 : y 0 = phi := by
    have hzero : (y 0 - phi) * (Real.exp (-lam * T) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h | h
    · linarith
    · exact absurd (by linarith : Real.exp (-lam * T) = 1) hexp_ne
  intro t ht
  rw [hy_eq t ht, hy0]
  unfold orbit
  ring
structure AttractionRegion2 (lam phi alpha beta : ℝ) where
  lt_left : alpha < phi
  lt_right : phi < beta
  attracts : ∀ y0 ∈ Set.Ioo alpha beta, ∃ Y : ℝ → ℝ,
    Y 0 = y0 ∧ (∀ t, HasDerivAt Y (-lam * (Y t - phi)) t) ∧ Tendsto Y atTop (𝓝 phi)
theorem attractionRegion2 (lam phi alpha beta : ℝ) (hlam : 0 < lam)
    (hα : alpha < phi) (hβ : phi < beta) : AttractionRegion2 lam phi alpha beta where
  lt_left := hα
  lt_right := hβ
  attracts := fun y0 _ =>
    ⟨orbit lam phi y0, orbit_init lam phi y0, orbit_ode lam phi y0, orbit_tendsto lam phi y0 hlam⟩
def Theorem2Instance1D (lam phi alpha beta : ℝ) : Prop :=
  (∀ y z : ℝ → ℝ,
      (∀ t, HasDerivAt y (-lam * (y t - phi)) t) →
      (∀ t, HasDerivAt z (-lam * (z t - phi)) t) →
      y 0 = z 0 → ∀ t, 0 ≤ t → y t = z t) ∧
  (∀ T, 0 < T → ∀ y : ℝ → ℝ,
      (∀ t, HasDerivAt y (-lam * (y t - phi)) t) →
      IsPeriodicT T y → ∀ t, 0 ≤ t → y t = phi) ∧
  (alpha < phi ∧ phi < beta ∧
    ∀ y0 ∈ Set.Ioo alpha beta, ∃ Y : ℝ → ℝ,
      Y 0 = y0 ∧ (∀ t, HasDerivAt Y (-lam * (Y t - phi)) t) ∧ Tendsto Y atTop (𝓝 phi))
theorem theorem2Instance1D (lam phi alpha beta : ℝ) (hlam : 0 < lam)
    (hα : alpha < phi) (hβ : phi < beta) : Theorem2Instance1D lam phi alpha beta := by
  refine ⟨?_, ?_, hα, hβ, ?_⟩
  · intro y z hy hz h0 t ht
    exact ode_unique lam phi hlam.ne' y z hy hz h0 t ht
  · intro T hT y hy hper t ht
    exact periodic_solution_const lam phi T hlam hT y hy hper t ht
  · intro y0 hy0
    exact (attractionRegion2 lam phi alpha beta hlam hα hβ).attracts y0 hy0
end DiplomP6y
namespace Diplom
structure IsPaperNthApproxUn2Valid (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  anchorM : ∀ x t, ubarM 0 x t = phiM x t

  anchorP : ∀ x t, ubarP 0 x t = phiP x t
def Theorem1TargetUn2Valid (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  ∀ U : ℝ → ℝ → ℝ → ℝ,
    IsPaperNthApproxUn2Valid Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ u : ℝ → ℝ → ℝ,
        IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε u ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
          |u x t - U x t ε| < C * ε ^ (n + 1)
theorem theorem1TargetUn2Valid_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Theorem1TargetUn2Valid Aminus Aplus fminus fplus x0 uMinus uPlus T n → True :=
  fun _ => trivial
theorem valid_excludes_audit_ubar (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxUn2Valid Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hphiP : h.phiP = fun _ _ => (1 : ℝ))
    (hubarP : h.ubarP = fun _ _ _ => (0 : ℝ)) : False := by
  have hz := h.anchorP 0 0
  rw [hphiP, hubarP] at hz
  norm_num at hz
theorem targetUn2_false_of_zero_approx
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (hcond : Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n)
    (h : IsPaperNthApproxUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n
      (fun _ _ _ => (0 : ℝ)))
    (hup : uPlus 0 = 1) :
    ¬ Theorem1TargetUn2 Aminus Aplus fminus fplus x0 uMinus uPlus T n := by
  intro htarget
  obtain ⟨ε₀, hε₀, C, hC, hb⟩ :=
    htarget hcond (fun _ _ _ => (0 : ℝ)) h

  set e : ℝ := min (ε₀ / 2) (1 / (C + 1)) with he
  have hepos : 0 < e := by
    apply lt_min
    · linarith
    · positivity
  have hele : e < ε₀ := by
    calc e ≤ ε₀ / 2 := min_le_left _ _
      _ < ε₀ := by linarith
  have hbound := hb e ⟨hepos, hele⟩
  obtain ⟨u, hu, herr⟩ := hbound

  have hbnd : u 1 0 = 1 := by
    rw [hu.bc_plus 0]
    exact hup

  have hsmall : C * e ^ (n + 1) < 1 := by
    have heC : e ≤ 1 / (C + 1) := min_le_right _ _
    have hCpos : 0 < C := hC
    have hbase_le_one : 1 / (C + 1) ≤ 1 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < C + 1)]
      linarith
    have hbase_nonneg : 0 ≤ 1 / (C + 1) := by positivity
    have hpow_le : e ^ (n + 1) ≤ e := by
      have h1 : e ^ (n + 1) = e ^ n * e := by rw [pow_succ]
      have h2 : e ^ n ≤ 1 := pow_le_one₀ hepos.le (le_trans heC hbase_le_one)
      calc e ^ (n + 1) = e ^ n * e := h1
        _ ≤ 1 * e := by
            apply mul_le_mul_of_nonneg_right h2 hepos.le
        _ = e := one_mul e
    have heC' : C * e ≤ C * (1 / (C + 1)) := by
      apply mul_le_mul_of_nonneg_left heC hCpos.le
    have hfrac : C * (1 / (C + 1)) < 1 := by
      rw [mul_one_div]
      rw [div_lt_one (by linarith : (0:ℝ) < C + 1)]
      linarith
    calc C * e ^ (n + 1) ≤ C * e := by
          apply mul_le_mul_of_nonneg_left hpow_le hCpos.le
      _ ≤ C * (1 / (C + 1)) := heC'
      _ < 1 := hfrac
  have := herr 1 ⟨by norm_num, by norm_num⟩ 0
  rw [hbnd, sub_zero, abs_one] at this
  linarith
end Diplom
open Set Classical MeasureTheory
open scoped Topology
namespace DiplomRepair
open Diplom Filter
noncomputable def regularTruncation (ubar : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x t ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ε^k * ubar k x t
noncomputable def regularResidual (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  ε * (Uxx (regularTruncation ubar 1) ε x t - Ut (regularTruncation ubar 1) ε x t)
    - A (regularTruncation ubar 1 x t ε) x t ε * Ux (regularTruncation ubar 1) ε x t
    - f (regularTruncation ubar 1 x t ε) x t ε
structure FirstOrderConstruction (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxUn2Valid Am Ap fm fp x0 um up T 1 U where
  coefficientSmoothM : ∀ k ≤ 1, ContDiff ℝ 3 (fun p : ℝ × ℝ => ubarM k p.1 p.2)
  coefficientSmoothP : ∀ k ≤ 1, ContDiff ℝ 3 (fun p : ℝ × ℝ => ubarP k p.1 p.2)
  layerSmoothM : ∀ k ≤ 1, ContDiff ℝ 3 (fun p : ℝ × ℝ => QM k p.1 p.2)
  layerSmoothP : ∀ k ≤ 1, ContDiff ℝ 3 (fun p : ℝ × ℝ => QP k p.1 p.2)
  residualCurveSmoothM : ∃ e0 > (0 : ℝ), ∀ ξ t,
    ContDiffOn ℝ 2 (G2 Am fm ubarM QM 1 x0 ξ t) (Icc 0 e0)
  residualCurveSmoothP : ∃ e0 > (0 : ℝ), ∀ ξ t,
    ContDiffOn ℝ 2 (G2 Ap fp ubarP QP 1 x0 ξ t) (Icc 0 e0)
  regularCancelM : ∀ j ≤ 1, ∀ x t, iteratedDeriv j (regularResidual Am fm ubarM x t) 0 = 0
  regularCancelP : ∀ j ≤ 1, ∀ x t, iteratedDeriv j (regularResidual Ap fp ubarP x t) 0 = 0
  layerCancelM : ∀ j ≤ 1, ∀ ξ t, iteratedDeriv j (G2 Am fm ubarM QM 1 x0 ξ t) 0 = 0
  layerCancelP : ∀ j ≤ 1, ∀ ξ t, iteratedDeriv j (G2 Ap fp ubarP QP 1 x0 ξ t) 0 = 0
  decayM : ∀ k ≤ 1, ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ξ ≤ 0, ∀ t,
    |QM k ξ t| ≤ C * Real.exp (κ * ξ)
  decayP : ∀ k ≤ 1, ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ξ ≥ 0, ∀ t,
    |QP k ξ t| ≤ C * Real.exp (-κ * ξ)
  interfaceDerivative0 : ∀ t,
    deriv (fun ξ => QM 0 ξ t) 0 = deriv (fun ξ => QP 0 ξ t) 0
  interfaceDerivative1 : ∀ t,
    deriv (fun x => ubarM 0 x t) (x0 t) + deriv (fun ξ => QM 1 ξ t) 0 =
    deriv (fun x => ubarP 0 x t) (x0 t) + deriv (fun ξ => QP 1 ξ t) 0
  approximation : IsNthOrderAsymptotic (pieced Am Ap x0) (pieced fm fp x0) x0 um up T 1 U
def Theorem1Constructed (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) : Prop :=
  Conditions Am Ap fm fp x0 um up T 1 →
  ∀ U, FirstOrderConstruction Am Ap fm fp x0 um up T U →
    ∃ ε0 > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε0,
      ∃ u, IsClassicalSolution (pieced Am Ap x0) (pieced fm fp x0) x0 um up T ε u ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, |u x t - U x t ε| < C * ε^2
def CoreForConstructed (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ U, FirstOrderConstruction Am Ap fm fp x0 um up T U →
    Theorem1CoreB Am Ap fm fp x0 um up T 1 U
theorem constructed_target_of_core (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) (hcore : CoreForConstructed Am Ap fm fp x0 um up T) :
    Theorem1Constructed Am Ap fm fp x0 um up T := by
  intro _hcond U hcert
  obtain ⟨e0, he0, C, hC, hall⟩ := hcore U hcert
  refine ⟨e0, he0, C, hC, ?_⟩
  intro ε he
  obtain ⟨u, α, β, hu, _hpair, hs, ha, hb⟩ := hall ε he
  refine ⟨u, hu, ?_⟩
  exact fun x hx t => abs_sub_lt_of_squeezeB u α β (fun x t => U x t ε) (C*ε^2)
    (fun p hpm => (hs p hpm).1) (fun p hpm => (hs p hpm).2) ha hb (x,t) ⟨hx,trivial⟩
theorem construction_excludes_zero (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) (hup : up 0 = 1)
    (h : FirstOrderConstruction Am Ap fm fp x0 um up T (fun _ _ _ => 0)) : False := by
  obtain ⟨e0, he0, C, _hC, hb⟩ := h.approximation.boundary
  have hid : Filter.Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Filter.Tendsto (fun e : ℝ => C*e^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hid.pow 2).const_mul C
  have hsmall := hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hbsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < e0 :=
    (eventually_lt_nhds he0).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he1, he2, he3⟩ := (hsmall.and (hpos.and hbsmall)).exists
  have hbad := (hb e ⟨he2,he3⟩ 0).2
  norm_num [hup] at hbad
  linarith
noncomputable def anchored_zero (n : ℕ) : IsPaperNthApproxUn2Valid
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
    (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 n (fun _ _ _ => 0) := by
  refine ⟨⟨(fun _ _ => 0), (fun _ _ => 1), ?_,
    (fun _ _ _ => 0), (fun _ _ _ => 1), (fun _ _ _ => 0),
    (fun _ _ _ => -1), (fun _ _ => 0),
    (by intros; simp [Un2, PaperUint]), (by intros; simp),
    (by intros; simp), (by intros; rfl)⟩,
    (by intros; rfl), (by intros; rfl)⟩
  constructor <;> intros <;> norm_num
theorem data_conditions_n (n : ℕ) : Conditions
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
    (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 n := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [SmoothData]
    refine ⟨by fun_prop, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_⟩
    all_goals intros; norm_num
  · intro t
    norm_num
  · refine ⟨(fun _ _ => 0), (fun _ _ => 1), (fun _ => 1/2), ?_, ?_, ?_⟩
    · constructor <;> intros <;> norm_num
    · constructor
      · intro t u hu
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        dsimp at hu ⊢
        linarith [hu.1]
      · intro t u hu
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        dsimp at hu ⊢
        linarith [hu.2]
    · have hH (t p : ℝ) :
          H0 (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1) t p = 1-2*p := by
        simp [H0]
        ring
      constructor
      · intros; rfl
      · intro t; norm_num
      · intro t; rw [hH]; norm_num
      · intro t
        have hh : (fun p => H0 (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1) t p)
              = (fun p => 1-2*p) := funext (hH t)
        rw [hh]
        norm_num [deriv_const_sub, deriv_const_mul_field]
      · intro q hper hin hq
        funext t
        have h := hq t
        rw [hH] at h
        linarith
theorem anchored_target_false_n (n : ℕ) : ¬ Theorem1TargetUn2Valid
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1)
    (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 n := by
  intro h
  obtain ⟨ε0, hε0, C, hC, hall⟩ := h (data_conditions_n n) (fun _ _ _ => 0) (anchored_zero n)
  let ε := min (ε0 / 2) (min 1 (1 / (2 * C)))
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hεlt : ε < ε0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεone : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεC : ε ≤ 1 / (2 * C) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hpow : ε ^ (n+1) ≤ ε := by
    calc ε ^ (n+1) = ε ^ n * ε := pow_succ ε n
         _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hεpos.le hεone) hεpos.le
         _ = ε := one_mul ε
  have hsmall : C * ε ^ (n+1) ≤ 1/2 := by
    have hbound := mul_le_mul_of_nonneg_left hεC hC.le
    have heq : C * (1 / (2*C)) = 1/2 := by field_simp
    rw [heq] at hbound
    exact (mul_le_mul_of_nonneg_left hpow hC.le).trans hbound
  obtain ⟨u, hu, herr⟩ := hall ε ⟨hεpos, hεlt⟩
  have hb := hu.bc_plus 0
  have hh := herr 1 (by norm_num) 0
  simp only [hb, sub_zero, abs_one] at hh
  linarith
end DiplomRepair
open Set Classical MeasureTheory
open scoped Topology
namespace DiplomRepair
open Diplom Filter
structure AdmissibleInitial (um up u0 : ℝ → ℝ) : Prop where
  continuous : ContinuousOn u0 (Icc (-1 : ℝ) 1)
  left : u0 (-1) = um 0
  right : u0 1 = up 0
structure IsIBTransmissionSolution (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ) : Prop
    extends IsIBSolutionB A f x0 um up u0 ε v where
  initial : AdmissibleInitial um up u0
  c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2) IBRegionB
def ConvergenceCoreRegular (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T ε : ℝ) (u α β : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalSolution A f x0 um up T ε u ∧
  IsOrderedBarrierPairB A f x0 um up T ε α β ∧
    ∀ u0, AdmissibleInitial um up u0 →
      (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
      ∃ v, IsIBTransmissionSolution A f x0 um up u0 ε v ∧ ConvergesUniformlyToB v u
noncomputable def heatMode (a x t : ℝ) : ℝ :=
  a * Real.cos (Real.pi / 2 * x) * Real.exp (-(Real.pi / 2)^2 * t)
lemma heatMode_x (a x t : ℝ) :
    ux (heatMode a) x t = -a * (Real.pi/2) * Real.sin (Real.pi/2*x) *
      Real.exp (-(Real.pi/2)^2*t) := by
  have h := (((hasDerivAt_id x).const_mul (Real.pi/2)).cos.const_mul a).mul_const
    (Real.exp (-(Real.pi/2)^2*t))
  convert h.deriv using 1 <;> dsimp [ux, heatMode]; ring
lemma heatMode_xx (a x t : ℝ) :
    uxx (heatMode a) x t = -(Real.pi/2)^2 * heatMode a x t := by
  have hx : (fun y => ux (heatMode a) y t) =
      fun y => -a * (Real.pi/2) * Real.sin (Real.pi/2*y) * Real.exp (-(Real.pi/2)^2*t) :=
    funext (fun y => heatMode_x a y t)
  have h := (((hasDerivAt_id x).const_mul (Real.pi/2)).sin.const_mul (-a*(Real.pi/2))).mul_const
    (Real.exp (-(Real.pi/2)^2*t))
  change deriv (fun y => ux (heatMode a) y t) x = _
  rw [hx]
  convert h.deriv using 1 <;> dsimp [heatMode]; ring
lemma heatMode_t (a x t : ℝ) :
    ut (heatMode a) x t = -(Real.pi/2)^2 * heatMode a x t := by
  have h := ((hasDerivAt_id t).const_mul (-(Real.pi/2)^2)).exp.const_mul
    (a * Real.cos (Real.pi/2*x))
  convert h.deriv using 1 <;> dsimp [ut, heatMode]; ring
theorem heatMode_transmission (a ε : ℝ) :
    IsIBTransmissionSolution (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => a * Real.cos (Real.pi/2*x)) ε (heatMode a) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp [heatMode]; fun_prop
  · dsimp [C21OnB, heatMode]; fun_prop
  · exact fun p _ => by simp [heatMode_xx, heatMode_t]
  · intro t _; constructor <;> simp [heatMode, Real.cos_neg]
  · exact fun x _ => by simp [heatMode]
  · refine ⟨by fun_prop, ?_, ?_⟩ <;> simp [Real.cos_neg]
  · dsimp [heatMode]; fun_prop
theorem heatMode_uniform_convergence (a : ℝ) :
    ConvergesUniformlyToB (heatMode a) (fun _ _ => 0) := by
  intro η hη
  have hl : 0 < (Real.pi/2)^2 := sq_pos_of_pos (by positivity)
  have he : Tendsto (fun t : ℝ => Real.exp (-(Real.pi/2)^2*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hl).mpr tendsto_id)
  have hlim : Tendsto (fun t : ℝ => |a| * Real.exp (-(Real.pi/2)^2*t)) atTop (𝓝 0) := by
    simpa using he.const_mul |a|
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hη))
  refine ⟨t0, ?_⟩
  intro t ht x _hx
  have hb : |heatMode a x t| ≤ |a| * Real.exp (-(Real.pi/2)^2*t) := by
    rw [heatMode, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg a)) (Real.exp_pos _).le
  exact (by simpa only [sub_zero] using hb.trans_lt (ht0 t ht))
noncomputable def spike (c x : ℝ) : ℝ := if x = 0 then c else 0
theorem initial_continuous {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 um up u0 : ℝ → ℝ}
    {ε : ℝ} {v : ℝ → ℝ → ℝ} (h : IsIBSolutionB A f x0 um up u0 ε v) :
    ContinuousOn u0 (Icc (-1 : ℝ) 1) := by
  have hc : ContinuousOn (fun x => v x 0) (Icc (-1 : ℝ) 1) :=
    h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (by intro x hx; exact ⟨hx, le_rfl⟩)
  exact hc.congr (fun x hx => (h.ic x hx).symm)
theorem spike_not_continuous (c : ℝ) (hc : 0 < c) :
    ¬ ContinuousOn (spike c) (Icc (-1 : ℝ) 1) := by
  intro h
  have h0 : ContinuousAt (spike c) 0 :=
    h.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp h0 (c/2) (by positivity)
  have hdist : dist (δ/2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hval := hh hdist
  have hne : δ/2 ≠ 0 := by positivity
  simp [spike, hne, Real.dist_eq, abs_of_pos hc] at hval
  linarith
theorem spike_initial_excluded (c : ℝ) (hc : 0 < c) (um up : ℝ → ℝ) :
    ¬ AdmissibleInitial um up (spike c) := by
  exact fun h => spike_not_continuous c hc h.continuous
theorem transmission_derivatives_agree {A f : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 um up u0 : ℝ → ℝ} {ε : ℝ} {v : ℝ → ℝ → ℝ}
    (h : IsIBTransmissionSolution A f x0 um up u0 ε v) (t : ℝ) (ht : 0 < t)
    (hx : x0 t ∈ Ioo (-1 : ℝ) 1) :
    xDerivRightB v (x0 t) t - xDerivLeftB v (x0 t) t = 0 := by
  have ho : IsOpen IBRegionB := by
    change IsOpen (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ))
    exact isOpen_Ioo.prod isOpen_Ioi
  have hcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2) (x0 t,t) :=
    h.c1.contDiffAt (ho.mem_nhds (show (x0 t,t) ∈ IBRegionB from ⟨hx,ht⟩))
  have hsect : ContDiffAt ℝ 1 (fun x => v x t) (x0 t) := by
    simpa only [Function.comp_def] using hcd.comp (x0 t)
      (show ContDiffAt ℝ 1 (fun x : ℝ => (x,t)) (x0 t) from by fun_prop)
  have hd := (hsect.differentiableAt (by norm_num)).hasDerivAt
  unfold xDerivRightB xDerivLeftB
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t)),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))]
  ring
theorem heatMode_exists_and_attracts (a ε : ℝ) :
    ∃ v, IsIBTransmissionSolution (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => a * Real.cos (Real.pi/2*x)) ε v ∧ ConvergesUniformlyToB v (fun _ _ => 0) := by
  exact ⟨heatMode a, heatMode_transmission a ε, heatMode_uniform_convergence a⟩
end DiplomRepair
