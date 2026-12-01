import SingularPerturbation.Archive.Equations
import SingularPerturbation.MathlibBridge
import SingularPerturbation.Physical

open Set Classical MeasureTheory
open scoped Topology intervalIntegral

namespace DiplomPDE
open Diplom
def HolderOn (α : ℝ) (f : ℝ → ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    ∃ C, 0 ≤ C ∧ ∀ p ∈ s, ∀ q ∈ s,
      |f p.1 p.2 - f q.1 q.2| ≤ C * (dist p q) ^ α
def C21On (f : ℝ → ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) s
def HasOneSidedXDerivs (f : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) : Prop :=
  ∀ t, (∃ dl, HasDerivWithinAt (fun x => f x t) dl (Iio (x0 t)) (x0 t)) ∧
       (∃ dr, HasDerivWithinAt (fun x => f x t) dr (Ioi (x0 t)) (x0 t))
noncomputable def xDerivLeft (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y => f y t) (Iio x) x
noncomputable def xDerivRight (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y => f y t) (Ioi x) x
theorem holderOn_const (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (c : ℝ) (s : Set (ℝ × ℝ)) :
    HolderOn α (fun _ _ => c) s := by
  refine ⟨hα.1, hα.2, 0, le_rfl, ?_⟩
  intro p _ q _
  simp
noncomputable def LinOp (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * (uxx u x t - ut u x t) - a x t * ux u x t - b x t * u x t
structure IsLinearSolution (a b g : ℝ → ℝ → ℝ) (T ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T u
  smooth : C21On u Omega
  eq : ∀ p ∈ Omega, LinOp a b ε u p.1 p.2 = g p.1 p.2
  bc : ∀ t, u (-1) t = 0 ∧ u 1 t = 0
structure LinearParabolicTheory (a b : ℝ → ℝ → ℝ) (T α : ℝ) : Prop where
  solvable : 0 < T → TPeriodic T a → TPeriodic T b → 0 < α → α ≤ 1 →
    ∀ ε > 0, ∀ g : ℝ → ℝ → ℝ,
      HolderOn α g Omega → TPeriodic T g →
      ∃ u, IsLinearSolution a b g T ε u
  uniqueness : 0 < T → ∀ ε > 0, ∀ g u v,
    IsLinearSolution a b g T ε u → IsLinearSolution a b g T ε v → u = v
  maximumPrinciple : 0 < T → (∀ x t, 0 ≤ b x t) →
    ∀ ε > 0, ∀ u,
      C21On u Omega → TPeriodic T u →
      (∀ p ∈ Omega, 0 < LinOp a b ε u p.1 p.2) →
      (∀ t, u (-1) t = 0 ∧ u 1 t = 0) →
      ∀ p ∈ Omega, u p.1 p.2 ≤ 0
  schauder : 0 < T → 0 < α → α ≤ 1 → ∀ ε > 0,
    ∃ C, 0 < C ∧ ∀ g u K0 Kα,
      IsLinearSolution a b g T ε u →
      (∀ p ∈ Omega, |g p.1 p.2| ≤ K0) →
      (∀ p ∈ Omega, ∀ q ∈ Omega,
        |g p.1 p.2 - g q.1 q.2| ≤ Kα * dist p q ^ α) →
      ∀ p ∈ Omega, |u p.1 p.2| ≤ C * (K0 + Kα)
noncomputable def NOp (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * (uxx w x t - ut w x t)
    - A (w x t) x t ε * ux w x t - f (w x t) x t ε
structure IsUpperSolution (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (β : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T β
  continuous : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) OmegaBar
  c21 : C21On β (OmegaMinus x0 ∪ OmegaPlus x0)
  onesided : HasOneSidedXDerivs β x0
  operator : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, NOp A f ε β p.1 p.2 ≤ 0
  boundary : ∀ t, uMinus t ≤ β (-1) t ∧ uPlus t ≤ β 1 t
  jump : ∀ t, xDerivRight β (x0 t) t - xDerivLeft β (x0 t) t ≤ 0
structure IsLowerSolution (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (α : ℝ → ℝ → ℝ) : Prop where
  periodic : TPeriodic T α
  continuous : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) OmegaBar
  c21 : C21On α (OmegaMinus x0 ∪ OmegaPlus x0)
  onesided : HasOneSidedXDerivs α x0
  operator : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, 0 ≤ NOp A f ε α p.1 p.2
  boundary : ∀ t, α (-1) t ≤ uMinus t ∧ α 1 t ≤ uPlus t
  jump : ∀ t, 0 ≤ xDerivRight α (x0 t) t - xDerivLeft α (x0 t) t
structure IsOrderedBarrierPair (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (α β : ℝ → ℝ → ℝ) : Prop where
  lower : IsLowerSolution A f x0 uMinus uPlus T ε α
  upper : IsUpperSolution A f x0 uMinus uPlus T ε β
  ordered : ∀ p ∈ OmegaBar, α p.1 p.2 ≤ β p.1 p.2
def BarrierConstructionStatement (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∀ ε ∈ Ioo (0 : ℝ) 1,
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β
def Theorem1ViaBarriers (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n →
  IsNthOrderAsymptotic (pieced Aminus Aplus x0) (pieced fminus fplus x0)
    x0 uMinus uPlus T n U →
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∃ u : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      (∃ α β : ℝ → ℝ → ℝ,
        IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε α β ∧
        ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
      ∀ p ∈ OmegaBar, |u p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1)
def IBRegion : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < p.2}
structure IsIBSolution (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2)
    {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ p.2}
  c21 : C21On v (IBRegion ∩ (OmegaMinus x0 ∪ OmegaPlus x0))
  eq : ∀ p ∈ IBRegion ∩ (OmegaMinus x0 ∪ OmegaPlus x0),
    ε * (uxx v p.1 p.2 - ut v p.1 p.2)
      = A (v p.1 p.2) p.1 p.2 ε * ux v p.1 p.2
        + f (v p.1 p.2) p.1 p.2 ε
  bc : ∀ t, 0 < t → v (-1) t = uMinus t ∧ v 1 t = uPlus t
  ic : ∀ x ∈ Icc (-1 : ℝ) 1, v x 0 = u0 x
def ConvergesUniformlyTo (v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ t₀, ∀ t ≥ t₀, ∀ x ∈ Icc (-1 : ℝ) 1, |v x t - w x t| < η
def Theorem2Statement (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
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
      IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem barrier_construction_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    BarrierConstructionStatement Aminus Aplus fminus fplus x0 uMinus uPlus T n U →
      True :=
  fun _ => trivial
theorem theorem1_via_barriers_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem1ViaBarriers Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
theorem theorem2_shape (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem2Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U → True :=
  fun _ => trivial
end DiplomPDE
namespace DiplomAsym
open Filter
def ExpDecay (f : ℝ → ℝ) : Prop :=
  ∃ C ϰ : ℝ, 0 < C ∧ 0 < ϰ ∧ ∀ ξ, |f ξ| ≤ C * Real.exp (-ϰ * |ξ|)
theorem expDecay_zero : ExpDecay (fun _ : ℝ => 0) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro ξ
  simpa using (Real.exp_pos (-1 * |ξ|)).le
theorem expDecay_neg {f : ℝ → ℝ} (h : ExpDecay f) : ExpDecay (fun ξ => -f ξ) := by
  obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
  refine ⟨C, ϰ, hC, hϰ, fun ξ => ?_⟩
  rw [abs_neg]
  exact hb ξ
theorem expDecay_mono {f g : ℝ → ℝ} (h : ExpDecay g) (hfg : ∀ ξ, |f ξ| ≤ |g ξ|) :
    ExpDecay f := by
  obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
  exact ⟨C, ϰ, hC, hϰ, fun ξ => le_trans (hfg ξ) (hb ξ)⟩
theorem expDecay_add {f g : ℝ → ℝ} (hf : ExpDecay f) (hg : ExpDecay g) :
    ExpDecay (fun ξ => f ξ + g ξ) := by
  obtain ⟨C1, ϰ1, hC1, hϰ1, hb1⟩ := hf
  obtain ⟨C2, ϰ2, hC2, hϰ2, hb2⟩ := hg
  refine ⟨C1 + C2, min ϰ1 ϰ2, by linarith, lt_min hϰ1 hϰ2, fun ξ => ?_⟩
  have e1 : Real.exp (-ϰ1 * |ξ|) ≤ Real.exp (-(min ϰ1 ϰ2) * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left ϰ1 ϰ2, abs_nonneg ξ]
  have e2 : Real.exp (-ϰ2 * |ξ|) ≤ Real.exp (-(min ϰ1 ϰ2) * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right ϰ1 ϰ2, abs_nonneg ξ]
  calc |f ξ + g ξ| ≤ |f ξ| + |g ξ| := abs_add_le _ _
    _ ≤ C1 * Real.exp (-ϰ1 * |ξ|) + C2 * Real.exp (-ϰ2 * |ξ|) :=
        add_le_add (hb1 ξ) (hb2 ξ)
    _ ≤ C1 * Real.exp (-(min ϰ1 ϰ2) * |ξ|) + C2 * Real.exp (-(min ϰ1 ϰ2) * |ξ|) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (le_of_lt hC1))
          (mul_le_mul_of_nonneg_left e2 (le_of_lt hC2))
    _ = (C1 + C2) * Real.exp (-(min ϰ1 ϰ2) * |ξ|) := by ring
theorem expDecay_const_mul {f : ℝ → ℝ} (c : ℝ) (h : ExpDecay f) :
    ExpDecay (fun ξ => c * f ξ) := by
  by_cases hc : c = 0
  · simpa [hc] using expDecay_zero
  · obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
    have hcpos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * C, ϰ, mul_pos hcpos hC, hϰ, fun ξ => ?_⟩
    calc |c * f ξ| = |c| * |f ξ| := abs_mul _ _
      _ ≤ |c| * (C * Real.exp (-ϰ * |ξ|)) :=
          mul_le_mul_of_nonneg_left (hb ξ) (le_of_lt hcpos)
      _ = |c| * C * Real.exp (-ϰ * |ξ|) := by ring
theorem expDecay_exp (ϰ : ℝ) (hϰ : 0 < ϰ) :
    ExpDecay (fun ξ => Real.exp (-ϰ * |ξ|)) := by
  refine ⟨1, ϰ, one_pos, hϰ, fun ξ => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul]
theorem ExpDecay.bound {f : ℝ → ℝ} (h : ExpDecay f) :
    ∃ C, 0 < C ∧ ∀ ξ, |f ξ| ≤ C := by
  obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
  refine ⟨C, hC, fun ξ => ?_⟩
  calc |f ξ| ≤ C * Real.exp (-ϰ * |ξ|) := hb ξ
    _ ≤ C * 1 := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
        rw [Real.exp_le_one_iff]
        nlinarith [abs_nonneg ξ]
    _ = C := mul_one C
structure LayerProfile (A0 : ℝ → ℝ) (φs p : ℝ) (Q0 : ℝ → ℝ) : Prop where
  ode : ∀ ξ, deriv (deriv Q0) ξ = A0 (φs + Q0 ξ) * deriv Q0 ξ
  boundary : Q0 0 = p - φs
  tendsto_right : Tendsto Q0 atTop (𝓝 0)
  tendsto_left : Tendsto Q0 atBot (𝓝 0)
  decay : ExpDecay Q0
  Phi_zero : 0 < deriv Q0 0
  Phi_pos_right : ∀ ξ, 0 < ξ → 0 < deriv Q0 ξ
  Phi_pos_left : ∀ ξ, ξ < 0 → 0 < deriv Q0 ξ
  Phi_decay : ExpDecay (deriv Q0)
  adjoint_bound : ∃ K, 0 < K ∧ ∀ ξ,
    |deriv Q0 ξ * ∫ s in (0:ℝ)..ξ, (deriv Q0 s)⁻¹| ≤ K
theorem LayerProfile.q0_bound {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) : ∃ C, 0 < C ∧ ∀ ξ, |Q0 ξ| ≤ C :=
  h.decay.bound
theorem LayerProfile.phi_bound {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) : ∃ C, 0 < C ∧ ∀ ξ, |deriv Q0 ξ| ≤ C :=
  h.Phi_decay.bound
theorem LayerProfile.phi_pos {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) : ∀ ξ, 0 < deriv Q0 ξ := by
  intro ξ
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · exact h.Phi_pos_left ξ hξ
  · simpa [hξ] using h.Phi_zero
  · exact h.Phi_pos_right ξ hξ
theorem LayerProfile.adjoint_bounded {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) :
    ∃ K, 0 < K ∧ ∀ ξ, |deriv Q0 ξ * ∫ s in (0:ℝ)..ξ, (deriv Q0 s)⁻¹| ≤ K :=
  h.adjoint_bound
noncomputable def xi (x0 : ℝ → ℝ) (x t ε : ℝ) : ℝ := (x - x0 t) / ε
noncomputable def pDelta (p0 p1 p2 : ℝ → ℝ) (δ t ε : ℝ) : ℝ :=
  p0 t + ε * p1 t + ε ^ 2 * p2 t + ε ^ 2 * δ
noncomputable def U1 (x0 : ℝ → ℝ) (ubar0 ubar1 : ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ) (Q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  ubar0 x t + ε * ubar1 x t + Q0 (xi x0 x t ε) t
    + ε * Q1 (xi x0 x t ε) t ε
noncomputable def barrier2 (x0 : ℝ → ℝ) (U2d : ℝ → ℝ → ℝ → ℝ) (mu : ℝ → ℝ → ℝ)
    (q0 : ℝ → ℝ → ℝ) (q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  U2d x t ε + ε ^ 2 * (mu x t + q0 (xi x0 x t ε) t + ε * q1 (xi x0 x t ε) t ε)
noncomputable def beta2 (x0 : ℝ → ℝ) (U2d : ℝ → ℝ → ℝ → ℝ) (mu : ℝ → ℝ → ℝ)
    (q0 : ℝ → ℝ → ℝ) (q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  barrier2 x0 U2d mu q0 q1 x t ε
noncomputable def alpha2 (x0 : ℝ → ℝ) (U2d : ℝ → ℝ → ℝ → ℝ) (mu : ℝ → ℝ → ℝ)
    (q0 : ℝ → ℝ → ℝ) (q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  barrier2 x0 U2d mu q0 q1 x t ε
theorem beta2_def (x0 : ℝ → ℝ) (U2d : ℝ → ℝ → ℝ → ℝ) (mu : ℝ → ℝ → ℝ)
    (q0 : ℝ → ℝ → ℝ) (q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    beta2 x0 U2d mu q0 q1 x t ε
      = U2d x t ε + ε ^ 2 * (mu x t + q0 (xi x0 x t ε) t
          + ε * q1 (xi x0 x t ε) t ε) := rfl
theorem alpha2_def (x0 : ℝ → ℝ) (U2d : ℝ → ℝ → ℝ → ℝ) (mu : ℝ → ℝ → ℝ)
    (q0 : ℝ → ℝ → ℝ) (q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    alpha2 x0 U2d mu q0 q1 x t ε
      = U2d x t ε + ε ^ 2 * (mu x t + q0 (xi x0 x t ε) t
          + ε * q1 (xi x0 x t ε) t ε) := rfl
theorem beta2_sub_alpha2 (x0 : ℝ → ℝ) (U2dP U2dM : ℝ → ℝ → ℝ → ℝ)
    (muP muM : ℝ → ℝ → ℝ)
    (q0P q0M : ℝ → ℝ → ℝ) (q1P q1M : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    beta2 x0 U2dP muP q0P q1P x t ε - alpha2 x0 U2dM muM q0M q1M x t ε
      = (U2dP x t ε - U2dM x t ε)
        + ε ^ 2 * ((muP x t - muM x t)
          + (q0P (xi x0 x t ε) t - q0M (xi x0 x t ε) t)
          + ε * (q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε)) := by
  rw [beta2_def, alpha2_def]
  ring
theorem layer_profile_shape (A0 : ℝ → ℝ) (φs p : ℝ) (Q0 : ℝ → ℝ) :
    LayerProfile A0 φs p Q0 → True := fun _ => trivial
theorem U1_shape (x0 : ℝ → ℝ) (ubar0 ubar1 : ℝ → ℝ → ℝ)
    (Q0 : ℝ → ℝ → ℝ) (Q1 : ℝ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    U1 x0 ubar0 ubar1 Q0 Q1 x t ε
      = ubar0 x t + ε * ubar1 x t + Q0 (xi x0 x t ε) t
        + ε * Q1 (xi x0 x t ε) t ε := rfl
end DiplomAsym
namespace DiplomAsymOrdering
open DiplomAsym
noncomputable def barrierDiff (ε δ φ φ0 dmu mu0 A phiI R : ℝ) : ℝ :=
  2 * ε ^ 2 * δ * (φ / φ0) + 2 * ε ^ 2 * dmu - 2 * ε ^ 2 * mu0 * A * phiI + ε ^ 3 * R
theorem barrierDiff_pos_inner (ε δ φ φ0 dmu mu0 A phiI R cφ K : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (_hc : 0 < cφ) (hmu0 : 0 ≤ mu0)
    (hφ : cφ ≤ φ / φ0)
    (hdmu : 0 ≤ dmu)
    (hsign : 0 ≤ -(A * phiI))
    (hR : |R| ≤ K)
    (hsmall : ε * K < 2 * δ * cφ) :
    0 < barrierDiff ε δ φ φ0 dmu mu0 A phiI R := by
  unfold barrierDiff
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : 2 * ε ^ 2 * δ * cφ ≤ 2 * ε ^ 2 * δ * (φ / φ0) :=
    mul_le_mul_of_nonneg_left hφ (by positivity)
  have h2 : 0 ≤ 2 * ε ^ 2 * dmu := mul_nonneg (by positivity) hdmu
  have h3 : 0 ≤ -2 * ε ^ 2 * mu0 * (A * phiI) := by
    have hfac : 0 ≤ 2 * ε ^ 2 * mu0 := by positivity
    have := mul_nonneg hfac hsign
    nlinarith
  have h4 : -ε ^ 3 * K ≤ ε ^ 3 * R := by
    have hε3 : 0 ≤ ε ^ 3 := by positivity
    have hR' : -K ≤ R := (abs_le.mp hR).1
    nlinarith [mul_le_mul_of_nonneg_left hR' hε3]
  have h5 : 0 < ε ^ 2 * (2 * δ * cφ - ε * K) :=
    mul_pos hε2 (by linarith)
  nlinarith [h1, h2, h3, h4, h5]
theorem barrierDiff_pos_outer (ε δ φ φ0 dmu mu0 A phiI R C ϰ M K : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hφ : 0 ≤ φ / φ0)
    (_hmu : 0 < dmu + mu0)
    (hmu0 : 0 < mu0)
    (hbracket : |1 + A * phiI| ≤ C * Real.exp (-ϰ * M))
    (hR : |R| ≤ K)
    (hsmall : ε * K < 2 * ((dmu + mu0) - mu0 * (C * Real.exp (-ϰ * M))))
    (_hpos : 0 < (dmu + mu0) - mu0 * (C * Real.exp (-ϰ * M))) :
    0 < barrierDiff ε δ φ φ0 dmu mu0 A phiI R := by
  unfold barrierDiff
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : 0 ≤ 2 * ε ^ 2 * δ * (φ / φ0) := by positivity
  have hb : 1 + A * phiI ≤ C * Real.exp (-ϰ * M) := (abs_le.mp hbracket).2
  have h2 : -2 * ε ^ 2 * mu0 * (C * Real.exp (-ϰ * M))
      ≤ -2 * ε ^ 2 * mu0 * (1 + A * phiI) := by
    have hfac : 0 ≤ 2 * ε ^ 2 * mu0 := by positivity
    have := mul_le_mul_of_nonneg_left hb hfac
    nlinarith
  have h3 : -ε ^ 3 * K ≤ ε ^ 3 * R := by
    have hε3 : 0 ≤ ε ^ 3 := by positivity
    have hR' : -K ≤ R := (abs_le.mp hR).1
    nlinarith [mul_le_mul_of_nonneg_left hR' hε3]
  have h5 : 0 < ε ^ 2
      * (2 * ((dmu + mu0) - mu0 * (C * Real.exp (-ϰ * M))) - ε * K) :=
    mul_pos hε2 (by linarith)
  nlinarith [h1, h2, h3, h5]
theorem barrier_sign_left (A phiI : ℝ) (hA : 0 < A) (hI : phiI < 0) :
    0 ≤ -(A * phiI) := by
  nlinarith
theorem barrier_sign_right (A phiI : ℝ) (hA : A < 0) (hI : 0 < phiI) :
    0 ≤ -(A * phiI) := by
  nlinarith
theorem pDelta_sub (p0 p1 p2 : ℝ → ℝ) (δ t ε : ℝ) :
    DiplomAsym.pDelta p0 p1 p2 δ t ε - DiplomAsym.pDelta p0 p1 p2 (-δ) t ε
      = 2 * ε ^ 2 * δ := by
  unfold DiplomAsym.pDelta
  ring
theorem barrier_ordering_of_decomp (betaDiff : ℝ) (ε δ φ φ0 dmu mu0 A phiI R : ℝ)
    (hdecomp : betaDiff = barrierDiff ε δ φ φ0 dmu mu0 A phiI R)
    (hpos : 0 < barrierDiff ε δ φ φ0 dmu mu0 A phiI R) :
    0 < betaDiff := by
  rw [hdecomp]
  exact hpos
theorem barrierDiff_pos_inner_example : 0 < barrierDiff 1 1 1 1 0 1 1 0 0 := by
  have h := barrierDiff_pos_inner 1 1 1 1 0 1 1 0 0 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h
end DiplomAsymOrdering
namespace Diplom
open DiplomPDE
theorem ut_sub (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableAt ℝ (fun s => u x s) t)
    (hv : DifferentiableAt ℝ (fun s => v x s) t) :
    ut (fun x t => u x t - v x t) x t = ut u x t - ut v x t := by
  unfold ut
  exact deriv_fun_sub hu hv
theorem ux_sub (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableAt ℝ (fun y => u y t) x)
    (hv : DifferentiableAt ℝ (fun y => v y t) x) :
    ux (fun x t => u x t - v x t) x t = ux u x t - ux v x t := by
  unfold ux
  exact deriv_fun_sub hu hv
theorem uxx_sub (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableAt ℝ (fun y => ux u y t) x)
    (hv : DifferentiableAt ℝ (fun y => ux v y t) x)
    (huv : ∀ y, ux (fun x t => u x t - v x t) y t = ux u y t - ux v y t) :
    uxx (fun x t => u x t - v x t) x t = uxx u x t - uxx v x t := by
  unfold uxx
  have hfun : (fun y => ux (fun x t => u x t - v x t) y t) = fun y => ux u y t - ux v y t :=
    funext huv
  rw [hfun]
  exact deriv_fun_sub hu hv
theorem linOp_sub (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (fun s => u x s) t)
    (hvt : DifferentiableAt ℝ (fun s => v x s) t)
    (hux : DifferentiableAt ℝ (fun y => u y t) x)
    (hvx : DifferentiableAt ℝ (fun y => v y t) x)
    (huxx : DifferentiableAt ℝ (fun y => ux u y t) x)
    (hvxx : DifferentiableAt ℝ (fun y => ux v y t) x)
    (huvx : ∀ y, ux (fun x t => u x t - v x t) y t = ux u y t - ux v y t) :
    LinOp a b ε (fun x t => u x t - v x t) x t = LinOp a b ε u x t - LinOp a b ε v x t := by
  unfold LinOp
  rw [ut_sub u v x t hut hvt, uxx_sub u v x t huxx hvxx huvx, ux_sub u v x t hux hvx]
  ring
theorem comparison_principle (a b : ℝ → ℝ → ℝ) (T α : ℝ) (LPT : LinearParabolicTheory a b T α)
    (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t) {ε : ℝ} (hε : 0 < ε)
    (u v : ℝ → ℝ → ℝ)
    (hw : C21On (fun x t => u x t - v x t) Omega)
    (hp : TPeriodic T (fun x t => u x t - v x t))
    (hbc : ∀ t, (fun x t => u x t - v x t) (-1) t = 0 ∧
      (fun x t => u x t - v x t) 1 t = 0)
    (hL : ∀ p ∈ Omega, 0 < LinOp a b ε (fun x t => u x t - v x t) p.1 p.2) :
    ∀ p ∈ Omega, u p.1 p.2 - v p.1 p.2 ≤ 0 :=
  LPT.maximumPrinciple hT hb ε hε (fun x t => u x t - v x t) hw hp hL hbc
theorem squeeze_principle (a b : ℝ → ℝ → ℝ) (T α : ℝ) (LPT : LinearParabolicTheory a b T α)
    (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t) {ε : ℝ} (hε : 0 < ε)
    (al uu be : ℝ → ℝ → ℝ)
    (hal2 : C21On al Omega) (huu2 : C21On uu Omega) (hbe2 : C21On be Omega)
    (halp : TPeriodic T al) (huup : TPeriodic T uu) (hbep : TPeriodic T be)
    (halb : ∀ t, al (-1) t = 0 ∧ al 1 t = 0)
    (huub : ∀ t, uu (-1) t = 0 ∧ uu 1 t = 0)
    (hbeb : ∀ t, be (-1) t = 0 ∧ be 1 t = 0)
    (hlo : ∀ p ∈ Omega, 0 < LinOp a b ε (fun x t => al x t - uu x t) p.1 p.2)
    (hhi : ∀ p ∈ Omega, 0 < LinOp a b ε (fun x t => uu x t - be x t) p.1 p.2) :
    ∀ p ∈ Omega, al p.1 p.2 ≤ uu p.1 p.2 ∧ uu p.1 p.2 ≤ be p.1 p.2 := by
  have hp1 : TPeriodic T (fun x t => al x t - uu x t) := fun x t => by
    show al x (t + T) - uu x (t + T) = al x t - uu x t
    rw [halp x t, huup x t]
  have hp2 : TPeriodic T (fun x t => uu x t - be x t) := fun x t => by
    show uu x (t + T) - be x (t + T) = uu x t - be x t
    rw [huup x t, hbep x t]
  have hbc1 : ∀ t, (fun x t => al x t - uu x t) (-1) t = 0 ∧
      (fun x t => al x t - uu x t) 1 t = 0 := fun t => by
    constructor
    · show al (-1) t - uu (-1) t = 0
      rw [(halb t).1, (huub t).1]; ring
    · show al 1 t - uu 1 t = 0
      rw [(halb t).2, (huub t).2]; ring
  have hbc2 : ∀ t, (fun x t => uu x t - be x t) (-1) t = 0 ∧
      (fun x t => uu x t - be x t) 1 t = 0 := fun t => by
    constructor
    · show uu (-1) t - be (-1) t = 0
      rw [(huub t).1, (hbeb t).1]; ring
    · show uu 1 t - be 1 t = 0
      rw [(huub t).2, (hbeb t).2]; ring
  have hw1 : C21On (fun x t => al x t - uu x t) Omega := hal2.sub huu2
  have hw2 : C21On (fun x t => uu x t - be x t) Omega := huu2.sub hbe2
  intro p hp
  constructor
  · have h := comparison_principle a b T α LPT hT hb hε al uu hw1 hp1 hbc1 hlo p hp
    linarith
  · have h := comparison_principle a b T α LPT hT hb hε uu be hw2 hp2 hbc2 hhi p hp
    linarith
end Diplom
namespace Diplom
open DiplomPDE
theorem contDiffAt_section_t (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : C21On u Omega) (hp : (x, t) ∈ Omega) :
    ContDiffAt ℝ 2 (fun s => u x s) t := by
  have hΩ : Omega ∈ 𝓝 ((x, t)) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hU : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t) := h.contDiffAt hΩ
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => ((x : ℝ), s)) t := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun s : ℝ => ((x : ℝ), s)) = fun s => u x s := by
    funext s
    rfl
  rw [← hfun]
  exact hU.comp t hg
theorem contDiffAt_section_x (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : C21On u Omega) (hp : (x, t) ∈ Omega) :
    ContDiffAt ℝ 2 (fun y => u y t) x := by
  have hΩ : Omega ∈ 𝓝 ((x, t)) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hU : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t) := h.contDiffAt hΩ
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => (y, t)) x := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun y : ℝ => (y, t)) = fun y => u y t := by
    funext y
    rfl
  rw [← hfun]
  exact hU.comp x hg
theorem ut_sub_of_C21On (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : C21On u Omega) (hv : C21On v Omega) (hp : (x, t) ∈ Omega) :
    ut (fun x t => u x t - v x t) x t = ut u x t - ut v x t := by
  have hu' : DifferentiableAt ℝ (fun s => u x s) t :=
    (contDiffAt_section_t u hu hp).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun s => v x s) t :=
    (contDiffAt_section_t v hv hp).differentiableAt (by norm_num)
  exact ut_sub u v x t hu' hv'
theorem ux_sub_of_C21On (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : C21On u Omega) (hv : C21On v Omega) (hp : (x, t) ∈ Omega) :
    ux (fun x t => u x t - v x t) x t = ux u x t - ux v x t := by
  have hu' : DifferentiableAt ℝ (fun y => u y t) x :=
    (contDiffAt_section_x u hu hp).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun y => v y t) x :=
    (contDiffAt_section_x v hv hp).differentiableAt (by norm_num)
  exact ux_sub u v x t hu' hv'
theorem uxx_sub_of_C21On (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : C21On u Omega) (hv : C21On v Omega) (hp : (x, t) ∈ Omega) :
    uxx (fun x t => u x t - v x t) x t = uxx u x t - uxx v x t := by
  have hu' : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x u hu hp
  have hv' : ContDiffAt ℝ 2 (fun y => v y t) x := contDiffAt_section_x v hv hp
  have h := iteratedDeriv_sub (n := 2) (x := x) hu' hv'
  have key : ∀ (f : ℝ → ℝ) (y : ℝ), deriv (fun y' => deriv f y') y = iteratedDeriv 2 f y := by
    intro f y
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have e2 : uxx u x t = iteratedDeriv 2 (fun y => u y t) x := by
    unfold uxx ux
    exact key (fun y => u y t) x
  have e3 : uxx v x t = iteratedDeriv 2 (fun y => v y t) x := by
    unfold uxx ux
    exact key (fun y => v y t) x
  have e1 : uxx (fun x t => u x t - v x t) x t
      = iteratedDeriv 2 (fun y => u y t - v y t) x := by
    unfold uxx ux
    exact key (fun y => u y t - v y t) x
  have e4 : ((fun y => u y t) - fun y => v y t) = fun y => u y t - v y t := rfl
  rw [e1, e2, e3, ← e4]
  exact h
theorem linOp_sub_of_C21On (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : C21On u Omega) (hv : C21On v Omega) (hp : (x, t) ∈ Omega) :
    LinOp a b ε (fun x t => u x t - v x t) x t = LinOp a b ε u x t - LinOp a b ε v x t := by
  unfold LinOp
  rw [ut_sub_of_C21On u v hu hv hp,
    uxx_sub_of_C21On u v hu hv hp,
    ux_sub_of_C21On u v hu hv hp]
  ring
end Diplom
namespace Diplom
open DiplomPDE
theorem linOp_const (a b : ℝ → ℝ → ℝ) (ε c : ℝ) (x t : ℝ) :
    LinOp a b ε (fun _ _ => c) x t = - b x t * c := by
  have hut : ut (fun _ _ => c) x t = 0 := by
    unfold ut
    simp
  have hux : ux (fun _ _ => c) x t = 0 := by
    unfold ux
    simp
  have huxxfun : (fun y : ℝ => ux (fun _ _ => c) y t) = fun _ => (0 : ℝ) := by
    funext y
    unfold ux
    simp
  have huxx : uxx (fun _ _ => c) x t = 0 := by
    unfold uxx
    rw [huxxfun]
    simp
  unfold LinOp
  rw [hut, hux, huxx]
  ring
theorem linOp_const_mul (a b : ℝ → ℝ → ℝ) (ε c : ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (fun s => ψ x s) t)
    (huc : ∀ y, ux (fun x t => c * ψ x t) y t = c * ux ψ y t)
    (hux : DifferentiableAt ℝ (fun y => ux ψ y t) x) :
    LinOp a b ε (fun x t => c * ψ x t) x t = c * LinOp a b ε ψ x t := by
  unfold LinOp
  rw [huc x]
  have hut' : ut (fun x t => c * ψ x t) x t = c * ut ψ x t := by
    unfold ut
    exact deriv_const_mul c hut
  rw [hut']
  have huxx' : uxx (fun x t => c * ψ x t) x t = c * uxx ψ x t := by
    unfold uxx
    have hfun : (fun y => ux (fun x t => c * ψ x t) y t) = fun y => c * ux ψ y t :=
      funext huc
    rw [hfun]
    exact deriv_const_mul c hux
  rw [huxx']
  ring
noncomputable def bumpBarrier (x : ℝ) : ℝ := 1 - x ^ 2
theorem bumpBarrier_bc : bumpBarrier (-1) = 0 ∧ bumpBarrier 1 = 0 := by
  constructor <;> simp [bumpBarrier]
end Diplom
namespace Diplom
open DiplomPDE
theorem bump_deriv (x : ℝ) : deriv bumpBarrier x = -(2 * x) := by
  unfold bumpBarrier
  rw [deriv_const_sub, deriv_fun_pow differentiableAt_id]
  norm_num
theorem bump_hasDerivAt (x : ℝ) : HasDerivAt bumpBarrier (-(2 * x)) x := by
  have hd : DifferentiableAt ℝ bumpBarrier x := by
    unfold bumpBarrier
    fun_prop
  refine (hd.hasDerivAt).congr_deriv ?_
  exact bump_deriv x
theorem bump_deriv2 (x : ℝ) : deriv (fun y => deriv bumpBarrier y) x = -2 := by
  have hfun : (fun y => deriv bumpBarrier y) = fun y => -(2 * y) := funext bump_deriv
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (-fun y : ℝ => 2 * y) (-2) x := h1.neg
  have hfun2 : (-fun y : ℝ => 2 * y) = fun y => -(2 * y) := by
    funext y
    simp
  rw [hfun2] at h2
  exact h2.deriv
theorem linOp_bumpBarrier (a b : ℝ → ℝ → ℝ) (ε : ℝ) (x t : ℝ) :
    LinOp a b ε (fun x _ => bumpBarrier x) x t
      = -(2 * ε) + 2 * a x t * x - b x t * bumpBarrier x := by
  have hux_fun : (fun y : ℝ => ux (fun x _ => bumpBarrier x) y t)
      = fun y => deriv (fun z : ℝ => bumpBarrier z) y := by
    funext y
    rfl
  have hut : ut (fun x _ => bumpBarrier x) x t = 0 := by
    unfold ut
    simp
  have hux : ux (fun x _ => bumpBarrier x) x t = -(2 * x) := by
    unfold ux
    exact bump_deriv x
  have huxx : uxx (fun x _ => bumpBarrier x) x t = -2 := by
    unfold uxx
    rw [hux_fun]
    exact bump_deriv2 x
  unfold LinOp
  rw [hut, hux, huxx]
  ring
theorem linOp_bumpBarrier_neg (a b : ℝ → ℝ → ℝ) (ε : ℝ) (x t : ℝ)
    (h : 2 * ε + b x t * bumpBarrier x - 2 * a x t * x > 0) :
    LinOp a b ε (fun x _ => bumpBarrier x) x t < 0 := by
  rw [linOp_bumpBarrier]
  linarith
end Diplom
namespace Diplom
open DiplomPDE
theorem c21On_bumpBarrier : C21On (fun x _ => bumpBarrier x) Omega := by
  unfold C21On bumpBarrier
  fun_prop
theorem c21On_const_mul_bump (δ : ℝ) : C21On (fun x _ => δ * bumpBarrier x) Omega := by
  unfold C21On bumpBarrier
  fun_prop
theorem tperiodic_bumpBarrier (T : ℝ) : TPeriodic T (fun x _ => bumpBarrier x) := by
  intro x t
  rfl
theorem linOp_const_mul_bumpBarrier (a b : ℝ → ℝ → ℝ) (ε δ : ℝ) (x t : ℝ) :
    LinOp a b ε (fun x _ => δ * bumpBarrier x) x t
      = δ * LinOp a b ε (fun x _ => bumpBarrier x) x t := by
  have huxc : ∀ y, ux (fun x _ => δ * bumpBarrier x) y t
      = δ * ux (fun x _ => bumpBarrier x) y t := by
    intro y
    unfold ux
    exact deriv_const_mul δ (by unfold bumpBarrier; fun_prop)
  have hut : ut (fun x _ => δ * bumpBarrier x) x t
      = δ * ut (fun x _ => bumpBarrier x) x t := by
    unfold ut
    exact deriv_const_mul δ (by unfold bumpBarrier; fun_prop)
  have hux : DifferentiableAt ℝ (fun y => ux (fun x _ => bumpBarrier x) y t) x := by
    have heq : (fun y => ux (fun x _ => bumpBarrier x) y t) = fun y => -(2 * y) := by
      funext y
      unfold ux
      simpa using bump_deriv y
    rw [heq]
    fun_prop
  have huxx : uxx (fun x _ => δ * bumpBarrier x) x t
      = δ * uxx (fun x _ => bumpBarrier x) x t := by
    unfold uxx
    have hfun : (fun y => ux (fun x _ => δ * bumpBarrier x) y t)
        = fun y => δ * ux (fun x _ => bumpBarrier x) y t := funext huxc
    rw [hfun]
    exact deriv_const_mul δ hux
  unfold LinOp
  rw [hut, huxc x, huxx]
  ring
theorem comparison_principle_weak (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    {ε : ℝ} (hε : 0 < ε) (u v : ℝ → ℝ → ℝ)
    (hu2 : C21On u Omega) (hv2 : C21On v Omega)
    (hup : TPeriodic T u) (hvp : TPeriodic T v)
    (hubc : ∀ t, u (-1) t = 0 ∧ u 1 t = 0)
    (hvbc : ∀ t, v (-1) t = 0 ∧ v 1 t = 0)
    (hPsi : ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0)
    (hW : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => u x t - v x t) p.1 p.2) :
    ∀ p ∈ Omega, u p.1 p.2 - v p.1 p.2 ≤ 0 := by
  have hw2 : C21On (fun x t => u x t - v x t) Omega := hu2.sub hv2
  have hwp : TPeriodic T (fun x t => u x t - v x t) := fun x t => by
    show u x (t + T) - v x (t + T) = u x t - v x t
    rw [hup x t, hvp x t]
  have hdelta : ∀ δ : ℝ, 0 < δ → ∀ p ∈ Omega,
      u p.1 p.2 - v p.1 p.2 - δ * bumpBarrier p.1 ≤ 0 := by
    intro δ hδ
    have hb2 : C21On (fun x _ => δ * bumpBarrier x) Omega := c21On_const_mul_bump δ
    have hd2 : C21On (fun x t => (u x t - v x t) - δ * bumpBarrier x) Omega := hw2.sub hb2
    have hdp : TPeriodic T (fun x t => (u x t - v x t) - δ * bumpBarrier x) := fun x t => by
      show (u x (t + T) - v x (t + T)) - δ * bumpBarrier x
        = (u x t - v x t) - δ * bumpBarrier x
      rw [hup x t, hvp x t]
    have hdbc : ∀ t, (fun x t => (u x t - v x t) - δ * bumpBarrier x) (-1) t = 0 ∧
        (fun x t => (u x t - v x t) - δ * bumpBarrier x) 1 t = 0 := fun t => by
      constructor
      · show (u (-1) t - v (-1) t) - δ * bumpBarrier (-1) = 0
        rw [(hubc t).1, (hvbc t).1, bumpBarrier_bc.1]; ring
      · show (u 1 t - v 1 t) - δ * bumpBarrier 1 = 0
        rw [(hubc t).2, (hvbc t).2, bumpBarrier_bc.2]; ring
    have hdL : ∀ p ∈ Omega,
        0 < LinOp a b ε (fun x t => (u x t - v x t) - δ * bumpBarrier x) p.1 p.2 := by
      intro p hp
      have hsplit := linOp_sub_of_C21On (a := a) (b := b) (ε := ε)
        (u := fun x t => u x t - v x t) (v := fun x _ => δ * bumpBarrier x)
        (x := p.1) (t := p.2) hw2 hb2 hp
      rw [hsplit]
      rw [linOp_const_mul_bumpBarrier a b ε δ p.1 p.2]
      have h1 := hW p hp
      have h2 := hPsi p hp
      nlinarith [h1, h2, hδ]
    have := comparison_principle a b T α LPT hT hb hε
      (fun x t => (u x t - v x t) - δ * bumpBarrier x) (fun _ _ => 0)
      (by simpa using hd2) (by simpa using hdp) (by simpa using hdbc) (by simpa using hdL)
    intro p hp
    have h0 := this p hp
    simpa using h0
  intro p hp
  have hpsi_pos : 0 < bumpBarrier p.1 := by
    have hx : p.1 ∈ Set.Ioo (-1 : ℝ) 1 := hp.1
    have h1 : -1 < p.1 := hx.1
    have h2 : p.1 < 1 := hx.2
    unfold bumpBarrier
    nlinarith [h1, h2]
  by_contra hcon
  have hwpos0 : 0 < u p.1 p.2 - v p.1 p.2 := not_le.mp hcon
  set w : ℝ := u p.1 p.2 - v p.1 p.2 with hwdef
  have hwpos : 0 < w := hwpos0
  have hδpos : 0 < w / (2 * bumpBarrier p.1) := by positivity
  have hle := hdelta (w / (2 * bumpBarrier p.1)) hδpos p hp
  have hval : (w / (2 * bumpBarrier p.1)) * bumpBarrier p.1 = w / 2 := by
    field_simp
  linarith [hle, hval]
end Diplom
namespace Diplom
open DiplomPDE
def MaxPrincipleWeak (a b : ℝ → ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ u, C21On u Omega → TPeriodic T u →
    (∀ p ∈ Omega, 0 ≤ LinOp a b ε u p.1 p.2) →
    (∀ t, u (-1) t = 0 ∧ u 1 t = 0) →
    ∀ p ∈ Omega, u p.1 p.2 ≤ 0
theorem c21On_neg {f : ℝ → ℝ → ℝ} (hf : C21On f Omega) :
    C21On (fun x t => -f x t) Omega := by
  unfold C21On at *
  simpa using hf.neg
theorem linOp_neg_of_C21On (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : C21On u Omega) (p : ℝ × ℝ) (hp : p ∈ Omega) :
    LinOp a b ε (fun x t => -u x t) p.1 p.2 = -LinOp a b ε u p.1 p.2 := by
  have hzero : C21On (fun _ _ => (0 : ℝ)) Omega := by
    unfold C21On
    fun_prop
  have hsplit := linOp_sub_of_C21On (a := a) (b := b) (ε := ε)
    (u := fun _ _ => (0 : ℝ)) (v := u) (x := p.1) (t := p.2) hzero hu hp
  have hc : LinOp a b ε (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := by
    rw [linOp_const]
    ring
  have hfun : (fun x t => (0 : ℝ) - u x t) = fun x t => -u x t := by
    funext x t
    ring
  rw [hfun, hc] at hsplit
  linarith
theorem uniqueness_on_Omega_of_weakMP (a b : ℝ → ℝ → ℝ) (T ε : ℝ)
    (hMP : MaxPrincipleWeak a b T ε) :
    ∀ g u v, IsLinearSolution a b g T ε u → IsLinearSolution a b g T ε v →
      ∀ x t, (x, t) ∈ Omega → u x t = v x t := by
  intro g u v hu hv x t hxt
  by_contra hne
  set w : ℝ → ℝ → ℝ := fun x t => u x t - v x t with hw
  have hw2 : C21On w Omega := hu.smooth.sub hv.smooth
  have hwp : TPeriodic T w := fun x t => by
    show u x (t + T) - v x (t + T) = u x t - v x t
    rw [hu.periodic x t, hv.periodic x t]
  have hwbc : ∀ t, w (-1) t = 0 ∧ w 1 t = 0 := fun t => by
    constructor
    · show u (-1) t - v (-1) t = 0
      rw [(hu.bc t).1, (hv.bc t).1]
      ring
    · show u 1 t - v 1 t = 0
      rw [(hu.bc t).2, (hv.bc t).2]
      ring
  have hwL0 : ∀ p ∈ Omega, LinOp a b ε w p.1 p.2 = 0 := by
    intro p hp
    have hsplit := linOp_sub_of_C21On (a := a) (b := b) (ε := ε)
      (u := u) (v := v) (x := p.1) (t := p.2) hu.smooth hv.smooth hp
    have heq : (fun x t => u x t - v x t) = w := rfl
    rw [heq] at hsplit
    rw [hsplit, hu.eq p hp, hv.eq p hp]
    ring
  have hwL : ∀ p ∈ Omega, 0 ≤ LinOp a b ε w p.1 p.2 := fun p hp => by
    rw [hwL0 p hp]
  have hwle : ∀ p ∈ Omega, w p.1 p.2 ≤ 0 := hMP w hw2 hwp hwL hwbc
  have hneg2 : C21On (fun x t => -w x t) Omega := c21On_neg hw2
  have hnegp : TPeriodic T (fun x t => -w x t) := fun x t => by
    show -w x (t + T) = -w x t
    rw [hwp x t]
  have hnegbc : ∀ t, (fun x t => -w x t) (-1) t = 0 ∧ (fun x t => -w x t) 1 t = 0 :=
    fun t => by
      constructor
      · show -w (-1) t = 0
        rw [(hwbc t).1]
        ring
      · show -w 1 t = 0
        rw [(hwbc t).2]
        ring
  have hnegL : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => -w x t) p.1 p.2 := by
    intro p hp
    rw [linOp_neg_of_C21On a b ε w hw2 p hp, hwL0 p hp]
    norm_num
  have hnegle : ∀ p ∈ Omega, (fun x t => -w x t) p.1 p.2 ≤ 0 := hMP _ hneg2 hnegp hnegL hnegbc
  have h1 : w x t ≤ 0 := hwle (x, t) hxt
  have h2 : (fun x t => -w x t) x t ≤ 0 := hnegle (x, t) hxt
  have h3 : w x t = 0 := by
    show w x t = 0
    linarith
  have h4 : u x t - v x t = 0 := h3
  exact hne (by linarith)
end Diplom
namespace Diplom
open DiplomPDE
structure LinearParabolicTheoryOnOmega (a b : ℝ → ℝ → ℝ) (T α : ℝ) : Prop where
  solvable : 0 < T → TPeriodic T a → TPeriodic T b → 0 < α → α ≤ 1 →
    ∀ ε > 0, ∀ g : ℝ → ℝ → ℝ,
      HolderOn α g Omega → TPeriodic T g →
      ∃ u, IsLinearSolution a b g T ε u
  maxPrincipleWeak : ∀ ε > 0, MaxPrincipleWeak a b T ε
  schauder : 0 < T → 0 < α → α ≤ 1 → ∀ ε > 0,
    ∃ C, 0 < C ∧ ∀ g u K0 Kα,
      IsLinearSolution a b g T ε u →
      (∀ p ∈ Omega, |g p.1 p.2| ≤ K0) →
      (∀ p ∈ Omega, ∀ q ∈ Omega,
        |g p.1 p.2 - g q.1 q.2| ≤ Kα * dist p q ^ α) →
      ∀ p ∈ Omega, |u p.1 p.2| ≤ C * (K0 + Kα)
theorem maxPrinciple_weak_of_LPT (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    {ε : ℝ} (hε : 0 < ε)
    (hPsi : ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0) :
    MaxPrincipleWeak a b T ε := by
  intro u hu2 hup huL hubc
  have hzero2 : C21On (fun _ _ => (0 : ℝ)) Omega := by
    unfold C21On
    fun_prop
  have hzerop : TPeriodic T (fun _ _ => (0 : ℝ)) := fun x t => rfl
  have hzerobc : ∀ t : ℝ, (fun _ _ => (0 : ℝ)) (-1) t = 0 ∧ (fun _ _ => (0 : ℝ)) 1 t = 0 := by
    intro t
    constructor <;> rfl
  have hW : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => u x t - (fun _ _ => (0 : ℝ)) x t) p.1 p.2 := by
    intro p hp
    have heq : (fun x t => u x t - (fun _ _ => (0 : ℝ)) x t) = u := by
      funext x t
      simp
    rw [heq]
    exact huL p hp
  have h := comparison_principle_weak a b T α LPT hT hb hε u (fun _ _ => (0 : ℝ))
    hu2 hzero2 hup hzerop hubc hzerobc hPsi hW
  intro p hp
  have := h p hp
  simpa using this
theorem LinearParabolicTheory.toOnOmega (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    (hPsi : ∀ ε > 0, ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0) :
    LinearParabolicTheoryOnOmega a b T α where
  solvable := LPT.solvable
  maxPrincipleWeak := fun ε hε => maxPrinciple_weak_of_LPT a b T α LPT hT hb hε (hPsi ε hε)
  schauder := LPT.schauder
theorem LinearParabolicTheoryOnOmega.maxPrinciple (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheoryOnOmega a b T α) {ε : ℝ} (hε : 0 < ε)
    (u : ℝ → ℝ → ℝ) (hu2 : C21On u Omega) (hup : TPeriodic T u)
    (huL : ∀ p ∈ Omega, 0 < LinOp a b ε u p.1 p.2)
    (hubc : ∀ t, u (-1) t = 0 ∧ u 1 t = 0) :
    ∀ p ∈ Omega, u p.1 p.2 ≤ 0 :=
  LPT.maxPrincipleWeak ε hε u hu2 hup (fun p hp => le_of_lt (huL p hp)) hubc
theorem LinearParabolicTheoryOnOmega.uniqueness_on_Omega (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheoryOnOmega a b T α) {ε : ℝ} (hε : 0 < ε) :
    ∀ g u v, IsLinearSolution a b g T ε u → IsLinearSolution a b g T ε v →
      ∀ x t, (x, t) ∈ Omega → u x t = v x t :=
  uniqueness_on_Omega_of_weakMP a b T ε (LPT.maxPrincipleWeak ε hε)
theorem LinearParabolicTheoryOnOmega.toLPT (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheoryOnOmega a b T α)
    (huniq : 0 < T → ∀ ε > 0, ∀ g u v,
      IsLinearSolution a b g T ε u → IsLinearSolution a b g T ε v → u = v) :
    LinearParabolicTheory a b T α where
  solvable := LPT.solvable
  uniqueness := huniq
  maximumPrinciple := fun _hT _hb _ε hε u hu2 hup huL hubc =>
    LinearParabolicTheoryOnOmega.maxPrinciple a b T α LPT hε u hu2 hup huL hubc
  schauder := LPT.schauder
end Diplom
namespace Diplom
open DiplomPDE
namespace IsUpperSolution
variable {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 : ℝ → ℝ} {uMinus uPlus : ℝ → ℝ}
  {T ε : ℝ} {β : ℝ → ℝ → ℝ}
theorem c21_minus (h : IsUpperSolution A f x0 uMinus uPlus T ε β) :
    C21On β (OmegaMinus x0) :=
  h.c21.mono (fun _ hp => Or.inl hp)
theorem c21_plus (h : IsUpperSolution A f x0 uMinus uPlus T ε β) :
    C21On β (OmegaPlus x0) :=
  h.c21.mono (fun _ hp => Or.inr hp)
theorem operator_le_minus (h : IsUpperSolution A f x0 uMinus uPlus T ε β)
    {p : ℝ × ℝ} (hp : p ∈ OmegaMinus x0) : NOp A f ε β p.1 p.2 ≤ 0 :=
  h.operator p (Or.inl hp)
theorem operator_le_plus (h : IsUpperSolution A f x0 uMinus uPlus T ε β)
    {p : ℝ × ℝ} (hp : p ∈ OmegaPlus x0) : NOp A f ε β p.1 p.2 ≤ 0 :=
  h.operator p (Or.inr hp)
theorem bc_left (h : IsUpperSolution A f x0 uMinus uPlus T ε β) (t : ℝ) :
    uMinus t ≤ β (-1) t :=
  (h.boundary t).1
theorem bc_right (h : IsUpperSolution A f x0 uMinus uPlus T ε β) (t : ℝ) :
    uPlus t ≤ β 1 t :=
  (h.boundary t).2
end IsUpperSolution
namespace IsLowerSolution
variable {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 : ℝ → ℝ} {uMinus uPlus : ℝ → ℝ}
  {T ε : ℝ} {α : ℝ → ℝ → ℝ}
theorem c21_minus (h : IsLowerSolution A f x0 uMinus uPlus T ε α) :
    C21On α (OmegaMinus x0) :=
  h.c21.mono (fun _ hp => Or.inl hp)
theorem c21_plus (h : IsLowerSolution A f x0 uMinus uPlus T ε α) :
    C21On α (OmegaPlus x0) :=
  h.c21.mono (fun _ hp => Or.inr hp)
theorem operator_nonneg_minus (h : IsLowerSolution A f x0 uMinus uPlus T ε α)
    {p : ℝ × ℝ} (hp : p ∈ OmegaMinus x0) : 0 ≤ NOp A f ε α p.1 p.2 :=
  h.operator p (Or.inl hp)
theorem operator_nonneg_plus (h : IsLowerSolution A f x0 uMinus uPlus T ε α)
    {p : ℝ × ℝ} (hp : p ∈ OmegaPlus x0) : 0 ≤ NOp A f ε α p.1 p.2 :=
  h.operator p (Or.inr hp)
theorem bc_left (h : IsLowerSolution A f x0 uMinus uPlus T ε α) (t : ℝ) :
    α (-1) t ≤ uMinus t :=
  (h.boundary t).1
theorem bc_right (h : IsLowerSolution A f x0 uMinus uPlus T ε α) (t : ℝ) :
    α 1 t ≤ uPlus t :=
  (h.boundary t).2
end IsLowerSolution
namespace IsOrderedBarrierPair
variable {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 : ℝ → ℝ} {uMinus uPlus : ℝ → ℝ}
  {T ε : ℝ} {α β : ℝ → ℝ → ℝ}
theorem lower_of (h : IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β) :
    IsLowerSolution A f x0 uMinus uPlus T ε α :=
  h.lower
theorem upper_of (h : IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β) :
    IsUpperSolution A f x0 uMinus uPlus T ε β :=
  h.upper
theorem ordered_of (h : IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β)
    {p : ℝ × ℝ} (hp : p ∈ OmegaBar) : α p.1 p.2 ≤ β p.1 p.2 :=
  h.ordered p hp
end IsOrderedBarrierPair
end Diplom
namespace Diplom
open DiplomPDE
theorem NOp_zeroA (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    NOp (fun _ _ _ _ => (0 : ℝ)) f ε u x t
      = LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u x t - f (u x t) x t ε := by
  unfold NOp LinOp
  ring
theorem NOp_sub_zeroA (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega) (x t : ℝ) (hxt : (x, t) ∈ Omega) :
    NOp (fun _ _ _ _ => (0 : ℝ)) f ε β x t - NOp (fun _ _ _ _ => (0 : ℝ)) f ε α x t
      = LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε
          (fun x t => β x t - α x t) x t
        - (f (β x t) x t ε - f (α x t) x t ε) := by
  rw [NOp_zeroA, NOp_zeroA]
  have hsub := linOp_sub_of_C21On (a := fun _ _ => (0 : ℝ)) (b := fun _ _ => (0 : ℝ))
    (ε := ε) (u := β) (v := α) (x := x) (t := t) hβ hα hxt
  rw [hsub]
  ring
theorem NOp_le_of_linOp_le (f : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega)
    (hmono : ∀ p q x t e, p ≤ q → f p x t e ≤ f q x t e)
    (horder : ∀ x t, α x t ≤ β x t)
    (x t : ℝ) (hxt : (x, t) ∈ Omega)
    (hlin : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε
        (fun x t => β x t - α x t) x t ≤ 0) :
    NOp (fun _ _ _ _ => (0 : ℝ)) f ε β x t ≤ NOp (fun _ _ _ _ => (0 : ℝ)) f ε α x t := by
  have h := NOp_sub_zeroA f ε β α hβ hα x t hxt
  have hf : 0 ≤ f (β x t) x t ε - f (α x t) x t ε := by
    have := hmono (α x t) (β x t) x t ε (horder x t)
    linarith
  linarith [h, hlin, hf]
end Diplom
namespace Diplom
open DiplomPDE
theorem NOp_sub_affine (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (A0 B : ℝ → ℝ → ℝ → ℝ) (ε : ℝ)
    (a b : ℝ → ℝ → ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega) (x t : ℝ) (hxt : (x, t) ∈ Omega)
    (hA : ∀ p x t e, A p x t e = A0 x t e + B x t e * p)
    (ha : a x t = A (β x t) x t ε)
    (hb : b x t = B x t ε * ux α x t) :
    NOp A f ε β x t - NOp A f ε α x t
      = LinOp a b ε (fun x t => β x t - α x t) x t
        - (f (β x t) x t ε - f (α x t) x t ε) := by
  have hlin := linOp_sub_of_C21On (a := a) (b := b) (ε := ε) (u := β) (v := α)
    (x := x) (t := t) hβ hα hxt
  rw [hlin]
  unfold NOp LinOp
  rw [ha, hb, hA (β x t) x t ε, hA (α x t) x t ε]
  ring
theorem NOp_le_of_linOp_le_affine (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (A0 B : ℝ → ℝ → ℝ → ℝ) (ε : ℝ)
    (a b : ℝ → ℝ → ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega)
    (hmono : ∀ p q x t e, p ≤ q → f p x t e ≤ f q x t e)
    (horder : ∀ x t, α x t ≤ β x t)
    (x t : ℝ) (hxt : (x, t) ∈ Omega)
    (hA : ∀ p x t e, A p x t e = A0 x t e + B x t e * p)
    (ha : a x t = A (β x t) x t ε)
    (hb : b x t = B x t ε * ux α x t)
    (hlin : LinOp a b ε (fun x t => β x t - α x t) x t ≤ 0) :
    NOp A f ε β x t ≤ NOp A f ε α x t := by
  have h := NOp_sub_affine A f A0 B ε a b β α hβ hα x t hxt hA ha hb
  have hf : 0 ≤ f (β x t) x t ε - f (α x t) x t ε := by
    have := hmono (α x t) (β x t) x t ε (horder x t)
    linarith
  linarith [h, hlin, hf]
end Diplom
namespace Diplom
open DiplomPDE
theorem min_principle_zero_bc (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    {ε : ℝ} (hε : 0 < ε) (w : ℝ → ℝ → ℝ)
    (hw2 : C21On w Omega) (hwp : TPeriodic T w)
    (hwbc : ∀ t, w (-1) t = 0 ∧ w 1 t = 0)
    (hPsi : ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0)
    (hL : ∀ p ∈ Omega, LinOp a b ε w p.1 p.2 ≤ 0) :
    ∀ p ∈ Omega, 0 ≤ w p.1 p.2 := by
  have hzero2 : C21On (fun _ _ => (0 : ℝ)) Omega := by
    unfold C21On
    fun_prop
  have hzerop : TPeriodic T (fun _ _ => (0 : ℝ)) := fun x t => rfl
  have hzerobc : ∀ t : ℝ, (fun _ _ => (0 : ℝ)) (-1) t = 0 ∧ (fun _ _ => (0 : ℝ)) 1 t = 0 := by
    intro t
    constructor <;> rfl

  have hW : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => (fun _ _ => (0 : ℝ)) x t - w x t) p.1 p.2 := by
    intro p hp
    have hfun : (fun x t => (fun _ _ => (0 : ℝ)) x t - w x t) = fun x t => -w x t := by
      funext x t
      simp
    rw [hfun, linOp_neg_of_C21On a b ε w hw2 p hp]
    have := hL p hp
    linarith
  have h := comparison_principle_weak a b T α LPT hT hb hε (fun _ _ => (0 : ℝ)) w
    hzero2 hw2 hzerop hwp hzerobc hwbc hPsi hW
  intro p hp
  have := h p hp
  simpa using this
theorem max_principle_zero_bc (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    {ε : ℝ} (hε : 0 < ε) (w : ℝ → ℝ → ℝ)
    (hw2 : C21On w Omega) (hwp : TPeriodic T w)
    (hwbc : ∀ t, w (-1) t = 0 ∧ w 1 t = 0)
    (hPsi : ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0)
    (hL : ∀ p ∈ Omega, 0 ≤ LinOp a b ε w p.1 p.2) :
    ∀ p ∈ Omega, w p.1 p.2 ≤ 0 := by
  have hzero2 : C21On (fun _ _ => (0 : ℝ)) Omega := by
    unfold C21On
    fun_prop
  have hzerop : TPeriodic T (fun _ _ => (0 : ℝ)) := fun x t => rfl
  have hzerobc : ∀ t : ℝ, (fun _ _ => (0 : ℝ)) (-1) t = 0 ∧ (fun _ _ => (0 : ℝ)) 1 t = 0 := by
    intro t
    constructor <;> rfl
  have hW : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => w x t - (fun _ _ => (0 : ℝ)) x t) p.1 p.2 := by
    intro p hp
    have hfun : (fun x t => w x t - (fun _ _ => (0 : ℝ)) x t) = w := by
      funext x t
      simp
    rw [hfun]
    exact hL p hp
  have h := comparison_principle_weak a b T α LPT hT hb hε w (fun _ _ => (0 : ℝ))
    hw2 hzero2 hwp hzerop hwbc hzerobc hPsi hW
  intro p hp
  have := h p hp
  simpa using this
theorem comparison_zero_bc (a b : ℝ → ℝ → ℝ) (T α : ℝ)
    (LPT : LinearParabolicTheory a b T α) (hT : 0 < T) (hb : ∀ x t, 0 ≤ b x t)
    {ε : ℝ} (hε : 0 < ε) (u v : ℝ → ℝ → ℝ)
    (hu2 : C21On u Omega) (hv2 : C21On v Omega)
    (hup : TPeriodic T u) (hvp : TPeriodic T v)
    (hubc : ∀ t, u (-1) t = 0 ∧ u 1 t = 0)
    (hvbc : ∀ t, v (-1) t = 0 ∧ v 1 t = 0)
    (hPsi : ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 < 0)
    (hW : ∀ p ∈ Omega, 0 ≤ LinOp a b ε (fun x t => u x t - v x t) p.1 p.2) :
    ∀ p ∈ Omega, u p.1 p.2 ≤ v p.1 p.2 := by
  intro p hp
  have h := comparison_principle_weak a b T α LPT hT hb hε u v hu2 hv2 hup hvp
    hubc hvbc hPsi hW p hp
  linarith
end Diplom
namespace Diplom
open DiplomPDE
theorem linOp_at_negative_min (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hε : 0 ≤ ε) (hb : 0 ≤ b x t) (hneg : u x t < 0)
    (hux : ux u x t = 0) (huxx : 0 ≤ uxx u x t) (hut : ut u x t = 0) :
    0 ≤ LinOp a b ε u x t := by
  unfold LinOp
  rw [hux, hut]
  have hbu : 0 ≤ -b x t * u x t := by
    have h1 : 0 ≤ -u x t := by linarith
    nlinarith [hb, h1]
  have heu : 0 ≤ ε * uxx u x t := by
    exact mul_nonneg hε huxx
  nlinarith [heu, hbu]
theorem no_negative_interior_min (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hε : 0 ≤ ε) (hb : 0 ≤ b x t)
    (hux : ux u x t = 0) (huxx : 0 ≤ uxx u x t) (hut : ut u x t = 0)
    (hL : LinOp a b ε u x t < 0) :
    0 ≤ u x t := by
  by_contra hcon
  have hcon' : u x t < 0 := not_le.mp hcon
  have h := linOp_at_negative_min a b ε u x t hε hb hcon' hux huxx hut
  linarith
end Diplom
namespace Diplom
open scoped Topology
def stripK (T : ℝ) : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T
theorem exists_min_on_strip (u : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (stripK T)) :
    ∃ p ∈ stripK T, ∀ q ∈ stripK T, u p.1 p.2 ≤ u q.1 q.2 := by
  have hcomp : IsCompact (stripK T) := isCompact_Icc.prod isCompact_Icc
  have hne : (stripK T).Nonempty :=
    ⟨(-1, 0), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hT⟩⟩⟩
  obtain ⟨p, hpK, hpmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨p, hpK, ?_⟩
  intro q hq
  exact hpmin hq
theorem exists_min_of_periodic_reduction (u : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (stripK T))
    (hred : ∀ q ∈ OmegaBar, ∃ q' ∈ stripK T, u q'.1 q'.2 = u q.1 q.2) :
    ∃ p ∈ OmegaBar, ∀ q ∈ OmegaBar, u p.1 p.2 ≤ u q.1 q.2 := by
  obtain ⟨p, hpK, hpmin⟩ := exists_min_on_strip u T hT hcont
  have hpBar : p ∈ OmegaBar := by
    have hsub : stripK T ⊆ OmegaBar := by
      intro q hq
      exact ⟨⟨hq.1.1, hq.1.2⟩, trivial⟩
    exact hsub hpK
  refine ⟨p, hpBar, ?_⟩
  intro q hq
  obtain ⟨q', hq'K, hq'eq⟩ := hred q hq
  have h := hpmin q' hq'K
  rw [hq'eq] at h
  exact h
end Diplom
namespace Diplom
open scoped Topology
theorem periodic_reduce (u : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hper : TPeriodic T u) (x t : ℝ) :
    ∃ t' ∈ Set.Icc 0 T, u x t' = u x t := by
  set g : ℝ → ℝ := fun s => u x s with hg
  have hgper : Function.Periodic g T := fun s => hper x s
  set m : ℤ := ⌊t / T⌋ with hm
  refine ⟨t - m * T, ⟨?_, ?_⟩, ?_⟩
  ·
    have h1 : (m : ℝ) ≤ t / T := by
      rw [hm]
      exact Int.floor_le (t / T)
    have h2 : (m : ℝ) * T ≤ t := by
      have hmul := mul_le_mul_of_nonneg_right h1 hT.le
      have hcancel : t / T * T = t := div_mul_cancel₀ t hT.ne'
      linarith [hmul, hcancel]
    linarith
  ·
    have h1 : t / T < (m : ℝ) + 1 := by
      rw [hm]
      exact Int.lt_floor_add_one (t / T)
    have h2 : t < (m : ℝ) * T + T := by
      have hmul := mul_lt_mul_of_pos_right h1 hT
      have hcancel : t / T * T = t := div_mul_cancel₀ t hT.ne'
      have hexp : ((m : ℝ) + 1) * T = (m : ℝ) * T + T := by ring
      linarith [hmul, hcancel, hexp]
    linarith
  ·
    have hc : Function.Periodic g ((m : ℝ) * T) := by
      have h := hgper.int_mul m
      simpa using h
    have h := hc (t - (m : ℝ) * T)
    have hsimp : (t - (m : ℝ) * T) + (m : ℝ) * T = t := by ring
    rw [hsimp] at h
    exact h.symm
theorem exists_min_of_periodic (u : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hper : TPeriodic T u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar) :
    ∃ p ∈ OmegaBar, ∀ q ∈ OmegaBar, u p.1 p.2 ≤ u q.1 q.2 := by
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (stripK T) :=
    hcont.mono (by
      intro q hq
      exact ⟨hq.1, trivial⟩)
  have hred : ∀ q ∈ OmegaBar, ∃ q' ∈ stripK T, u q'.1 q'.2 = u q.1 q.2 := by
    intro q hq
    obtain ⟨t', ht'mem, ht'eq⟩ := periodic_reduce u T hT hper q.1 q.2
    exact ⟨(q.1, t'), ⟨hq.1, ht'mem⟩, ht'eq⟩
  exact exists_min_of_periodic_reduction u T hT.le hcontK hred
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem fermat_ux (u : ℝ → ℝ → ℝ) (x t : ℝ) (hC21 : C21On u Omega)
    (hxt : (x, t) ∈ Omega)
    (hmin : ∀ q ∈ Omega, u x t ≤ u q.1 q.2) :
    ux u x t = 0 := by
  have hsec : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x u hC21 hxt
  have hderiv : HasDerivAt (fun y => u y t) (deriv (fun y => u y t) x) x :=
    (hsec.differentiableAt (by norm_num)).hasDerivAt
  have hloc : IsLocalMin (fun y => u y t) x := by
    have hmem : Omega ∈ 𝓝 ((x, t) : ℝ × ℝ) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hxt
    have hproj : (fun y : ℝ => (y, t)) ⁻¹' Omega ∈ 𝓝 x := by
      have heq : (fun y : ℝ => (y, t)) ⁻¹' Omega = Set.Ioo (-1 : ℝ) 1 := by
        ext y
        simp [Omega]
      rw [heq]
      exact isOpen_Ioo.mem_nhds hxt.1
    filter_upwards [hproj] with y hy
    exact hmin (y, t) hy
  have := hloc.hasDerivAt_eq_zero hderiv
  show ux u x t = 0
  unfold ux
  exact this
theorem fermat_ut (u : ℝ → ℝ → ℝ) (x t : ℝ) (hC21 : C21On u Omega)
    (hxt : (x, t) ∈ Omega)
    (hmin : ∀ q ∈ Omega, u x t ≤ u q.1 q.2) :
    ut u x t = 0 := by
  have hsec : ContDiffAt ℝ 2 (fun s => u x s) t := contDiffAt_section_t u hC21 hxt
  have hderiv : HasDerivAt (fun s => u x s) (deriv (fun s => u x s) t) t :=
    (hsec.differentiableAt (by norm_num)).hasDerivAt
  have hloc : IsLocalMin (fun s => u x s) t := by
    have hmem : Omega ∈ 𝓝 ((x, t) : ℝ × ℝ) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hxt
    have hproj : (fun s : ℝ => (x, s)) ⁻¹' Omega ∈ 𝓝 t := by
      have heq : (fun s : ℝ => (x, s)) ⁻¹' Omega = Set.univ := by
        ext s
        simp [Omega, hxt.1]
      rw [heq]
      exact univ_mem
    filter_upwards [hproj] with s hs
    exact hmin (x, s) hs
  have := hloc.hasDerivAt_eq_zero hderiv
  show ut u x t = 0
  unfold ut
  exact this
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem max_principle_nonzero_bc (a b : ℝ → ℝ → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hε : 0 ≤ ε) (hb : ∀ x t, 0 ≤ b x t) (u : ℝ → ℝ → ℝ)
    (hC21 : C21On u Omega) (hper : TPeriodic T u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar)
    (hbc : ∀ t, 0 ≤ u (-1) t ∧ 0 ≤ u 1 t)
    (hL : ∀ p ∈ Omega, LinOp a b ε u p.1 p.2 < 0)
    (hsec : ∀ p ∈ OmegaBar, (∀ q ∈ OmegaBar, u p.1 p.2 ≤ u q.1 q.2) →
      -1 < p.1 → p.1 < 1 → 0 ≤ uxx u p.1 p.2) :
    ∀ p ∈ Omega, 0 ≤ u p.1 p.2 := by
  obtain ⟨p0, hp0Bar, hp0min⟩ := exists_min_of_periodic u T hT hper hcont
  have hp0mem : p0.1 ∈ Set.Icc (-1 : ℝ) 1 := hp0Bar.1
  have hminval : 0 ≤ u p0.1 p0.2 := by
    rcases lt_or_ge p0.1 1 with hlt1 | hge1
    · rcases lt_or_ge (-1 : ℝ) p0.1 with hint | hle
      ·
        have hp0Omega : (p0.1, p0.2) ∈ Omega := ⟨⟨hint, hlt1⟩, trivial⟩
        have hminOm : ∀ q ∈ Omega, u p0.1 p0.2 ≤ u q.1 q.2 := by
          intro q hq
          exact hp0min q ⟨⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, trivial⟩
        have hux := fermat_ux u p0.1 p0.2 hC21 hp0Omega hminOm
        have hut := fermat_ut u p0.1 p0.2 hC21 hp0Omega hminOm
        have hs := hsec p0 hp0Bar hp0min hint hlt1
        by_contra hcon
        have hneg : u p0.1 p0.2 < 0 := not_le.mp hcon
        have hnonneg := linOp_at_negative_min a b ε u p0.1 p0.2 hε (hb p0.1 p0.2) hneg hux hs hut
        have hneg' := hL (p0.1, p0.2) hp0Omega
        linarith
      ·
        have hx1 : p0.1 = -1 := le_antisymm hle hp0mem.1
        rw [hx1]
        exact (hbc p0.2).1
    ·
      have hx1 : p0.1 = 1 := le_antisymm hp0mem.2 hge1
      rw [hx1]
      exact (hbc p0.2).2
  intro q hq
  have hqBar : q ∈ OmegaBar := ⟨⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, trivial⟩
  have := hp0min q hqBar
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem second_deriv_nonneg_of_localMin (g : ℝ → ℝ) (x m : ℝ)
    (hd2 : HasDerivAt (deriv g) m x) (hmin : IsLocalMin g x)
    (hcont : ContinuousOn g (Set.Icc x (x + 1)))
    (hdo : DifferentiableOn ℝ g (Set.Ioo x (x + 1))) :
    0 ≤ m := by
  by_contra hcon
  have hm : m < 0 := not_le.mp hcon
  have hm2 : m / 2 < 0 := by linarith
  have hx0 : deriv g x = 0 := hmin.deriv_eq_zero

  have hslope : ∀ᶠ y in 𝓝[≠] x, slope (deriv g) x y < m / 2 :=
    hd2.tendsto_slope.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hslope
  rw [Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ, hδP⟩ := hslope

  set δ' : ℝ := min δ 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'le : δ' ≤ δ := min_le_left δ 1

  have hsign : ∀ y ∈ Set.Ioo x (x + δ'), deriv g y < 0 := by
    intro y hy
    have hyx : 0 < y - x := by linarith [hy.1]
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos hyx]
      linarith [hy.2, hδ'le]
    have hne : y ≠ x := by linarith [hy.1]
    have hs := hδP (y := y) hdist hne
    have hslope_eq : slope (deriv g) x y = (deriv g y - deriv g x) / (y - x) := by
      rw [slope_def_field]
    rw [hslope_eq, hx0] at hs
    have hmul : (deriv g y - 0) / (y - x) * (y - x) < (m / 2) * (y - x) :=
      mul_lt_mul_of_pos_right hs hyx
    have hsimp : (deriv g y - 0) / (y - x) * (y - x) = deriv g y := by
      field_simp
      ring
    rw [hsimp] at hmul
    have hm2neg : (m / 2) * (y - x) < 0 := mul_neg_of_neg_of_pos hm2 hyx
    linarith

  have key : ∀ y ∈ Set.Ioo (0 : ℝ) δ', g (x + y) < g x := by
    intro y hy
    have hxy : x < x + y := by linarith [hy.1]
    have hcontI : ContinuousOn g (Set.Icc x (x + y)) := by
      refine hcont.mono ?_
      intro z hz
      exact ⟨hz.1, by linarith [hz.2, hy.2, hδ'le1]⟩
    have hdoI : DifferentiableOn ℝ g (Set.Ioo x (x + y)) := by
      refine hdo.mono ?_
      intro z hz
      exact ⟨hz.1, by linarith [hz.2, hy.2, hδ'le1]⟩
    obtain ⟨c, hcI, hcslope⟩ := exists_deriv_eq_slope g hxy hcontI hdoI
    have hcsign : deriv g c < 0 := by
      apply hsign c
      constructor
      · exact hcI.1
      · linarith [hcI.2, hy.2]
    have hypos : 0 < (x + y) - x := by linarith
    have hcslope' : deriv g c = (g (x + y) - g x) / ((x + y) - x) := hcslope
    rw [hcslope'] at hcsign
    have hmul : (g (x + y) - g x) / ((x + y) - x) * ((x + y) - x) < 0 :=
      mul_neg_of_neg_of_pos hcsign hypos
    have hsimp : (g (x + y) - g x) / ((x + y) - x) * ((x + y) - x) = g (x + y) - g x := by
      field_simp
    rw [hsimp] at hmul
    linarith

  have hevA : ∀ᶠ z in 𝓝 x, g x ≤ g z := hmin
  rw [Metric.eventually_nhds_iff] at hevA
  obtain ⟨ε, hε, hεA⟩ := hevA
  set y₁ : ℝ := min (ε / 2) (δ' / 2) with hy₁
  have hy₁pos : 0 < y₁ := lt_min (by linarith) (by linarith)
  have hy₁lt : y₁ < δ' := by
    simp only [hy₁]
    have : min (ε / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
    linarith
  have hy₁le : y₁ ≤ ε / 2 := by
    simp only [hy₁]
    exact min_le_left _ _
  have hdist : dist (x + y₁) x < ε := by
    rw [Real.dist_eq, abs_of_pos (show 0 < x + y₁ - x by linarith)]
    have : x + y₁ - x = y₁ := by ring
    rw [this]
    linarith
  have hA := hεA (y := x + y₁) hdist
  have hkey := key y₁ ⟨hy₁pos, hy₁lt⟩
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem hasDerivAt_deriv_of_contDiffAt_two (g : ℝ → ℝ) (x : ℝ)
    (hg2 : ContDiffAt ℝ 2 g x) :
    HasDerivAt (deriv g) (deriv (deriv g) x) x := by
  have h1 : ContDiffAt ℝ 1 (deriv g) x := hg2.derivWithin (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasDerivAt
theorem second_deriv_nonneg_of_contDiffAt (g : ℝ → ℝ) (x : ℝ)
    (hg2 : ContDiffAt ℝ 2 g x) (hmin : IsLocalMin g x)
    (hcont : ContinuousOn g (Set.Icc x (x + 1)))
    (hdo : DifferentiableOn ℝ g (Set.Ioo x (x + 1))) :
    0 ≤ deriv (deriv g) x :=
  second_deriv_nonneg_of_localMin g x (deriv (deriv g) x)
    (hasDerivAt_deriv_of_contDiffAt_two g x hg2) hmin hcont hdo
theorem uxx_nonneg_at_min (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hC21 : C21On u Omega) (hxt : (x, t) ∈ Omega)
    (hmin : ∀ q ∈ Omega, u x t ≤ u q.1 q.2)
    (hcont : ContinuousOn (fun y => u y t) (Set.Icc x (x + 1)))
    (hdo : DifferentiableOn ℝ (fun y => u y t) (Set.Ioo x (x + 1))) :
    0 ≤ uxx u x t := by
  have hsec2 : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x u hC21 hxt

  have hloc : IsLocalMin (fun y => u y t) x := by
    have hmem : Omega ∈ 𝓝 ((x, t) : ℝ × ℝ) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hxt
    have hproj : (fun y : ℝ => (y, t)) ⁻¹' Omega ∈ 𝓝 x := by
      have heq : (fun y : ℝ => (y, t)) ⁻¹' Omega = Set.Ioo (-1 : ℝ) 1 := by
        ext y
        simp [Omega]
      rw [heq]
      exact isOpen_Ioo.mem_nhds hxt.1
    filter_upwards [hproj] with y hy
    exact hmin (y, t) hy
  have h := second_deriv_nonneg_of_contDiffAt (fun y => u y t) x hsec2 hloc hcont hdo
  show 0 ≤ uxx u x t
  unfold uxx
  exact h
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem second_deriv_nonneg_of_localMin_par (g : ℝ → ℝ) (x m δ : ℝ)
    (hd2 : HasDerivAt (deriv g) m x) (hmin : IsLocalMin g x)
    (hδ : 0 < δ)
    (hcont : ContinuousOn g (Set.Icc x (x + δ)))
    (hdo : DifferentiableOn ℝ g (Set.Ioo x (x + δ))) :
    0 ≤ m := by
  by_contra hcon
  have hm : m < 0 := not_le.mp hcon
  have hm2 : m / 2 < 0 := by linarith
  have hx0 : deriv g x = 0 := hmin.deriv_eq_zero
  have hslope : ∀ᶠ y in 𝓝[≠] x, slope (deriv g) x y < m / 2 :=
    hd2.tendsto_slope.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hslope
  rw [Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ₁, hδ₁, hδ₁P⟩ := hslope

  set δ' : ℝ := min δ₁ δ with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ₁ hδ
  have hδ'leδ : δ' ≤ δ := min_le_right δ₁ δ
  have hδ'le₁ : δ' ≤ δ₁ := min_le_left δ₁ δ

  have hsign : ∀ y ∈ Set.Ioo x (x + δ'), deriv g y < 0 := by
    intro y hy
    have hyx : 0 < y - x := by linarith [hy.1]
    have hdist : dist y x < δ₁ := by
      rw [Real.dist_eq, abs_of_pos hyx]
      linarith [hy.2, hδ'le₁]
    have hne : y ≠ x := by linarith [hy.1]
    have hs := hδ₁P (y := y) hdist hne
    have hslope_eq : slope (deriv g) x y = (deriv g y - deriv g x) / (y - x) := by
      rw [slope_def_field]
    rw [hslope_eq, hx0] at hs
    have hmul : (deriv g y - 0) / (y - x) * (y - x) < (m / 2) * (y - x) :=
      mul_lt_mul_of_pos_right hs hyx
    have hsimp : (deriv g y - 0) / (y - x) * (y - x) = deriv g y := by
      field_simp
      ring
    rw [hsimp] at hmul
    have hm2neg : (m / 2) * (y - x) < 0 := mul_neg_of_neg_of_pos hm2 hyx
    linarith

  have key : ∀ y ∈ Set.Ioo (0 : ℝ) δ', g (x + y) < g x := by
    intro y hy
    have hxy : x < x + y := by linarith [hy.1]
    have hyδ : y ≤ δ := by linarith [hy.2, hδ'leδ]
    have hcontI : ContinuousOn g (Set.Icc x (x + y)) := by
      refine hcont.mono ?_
      intro z hz
      exact ⟨hz.1, by linarith [hz.2]⟩
    have hdoI : DifferentiableOn ℝ g (Set.Ioo x (x + y)) := by
      refine hdo.mono ?_
      intro z hz
      exact ⟨hz.1, by linarith [hz.2]⟩
    obtain ⟨c, hcI, hcslope⟩ := exists_deriv_eq_slope g hxy hcontI hdoI
    have hcsign : deriv g c < 0 := by
      apply hsign c
      constructor
      · exact hcI.1
      · linarith [hcI.2, hy.2]
    have hypos : 0 < (x + y) - x := by linarith
    have hcslope' : deriv g c = (g (x + y) - g x) / ((x + y) - x) := hcslope
    rw [hcslope'] at hcsign
    have hmul : (g (x + y) - g x) / ((x + y) - x) * ((x + y) - x) < 0 :=
      mul_neg_of_neg_of_pos hcsign hypos
    have hsimp : (g (x + y) - g x) / ((x + y) - x) * ((x + y) - x) = g (x + y) - g x := by
      field_simp
    rw [hsimp] at hmul
    linarith

  have hevA : ∀ᶠ z in 𝓝 x, g x ≤ g z := hmin
  rw [Metric.eventually_nhds_iff] at hevA
  obtain ⟨ε, hε, hεA⟩ := hevA
  set y₁ : ℝ := min (ε / 2) (δ' / 2) with hy₁
  have hy₁pos : 0 < y₁ := lt_min (by linarith) (by linarith)
  have hy₁lt : y₁ < δ' := by
    simp only [hy₁]
    have : min (ε / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
    linarith
  have hy₁le : y₁ ≤ ε / 2 := by
    simp only [hy₁]
    exact min_le_left _ _
  have hdist : dist (x + y₁) x < ε := by
    rw [Real.dist_eq, abs_of_pos (show 0 < x + y₁ - x by linarith)]
    have hx : x + y₁ - x = y₁ := by ring
    rw [hx]
    linarith
  have hA := hεA (y := x + y₁) hdist
  have hkey := key y₁ ⟨hy₁pos, hy₁lt⟩
  linarith
theorem uxx_nonneg_at_min' (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hC21 : C21On u Omega) (hxt : (x, t) ∈ Omega)
    (hmin : ∀ q ∈ Omega, u x t ≤ u q.1 q.2) :
    0 ≤ uxx u x t := by

  set δ : ℝ := (1 - x) / 2 with hδ
  have hδpos : 0 < δ := by
    simp only [hδ]
    linarith [hxt.1.2]
  have hxδ : x + δ < 1 := by
    simp only [hδ]
    linarith [hxt.1.2]
  have hsec2 : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x u hC21 hxt
  have hloc : IsLocalMin (fun y => u y t) x := by
    have hmem : Omega ∈ 𝓝 ((x, t) : ℝ × ℝ) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hxt
    have hproj : (fun y : ℝ => (y, t)) ⁻¹' Omega ∈ 𝓝 x := by
      have heq : (fun y : ℝ => (y, t)) ⁻¹' Omega = Set.Ioo (-1 : ℝ) 1 := by
        ext y
        simp [Omega]
      rw [heq]
      exact isOpen_Ioo.mem_nhds hxt.1
    filter_upwards [hproj] with y hy
    exact hmin (y, t) hy
  have hcontS : ContinuousOn (fun y => u y t) (Set.Icc x (x + δ)) := by
    intro y hy
    have hyL : -1 < y := by linarith [hy.1, hxt.1.1]
    have hyU : y < 1 := by linarith [hy.2, hxδ]
    have hyΩ : (y, t) ∈ Omega := ⟨⟨hyL, hyU⟩, trivial⟩
    exact ((contDiffAt_section_x u hC21 hyΩ).continuousAt).continuousWithinAt
  have hdoS : DifferentiableOn ℝ (fun y => u y t) (Set.Ioo x (x + δ)) := by
    intro y hy
    have hyL : -1 < y := by linarith [hy.1, hxt.1.1]
    have hyU : y < 1 := by linarith [hy.2, hxδ]
    have hyΩ : (y, t) ∈ Omega := ⟨⟨hyL, hyU⟩, trivial⟩
    exact ((contDiffAt_section_x u hC21 hyΩ).differentiableAt (by norm_num)).differentiableWithinAt
  have hm : HasDerivAt (deriv (fun y => u y t)) (deriv (deriv (fun y => u y t)) x) x :=
    hasDerivAt_deriv_of_contDiffAt_two (fun y => u y t) x hsec2
  have h := second_deriv_nonneg_of_localMin_par (fun y => u y t) x
    (deriv (deriv (fun y => u y t)) x) δ hm hloc hδpos hcontS hdoS
  show 0 ≤ uxx u x t
  unfold uxx
  exact h
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem max_principle_nonzero_bc' (a b : ℝ → ℝ → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hε : 0 ≤ ε) (hb : ∀ x t, 0 ≤ b x t) (u : ℝ → ℝ → ℝ)
    (hC21 : C21On u Omega) (hper : TPeriodic T u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar)
    (hbc : ∀ t, 0 ≤ u (-1) t ∧ 0 ≤ u 1 t)
    (hL : ∀ p ∈ Omega, LinOp a b ε u p.1 p.2 < 0) :
    ∀ p ∈ Omega, 0 ≤ u p.1 p.2 := by
  obtain ⟨p0, hp0Bar, hp0min⟩ := exists_min_of_periodic u T hT hper hcont
  have hp0mem : p0.1 ∈ Set.Icc (-1 : ℝ) 1 := hp0Bar.1
  have hminval : 0 ≤ u p0.1 p0.2 := by
    rcases lt_or_ge p0.1 1 with hlt1 | hge1
    · rcases lt_or_ge (-1 : ℝ) p0.1 with hint | hle
      ·
        have hp0Omega : (p0.1, p0.2) ∈ Omega := ⟨⟨hint, hlt1⟩, trivial⟩
        have hminOm : ∀ q ∈ Omega, u p0.1 p0.2 ≤ u q.1 q.2 := by
          intro q hq
          exact hp0min q ⟨⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, trivial⟩
        have hux := fermat_ux u p0.1 p0.2 hC21 hp0Omega hminOm
        have hut := fermat_ut u p0.1 p0.2 hC21 hp0Omega hminOm
        have hs := uxx_nonneg_at_min' u p0.1 p0.2 hC21 hp0Omega hminOm
        by_contra hcon
        have hneg : u p0.1 p0.2 < 0 := not_le.mp hcon
        have hnonneg := linOp_at_negative_min a b ε u p0.1 p0.2 hε (hb p0.1 p0.2) hneg hux hs hut
        have hneg' := hL (p0.1, p0.2) hp0Omega
        linarith
      · have hx1 : p0.1 = -1 := le_antisymm hle hp0mem.1
        rw [hx1]
        exact (hbc p0.2).1
    · have hx1 : p0.1 = 1 := le_antisymm hp0mem.2 hge1
      rw [hx1]
      exact (hbc p0.2).2
  intro q hq
  have hqBar : q ∈ OmegaBar := ⟨⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, trivial⟩
  have := hp0min q hqBar
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem bumpBarrier_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < bumpBarrier x := by
  simp only [bumpBarrier]
  nlinarith [hx.1, hx.2]
theorem linOp_add_of_C21On (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : C21On u Omega) (hv : C21On v Omega) (x t : ℝ) (hxt : (x, t) ∈ Omega) :
    LinOp a b ε (fun x s => u x s + v x s) x t
      = LinOp a b ε u x t + LinOp a b ε v x t := by
  have h₁ : (fun x s => u x s + v x s) = fun x s => u x s - (-v x s) := by
    funext x s
    ring
  rw [h₁]
  have hsub := linOp_sub_of_C21On (a := a) (b := b) (ε := ε)
    (u := u) (v := fun x s => -v x s) (x := x) (t := t) hu hv.neg hxt
  have hneg := linOp_neg_of_C21On a b ε v hv (x, t) hxt
  rw [hsub, hneg]
  ring
theorem max_principle_nonzero_bc_le (a b : ℝ → ℝ → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hε : 0 ≤ ε) (hb : ∀ x t, 0 ≤ b x t) (u : ℝ → ℝ → ℝ)
    (hC21 : C21On u Omega) (hper : TPeriodic T u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar)
    (hbc : ∀ t, 0 ≤ u (-1) t ∧ 0 ≤ u 1 t)
    (hL : ∀ p ∈ Omega, LinOp a b ε u p.1 p.2 ≤ 0)
    (hΨ : ∃ c, 0 < c ∧ ∀ p ∈ Omega,
      LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 ≤ -c) :
    ∀ p ∈ Omega, 0 ≤ u p.1 p.2 := by
  obtain ⟨c, hcpos, hΨc⟩ := hΨ

  have hmain : ∀ δ : ℝ, 0 < δ → ∀ p ∈ Omega, 0 ≤ u p.1 p.2 + δ * bumpBarrier p.1 := by
    intro δ hδ p hp
    set v : ℝ → ℝ → ℝ := fun x s => u x s + δ * bumpBarrier x with hv
    have hψ2 : C21On (fun x s => δ * bumpBarrier x) Omega := by
      unfold C21On bumpBarrier
      fun_prop
    have hv2 : C21On v Omega := by
      show C21On (fun x s => u x s + δ * bumpBarrier x) Omega
      unfold C21On at *
      exact hC21.add hψ2
    have hvp : TPeriodic T v := fun x s => by
      show u x (s + T) + δ * bumpBarrier x = u x s + δ * bumpBarrier x
      rw [hper x s]
    have hvcont : ContinuousOn (fun q : ℝ × ℝ => v q.1 q.2) OmegaBar := by
      have hψcont : ContinuousOn (fun q : ℝ × ℝ => δ * bumpBarrier q.1) OmegaBar := by
        have hbump : Continuous (fun q : ℝ × ℝ => bumpBarrier q.1) := by
          have : (fun q : ℝ × ℝ => bumpBarrier q.1) = fun q => (1 - q.1 ^ 2) := by
            funext q
            simp only [bumpBarrier]
          rw [this]
          fun_prop
        exact (continuous_const.mul hbump).continuousOn
      have hfun : (fun q : ℝ × ℝ => v q.1 q.2)
          = fun q => u q.1 q.2 + δ * bumpBarrier q.1 := rfl
      rw [hfun]
      exact hcont.add hψcont
    have hvbc : ∀ t, 0 ≤ v (-1) t ∧ 0 ≤ v 1 t := fun t => by
      have h1 : v (-1) t = u (-1) t := by
        show u (-1) t + δ * bumpBarrier (-1) = u (-1) t
        rw [bumpBarrier_bc.1]
        ring
      have h2 : v 1 t = u 1 t := by
        show u 1 t + δ * bumpBarrier 1 = u 1 t
        rw [bumpBarrier_bc.2]
        ring
      rw [h1, h2]
      exact hbc t
    have hvL : ∀ q ∈ Omega, LinOp a b ε v q.1 q.2 < 0 := by
      intro q hq
      have hadd : LinOp a b ε v q.1 q.2
          = LinOp a b ε u q.1 q.2 + LinOp a b ε (fun x s => δ * bumpBarrier x) q.1 q.2 := by
        show LinOp a b ε (fun x s => u x s + δ * bumpBarrier x) q.1 q.2
          = LinOp a b ε u q.1 q.2 + LinOp a b ε (fun x s => δ * bumpBarrier x) q.1 q.2
        exact linOp_add_of_C21On a b ε u (fun x s => δ * bumpBarrier x) hC21 hψ2 q.1 q.2 hq
      have hmul : LinOp a b ε (fun x s => δ * bumpBarrier x) q.1 q.2
          = δ * LinOp a b ε (fun x _ => bumpBarrier x) q.1 q.2 :=
        linOp_const_mul_bumpBarrier a b ε δ q.1 q.2
      have hbnd := hΨc q hq
      have hneg : LinOp a b ε (fun x _ => bumpBarrier x) q.1 q.2 ≤ -c := hbnd
      have hle := hL q hq
      rw [hadd, hmul]
      nlinarith [hneg, hle, hδ, hcpos]
    exact max_principle_nonzero_bc' a b ε T hT hε hb v hv2 hvp hvcont hvbc hvL p hp

  intro p hp
  have hψpos : 0 < bumpBarrier p.1 := bumpBarrier_pos hp.1
  by_contra hcon
  have hneg : u p.1 p.2 < 0 := not_le.mp hcon
  set δ : ℝ := -(u p.1 p.2) / (2 * bumpBarrier p.1) with hδdef
  have hδpos : 0 < δ := by
    apply div_pos (by linarith) (by nlinarith)
  have hineq := hmain δ hδpos p hp
  have hval : u p.1 p.2 + δ * bumpBarrier p.1 = u p.1 p.2 / 2 := by
    simp only [hδdef]
    field_simp
    ring
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem quantitative_barrier (a b : ℝ → ℝ → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hacont : ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) OmegaBar)
    (hbcont : ContinuousOn (fun p : ℝ × ℝ => b p.1 p.2) OmegaBar)
    (hap : TPeriodic T a) (hbp : TPeriodic T b)
    (hpt : ∀ p ∈ OmegaBar,
      0 < 2 * ε + b p.1 p.2 * bumpBarrier p.1 - 2 * a p.1 p.2 * p.1) :
    ∃ c, 0 < c ∧ ∀ p ∈ Omega, LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 ≤ -c := by
  set F : ℝ → ℝ → ℝ := fun x s =>
    2 * ε + b x s * bumpBarrier x - 2 * a x s * x with hF

  have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) OmegaBar := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => b p.1 p.2 * bumpBarrier p.1) OmegaBar := by
      have hbump : Continuous (fun p : ℝ × ℝ => bumpBarrier p.1) := by
        have : (fun p : ℝ × ℝ => bumpBarrier p.1) = fun p => 1 - p.1 ^ 2 := by
          funext p
          simp only [bumpBarrier]
        rw [this]
        fun_prop
      exact hbcont.mul hbump.continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => 2 * a p.1 p.2 * p.1) OmegaBar := by
      have hproj : ContinuousOn (fun p : ℝ × ℝ => p.1) OmegaBar := continuous_fst.continuousOn
      have := (hacont.const_mul 2).mul hproj
      have hfun : ((fun p : ℝ × ℝ => 2 * a p.1 p.2) * fun p => p.1)
          = fun p => 2 * a p.1 p.2 * p.1 := rfl
      rw [hfun] at this
      exact this
    have hconst : ContinuousOn (fun _ : ℝ × ℝ => 2 * ε) OmegaBar := continuous_const.continuousOn
    have hfun : (fun p : ℝ × ℝ => F p.1 p.2)
        = fun p => 2 * ε + b p.1 p.2 * bumpBarrier p.1 - 2 * a p.1 p.2 * p.1 := rfl
    rw [hfun]
    exact (hconst.add h1).sub h2

  have hKcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (stripK T) :=
    hFcont.mono (by
      intro q hq
      exact ⟨hq.1, trivial⟩)
  obtain ⟨q0, hq0K, hq0min⟩ := exists_min_on_strip (fun x s => F x s) T hT.le hKcont
  have hq0Bar : q0 ∈ OmegaBar := ⟨⟨hq0K.1.1, hq0K.1.2⟩, trivial⟩
  have hmpos : 0 < F q0.1 q0.2 := hpt q0 hq0Bar

  have hFper : TPeriodic T F := fun x s => by
    show 2 * ε + b x (s + T) * bumpBarrier x - 2 * a x (s + T) * x
      = 2 * ε + b x s * bumpBarrier x - 2 * a x s * x
    rw [hbp x s, hap x s]
  refine ⟨F q0.1 q0.2, hmpos, ?_⟩
  intro p hp

  obtain ⟨t', ht'mem, ht'eq⟩ := periodic_reduce F T hT hFper p.1 p.2
  have hpBar : p ∈ OmegaBar := ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, trivial⟩
  have ht'Bar : (p.1, t') ∈ OmegaBar := ⟨hpBar.1, trivial⟩
  have hge : F q0.1 q0.2 ≤ F p.1 t' := hq0min (p.1, t') ⟨hpBar.1, ht'mem⟩
  have hval : F p.1 p.2 = F p.1 t' := ht'eq.symm

  have hlin : LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 = -F p.1 p.2 := by
    rw [linOp_bumpBarrier]
    show -(2 * ε) + 2 * a p.1 p.2 * p.1 - b p.1 p.2 * bumpBarrier p.1 = -F p.1 p.2
    show -(2 * ε) + 2 * a p.1 p.2 * p.1 - b p.1 p.2 * bumpBarrier p.1
      = -(2 * ε + b p.1 p.2 * bumpBarrier p.1 - 2 * a p.1 p.2 * p.1)
    ring
  rw [hlin, hval]
  linarith
theorem max_principle_nonzero_bc_le' (a b : ℝ → ℝ → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hε : 0 ≤ ε) (hb : ∀ x t, 0 ≤ b x t) (u : ℝ → ℝ → ℝ)
    (hC21 : C21On u Omega) (hper : TPeriodic T u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar)
    (hbc : ∀ t, 0 ≤ u (-1) t ∧ 0 ≤ u 1 t)
    (hL : ∀ p ∈ Omega, LinOp a b ε u p.1 p.2 ≤ 0)
    (hacont : ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) OmegaBar)
    (hbcont : ContinuousOn (fun p : ℝ × ℝ => b p.1 p.2) OmegaBar)
    (hap : TPeriodic T a) (hbp : TPeriodic T b)
    (hpt : ∀ p ∈ OmegaBar,
      0 < 2 * ε + b p.1 p.2 * bumpBarrier p.1 - 2 * a p.1 p.2 * p.1) :
    ∀ p ∈ Omega, 0 ≤ u p.1 p.2 :=
  max_principle_nonzero_bc_le a b ε T hT hε hb u hC21 hper hcont hbc hL
    (quantitative_barrier a b ε T hT hacont hbcont hap hbp hpt)
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem xDerivRight_sub (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableWithinAt ℝ (fun y => u y t) (Set.Ioi x) x)
    (hv : DifferentiableWithinAt ℝ (fun y => v y t) (Set.Ioi x) x) :
    xDerivRight (fun y s => u y s - v y s) x t
      = xDerivRight u x t - xDerivRight v x t := by
  unfold xDerivRight
  have hfun : (fun y => (fun y s => u y s - v y s) y t)
      = fun y => u y t - v y t := rfl
  rw [hfun]
  exact derivWithin_sub hu hv
theorem xDerivLeft_sub (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu : DifferentiableWithinAt ℝ (fun y => u y t) (Set.Iio x) x)
    (hv : DifferentiableWithinAt ℝ (fun y => v y t) (Set.Iio x) x) :
    xDerivLeft (fun y s => u y s - v y s) x t
      = xDerivLeft u x t - xDerivLeft v x t := by
  unfold xDerivLeft
  have hfun : (fun y => (fun y s => u y s - v y s) y t)
      = fun y => u y t - v y t := rfl
  rw [hfun]
  exact derivWithin_sub hu hv
theorem jump_of_upper_lower (β α : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (t : ℝ)
    (hβ : xDerivRight β (x0 t) t - xDerivLeft β (x0 t) t ≤ 0)
    (hα : 0 ≤ xDerivRight α (x0 t) t - xDerivLeft α (x0 t) t)
    (hβR : DifferentiableWithinAt ℝ (fun y => β y t) (Set.Ioi (x0 t)) (x0 t))
    (hβL : DifferentiableWithinAt ℝ (fun y => β y t) (Set.Iio (x0 t)) (x0 t))
    (hαR : DifferentiableWithinAt ℝ (fun y => α y t) (Set.Ioi (x0 t)) (x0 t))
    (hαL : DifferentiableWithinAt ℝ (fun y => α y t) (Set.Iio (x0 t)) (x0 t)) :
    xDerivRight (fun y s => β y s - α y s) (x0 t) t
      - xDerivLeft (fun y s => β y s - α y s) (x0 t) t ≤ 0 := by
  rw [xDerivRight_sub β α (x0 t) t hβR hαR, xDerivLeft_sub β α (x0 t) t hβL hαL]
  linarith
theorem NOp_sub_eq_linOp_of_sigma (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (A0 B : ℝ → ℝ → ℝ → ℝ)
    (ε : ℝ) (a b σ : ℝ → ℝ → ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega) (x t : ℝ) (hxt : (x, t) ∈ Omega)
    (hA : ∀ p x t e, A p x t e = A0 x t e + B x t e * p)
    (ha : a x t = A (β x t) x t ε)
    (hb : b x t = B x t ε * ux α x t)
    (hσ : f (β x t) x t ε - f (α x t) x t ε
      = σ x t * (β x t - α x t)) :
    NOp A f ε β x t - NOp A f ε α x t
      = LinOp a (fun x t => b x t + σ x t) ε (fun x t => β x t - α x t) x t := by
  have h := NOp_sub_affine A f A0 B ε a b β α hβ hα x t hxt hA ha hb
  rw [h, hσ]
  unfold LinOp
  ring
theorem linOp_add_coeff_le_of_barriers (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (A0 B : ℝ → ℝ → ℝ → ℝ)
    (ε : ℝ) (a b σ : ℝ → ℝ → ℝ) (β α : ℝ → ℝ → ℝ)
    (hβ : C21On β Omega) (hα : C21On α Omega) (x t : ℝ) (hxt : (x, t) ∈ Omega)
    (hA : ∀ p x t e, A p x t e = A0 x t e + B x t e * p)
    (ha : a x t = A (β x t) x t ε)
    (hb : b x t = B x t ε * ux α x t)
    (hσ : f (β x t) x t ε - f (α x t) x t ε
      = σ x t * (β x t - α x t))
    (hβ0 : NOp A f ε β x t ≤ 0) (hα0 : 0 ≤ NOp A f ε α x t) :
    LinOp a (fun x t => b x t + σ x t) ε (fun x t => β x t - α x t) x t ≤ 0 := by
  have h := NOp_sub_eq_linOp_of_sigma A f A0 B ε a b σ β α hβ hα x t hxt hA ha hb hσ
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def TwoDomainMaxPrinciple (a b : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ w, C21On w (OmegaMinus x0 ∪ OmegaPlus x0) → TPeriodic T w →
    ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar →
    (∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, LinOp a b ε w p.1 p.2 ≤ 0) →
    (∀ t, xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t ≤ 0) →
    ∀ p ∈ Omega, 0 ≤ w p.1 p.2
theorem ordering_of_twoDomainMP (a b : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (T ε : ℝ)
    (hMP : TwoDomainMaxPrinciple a b x0 T ε)
    (β α : ℝ → ℝ → ℝ)
    (hβ21 : C21On β (OmegaMinus x0 ∪ OmegaPlus x0))
    (hα21 : C21On α (OmegaMinus x0 ∪ OmegaPlus x0))
    (hβper : TPeriodic T β) (hαper : TPeriodic T α)
    (hβcont : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) OmegaBar)
    (hαcont : ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2) OmegaBar)
    (hbc : ∀ t, α (-1) t ≤ β (-1) t ∧ α 1 t ≤ β 1 t)
    (hL : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, LinOp a b ε (fun x t => β x t - α x t) p.1 p.2 ≤ 0)
    (hjump : ∀ t,
      xDerivRight (fun x t => β x t - α x t) (x0 t) t
        - xDerivLeft (fun x t => β x t - α x t) (x0 t) t ≤ 0) :
    ∀ p ∈ Omega, α p.1 p.2 ≤ β p.1 p.2 := by

  have hw21 : C21On (fun x t => β x t - α x t) (OmegaMinus x0 ∪ OmegaPlus x0) :=
    hβ21.sub hα21
  have hwper : TPeriodic T (fun x t => β x t - α x t) := fun x t => by
    show β x (t + T) - α x (t + T) = β x t - α x t
    rw [hβper x t, hαper x t]
  have hwcont : ContinuousOn (fun p : ℝ × ℝ => (fun x t => β x t - α x t) p.1 p.2) OmegaBar := by
    have hfun : (fun p : ℝ × ℝ => (fun x t => β x t - α x t) p.1 p.2)
        = fun p => β p.1 p.2 - α p.1 p.2 := rfl
    rw [hfun]
    exact hβcont.sub hαcont
  have hwbc : ∀ t, 0 ≤ (fun x t => β x t - α x t) (-1) t
      ∧ 0 ≤ (fun x t => β x t - α x t) 1 t := fun t => by
    constructor
    · show 0 ≤ β (-1) t - α (-1) t
      linarith [(hbc t).1]
    · show 0 ≤ β 1 t - α 1 t
      linarith [(hbc t).2]
  have hw := hMP _ hw21 hwper hwcont hwbc hL hjump
  intro p hp
  have := hw p hp
  linarith
theorem squeeze_of_ordering (u α β : ℝ → ℝ → ℝ)
    (hαu : ∀ p ∈ Omega, α p.1 p.2 ≤ u p.1 p.2)
    (huβ : ∀ p ∈ Omega, u p.1 p.2 ≤ β p.1 p.2) :
    ∀ p ∈ Omega, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 :=
  fun p hp => ⟨hαu p hp, huβ p hp⟩
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem c21On_neg_gen {s : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} (hf : C21On f s) :
    C21On (fun x t => -f x t) s := by
  unfold C21On at *
  simpa using hf.neg
theorem bumpBarrier_nonneg_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ bumpBarrier x := by
  simp only [bumpBarrier]
  nlinarith [hx.1, hx.2]
theorem linOp_zero_zero_bumpBarrier (ε x t : ℝ) :
    LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x _ => bumpBarrier x) x t
      = -(2 * ε) := by
  rw [linOp_bumpBarrier]
  ring
theorem NOp_zero_zero_eq_linOp (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    NOp (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) ε u x t
      = LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u x t := by
  unfold NOp LinOp
  ring
theorem hasOneSidedXDerivs_bumpBarrier (x0 : ℝ → ℝ) :
    HasOneSidedXDerivs (fun x _ => bumpBarrier x) x0 := by
  intro t
  constructor
  · exact ⟨-(2 * x0 t), (bump_hasDerivAt (x0 t)).hasDerivWithinAt (s := Set.Iio (x0 t))⟩
  · exact ⟨-(2 * x0 t), (bump_hasDerivAt (x0 t)).hasDerivWithinAt (s := Set.Ioi (x0 t))⟩
theorem hasOneSidedXDerivs_neg_bumpBarrier (x0 : ℝ → ℝ) :
    HasOneSidedXDerivs (fun x _ => -bumpBarrier x) x0 := by
  intro t
  constructor
  · obtain ⟨dl, hdl⟩ := (hasOneSidedXDerivs_bumpBarrier x0 t).1
    exact ⟨-dl, hdl.neg⟩
  · obtain ⟨dr, hdr⟩ := (hasOneSidedXDerivs_bumpBarrier x0 t).2
    exact ⟨-dr, hdr.neg⟩
theorem continuousOn_bumpBarrier :
    ContinuousOn (fun p : ℝ × ℝ => (fun x _ => bumpBarrier x) p.1 p.2) OmegaBar := by
  have hbump : Continuous (fun p : ℝ × ℝ => bumpBarrier p.1) := by
    have hfun : (fun p : ℝ × ℝ => bumpBarrier p.1) = fun p => 1 - p.1 ^ 2 := by
      funext p
      simp only [bumpBarrier]
    rw [hfun]
    fun_prop
  exact hbump.continuousOn
theorem c21On_bumpBarrier_union (x0 : ℝ → ℝ) :
    C21On (fun x _ => bumpBarrier x) (OmegaMinus x0 ∪ OmegaPlus x0) := by
  unfold C21On at *
  exact c21On_bumpBarrier.mono
    (Set.union_subset (OmegaMinus_subset_Omega x0) (OmegaPlus_subset_Omega x0))
theorem xDeriv_bumpBarrier (x0 : ℝ → ℝ) (t : ℝ) :
    xDerivRight (fun x _ => bumpBarrier x) (x0 t) t = -(2 * x0 t)
      ∧ xDerivLeft (fun x _ => bumpBarrier x) (x0 t) t = -(2 * x0 t) := by
  have hd : HasDerivAt (fun x => bumpBarrier x) (-(2 * x0 t)) (x0 t) := bump_hasDerivAt (x0 t)
  constructor
  · unfold xDerivRight
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t))
  · unfold xDerivLeft
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))
theorem xDeriv_neg_bumpBarrier (x0 : ℝ → ℝ) (t : ℝ) :
    xDerivRight (fun x _ => -bumpBarrier x) (x0 t) t = 2 * x0 t
      ∧ xDerivLeft (fun x _ => -bumpBarrier x) (x0 t) t = 2 * x0 t := by
  have hbase := (bump_hasDerivAt (x0 t)).const_mul (-1)
  have hval : (-1 : ℝ) * (-(2 * x0 t)) = 2 * x0 t := by ring
  have hfun : (fun x => (-1 : ℝ) * bumpBarrier x) = fun x => -bumpBarrier x := by
    funext x
    ring
  rw [hfun, hval] at hbase
  constructor
  · unfold xDerivRight
    exact hbase.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t))
  · unfold xDerivLeft
    exact hbase.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))
theorem exists_orderedBarrierPair_zeroOp (x0 : ℝ → ℝ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
        x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε α β := by
  refine ⟨fun x _ => -bumpBarrier x, fun x _ => bumpBarrier x, ?_, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_bumpBarrier.neg
    · exact c21On_neg_gen (c21On_bumpBarrier_union x0)
    · exact hasOneSidedXDerivs_neg_bumpBarrier x0
    · intro p hp
      have hpΩ : p ∈ Omega := (Set.union_subset
        (OmegaMinus_subset_Omega x0) (OmegaPlus_subset_Omega x0)) hp
      rw [NOp_zero_zero_eq_linOp]
      have hneg := linOp_neg_of_C21On (a := fun _ _ => (0 : ℝ)) (b := fun _ _ => (0 : ℝ))
        ε (fun x _ => bumpBarrier x) c21On_bumpBarrier p hpΩ
      rw [hneg, linOp_zero_zero_bumpBarrier]
      nlinarith [hε]
    · intro t
      constructor
      · show -bumpBarrier (-1) ≤ (0 : ℝ)
        simp [bumpBarrier_bc.1]
      · show -bumpBarrier 1 ≤ (0 : ℝ)
        simp [bumpBarrier_bc.2]
    · intro t
      rw [(xDeriv_neg_bumpBarrier x0 t).1, (xDeriv_neg_bumpBarrier x0 t).2]
      norm_num
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; rfl
    · exact continuousOn_bumpBarrier
    · exact c21On_bumpBarrier_union x0
    · exact hasOneSidedXDerivs_bumpBarrier x0
    · intro p hp
      rw [NOp_zero_zero_eq_linOp, linOp_zero_zero_bumpBarrier]
      nlinarith [hε]
    · intro t
      constructor
      · show (0 : ℝ) ≤ bumpBarrier (-1)
        simp [bumpBarrier_bc.1]
      · show (0 : ℝ) ≤ bumpBarrier 1
        simp [bumpBarrier_bc.2]
    · intro t
      rw [(xDeriv_bumpBarrier x0 t).1, (xDeriv_bumpBarrier x0 t).2]
      norm_num
  ·
    intro p hp
    have hnn : 0 ≤ bumpBarrier p.1 := bumpBarrier_nonneg_Icc hp.1
    show -bumpBarrier p.1 ≤ bumpBarrier p.1
    linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem abs_sub_lt_of_squeeze (u α β U : ℝ → ℝ → ℝ) (K : ℝ)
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
theorem theorem1_body_of_squeeze (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (n : ℕ) (C : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (u α β : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution A f x0 uMinus uPlus T ε u)
    (hpair : IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β)
    (hαu : ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2)
    (huβ : ∀ p ∈ OmegaBar, u p.1 p.2 ≤ β p.1 p.2)
    (hα : ∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1))
    (hβ : ∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1)) :
    IsClassicalSolution A f x0 uMinus uPlus T ε u ∧
      (∃ α β : ℝ → ℝ → ℝ,
        IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
        ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
      ∀ p ∈ OmegaBar, |u p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1) := by
  refine ⟨hu, ⟨α, β, hpair, fun p hp => ⟨hαu p hp, huβ p hp⟩⟩, ?_⟩
  exact abs_sub_lt_of_squeeze u α β (fun x t => U x t ε) (C * ε ^ (n + 1))
    hαu huβ hα hβ
theorem theorem1ViaBarriers_of_squeeze
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (ε₀ C : ℝ) (hε₀ : 0 < ε₀) (hC : 0 < C)
    (hdata : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ u α β : ℝ → ℝ → ℝ,
        IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε u ∧
        IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε α β ∧
        (∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
        (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1)) ∧
        (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1))) :
    ∃ ε₀' > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀',
      ∃ u : ℝ → ℝ → ℝ,
        IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
          x0 uMinus uPlus T ε u ∧
        (∃ α β : ℝ → ℝ → ℝ,
          IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus T ε α β ∧
          ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
        ∀ p ∈ OmegaBar, |u p.1 p.2 - U p.1 p.2 ε| < C' * ε ^ (n + 1) := by
  refine ⟨ε₀, hε₀, C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, hu, hpair, hsqueeze, hα, hβ⟩ := hdata ε hε
  refine ⟨u, hu, ⟨α, β, hpair, hsqueeze⟩, ?_⟩
  exact abs_sub_lt_of_squeeze u α β (fun x t => U x t ε) (C * ε ^ (n + 1))
    (fun p hp => (hsqueeze p hp).1) (fun p hp => (hsqueeze p hp).2) hα hβ
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def Theorem1Core (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₁,
    ∃ u α β : ℝ → ℝ → ℝ,
      IsClassicalSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε u ∧
      IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      (∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) ∧
      (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1)) ∧
      (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ (n + 1))
theorem theorem1_of_core (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem1Core Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem1Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₁, hε₁, C, hC, hbody⟩ := hcore
  refine ⟨ε₁, hε₁, C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, hu, _hpair, hsqueeze, hα, hβ⟩ := hbody ε hε
  refine ⟨u, hu, ?_⟩
  intro x hx t
  have hbar : (x, t) ∈ OmegaBar := ⟨hx, trivial⟩
  have hbound := abs_sub_lt_of_squeeze u α β (fun x t => U x t ε) (C * ε ^ (n + 1))
    (fun p hp => (hsqueeze p hp).1) (fun p hp => (hsqueeze p hp).2) hα hβ
  exact hbound (x, t) hbar
theorem theorem1ViaBarriers_of_core (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem1Core Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem1ViaBarriers Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₁, hε₁, C, hC, hbody⟩ := hcore
  refine ⟨ε₁, hε₁, C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, hu, hpair, hsqueeze, hα, hβ⟩ := hbody ε hε
  refine ⟨u, hu, ⟨α, β, hpair, hsqueeze⟩, ?_⟩
  exact abs_sub_lt_of_squeeze u α β (fun x t => U x t ε) (C * ε ^ (n + 1))
    (fun p hp => (hsqueeze p hp).1) (fun p hp => (hsqueeze p hp).2) hα hβ
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem convergesUniformlyTo_self (v : ℝ → ℝ → ℝ) : ConvergesUniformlyTo v v := by
  intro η hη
  refine ⟨0, ?_⟩
  intro t _ x _
  have h : v x t - v x t = 0 := by ring
  rw [h, abs_zero]
  exact hη
def LocalUniquenessCore (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) → v = uε
def AttractionCore (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (_U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolution A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
def Theorem2Core (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) → v = uε) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolution A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem theorem2Core_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCore A f x0 uMinus uPlus T n U)
    (hattr : AttractionCore A f x0 uMinus uPlus T n U) :
    Theorem2Core A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, huniq'⟩ := huniq
  obtain ⟨ε₂, hε₂, hattr'⟩ := hattr
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε hnear
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  exact ⟨huniq' ε hε₁' uε huε hnear, hattr' ε hε₂' uε huε⟩
theorem theorem2_of_core (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem2Core (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U) :
    Theorem2Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := hcore
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear
  exact hbody ε hε uε huε hnear
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem bumpBarrier_le_one {x : ℝ} (_hx : x ∈ Set.Icc (-1 : ℝ) 1) : bumpBarrier x ≤ 1 := by
  simp only [bumpBarrier]
  nlinarith [sq_nonneg x]
theorem linOp_zero_zero_smul_bump (ε c x t : ℝ) :
    LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x _ => c * bumpBarrier x) x t
      = c * (-(2 * ε)) := by
  rw [linOp_const_mul_bumpBarrier, linOp_zero_zero_bumpBarrier]
theorem c21On_smul_bump (c : ℝ) (x0 : ℝ → ℝ) :
    C21On (fun x _ => c * bumpBarrier x) (OmegaMinus x0 ∪ OmegaPlus x0) := by
  unfold C21On bumpBarrier
  fun_prop
theorem continuousOn_smul_bump (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => c * bumpBarrier p.1) OmegaBar := by
  have hbump : Continuous (fun p : ℝ × ℝ => bumpBarrier p.1) := by
    have hfun : (fun p : ℝ × ℝ => bumpBarrier p.1) = fun p => 1 - p.1 ^ 2 := by
      funext p
      simp only [bumpBarrier]
    rw [hfun]
    fun_prop
  exact (continuous_const.mul hbump).continuousOn
theorem hasOneSidedXDerivs_smul_bump (c : ℝ) (x0 : ℝ → ℝ) :
    HasOneSidedXDerivs (fun x _ => c * bumpBarrier x) x0 := by
  intro t
  have hd : HasDerivAt (fun x => c * bumpBarrier x) (c * (-(2 * x0 t))) (x0 t) :=
    (bump_hasDerivAt (x0 t)).const_mul c
  constructor
  · exact ⟨c * (-(2 * x0 t)), hd.hasDerivWithinAt (s := Set.Iio (x0 t))⟩
  · exact ⟨c * (-(2 * x0 t)), hd.hasDerivWithinAt (s := Set.Ioi (x0 t))⟩
theorem xDeriv_smul_bump (c : ℝ) (x0 : ℝ → ℝ) (t : ℝ) :
    xDerivRight (fun x _ => c * bumpBarrier x) (x0 t) t = c * (-(2 * x0 t))
      ∧ xDerivLeft (fun x _ => c * bumpBarrier x) (x0 t) t = c * (-(2 * x0 t)) := by
  have hd : HasDerivAt (fun x => c * bumpBarrier x) (c * (-(2 * x0 t))) (x0 t) :=
    (bump_hasDerivAt (x0 t)).const_mul c
  constructor
  · unfold xDerivRight
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t))
  · unfold xDerivLeft
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))
theorem abs_smul_bump_le {c : ℝ} (hc : 0 ≤ c) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |c * bumpBarrier x| ≤ c := by
  have h1 : 0 ≤ bumpBarrier x := bumpBarrier_nonneg_Icc hx
  have h2 : bumpBarrier x ≤ 1 := bumpBarrier_le_one hx
  rw [abs_of_nonneg (mul_nonneg hc h1)]
  nlinarith
theorem theorem1Core_zeroOp (x0 : ℝ → ℝ) (T : ℝ) :
    Theorem1Core (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T 0 (fun _ _ _ => (0 : ℝ)) := by
  have hP : pieced (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) x0
      = fun _ _ _ _ => (0 : ℝ) := by
    funext u x t e
    simp [pieced]
  refine ⟨1, one_pos, 2, two_pos, ?_⟩
  intro ε hε
  have hεpos : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  refine ⟨(fun _ _ => (0 : ℝ)), (fun x _ => -ε * bumpBarrier x),
    (fun x _ => ε * bumpBarrier x), ?_, ?_, ?_, ?_, ?_⟩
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
      · exact continuousOn_smul_bump (-ε)
      · exact c21On_smul_bump (-ε) x0
      · exact hasOneSidedXDerivs_smul_bump (-ε) x0
      · intro p hp
        have hpΩ : p ∈ Omega := (Set.union_subset
          (OmegaMinus_subset_Omega x0) (OmegaPlus_subset_Omega x0)) hp
        rw [hP, NOp_zero_zero_eq_linOp, linOp_zero_zero_smul_bump]
        nlinarith [hεpos]
      · intro t
        constructor
        · show -ε * bumpBarrier (-1) ≤ (0 : ℝ)
          simp [bumpBarrier]
        · show -ε * bumpBarrier 1 ≤ (0 : ℝ)
          simp [bumpBarrier]
      · intro t
        rw [(xDeriv_smul_bump (-ε) x0 t).1, (xDeriv_smul_bump (-ε) x0 t).2]
        linarith
    ·
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x t; rfl
      · exact continuousOn_smul_bump ε
      · exact c21On_smul_bump ε x0
      · exact hasOneSidedXDerivs_smul_bump ε x0
      · intro p hp
        rw [hP, NOp_zero_zero_eq_linOp, linOp_zero_zero_smul_bump]
        nlinarith [hεpos]
      · intro t
        constructor
        · show (0 : ℝ) ≤ ε * bumpBarrier (-1)
          simp [bumpBarrier]
        · show (0 : ℝ) ≤ ε * bumpBarrier 1
          simp [bumpBarrier]
      · intro t
        rw [(xDeriv_smul_bump ε x0 t).1, (xDeriv_smul_bump ε x0 t).2]
        linarith
    ·
      intro p hp
      have h1 : 0 ≤ bumpBarrier p.1 := bumpBarrier_nonneg_Icc hp.1
      show -ε * bumpBarrier p.1 ≤ ε * bumpBarrier p.1
      nlinarith
  ·
    intro p hp
    have h1 : 0 ≤ bumpBarrier p.1 := bumpBarrier_nonneg_Icc hp.1
    constructor
    · show -ε * bumpBarrier p.1 ≤ (0 : ℝ)
      nlinarith
    · show (0 : ℝ) ≤ ε * bumpBarrier p.1
      nlinarith
  ·
    intro p hp
    have h : |ε * bumpBarrier p.1| ≤ ε := abs_smul_bump_le hεpos.le hp.1
    show |(-ε) * bumpBarrier p.1 - (0 : ℝ)| < 2 * ε ^ (0 + 1)
    rw [pow_one, sub_zero]
    have heq : (-ε) * bumpBarrier p.1 = -(ε * bumpBarrier p.1) := by ring
    rw [heq, abs_neg]
    linarith
  ·
    intro p hp
    have h : |ε * bumpBarrier p.1| ≤ ε := abs_smul_bump_le hεpos.le hp.1
    show |ε * bumpBarrier p.1 - (0 : ℝ)| < 2 * ε ^ (0 + 1)
    rw [pow_one, sub_zero]
    linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem near_diff_bound (u v U : ℝ → ℝ → ℝ) (ε : ℝ)
    (hu : ∀ p ∈ OmegaBar, |u p.1 p.2 - U p.1 p.2| < ε)
    (hv : ∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2| < ε) :
    ∀ p ∈ OmegaBar, |u p.1 p.2 - v p.1 p.2| < 2 * ε := by
  intro p hp
  have h1 := hu p hp
  have h2 := hv p hp
  rw [abs_lt] at h1 h2 ⊢
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  constructor <;> linarith
theorem function_eq_of_pointwise (u v : ℝ → ℝ → ℝ)
    (h : ∀ x t, u x t = v x t) : u = v := by
  funext x t
  exact h x t
def PointwiseUniqueCore (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ x t, v x t = uε x t
theorem localUniquenessCore_of_pointwise (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : PointwiseUniqueCore A f x0 uMinus uPlus T n U) :
    LocalUniquenessCore A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₀, hε₀, hpt⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear v hv hvnear
  exact function_eq_of_pointwise v uε (fun x t => hpt ε hε uε huε hnear v hv hvnear x t)
theorem theorem2Core_of_pointwise (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpt : PointwiseUniqueCore A f x0 uMinus uPlus T n U)
    (hattr : AttractionCore A f x0 uMinus uPlus T n U) :
    Theorem2Core A f x0 uMinus uPlus T n U :=
  theorem2Core_of_parts A f x0 uMinus uPlus T n U
    (localUniquenessCore_of_pointwise A f x0 uMinus uPlus T n U hpt) hattr
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def BarrierPairCore (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ α β : ℝ → ℝ → ℝ, IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β
def ConvergenceCore (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∀ α β : ℝ → ℝ → ℝ, IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β →
    ∀ u0 : ℝ → ℝ,
      (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
      ∃ v : ℝ → ℝ → ℝ,
        IsIBSolution A f x0 uMinus uPlus u0 ε v ∧
        ConvergesUniformlyTo v uε
theorem attractionCore_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpair : BarrierPairCore A f x0 uMinus uPlus T)
    (hconv : ConvergenceCore A f x0 uMinus uPlus T) :
    AttractionCore A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, hpair'⟩ := hpair
  obtain ⟨ε₂, hε₂, hconv'⟩ := hconv
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨α, β, hbar⟩ := hpair' ε hε₁' uε huε
  exact ⟨α, β, hbar, hconv' ε hε₂' uε huε α β hbar⟩
theorem theorem2Core_of_four_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpt : PointwiseUniqueCore A f x0 uMinus uPlus T n U)
    (hpair : BarrierPairCore A f x0 uMinus uPlus T)
    (hconv : ConvergenceCore A f x0 uMinus uPlus T) :
    Theorem2Core A f x0 uMinus uPlus T n U :=
  theorem2Core_of_pointwise A f x0 uMinus uPlus T n U hpt
    (attractionCore_of_parts A f x0 uMinus uPlus T n U hpair hconv)
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def PointwiseUniqueCoreOnOmega (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2
def LocalUniquenessCoreOnOmega (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2
theorem localOnOmega_of_pointwiseOnOmega (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : PointwiseUniqueCoreOnOmega A f x0 uMinus uPlus T n U) :
    LocalUniquenessCoreOnOmega A f x0 uMinus uPlus T n U :=
  h
def Theorem2CoreOnOmega (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolution A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem theorem2CoreOnOmega_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCoreOnOmega A f x0 uMinus uPlus T n U)
    (hattr : AttractionCore A f x0 uMinus uPlus T n U) :
    Theorem2CoreOnOmega A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, huniq'⟩ := huniq
  obtain ⟨ε₂, hε₂, hattr'⟩ := hattr
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε hnear
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  exact ⟨fun v hv hvn => huniq' ε hε₁' uε huε hnear v hv hvn,
    hattr' ε hε₂' uε huε⟩
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def Theorem2StatementOnOmega (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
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
      IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolution (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem theorem2Statement_implies_onOmega
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2Statement Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmega Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro hcond hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := h hcond hasym
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear
  obtain ⟨huniq, hattr⟩ := hbody ε hε uε huε hnear
  refine ⟨?_, hattr⟩
  intro v hv hvn p hp
  have heq : v = uε := huniq v hv hvn
  rw [heq]
theorem theorem2StatementOnOmega_of_core
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem2CoreOnOmega (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmega Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := hcore
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε hnear
  exact hbody ε hε uε huε hnear
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem ibSolution_zero (x0 : ℝ → ℝ) (ε : ℝ) :
    IsIBSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) ε
      (fun _ _ => (0 : ℝ)) := by
  have hP : pieced (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) x0
      = fun _ _ _ _ => (0 : ℝ) := by
    funext u x t e
    simp [pieced]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.continuousOn
  · unfold C21On
    fun_prop
  · intro p hp
    simp [ux, ut, uxx]
  · intro t ht
    constructor <;> rfl
  · intro x hx
    rfl
theorem barrierPairCore_zeroOp (x0 : ℝ → ℝ) (T : ℝ) :
    BarrierPairCore (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε uε huε
  exact exists_orderedBarrierPair_zeroOp x0 T ε hε.1
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem isIBSolution_of_classical_of_init (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution A f x0 uMinus uPlus T ε u)
    (hc21 : C21On u (IBRegion ∩ (OmegaMinus x0 ∪ OmegaPlus x0))) :
    IsIBSolution A f x0 uMinus uPlus (fun x => u x 0) ε u := by
  refine ⟨?_, hc21, ?_, ?_, ?_⟩
  ·
    exact hu.continuous.mono (by
      intro p hp
      exact ⟨hp.1, trivial⟩)
  ·
    intro p hp
    rcases hp.2 with h | h
    · exact hu.eq_minus p h
    · exact hu.eq_plus p h
  ·
    intro t ht
    exact ⟨hu.bc_minus t, hu.bc_plus t⟩
  ·
    intro x hx
    rfl
theorem convergesUniformlyTo_refl (v : ℝ → ℝ → ℝ) : ConvergesUniformlyTo v v := by
  intro η hη
  refine ⟨0, ?_⟩
  intro t _ x _
  simpa using hη
theorem exists_ibSolution_self (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (uε : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution A f x0 uMinus uPlus T ε uε)
    (hc21 : C21On uε (IBRegion ∩ (OmegaMinus x0 ∪ OmegaPlus x0))) :
    ∃ v : ℝ → ℝ → ℝ,
      IsIBSolution A f x0 uMinus uPlus (fun x => uε x 0) ε v ∧
      ConvergesUniformlyTo v uε :=
  ⟨uε, isIBSolution_of_classical_of_init A f x0 uMinus uPlus T ε uε hu hc21,
    convergesUniformlyTo_refl uε⟩
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
structure IsIBSolutionSplit (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2)
    {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ p.2}
  c21_minus : C21On v (IBRegion ∩ OmegaMinus x0)
  c21_plus : C21On v (IBRegion ∩ OmegaPlus x0)
  eq_minus : ∀ p ∈ IBRegion ∩ OmegaMinus x0,
    ε * (uxx v p.1 p.2 - ut v p.1 p.2)
      = A (v p.1 p.2) p.1 p.2 ε * ux v p.1 p.2
        + f (v p.1 p.2) p.1 p.2 ε
  eq_plus : ∀ p ∈ IBRegion ∩ OmegaPlus x0,
    ε * (uxx v p.1 p.2 - ut v p.1 p.2)
      = A (v p.1 p.2) p.1 p.2 ε * ux v p.1 p.2
        + f (v p.1 p.2) p.1 p.2 ε
  bc : ∀ t, 0 < t → v (-1) t = uMinus t ∧ v 1 t = uPlus t
  ic : ∀ x ∈ Icc (-1 : ℝ) 1, v x 0 = u0 x
theorem ibSplit_of_classical (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution A f x0 uMinus uPlus T ε u) :
    IsIBSolutionSplit A f x0 uMinus uPlus (fun x => u x 0) ε u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.continuous.mono (by
      intro p hp
      exact ⟨hp.1, trivial⟩)
  ·
    unfold C21On
    exact hu.c2_minus.mono (by
      intro p hp
      exact hp.2)
  · unfold C21On
    exact hu.c2_plus.mono (by
      intro p hp
      exact hp.2)
  · intro p hp
    exact hu.eq_minus p hp.2
  · intro p hp
    exact hu.eq_plus p hp.2
  · intro t ht
    exact ⟨hu.bc_minus t, hu.bc_plus t⟩
  · intro x hx
    rfl
theorem ibSplit_of_ib (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ)
    (h : IsIBSolution A f x0 uMinus uPlus u0 ε v) :
    IsIBSolutionSplit A f x0 uMinus uPlus u0 ε v := by
  refine ⟨h.continuous, ?_, ?_, ?_, ?_, h.bc, h.ic⟩
  · unfold C21On
    exact h.c21.mono (by
      intro p hp
      exact ⟨hp.1, Or.inl hp.2⟩)
  · unfold C21On
    exact h.c21.mono (by
      intro p hp
      exact ⟨hp.1, Or.inr hp.2⟩)
  · intro p hp
    exact h.eq p ⟨hp.1, Or.inl hp.2⟩
  · intro p hp
    exact h.eq p ⟨hp.1, Or.inr hp.2⟩
theorem ib_of_split_of_c21 (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus u0 : ℝ → ℝ) (ε : ℝ) (v : ℝ → ℝ → ℝ)
    (h : IsIBSolutionSplit A f x0 uMinus uPlus u0 ε v)
    (hc21 : C21On v (IBRegion ∩ (OmegaMinus x0 ∪ OmegaPlus x0))) :
    IsIBSolution A f x0 uMinus uPlus u0 ε v := by
  refine ⟨h.continuous, hc21, ?_, h.bc, h.ic⟩
  intro p hp
  rcases hp.2 with h' | h'
  · exact h.eq_minus p ⟨hp.1, h'⟩
  · exact h.eq_plus p ⟨hp.1, h'⟩
theorem exists_ibSplit_self (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T ε : ℝ) (uε : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution A f x0 uMinus uPlus T ε uε) :
    ∃ v : ℝ → ℝ → ℝ,
      IsIBSolutionSplit A f x0 uMinus uPlus (fun x => uε x 0) ε v ∧
      ConvergesUniformlyTo v uε :=
  ⟨uε, ibSplit_of_classical A f x0 uMinus uPlus T ε uε hu, convergesUniformlyTo_refl uε⟩
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def ConvergenceCoreSplit (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∀ α β : ℝ → ℝ → ℝ, IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β →
    ∀ u0 : ℝ → ℝ,
      (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
      ∃ v : ℝ → ℝ → ℝ,
        IsIBSolutionSplit A f x0 uMinus uPlus u0 ε v ∧
        ConvergesUniformlyTo v uε
def AttractionCoreSplit (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (_U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionSplit A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem convergenceCoreSplit_of_core (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ)
    (h : ConvergenceCore A f x0 uMinus uPlus T) :
    ConvergenceCoreSplit A f x0 uMinus uPlus T := by
  obtain ⟨ε₀, hε₀, hbody⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε α β hbar u0 hu0
  obtain ⟨v, hv, hconv⟩ := hbody ε hε uε huε α β hbar u0 hu0
  exact ⟨v, ibSplit_of_ib A f x0 uMinus uPlus u0 ε v hv, hconv⟩
theorem attractionCoreSplit_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hpair : BarrierPairCore A f x0 uMinus uPlus T)
    (hconv : ConvergenceCoreSplit A f x0 uMinus uPlus T) :
    AttractionCoreSplit A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, hpair'⟩ := hpair
  obtain ⟨ε₂, hε₂, hconv'⟩ := hconv
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨α, β, hbar⟩ := hpair' ε hε₁' uε huε
  exact ⟨α, β, hbar, hconv' ε hε₂' uε huε α β hbar⟩
theorem attractionCoreSplit_of_core (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : AttractionCore A f x0 uMinus uPlus T n U) :
    AttractionCoreSplit A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₀, hε₀, hbody⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε uε huε
  obtain ⟨α, β, hbar, hconv⟩ := hbody ε hε uε huε
  refine ⟨α, β, hbar, ?_⟩
  intro u0 hu0
  obtain ⟨v, hv, hcv⟩ := hconv u0 hu0
  exact ⟨v, ibSplit_of_ib A f x0 uMinus uPlus u0 ε v hv, hcv⟩
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def Theorem2CoreOnOmegaSplit (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (_n : ℕ) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    IsClassicalSolution A f x0 uMinus uPlus T ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      IsClassicalSolution A f x0 uMinus uPlus T ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ α β : ℝ → ℝ → ℝ,
      IsOrderedBarrierPair A f x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionSplit A f x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem theorem2CoreOnOmegaSplit_of_parts (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCoreOnOmega A f x0 uMinus uPlus T n U)
    (hattr : AttractionCoreSplit A f x0 uMinus uPlus T n U) :
    Theorem2CoreOnOmegaSplit A f x0 uMinus uPlus T n U := by
  obtain ⟨ε₁, hε₁, huniq'⟩ := huniq
  obtain ⟨ε₂, hε₂, hattr'⟩ := hattr
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε uε huε hnear
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  exact ⟨fun v hv hvn => huniq' ε hε₁' uε huε hnear v hv hvn,
    hattr' ε hε₂' uε huε⟩
def Theorem2StatementOnOmegaSplit (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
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
      IsOrderedBarrierPair (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T ε α β ∧
      ∀ u0 : ℝ → ℝ,
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBSolutionSplit (pieced Aminus Aplus x0) (pieced fminus fplus x0)
            x0 uMinus uPlus u0 ε v ∧
          ConvergesUniformlyTo v uε
theorem theorem2StatementOnOmegaSplit_of_core
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hcore : Theorem2CoreOnOmegaSplit (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U) :
    Theorem2StatementOnOmegaSplit Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  intro _hcond _hasym
  obtain ⟨ε₀, hε₀, hbody⟩ := hcore
  exact ⟨ε₀, hε₀, hbody⟩
theorem theorem2StatementOnOmegaSplit_of_parts
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (huniq : LocalUniquenessCoreOnOmega (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U)
    (hpair : BarrierPairCore (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T)
    (hconv : ConvergenceCoreSplit (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T) :
    Theorem2StatementOnOmegaSplit Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  theorem2StatementOnOmegaSplit_of_core Aminus Aplus fminus fplus x0 uMinus uPlus T n U
    (theorem2CoreOnOmegaSplit_of_parts (pieced Aminus Aplus x0) (pieced fminus fplus x0)
      x0 uMinus uPlus T n U huniq
      (attractionCoreSplit_of_parts (pieced Aminus Aplus x0) (pieced fminus fplus x0)
        x0 uMinus uPlus T n U hpair hconv))
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem eqOn_omega_of_twoDomainMP_twoSided (a b : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (T ε : ℝ)
    (hMP : TwoDomainMaxPrinciple a b x0 T ε)
    (w : ℝ → ℝ → ℝ)
    (hc21 : C21On w (OmegaMinus x0 ∪ OmegaPlus x0))
    (hper : TPeriodic T w)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar)
    (hbc0 : ∀ t, w (-1) t = 0 ∧ w 1 t = 0)
    (hL : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, LinOp a b ε w p.1 p.2 ≤ 0)
    (hjump : ∀ t, xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t ≤ 0)
    (hLneg : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      LinOp a b ε (fun x t => -w x t) p.1 p.2 ≤ 0)
    (hjumpN : ∀ t,
      xDerivRight (fun x t => -w x t) (x0 t) t
        - xDerivLeft (fun x t => -w x t) (x0 t) t ≤ 0) :
    ∀ p ∈ Omega, w p.1 p.2 = 0 := by

  have hbc : ∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t := by
    intro t
    constructor
    · rw [hbc0 t |>.1]
    · rw [hbc0 t |>.2]
  have hpos : ∀ p ∈ Omega, 0 ≤ w p.1 p.2 :=
    hMP w hc21 hper hcont hbc hL hjump

  have hneg21 : C21On (fun x t => -w x t) (OmegaMinus x0 ∪ OmegaPlus x0) := by
    unfold C21On at *
    exact hc21.neg
  have hnegper : TPeriodic T (fun x t => -w x t) := by
    intro x t
    simp only [TPeriodic] at *
    rw [hper x t]
  have hnegcont : ContinuousOn (fun p : ℝ × ℝ => -w p.1 p.2) OmegaBar :=
    hcont.neg
  have hnegbc : ∀ t, 0 ≤ (fun x t => -w x t) (-1) t ∧ 0 ≤ (fun x t => -w x t) 1 t := by
    intro t
    constructor
    · show 0 ≤ -w (-1) t
      rw [hbc0 t |>.1]
      norm_num
    · show 0 ≤ -w 1 t
      rw [hbc0 t |>.2]
      norm_num
  have hnegmp : ∀ p ∈ Omega, 0 ≤ (fun x t => -w x t) p.1 p.2 :=
    hMP (fun x t => -w x t) hneg21 hnegper hnegcont hnegbc hLneg hjumpN
  have hle : ∀ p ∈ Omega, w p.1 p.2 ≤ 0 := by
    intro p hp
    have := hnegmp p hp
    simp only at this
    linarith
  intro p hp
  exact le_antisymm (hle p hp) (hpos p hp)
theorem pointwiseUniqueOnOmega_of_MP (x0 : ℝ → ℝ) (T ε : ℝ)
    (hMP : TwoDomainMaxPrinciple (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε)
    (uε v : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (hw : ∀ x t, w x t = v x t - uε x t)
    (hc21 : C21On w (OmegaMinus x0 ∪ OmegaPlus x0))
    (hper : TPeriodic T w)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar)
    (hbc0 : ∀ t, w (-1) t = 0 ∧ w 1 t = 0)
    (hL : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 ≤ 0)
    (hjump : ∀ t, xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t ≤ 0)
    (hLneg : ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x t => -w x t) p.1 p.2 ≤ 0)
    (hjumpN : ∀ t,
      xDerivRight (fun x t => -w x t) (x0 t) t
        - xDerivLeft (fun x t => -w x t) (x0 t) t ≤ 0) :
    ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2 := by
  have hzero := eqOn_omega_of_twoDomainMP_twoSided
    (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε hMP w
    hc21 hper hcont hbc0 hL hjump hLneg hjumpN
  intro p hp
  have hw0 : w p.1 p.2 = 0 := hzero p hp
  rw [hw] at hw0
  linarith
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem contDiffAt_section_t' (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    ContDiffAt ℝ 2 (fun s => u x s) t := by
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => ((x : ℝ), s)) t := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun s : ℝ => ((x : ℝ), s)) = fun s => u x s := by
    funext s
    rfl
  rw [← hfun]
  exact h.comp t hg
theorem contDiffAt_section_x' (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    ContDiffAt ℝ 2 (fun y => u y t) x := by
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => (y, t)) x := by fun_prop
  have hfun : ((fun p : ℝ × ℝ => u p.1 p.2) ∘ fun y : ℝ => (y, t)) = fun y => u y t := by
    funext y
    rfl
  rw [← hfun]
  exact h.comp x hg
theorem ut_sub_of_contDiffAt (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    ut (fun x t => u x t - v x t) x t = ut u x t - ut v x t := by
  have hu' : DifferentiableAt ℝ (fun s => u x s) t :=
    (contDiffAt_section_t' u hu).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun s => v x s) t :=
    (contDiffAt_section_t' v hv).differentiableAt (by norm_num)
  exact ut_sub u v x t hu' hv'
theorem ux_sub_of_contDiffAt (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    ux (fun x t => u x t - v x t) x t = ux u x t - ux v x t := by
  have hu' : DifferentiableAt ℝ (fun y => u y t) x :=
    (contDiffAt_section_x' u hu).differentiableAt (by norm_num)
  have hv' : DifferentiableAt ℝ (fun y => v y t) x :=
    (contDiffAt_section_x' v hv).differentiableAt (by norm_num)
  exact ux_sub u v x t hu' hv'
theorem uxx_sub_of_contDiffAt (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    uxx (fun x t => u x t - v x t) x t = uxx u x t - uxx v x t := by
  have hu' : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x' u hu
  have hv' : ContDiffAt ℝ 2 (fun y => v y t) x := contDiffAt_section_x' v hv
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
theorem linOp_sub_of_contDiffAt (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t))
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2) (x, t)) :
    LinOp a b ε (fun x t => u x t - v x t) x t
      = LinOp a b ε u x t - LinOp a b ε v x t := by
  unfold LinOp
  rw [ut_sub_of_contDiffAt u v hu hv,
    uxx_sub_of_contDiffAt u v hu hv,
    ux_sub_of_contDiffAt u v hu hv]
  ring
theorem linOp_neg_of_contDiffAt (a b : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x, t)) :
    LinOp a b ε (fun x t => -u x t) x t = -LinOp a b ε u x t := by
  unfold LinOp
  have hu't : DifferentiableAt ℝ (fun s => u x s) t :=
    (contDiffAt_section_t' u hu).differentiableAt (by norm_num)
  have hu'x : DifferentiableAt ℝ (fun y => u y t) x :=
    (contDiffAt_section_x' u hu).differentiableAt (by norm_num)
  have hut : ut (fun x t => -u x t) x t = -ut u x t := by
    unfold ut
    rw [show (fun s : ℝ => (fun x t => -u x t) x s) = fun s => -u x s from rfl]
    exact (hu't.hasDerivAt.neg).deriv
  have hux : ux (fun x t => -u x t) x t = -ux u x t := by
    unfold ux
    rw [show (fun y : ℝ => (fun x t => -u x t) y t) = fun y => -u y t from rfl]
    exact (hu'x.hasDerivAt.neg).deriv
  have huxx : uxx (fun x t => -u x t) x t = -uxx u x t := by
    have hu' : ContDiffAt ℝ 2 (fun y => u y t) x := contDiffAt_section_x' u hu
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
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
def TwoDomainMaxPrincipleSplit (a b : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ w, C21On w (OmegaMinus x0) → C21On w (OmegaPlus x0) → TPeriodic T w →
    ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar →
    (∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ OmegaMinus x0, LinOp a b ε w p.1 p.2 ≤ 0) →
    (∀ p ∈ OmegaPlus x0, LinOp a b ε w p.1 p.2 ≤ 0) →
    (∀ t, xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t ≤ 0) →
    ∀ p ∈ Omega, 0 ≤ w p.1 p.2
theorem omegaMinus_isOpen_of_continuous (x0 : ℝ → ℝ) (hx0 : Continuous x0) :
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
theorem omegaPlus_isOpen_of_continuous (x0 : ℝ → ℝ) (hx0 : Continuous x0) :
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
theorem jump_zero_of_contDiffOn_one {w : ℝ → ℝ → ℝ} {x0 : ℝ → ℝ} (t : ℝ)
    (hx0mem : x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hw1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) Omega) :
    xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t = 0 := by
  have hp : ((x0 t), t) ∈ Omega := ⟨hx0mem, trivial⟩
  have hΩ : Omega ∈ 𝓝 (((x0 t), t)) := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hCd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) ((x0 t), t) :=
    hw1.contDiffAt hΩ
  have hg : ContDiffAt ℝ 1 (fun y : ℝ => (y, t)) (x0 t) := by fun_prop
  have hsect : ContDiffAt ℝ 1 (fun y => w y t) (x0 t) := by
    have hfun : ((fun p : ℝ × ℝ => w p.1 p.2) ∘ fun y : ℝ => (y, t))
        = fun y => w y t := by
      funext y
      rfl
    rw [← hfun]
    exact hCd.comp (x0 t) hg
  have hd : DifferentiableAt ℝ (fun y => w y t) (x0 t) :=
    hsect.differentiableAt (by norm_num)
  unfold xDerivRight xDerivLeft
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (x0 t)),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (x0 t))]
  ring
theorem classical_linOp_zero {x0 : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T ε : ℝ}
    (hu : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε u) :
    ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0, LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 := by
  intro p hp
  have heq : ε * (uxx u p.1 p.2 - ut u p.1 p.2) = 0 := by
    rcases hp with h | h
    · have := hu.eq_minus p h
      simpa using this
    · have := hu.eq_plus p h
      simpa using this
  unfold LinOp
  rw [heq]
  ring
end Diplom
namespace Diplom
open DiplomPDE
open scoped Topology
open Filter
theorem pointwiseUniqueOnOmega_zeroOp (x0 : ℝ → ℝ) (T ε : ℝ)
    (hx0 : Continuous x0) (hx0mem : ∀ t, x0 t ∈ Set.Ioo (-1 : ℝ) 1)
    (hMP : TwoDomainMaxPrincipleSplit (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) x0 T ε)
    (u v : ℝ → ℝ → ℝ)
    (hu : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε u)
    (hv : IsClassicalSolution (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      x0 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) T ε v) :
    ∀ p ∈ Omega, v p.1 p.2 = u p.1 p.2 := by
  have hOpenM := omegaMinus_isOpen_of_continuous x0 hx0
  have hOpenP := omegaPlus_isOpen_of_continuous x0 hx0

  set w : ℝ → ℝ → ℝ := fun x t => u x t - v x t with hwdef

  have h21m : C21On w (OmegaMinus x0) := by
    unfold C21On
    exact hu.c2_minus.sub hv.c2_minus
  have h21p : C21On w (OmegaPlus x0) := by
    unfold C21On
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

  have hLm : ∀ p ∈ OmegaMinus x0, LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 ≤ 0 := by
    intro p hp
    have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
      hu.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
    have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
      hv.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
    have hsub := linOp_sub_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
    have hzU : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
      classical_linOp_zero (T := T) hu p (Or.inl hp)
    have hzV : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
      classical_linOp_zero (T := T) hv p (Or.inl hp)
    simp only [hwdef]
    rw [hsub, hzU, hzV]
    norm_num
  have hLp : ∀ p ∈ OmegaPlus x0, LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 ≤ 0 := by
    intro p hp
    have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
      hu.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
    have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
      hv.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
    have hsub := linOp_sub_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
    have hzU : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
      classical_linOp_zero (T := T) hu p (Or.inr hp)
    have hzV : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
      classical_linOp_zero (T := T) hv p (Or.inr hp)
    simp only [hwdef]
    rw [hsub, hzU, hzV]
    norm_num

  have hw1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) Omega := hu.c1.sub hv.c1
  have hjump : ∀ t, xDerivRight w (x0 t) t - xDerivLeft w (x0 t) t ≤ 0 := by
    intro t
    rw [jump_zero_of_contDiffOn_one t (hx0mem t) hw1]

  have hpos : ∀ p ∈ Omega, 0 ≤ w p.1 p.2 :=
    hMP w h21m h21p hper hcont hbc hLm hLp hjump

  have h21m' : C21On (fun x t => -w x t) (OmegaMinus x0) := by
    unfold C21On
    exact h21m.neg
  have h21p' : C21On (fun x t => -w x t) (OmegaPlus x0) := by
    unfold C21On
    exact h21p.neg
  have hper' : TPeriodic T (fun x t => -w x t) := by
    intro x t
    have h1 := hper x t
    simp only at h1 ⊢
    rw [h1]
  have hcont' : ContinuousOn (fun p : ℝ × ℝ => (fun x t => -w x t) p.1 p.2) OmegaBar :=
    hcont.neg
  have hLm' : ∀ p ∈ OmegaMinus x0,
      LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x t => -w x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hwAt : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => w q.1 q.2) (p.1, p.2) :=
      h21m.contDiffAt (hOpenM.mem_nhds hp)
    have h := linOp_neg_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w hwAt
    have hz : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by
      have hle := hLm p hp
      have hle0 : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by

        have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
          hu.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
        have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
          hv.c2_minus.contDiffAt (hOpenM.mem_nhds hp)
        have hsub := linOp_sub_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
        have hzU : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
          classical_linOp_zero (T := T) hu p (Or.inl hp)
        have hzV : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
          classical_linOp_zero (T := T) hv p (Or.inl hp)
        simp only [hwdef]
        rw [hsub, hzU, hzV]
        norm_num
      exact hle0
    rw [h, hz]
    norm_num
  have hLp' : ∀ p ∈ OmegaPlus x0,
      LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε (fun x t => -w x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hwAt : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => w q.1 q.2) (p.1, p.2) :=
      h21p.contDiffAt (hOpenP.mem_nhds hp)
    have h := linOp_neg_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w hwAt
    have hz : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε w p.1 p.2 = 0 := by
      have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (p.1, p.2) :=
        hu.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
      have hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (p.1, p.2) :=
        hv.c2_plus.contDiffAt (hOpenP.mem_nhds hp)
      have hsub := linOp_sub_of_contDiffAt (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u v hU hV
      have hzU : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε u p.1 p.2 = 0 :=
        classical_linOp_zero (T := T) hu p (Or.inr hp)
      have hzV : LinOp (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) ε v p.1 p.2 = 0 :=
        classical_linOp_zero (T := T) hv p (Or.inr hp)
      simp only [hwdef]
      rw [hsub, hzU, hzV]
      norm_num
    rw [h, hz]
    norm_num
  have hw1' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (fun x t => -w x t) p.1 p.2) Omega := by
    simpa using hw1.neg
  have hjump' : ∀ t, xDerivRight (fun x t => -w x t) (x0 t) t
      - xDerivLeft (fun x t => -w x t) (x0 t) t ≤ 0 := by
    intro t
    rw [jump_zero_of_contDiffOn_one t (hx0mem t) hw1']
  have hneg : ∀ p ∈ Omega, 0 ≤ (fun x t => -w x t) p.1 p.2 :=
    hMP (fun x t => -w x t) h21m' h21p' hper' hcont' hbcN hLm' hLp' hjump'

  intro p hp
  have h1 : 0 ≤ w p.1 p.2 := hpos p hp
  have h2 : 0 ≤ -w p.1 p.2 := hneg p hp
  have hz : w p.1 p.2 = 0 := by linarith
  simp only [hwdef] at hz
  linarith
end Diplom
open Set Classical MeasureTheory
open scoped Topology
namespace DiplomRepair
open Diplom DiplomPDE
def MaxPrincipleWeakClosed (a b : ℝ → ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ u, ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar →
    C21On u Omega → TPeriodic T u →
    (∀ p ∈ Omega, 0 ≤ LinOp a b ε u p.1 p.2) →
    (∀ t, u (-1) t = 0 ∧ u 1 t = 0) →
    ∀ p ∈ Omega, u p.1 p.2 ≤ 0
structure IsLinearSolutionClosed (a b g : ℝ → ℝ → ℝ) (T ε : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop extends IsLinearSolution a b g T ε u where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) OmegaBar
theorem weakMP_closed_of_barrier (a b : ℝ → ℝ → ℝ) (T ε : ℝ)
    (hT : 0 < T) (hε : 0 ≤ ε) (hb : ∀ x t, 0 ≤ b x t)
    (hbar : ∃ c, 0 < c ∧ ∀ p ∈ Omega,
      LinOp a b ε (fun x _ => bumpBarrier x) p.1 p.2 ≤ -c) :
    MaxPrincipleWeakClosed a b T ε := by
  intro u hc h2 hp hL hbc
  have hn2 : C21On (fun x t => -u x t) Omega := h2.neg
  have hn := max_principle_nonzero_bc_le a b ε T hT hε hb (fun x t => -u x t)
    hn2 (fun x t => congrArg Neg.neg (hp x t)) hc.neg
    (fun t => by simp [(hbc t).1, (hbc t).2])
    (fun p hpm => by rw [linOp_neg_of_C21On a b ε u h2 p hpm]; exact neg_nonpos.mpr (hL p hpm)) hbar
  exact fun p hpm => neg_nonneg.mp (hn p hpm)
theorem weakMP_closed_zero (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    MaxPrincipleWeakClosed (fun _ _ => 0) (fun _ _ => 0) T ε := by
  exact weakMP_closed_of_barrier _ _ T ε hT hε.le (fun _ _ => le_rfl)
    ⟨2*ε, by positivity, fun p _ => by simp [linOp_bumpBarrier]⟩
theorem linearSolutionClosed_sub {a b g : ℝ → ℝ → ℝ} {T ε : ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : IsLinearSolutionClosed a b g T ε u)
    (hv : IsLinearSolutionClosed a b g T ε v) :
    IsLinearSolutionClosed a b (fun _ _ => 0) T ε (fun x t => u x t - v x t) := by
  refine ⟨⟨?_, hu.smooth.sub hv.smooth, ?_, ?_⟩, hu.continuous.sub hv.continuous⟩
  · exact fun x t => congrArg₂ (fun a b : ℝ => a-b) (hu.periodic x t) (hv.periodic x t)
  · exact fun p hpm => (linOp_sub_of_C21On a b ε u v hu.smooth hv.smooth hpm).trans
      (by rw [hu.eq p hpm, hv.eq p hpm]; ring)
  · exact fun t => by simp [(hu.bc t).1, (hu.bc t).2, (hv.bc t).1, (hv.bc t).2]
theorem uniqueness_closed_of_MP {a b g : ℝ → ℝ → ℝ} {T ε : ℝ}
    (hMP : MaxPrincipleWeakClosed a b T ε) {u v : ℝ → ℝ → ℝ}
    (hu : IsLinearSolutionClosed a b g T ε u) (hv : IsLinearSolutionClosed a b g T ε v) :
    ∀ p ∈ Omega, u p.1 p.2 = v p.1 p.2 := by
  have hd := linearSolutionClosed_sub hu hv
  have hle := hMP _ hd.continuous hd.smooth hd.periodic
    (fun p hpm => by rw [hd.eq p hpm]) hd.bc
  have hr := linearSolutionClosed_sub hv hu
  have hge := hMP _ hr.continuous hr.smooth hr.periodic
    (fun p hpm => by rw [hr.eq p hpm]) hr.bc
  exact fun p hpm => by linarith [hle p hpm, hge p hpm]
noncomputable def w (x _t : ℝ) : ℝ := if x ∈ Ioo (-1 : ℝ) 1 then 1 else 0
lemma w_smooth : C21On w Omega := by
  apply (show ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (1 : ℝ)) Omega from contDiffOn_const).congr
  intro p hp
  simp [w, Omega] at hp ⊢
  exact hp
lemma w_ux (x t : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : ux w x t = 0 := by
  have heq : (fun y => w y t) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp [w,hy]
  simpa [ux] using heq.deriv_eq
lemma w_uxx (x t : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : uxx w x t = 0 := by
  have heq : (fun y => ux w y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact w_ux y t hy
  simpa [uxx] using heq.deriv_eq
lemma w_lin (ε : ℝ) : ∀ p ∈ Omega,
    LinOp (fun _ _ => 0) (fun _ _ => 0) ε w p.1 p.2 = 0 := by
  intro p hp
  have hx : p.1 ∈ Ioo (-1 : ℝ) 1 := hp.1
  simp [LinOp,w_uxx p.1 p.2 hx,ut,w]
theorem boundary_spike_excluded :
    ¬ ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) OmegaBar := by
  intro hc
  have hh := weakMP_closed_zero 1 1 zero_lt_one zero_lt_one w hc w_smooth
    (fun _ _ => rfl) (fun p hp => by rw [w_lin 1 p hp])
    (fun t => by norm_num [w]) (0,0) (by norm_num [Omega])
  norm_num [w] at hh
end DiplomRepair
