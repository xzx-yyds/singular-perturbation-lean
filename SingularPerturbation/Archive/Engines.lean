import SingularPerturbation.Archive.Equations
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
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
structure PaperEquation where
  Am : ℝ → ℝ → ℝ → ℝ → ℝ
  Ap : ℝ → ℝ → ℝ → ℝ → ℝ
  fm : ℝ → ℝ → ℝ → ℝ → ℝ
  fp : ℝ → ℝ → ℝ → ℝ → ℝ
  x0 : ℝ → ℝ
  uMinus : ℝ → ℝ
  uPlus : ℝ → ℝ
  T : ℝ
  n : ℕ
def PaperEquation.IsClassical (P : PaperEquation) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalSolution (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T ε u
def PaperEquation.IsBarrier (P : PaperEquation) (ε : ℝ) (α β : ℝ → ℝ → ℝ) : Prop :=
  IsOrderedBarrierPairB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T ε α β
structure Theorem1Obligations (P : PaperEquation) : Prop where
  solvable : ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U →
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ u, P.IsClassical ε u
  barriers : ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U →
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ α β, P.IsBarrier ε α β ∧
        (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2) ∧
        (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2)
  squeeze : ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U → ∀ (ε : ℝ) (α β u : ℝ → ℝ → ℝ),
    P.IsClassical ε u → P.IsBarrier ε α β →
      ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2
theorem core_of_obligations (P : PaperEquation) (h : Theorem1Obligations P) :
    CoreForConstructed P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T := by
  intro U hU
  obtain ⟨ε₁, hε₁, hsolv⟩ := h.solvable U hU
  obtain ⟨ε₂, hε₂, C, hC, hbar⟩ := h.barriers U hU
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C, hC, ?_⟩
  intro ε hε
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₂' : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨u, hu⟩ := hsolv ε hε₁'
  obtain ⟨α, β, hpair, ha, hb⟩ := hbar ε hε₂'
  exact ⟨u, α, β, hu, hpair, h.squeeze U hU ε α β u hu hpair, ha, hb⟩
theorem theorem1_engine (P : PaperEquation) (h : Theorem1Obligations P) :
    Theorem1Constructed P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T :=
  constructed_target_of_core P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T
    (core_of_obligations P h)
theorem solvable_of_core (P : PaperEquation)
    (hcore : CoreForConstructed P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T) :
    ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ u, P.IsClassical ε u := by
  intro U hU
  obtain ⟨ε₀, hε₀, C, hC, hall⟩ := hcore U hU
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, hu, _hpair, _hsq, _ha, _hb⟩ := hall ε hε
  exact ⟨u, hu⟩
theorem barriers_of_core (P : PaperEquation)
    (hcore : CoreForConstructed P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T) :
    ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U →
      ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ α β, P.IsBarrier ε α β ∧
          (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2) ∧
          (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2) := by
  intro U hU
  obtain ⟨ε₀, hε₀, C, hC, hall⟩ := hcore U hU
  refine ⟨ε₀, hε₀, C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, α, β, _hu, hpair, _hsq, ha, hb⟩ := hall ε hε
  exact ⟨α, β, hpair, ha, hb⟩
theorem obligations_of_core (P : PaperEquation)
    (hcore : CoreForConstructed P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T)
    (hsq : ∀ U, FirstOrderConstruction P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T U → ∀ (ε : ℝ) (α β u : ℝ → ℝ → ℝ),
      P.IsClassical ε u → P.IsBarrier ε α β →
        ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2) :
    Theorem1Obligations P where
  solvable := solvable_of_core P hcore
  barriers := barriers_of_core P hcore
  squeeze := hsq
end DiplomEngine
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
structure Theorem2Obligations (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ) : Prop where
  periodic_exists : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u
  uniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T P.n U
  pair : BarrierPairCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T
  conv : ConvergenceCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T
theorem core2_of_obligations (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2Obligations P U) :
    Theorem2CoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U :=
  theorem2CoreOnOmegaB_of_parts (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T P.n U h.uniq
    (attractionCoreB_of_parts (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U h.pair h.conv)
theorem theorem2_engine (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2Obligations P U) :
    Theorem2StatementOnOmegaB P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T P.n U :=
  theorem2StatementOnOmegaB_of_core P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T P.n U
    (core2_of_obligations P U h)
theorem periodic_of_obligations (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2Obligations P U) : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u :=
  h.periodic_exists
theorem obligations2_of_parts (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (hper : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u)
    (huniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U)
    (hpair : BarrierPairCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T)
    (hconv : ConvergenceCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T) : Theorem2Obligations P U where
  periodic_exists := hper
  uniq := huniq
  pair := hpair
  conv := hconv
theorem theorem2_engine_of_parts (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (hper : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u)
    (huniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U)
    (hpair : BarrierPairCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T)
    (hconv : ConvergenceCoreB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T) :
    Theorem2StatementOnOmegaB P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T P.n U :=
  theorem2_engine P U (obligations2_of_parts P U hper huniq hpair hconv)
end DiplomEngine
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
def Theorem2StatementOnOmegaRegular (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Conditions P.Am P.Ap P.fm P.fp P.x0 P.uMinus P.uPlus P.T P.n →
  IsNthOrderAsymptotic (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T P.n U →
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ uε : ℝ → ℝ → ℝ,
    P.IsClassical ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    (∀ v : ℝ → ℝ → ℝ,
      P.IsClassical ε v →
      (∀ p ∈ OmegaBar, |v p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∀ p ∈ Omega, v p.1 p.2 = uε p.1 p.2) ∧
    ∃ α β : ℝ → ℝ → ℝ, P.IsBarrier ε α β ∧
      ∀ u0 : ℝ → ℝ, AdmissibleInitial P.uMinus P.uPlus u0 →
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBTransmissionSolution (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
            P.x0 P.uMinus P.uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem theorem2StatementOnOmegaRegular_shape (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ) :
    Theorem2StatementOnOmegaRegular P U → True :=
  fun _ => trivial
structure Theorem2ObligationsRegular (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ) : Prop where
  periodic_exists : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u
  uniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
    P.x0 P.uMinus P.uPlus P.T P.n U

  attract : ∀ ε, 0 < ε → ∀ uε : ℝ → ℝ → ℝ, P.IsClassical ε uε →
    (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
    ∃ α β : ℝ → ℝ → ℝ, P.IsBarrier ε α β ∧
      ∀ u0 : ℝ → ℝ, AdmissibleInitial P.uMinus P.uPlus u0 →
        (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
        ∃ v : ℝ → ℝ → ℝ,
          IsIBTransmissionSolution (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
            P.x0 P.uMinus P.uPlus u0 ε v ∧
          ConvergesUniformlyToB v uε
theorem theorem2_engine_regular (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2ObligationsRegular P U) : Theorem2StatementOnOmegaRegular P U := by
  intro _hcond _hasym
  obtain ⟨ε₁, hε₁, huniq⟩ := h.uniq
  refine ⟨min ε₁ 1, lt_min hε₁ zero_lt_one, ?_⟩
  intro ε hε uε huε hnear
  have hε₁' : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  refine ⟨fun v hv hvn => huniq ε hε₁' uε huε hnear v hv hvn, ?_⟩
  obtain ⟨α, β, hbar, hconv⟩ := h.attract ε hε.1 uε huε hnear
  exact ⟨α, β, hbar, fun u0 hu0 hs => hconv u0 hu0 hs⟩
theorem periodic_of_obligationsRegular (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (h : Theorem2ObligationsRegular P U) : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u :=
  h.periodic_exists
theorem obligations2Regular_of_parts (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (hper : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u)
    (huniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U)
    (hattract : ∀ ε, 0 < ε → ∀ uε : ℝ → ℝ → ℝ, P.IsClassical ε uε →
      (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∃ α β : ℝ → ℝ → ℝ, P.IsBarrier ε α β ∧
        ∀ u0 : ℝ → ℝ, AdmissibleInitial P.uMinus P.uPlus u0 →
          (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
          ∃ v : ℝ → ℝ → ℝ,
            IsIBTransmissionSolution (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
              P.x0 P.uMinus P.uPlus u0 ε v ∧
            ConvergesUniformlyToB v uε) : Theorem2ObligationsRegular P U where
  periodic_exists := hper
  uniq := huniq
  attract := hattract
theorem theorem2_engine_regular_of_parts (P : PaperEquation) (U : ℝ → ℝ → ℝ → ℝ)
    (hper : ∀ ε, 0 < ε → ∃ u, P.IsClassical ε u)
    (huniq : LocalUniquenessCoreOnOmegaB (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
      P.x0 P.uMinus P.uPlus P.T P.n U)
    (hattract : ∀ ε, 0 < ε → ∀ uε : ℝ → ℝ → ℝ, P.IsClassical ε uε →
      (∀ p ∈ OmegaBar, |uε p.1 p.2 - U p.1 p.2 ε| < ε) →
      ∃ α β : ℝ → ℝ → ℝ, P.IsBarrier ε α β ∧
        ∀ u0 : ℝ → ℝ, AdmissibleInitial P.uMinus P.uPlus u0 →
          (∀ x ∈ Icc (-1 : ℝ) 1, α x 0 ≤ u0 x ∧ u0 x ≤ β x 0) →
          ∃ v : ℝ → ℝ → ℝ,
            IsIBTransmissionSolution (pieced P.Am P.Ap P.x0) (pieced P.fm P.fp P.x0)
              P.x0 P.uMinus P.uPlus u0 ε v ∧
            ConvergesUniformlyToB v uε) :
    Theorem2StatementOnOmegaRegular P U :=
  theorem2_engine_regular P U (obligations2Regular_of_parts P U hper huniq hattract)
end DiplomEngine
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
theorem heatKernel_deriv_deriv (t x : ℝ) (ht : 0 < t) :
    deriv (deriv (heatKernel t)) x
      = (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x := by
  have h1 : deriv (heatKernel t) = fun y => -(y / (2 * t)) * heatKernel t y := by
    funext y
    exact (heatKernel_hasDerivAt_x t y ht).deriv
  rw [h1]
  exact (heatKernel_hasDerivAt_xx t x ht).deriv
end DiplomEngine
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
theorem heatKernel_deriv_t (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => heatKernel s x) t
      = (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x :=
  (heatKernel_hasDerivAt_t t x ht).deriv
theorem heatKernel_heat_equation (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => heatKernel s x) t = deriv (deriv (fun y => heatKernel t y)) x := by
  rw [heatKernel_deriv_t t x ht, heatKernel_deriv_deriv t x ht]
theorem heatKernel_heat_equation_sub (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => heatKernel s x) t - deriv (deriv (fun y => heatKernel t y)) x = 0 := by
  rw [heatKernel_heat_equation t x ht, sub_self]
end DiplomEngine
namespace DiplomEngine
open Filter Topology Diplom DiplomRepair
open scoped Topology
theorem heatKernel_zero (t : ℝ) : heatKernel t 0 = 1 / Real.sqrt (4 * Real.pi * t) := by
  unfold heatKernel
  simp
theorem abs_heatKernel_le_inv_sqrt (t x : ℝ) (ht : 0 < t) :
    |heatKernel t x| ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
  have hnn : 0 ≤ heatKernel t x := by unfold heatKernel; positivity
  rw [abs_of_nonneg hnn]
  have hexp : Real.exp (-(x ^ 2) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have ht4 : 0 < 4 * t := by positivity
    have h1 : 0 ≤ x ^ 2 / (4 * t) := div_nonneg hx ht4.le
    have h2 : -x ^ 2 / (4 * t) = -(x ^ 2 / (4 * t)) := by ring
    rw [h2]
    linarith
  unfold heatKernel
  gcongr
theorem heatKernel_mul_sqrt_le_one (t x : ℝ) (ht : 0 < t) :
    heatKernel t x * Real.sqrt (4 * Real.pi * t) ≤ 1 := by
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have h := heatKernel_le_inv_sqrt t x ht
  have := mul_le_mul_of_nonneg_right h hs.le
  rwa [one_div, inv_mul_cancel₀ hs.ne'] at this
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatKernel_eq_gaussianPDF (t x : ℝ) (ht : 0 < t) :
    heatKernel t x
      = ProbabilityTheory.gaussianPDFReal 0 (⟨2 * t, by positivity⟩ : ℝ≥0) x := by
  have hv0 : (0 : ℝ) ≤ 2 * t := by positivity
  let v : ℝ≥0 := ⟨2 * t, hv0⟩
  have hvco : (v : ℝ) = 2 * t := rfl
  have hwidth : (⟨2 * t, by positivity⟩ : ℝ≥0) = v := rfl
  rw [hwidth]
  unfold heatKernel ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero]
  rw [hvco]
  rw [show Real.sqrt (2 * Real.pi * (2 * t)) = Real.sqrt (4 * Real.pi * t) by
    rw [Real.sqrt_inj (by positivity) (by positivity)]
    ring]
  rw [show -(x ^ 2) / (2 * (2 * t)) = -(x ^ 2) / (4 * t) by ring]
  ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatKernel_integral_sub_left (t x : ℝ) (ht : 0 < t) :
    ∫ y, heatKernel t (x - y) = 1 := by
  rw [integral_sub_left_eq_self]
  exact heatKernel_integral_eq_one t ht
theorem heatKernel_integral_sub_right (t x : ℝ) (ht : 0 < t) :
    ∫ y, heatKernel t (y - x) = 1 := by
  rw [integral_sub_right_eq_self]
  exact heatKernel_integral_eq_one t ht
theorem abs_heatKernel_integral_sub_left (t x : ℝ) (ht : 0 < t) :
    ∫ y, |heatKernel t (x - y)| = 1 := by
  rw [show (fun y => |heatKernel t (x - y)|) = fun y => heatKernel t (x - y) from
    funext (fun y => abs_of_nonneg (by unfold heatKernel; positivity))]
  exact heatKernel_integral_sub_left t x ht
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
noncomputable def heatSolution (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernel t (x - y) * f y
theorem heatSolution_zero (t x : ℝ) : heatSolution (fun _ => 0) t x = 0 := by
  unfold heatSolution
  simp
theorem heatSolution_const (c t x : ℝ) (ht : 0 < t) :
    heatSolution (fun _ => c) t x = c := by
  unfold heatSolution
  rw [show (fun y => heatKernel t (x - y) * c) = fun y => c * heatKernel t (x - y) by
    funext y; ring]
  rw [integral_const_mul, heatKernel_integral_sub_left t x ht, mul_one]
theorem heatSolution_one (t x : ℝ) (ht : 0 < t) :
    heatSolution (fun _ => 1) t x = 1 := by
  simpa using heatSolution_const 1 t x ht
theorem heatSolution_congr {f g : ℝ → ℝ} (h : ∀ y, f y = g y) (t x : ℝ) :
    heatSolution f t x = heatSolution g t x := by
  unfold heatSolution
  congr 1
  funext y
  rw [h y]
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
noncomputable def heatSolution_xIntegrand (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  (-((x - y) / (2 * t)) * heatKernel t (x - y)) * f y
noncomputable def heatSolution_tIntegrand (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t (x - y) * f y
theorem heatSolution_heat_equation_of_diff (f : ℝ → ℝ) (t x : ℝ) (ht : 0 < t)
    (hdx : ∀ z, HasDerivAt (fun z => heatSolution f t z)
      (∫ y, heatSolution_xIntegrand f t z y) z)
    (hdx2 : HasDerivAt (fun z => ∫ y, heatSolution_xIntegrand f t z y)
      (∫ y, heatSolution_tIntegrand f t x y) x)
    (hdt : HasDerivAt (fun s => heatSolution f s x)
      (∫ y, heatSolution_tIntegrand f t x y) t) :
    deriv (fun s => heatSolution f s x) t
      = deriv (deriv (fun z => heatSolution f t z)) x := by
  rw [hdt.deriv]
  have hderiv : deriv (fun z => heatSolution f t z)
      = fun z => ∫ y, heatSolution_xIntegrand f t z y :=
    funext (fun z => (hdx z).deriv)
  rw [hderiv]
  exact hdx2.deriv.symm
theorem heatSolution_heat_equation_zero (t x : ℝ) :
    deriv (fun s => heatSolution (fun _ => (0 : ℝ)) s x) t
      = deriv (deriv (fun z => heatSolution (fun _ => (0 : ℝ)) t z)) x := by
  have hfun : (fun s => heatSolution (fun _ => (0 : ℝ)) s x) = fun _ => (0 : ℝ) := by
    funext s
    exact heatSolution_zero s x
  have hfun2 : (fun z => heatSolution (fun _ => (0 : ℝ)) t z) = fun _ => (0 : ℝ) := by
    funext z
    exact heatSolution_zero t z
  rw [hfun, hfun2]
  simp
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem integrable_dominating (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => (1 + x ^ 2) * Real.exp (-c * x ^ 2)) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (0:ℝ)) (by norm_num)
    simpa using h
  have h2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-c * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (2:ℝ)) (by norm_num)
    convert h using 1
    funext x
    rw [Real.rpow_two]
  have hsum := h0.add h2
  convert hsum using 1
  funext x
  simp only [Pi.add_apply]
  ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem abs_deriv_x_le_K (t z : ℝ) (ht : 0 < t) :
    |deriv (heatKernel t) z| = (|z| / (2 * t)) * heatKernel t z := by
  rw [show deriv (heatKernel t) z = -(z / (2 * t)) * heatKernel t z from
    (heatKernel_hasDerivAt_x t z ht).deriv]
  have hK : 0 ≤ heatKernel t z := (heatKernel_pos t z ht).le
  rw [abs_mul, abs_neg]
  have hz : |z / (2 * t)| = |z| / (2 * t) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
  rw [hz, abs_of_nonneg hK]
theorem abs_deriv_xx_le_K (t z : ℝ) (ht : 0 < t) :
    |deriv (deriv (heatKernel t)) z|
      ≤ (z ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t z := by
  rw [heatKernel_deriv_deriv t z ht]
  have hK : 0 ≤ heatKernel t z := (heatKernel_pos t z ht).le
  rw [abs_mul, abs_of_nonneg hK]
  apply mul_le_mul_of_nonneg_right _ hK
  have htri : |z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
      ≤ |z ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le (z ^ 2 / (4 * t ^ 2)) (-(1 / (2 * t)))
  calc |z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
      ≤ |z ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := htri
    _ = z ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
theorem abs_deriv_t_le_K (t z : ℝ) (ht : 0 < t) :
    |deriv (fun s => heatKernel s z) t|
      ≤ (z ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t z := by
  rw [heatKernel_deriv_t t z ht]
  have hK : 0 ≤ heatKernel t z := (heatKernel_pos t z ht).le
  rw [abs_mul, abs_of_nonneg hK]
  apply mul_le_mul_of_nonneg_right _ hK
  have htri : |z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
      ≤ |z ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le (z ^ 2 / (4 * t ^ 2)) (-(1 / (2 * t)))
  calc |z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
      ≤ |z ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := htri
    _ = z ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_xIntegrand_hasDerivAt (f : ℝ → ℝ) (t z : ℝ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun z => heatKernel t (z - y) * f y) (heatSolution_xIntegrand f t z y) z := by
  have hsub : HasDerivAt (fun z : ℝ => z - y) 1 z := by
    simpa using (hasDerivAt_id z).sub_const y
  have hK := (heatKernel_hasDerivAt_x t (z - y) ht).comp z hsub
  have hmul := hK.mul_const (f y)
  unfold heatSolution_xIntegrand
  convert hmul using 1
  · ext w
    simp [Function.comp, mul_comm]
  · ring
theorem continuous_heatSolution_integrand_y (f : ℝ → ℝ) (hf : Continuous f) (t x : ℝ) :
    Continuous (fun y => heatKernel t (x - y) * f y) := by
  have hKy : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (heatKernel_continuous t).comp (continuous_const.sub continuous_id)
  exact hKy.mul hf
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem continuous_heatSolution_xIntegrand_y (f : ℝ → ℝ) (hf : Continuous f)
    (t x : ℝ) :
    Continuous (fun y => heatSolution_xIntegrand f t x y) := by
  unfold heatSolution_xIntegrand
  have h1 : Continuous (fun y : ℝ => -((x - y) / (2 * t))) := by fun_prop
  have h2 : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (heatKernel_continuous t).comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun y : ℝ => -((x - y) / (2 * t)) * heatKernel t (x - y)) := h1.mul h2
  exact h3.mul hf
theorem continuous_heatSolution_tIntegrand_y (f : ℝ → ℝ) (hf : Continuous f)
    (t x : ℝ) :
    Continuous (fun y => heatSolution_tIntegrand f t x y) := by
  unfold heatSolution_tIntegrand
  have h1 : Continuous (fun y : ℝ => (x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by fun_prop
  have h2 : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (heatKernel_continuous t).comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun y : ℝ =>
      ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t (x - y)) := h1.mul h2
  exact h3.mul hf
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem exp_shift_bound (t x y : ℝ) (ht : 0 < t) :
    Real.exp (-((x - y) ^ 2) / (4 * t))
      ≤ Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (0:ℝ) ≤ (2 * x - y) ^ 2 := sq_nonneg _
  have h4t : (0:ℝ) < 4 * t := by positivity
  rw [div_le_iff₀ h4t]
  field_simp
  nlinarith [hsq]
theorem abs_sub_le_mul (x y : ℝ) : |x - y| ≤ (1 + |x|) * (1 + y ^ 2) := by
  have h1 : |x - y| ≤ |x| + |y| := by
    calc |x - y| = |x + (-y)| := by ring_nf
      _ ≤ |x| + |-y| := abs_add_le _ _
      _ = |x| + |y| := by rw [abs_neg]
  have hy : |y| ≤ 1 + y ^ 2 := by
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - 1/2), abs_nonneg y]
  have hx0 : (0:ℝ) ≤ |x| := abs_nonneg x
  have hy0 : (0:ℝ) ≤ y ^ 2 := sq_nonneg y
  nlinarith [h1, hy, hx0, hy0]
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem deriv_x_dominating (t x : ℝ) (ht : 0 < t) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ y : ℝ,
      |deriv (heatKernel t) (x - y)| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((1 + |x|) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (x ^ 2 / (4 * t)),
    by positivity, 1 / (8 * t), by positivity, ?_⟩
  intro y
  have hK0 : 0 ≤ heatKernel t (x - y) := (heatKernel_pos t (x - y) ht).le
  have hform : deriv (heatKernel t) (x - y) = -((x - y) / (2 * t)) * heatKernel t (x - y) :=
    (heatKernel_hasDerivAt_x t (x - y) ht).deriv
  rw [hform, abs_mul, abs_neg]
  have h1 : |(x - y) / (2 * t)| = |x - y| / (2 * t) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
  rw [h1, abs_of_nonneg hK0]
  have hKle : heatKernel t (x - y)
      ≤ Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)) / Real.sqrt (4 * Real.pi * t) := by
    unfold heatKernel
    apply div_le_div_of_nonneg_right _ hs.le
    exact exp_shift_bound t x y ht
  have habs : |x - y| / (2 * t) ≤ (1 + |x|) * (1 + y ^ 2) / (2 * t) :=
    div_le_div_of_nonneg_right (abs_sub_le_mul x y) (by positivity)
  have hmul : (|x - y| / (2 * t)) * heatKernel t (x - y)
      ≤ ((1 + |x|) * (1 + y ^ 2) / (2 * t))
        * (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) :=
    mul_le_mul habs hKle (by positivity) (by positivity)
  have hgoal : ((1 + |x|) * (1 + y ^ 2) / (2 * t))
        * (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t))
      = ((1 + |x|) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))
          * Real.exp (x ^ 2 / (4 * t)) * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := by
    rw [show -(1 / (8 * t) * y ^ 2) = -(y ^ 2) / (8 * t) by ring]
    field_simp
  rw [hgoal] at hmul
  exact hmul
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem sq_sub_le_two_mul (x y : ℝ) : (x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
theorem deriv_xx_dominating (t x : ℝ) (ht : 0 < t) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ y : ℝ,
      |deriv (deriv (heatKernel t)) (x - y)| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  set A : ℝ := 2 * (1 + x ^ 2) / (4 * t ^ 2) + 1 / (2 * t) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨A * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (x ^ 2 / (4 * t)),
    by positivity, 1 / (8 * t), by positivity, ?_⟩
  intro y
  have hK0 : 0 ≤ heatKernel t (x - y) := (heatKernel_pos t (x - y) ht).le
  have hKle : heatKernel t (x - y)
      ≤ Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)) / Real.sqrt (4 * Real.pi * t) := by
    unfold heatKernel
    apply div_le_div_of_nonneg_right _ hs.le
    exact exp_shift_bound t x y ht
  have hfac : (x - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t) ≤ A * (1 + y ^ 2) := by
    have ht2 : (0:ℝ) < 4 * t ^ 2 := by positivity
    have h1 : (x - y) ^ 2 / (4 * t ^ 2) ≤ (2 * (1 + x ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) := by
      calc (x - y) ^ 2 / (4 * t ^ 2) ≤ (2 * (1 + x ^ 2) * (1 + y ^ 2)) / (4 * t ^ 2) :=
            div_le_div_of_nonneg_right (sq_sub_le_two_mul x y) ht2.le
        _ = (2 * (1 + x ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) := by ring
    have h2 : 1 / (2 * t) ≤ (1 / (2 * t)) * (1 + y ^ 2) := by
      have hc : (0:ℝ) ≤ 1 / (2 * t) := by positivity
      nlinarith [sq_nonneg y, hc]
    calc (x - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)
        ≤ (2 * (1 + x ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) + (1 / (2 * t)) * (1 + y ^ 2) :=
          add_le_add h1 h2
      _ = A * (1 + y ^ 2) := by rw [hA]; ring
  have habs := abs_deriv_xx_le_K t (x - y) ht
  have hmul : ((x - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t (x - y)
      ≤ (A * (1 + y ^ 2))
        * (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) :=
    mul_le_mul hfac hKle (by positivity) (by positivity)
  have hgoal : (A * (1 + y ^ 2))
        * (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t))
      = A * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (x ^ 2 / (4 * t))
          * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := by
    rw [show -(1 / (8 * t) * y ^ 2) = -(y ^ 2) / (8 * t) by ring]
    field_simp
  calc |deriv (deriv (heatKernel t)) (x - y)|
      ≤ ((x - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t (x - y) := habs
    _ ≤ (A * (1 + y ^ 2))
        * (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) := hmul
    _ = A * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (x ^ 2 / (4 * t))
          * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := hgoal
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem deriv_t_dominating (t x : ℝ) (ht : 0 < t) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ y : ℝ,
      |deriv (fun s => heatKernel s (x - y)) t| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  obtain ⟨C, hC, c, hc, h⟩ := deriv_xx_dominating t x ht
  refine ⟨C, hC, c, hc, ?_⟩
  intro y
  rw [heatKernel_heat_equation t (x - y) ht]
  exact h y
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem integrable_dominating_const_mul (C c : ℝ) (hc : 0 < c) :
    Integrable (fun y : ℝ => C * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) :=
  (integrable_dominating c hc).const_mul C
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatKernel_translate_integrable (t x : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => heatKernel t (x - y)) := by
  have h := (heatKernel_integrable t ht).comp_sub_right x
  convert h using 1
  funext y
  rw [show x - y = -(y - x) by ring, heatKernel_neg]
theorem heatSolution_integrand_integrable (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => heatKernel t (x - y) * f y) := by
  have hKint : Integrable (fun y : ℝ => heatKernel t (x - y)) :=
    heatKernel_translate_integrable t x ht
  have hKabs : Integrable (fun y : ℝ => |heatKernel t (x - y)|) := hKint.norm
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  have hb : Integrable (fun y : ℝ => M * |heatKernel t (x - y)|) := hKabs.const_mul M
  refine hb.mono' (continuous_heatSolution_integrand_y f hf t x).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  calc |heatKernel t (x - y)| * |f y| ≤ |heatKernel t (x - y)| * M :=
        mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    _ = M * |heatKernel t (x - y)| := by ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_tIntegrand_hasDerivAt (f : ℝ → ℝ) (t x : ℝ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s : ℝ => heatKernel s (x - y) * f y)
      (heatSolution_tIntegrand f t x y) t := by
  have h := (heatKernel_hasDerivAt_t t (x - y) ht).mul_const (f y)
  unfold heatSolution_tIntegrand
  exact h
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem aestronglyMeasurable_heatSolution_integrand (f : ℝ → ℝ) (hf : Continuous f)
    (t x : ℝ) :
    AEStronglyMeasurable (fun y : ℝ => heatKernel t (x - y) * f y) :=
  (continuous_heatSolution_integrand_y f hf t x).aestronglyMeasurable
theorem aestronglyMeasurable_heatSolution_xIntegrand (f : ℝ → ℝ) (hf : Continuous f)
    (t x : ℝ) :
    AEStronglyMeasurable (fun y : ℝ => heatSolution_xIntegrand f t x y) :=
  (continuous_heatSolution_xIntegrand_y f hf t x).aestronglyMeasurable
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem deriv_x_dominating_uniform (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ x' ∈ Set.Icc (-R) R, ∀ y : ℝ,
      |deriv (heatKernel t) (x' - y)| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((1 + R) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (R ^ 2 / (4 * t)),
    by positivity, 1 / (8 * t), by positivity, ?_⟩
  intro x' hx' y
  have hxR : |x'| ≤ R := by
    have h1 : -R ≤ x' := hx'.1
    have h2 : x' ≤ R := hx'.2
    rw [abs_le]
    exact ⟨h1, h2⟩
  have hK0 : 0 ≤ heatKernel t (x' - y) := (heatKernel_pos t (x' - y) ht).le
  have hform : deriv (heatKernel t) (x' - y) = -((x' - y) / (2 * t)) * heatKernel t (x' - y) :=
    (heatKernel_hasDerivAt_x t (x' - y) ht).deriv
  rw [hform, abs_mul, abs_neg]
  have h1 : |(x' - y) / (2 * t)| = |x' - y| / (2 * t) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
  rw [h1, abs_of_nonneg hK0]
  have hKle : heatKernel t (x' - y)
      ≤ Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)) / Real.sqrt (4 * Real.pi * t) := by
    have hshift := exp_shift_bound t x' y ht
    have hx2 : x' ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hxR]
    have hexp : Real.exp (x' ^ 2 / (4 * t)) ≤ Real.exp (R ^ 2 / (4 * t)) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right hx2 (by positivity)
    calc heatKernel t (x' - y)
        = Real.exp (-((x' - y) ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) := rfl
      _ ≤ (Real.exp (x' ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)))
            / Real.sqrt (4 * Real.pi * t) := by
            apply div_le_div_of_nonneg_right hshift hs.le
      _ ≤ (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)))
            / Real.sqrt (4 * Real.pi * t) := by
            apply div_le_div_of_nonneg_right _ hs.le
            exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have habs : |x' - y| / (2 * t) ≤ (1 + R) * (1 + y ^ 2) / (2 * t) := by
    have h : |x' - y| ≤ (1 + |x'|) * (1 + y ^ 2) := abs_sub_le_mul x' y
    have hR1 : (1 + |x'|) * (1 + y ^ 2) ≤ (1 + R) * (1 + y ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    calc |x' - y| / (2 * t) ≤ ((1 + |x'|) * (1 + y ^ 2)) / (2 * t) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ ≤ ((1 + R) * (1 + y ^ 2)) / (2 * t) :=
          div_le_div_of_nonneg_right hR1 (by positivity)
  have hmul : (|x' - y| / (2 * t)) * heatKernel t (x' - y)
      ≤ ((1 + R) * (1 + y ^ 2) / (2 * t))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) :=
    mul_le_mul habs hKle (by positivity) (by positivity)
  have hgoal : ((1 + R) * (1 + y ^ 2) / (2 * t))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t))
      = ((1 + R) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))
          * Real.exp (R ^ 2 / (4 * t)) * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := by
    rw [show -(1 / (8 * t) * y ^ 2) = -(y ^ 2) / (8 * t) by ring]
    field_simp
  calc |x' - y| / (2 * t) * heatKernel t (x' - y)
      ≤ ((1 + R) * (1 + y ^ 2) / (2 * t))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) := hmul
    _ = ((1 + R) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))
          * Real.exp (R ^ 2 / (4 * t)) * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := hgoal
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem deriv_xx_dominating_uniform (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ x' ∈ Set.Icc (-R) R, ∀ y : ℝ,
      |deriv (deriv (heatKernel t)) (x' - y)| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t))
      * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (R ^ 2 / (4 * t)),
    by positivity, 1 / (8 * t), by positivity, ?_⟩
  intro x' hx' y
  have hK0 : 0 ≤ heatKernel t (x' - y) := (heatKernel_pos t (x' - y) ht).le
  have hKle : heatKernel t (x' - y)
      ≤ Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)) / Real.sqrt (4 * Real.pi * t) := by
    have habs : |x'| ≤ R := by
      rw [abs_le]
      exact ⟨hx'.1, hx'.2⟩
    have hx2 : x' ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp habs]
    have hshift := exp_shift_bound t x' y ht
    have hexp : Real.exp (x' ^ 2 / (4 * t)) ≤ Real.exp (R ^ 2 / (4 * t)) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right hx2 (by positivity)
    calc heatKernel t (x' - y)
        = Real.exp (-((x' - y) ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) := rfl
      _ ≤ (Real.exp (x' ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)))
            / Real.sqrt (4 * Real.pi * t) := by
            apply div_le_div_of_nonneg_right hshift hs.le
      _ ≤ (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t)))
            / Real.sqrt (4 * Real.pi * t) := by
            apply div_le_div_of_nonneg_right _ hs.le
            exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have hfac : (x' - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)
      ≤ (2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t)) * (1 + y ^ 2) := by
    have ht2 : (0:ℝ) < 4 * t ^ 2 := by positivity
    have hz : (x' - y) ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + y ^ 2) := by
      have h1 : (x' - y) ^ 2 ≤ 2 * (1 + x' ^ 2) * (1 + y ^ 2) := sq_sub_le_two_mul x' y
      have hx2 : x' ^ 2 ≤ R ^ 2 := by
        have h : |x'| ≤ R := by rw [abs_le]; exact ⟨hx'.1, hx'.2⟩
        nlinarith [abs_le.mp h]
      nlinarith [h1, hx2, sq_nonneg y, sq_nonneg x']
    have h1 : (x' - y) ^ 2 / (4 * t ^ 2) ≤ (2 * (1 + R ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) := by
      calc (x' - y) ^ 2 / (4 * t ^ 2) ≤ (2 * (1 + R ^ 2) * (1 + y ^ 2)) / (4 * t ^ 2) :=
            div_le_div_of_nonneg_right hz ht2.le
        _ = (2 * (1 + R ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) := by ring
    have h2 : 1 / (2 * t) ≤ (1 / (2 * t)) * (1 + y ^ 2) := by
      have hc : (0:ℝ) ≤ 1 / (2 * t) := by positivity
      nlinarith [sq_nonneg y, hc]
    calc (x' - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)
        ≤ (2 * (1 + R ^ 2) / (4 * t ^ 2)) * (1 + y ^ 2) + (1 / (2 * t)) * (1 + y ^ 2) :=
          add_le_add h1 h2
      _ = (2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t)) * (1 + y ^ 2) := by ring
  have habs := abs_deriv_xx_le_K t (x' - y) ht
  have hmul : ((x' - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t (x' - y)
      ≤ ((2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t)) * (1 + y ^ 2))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) :=
    mul_le_mul hfac hKle (by positivity) (by positivity)
  have hgoal : ((2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t)) * (1 + y ^ 2))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t))
      = (2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t))
          * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (R ^ 2 / (4 * t))
          * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := by
    rw [show -(1 / (8 * t) * y ^ 2) = -(y ^ 2) / (8 * t) by ring]
    field_simp
  calc |deriv (deriv (heatKernel t)) (x' - y)|
      ≤ ((x' - y) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel t (x' - y) := habs
    _ ≤ ((2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t)) * (1 + y ^ 2))
        * (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2) / (8 * t))
            / Real.sqrt (4 * Real.pi * t)) := hmul
    _ = (2 * (1 + R ^ 2) / (4 * t ^ 2) + 1 / (2 * t))
          * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (R ^ 2 / (4 * t))
          * (1 + y ^ 2) * Real.exp (-(1 / (8 * t) * y ^ 2)) := hgoal
theorem deriv_t_dominating_uniform (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ x' ∈ Set.Icc (-R) R, ∀ y : ℝ,
      |deriv (fun s => heatKernel s (x' - y)) t| ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  obtain ⟨C, hC, c, hc, h⟩ := deriv_xx_dominating_uniform t R ht hR
  refine ⟨C, hC, c, hc, ?_⟩
  intro x' hx' y
  rw [heatKernel_heat_equation t (x' - y) ht]
  exact h x' hx' y
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_hasDerivAt_x (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun z => heatSolution f t z)
      (∫ y, heatSolution_xIntegrand f t x y) x := by
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  obtain ⟨C, hC, c, hc, hbound⟩ := deriv_x_dominating_uniform t (|x| + 1) ht (by positivity)
  have hs : Set.Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)

  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y : ℝ => heatKernel t (z - y) * f y) :=
    Eventually.of_forall fun z => aestronglyMeasurable_heatSolution_integrand f hf t z
  have hF_int : Integrable (fun y : ℝ => heatKernel t (x - y) * f y) :=
    heatSolution_integrand_integrable f hf M hM t x ht
  have hF'_meas : AEStronglyMeasurable (fun y : ℝ => heatSolution_xIntegrand f t x y) :=
    aestronglyMeasurable_heatSolution_xIntegrand f hf t x
  have hbound_int : Integrable (fun y : ℝ => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) :=
    integrable_dominating_const_mul (C * M) c hc
  have hbound' : ∀ᵐ y : ℝ, ∀ z ∈ Set.Icc (x - 1) (x + 1),
      ‖heatSolution_xIntegrand f t z y‖ ≤ (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hzR : z ∈ Set.Icc (-(|x| + 1)) (|x| + 1) := by
      constructor
      · have h1 : x - 1 ≤ z := hz.1
        have h2 : -(1:ℝ) ≤ 1 := by norm_num
        nlinarith [neg_abs_le x, abs_nonneg x]
      · have h2 : z ≤ x + 1 := hz.2
        nlinarith [le_abs_self x, abs_nonneg x]
    have hd0 := hbound z hzR y
    have hd : |-((z - y) / (2 * t)) * heatKernel t (z - y)|
        ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
      rwa [show -((z - y) / (2 * t)) * heatKernel t (z - y)
          = deriv (heatKernel t) (z - y) from ((heatKernel_hasDerivAt_x t (z - y) ht).deriv).symm]
    have hf' : |f y| ≤ M := hM y
    unfold heatSolution_xIntegrand
    rw [Real.norm_eq_abs, abs_mul]
    calc |(-((z - y) / (2 * t)) * heatKernel t (z - y))| * |f y|
        ≤ (C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2))) * M := by
          have hnn : (0:ℝ) ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by positivity
          exact mul_le_mul hd hf' (abs_nonneg _) hnn
      _ = (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
  have hdiff : ∀ᵐ y : ℝ, ∀ z ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun z => heatKernel t (z - y) * f y) (heatSolution_xIntegrand f t z y) z :=
    Filter.Eventually.of_forall fun y z _ => heatSolution_xIntegrand_hasDerivAt f t z ht y
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => heatKernel t (z - y) * f y)
    (F' := fun z y => heatSolution_xIntegrand f t z y)
    (bound := fun y => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)))
    hs hF_meas hF_int hF'_meas hbound' hbound_int hdiff
  exact key.2
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_xIntegrand_integrable (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => heatSolution_xIntegrand f t x y) := by
  obtain ⟨C, hC, c, hc, hbound⟩ := deriv_x_dominating t x ht
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  have hb : Integrable (fun y : ℝ => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) :=
    integrable_dominating_const_mul (C * M) c hc
  refine hb.mono' (aestronglyMeasurable_heatSolution_xIntegrand f hf t x) ?_
  filter_upwards with y
  have hd0 := hbound y
  have hd : |-((x - y) / (2 * t)) * heatKernel t (x - y)|
      ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
    rwa [show -((x - y) / (2 * t)) * heatKernel t (x - y)
        = deriv (heatKernel t) (x - y) from ((heatKernel_hasDerivAt_x t (x - y) ht).deriv).symm]
  unfold heatSolution_xIntegrand
  rw [Real.norm_eq_abs, abs_mul]
  calc |-((x - y) / (2 * t)) * heatKernel t (x - y)| * |f y|
      ≤ (C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2))) * M :=
        mul_le_mul hd (hM y) (abs_nonneg _) (by positivity)
    _ = (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_xIntegrand_hasDerivAt_xx (f : ℝ → ℝ) (t z : ℝ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun z => heatSolution_xIntegrand f t z y) (heatSolution_tIntegrand f t z y) z := by
  have hsub : HasDerivAt (fun z : ℝ => z - y) 1 z := by
    simpa using (hasDerivAt_id z).sub_const y
  have h := (heatKernel_hasDerivAt_xx t (z - y) ht).comp z hsub
  have hmul := h.mul_const (f y)
  unfold heatSolution_xIntegrand heatSolution_tIntegrand
  convert hmul using 1
  · ext w
    simp only [Function.comp]
  · ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_hasDerivAt_xx (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun z => ∫ y, heatSolution_xIntegrand f t z y)
      (∫ y, heatSolution_tIntegrand f t x y) x := by
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  obtain ⟨C, hC, c, hc, hbound⟩ := deriv_xx_dominating_uniform t (|x| + 1) ht (by positivity)
  have hs : Set.Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y : ℝ => heatSolution_xIntegrand f t z y) :=
    Eventually.of_forall fun z => aestronglyMeasurable_heatSolution_xIntegrand f hf t z
  have hF_int : Integrable (fun y : ℝ => heatSolution_xIntegrand f t x y) :=
    heatSolution_xIntegrand_integrable f hf M hM t x ht
  have hF'_meas : AEStronglyMeasurable (fun y : ℝ => heatSolution_tIntegrand f t x y) :=
    (continuous_heatSolution_tIntegrand_y f hf t x).aestronglyMeasurable
  have hbound_int : Integrable (fun y : ℝ => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) :=
    integrable_dominating_const_mul (C * M) c hc
  have hbound' : ∀ᵐ y : ℝ, ∀ z ∈ Set.Icc (x - 1) (x + 1),
      ‖heatSolution_tIntegrand f t z y‖ ≤ (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hzR : z ∈ Set.Icc (-(|x| + 1)) (|x| + 1) := by
      constructor
      · have h1 : x - 1 ≤ z := hz.1
        nlinarith [neg_abs_le x, abs_nonneg x]
      · have h2 : z ≤ x + 1 := hz.2
        nlinarith [le_abs_self x, abs_nonneg x]
    have hd0 := hbound z hzR y
    have hd : |((z - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t (z - y)|
        ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
      rwa [show ((z - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t (z - y)
          = deriv (deriv (heatKernel t)) (z - y) from (heatKernel_deriv_deriv t (z - y) ht).symm]
    have hf' : |f y| ≤ M := hM y
    unfold heatSolution_tIntegrand
    rw [Real.norm_eq_abs, abs_mul]
    calc |((z - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t (z - y)| * |f y|
        ≤ (C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2))) * M :=
          mul_le_mul hd hf' (abs_nonneg _) (by positivity)
      _ = (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
  have hdiff : ∀ᵐ y : ℝ, ∀ z ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun z => heatSolution_xIntegrand f t z y) (heatSolution_tIntegrand f t z y) z :=
    Filter.Eventually.of_forall fun y z _ => heatSolution_xIntegrand_hasDerivAt_xx f t z ht y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => heatSolution_xIntegrand f t z y)
    (F' := fun z y => heatSolution_tIntegrand f t z y)
    (bound := fun y => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)))
    hs hF_meas hF_int hF'_meas hbound' hbound_int hdiff).2
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatKernel_bound_sUniform (t x y : ℝ) (ht : 0 < t) {s : ℝ}
    (hs : s ∈ Set.Icc (t / 2) (3 * t / 2)) :
    heatKernel s (x - y)
      ≤ Real.exp (x ^ 2 / (6 * t)) * Real.exp (-(y ^ 2) / (12 * t))
          / Real.sqrt (2 * Real.pi * t) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith : (0:ℝ) < t / 2) hs.1
  have hz : (0:ℝ) ≤ (x - y) ^ 2 := sq_nonneg _
  have h6t : (0:ℝ) < 6 * t := by positivity
  have h4s : (0:ℝ) < 4 * s := by positivity
  have h1 : Real.exp (-((x - y) ^ 2) / (4 * s)) ≤ Real.exp (-((x - y) ^ 2) / (6 * t)) := by
    apply Real.exp_le_exp.mpr
    have h4s6 : 4 * s ≤ 6 * t := by linarith [hs.2]
    have hle : (x - y) ^ 2 / (6 * t) ≤ (x - y) ^ 2 / (4 * s) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hz
      rw [inv_le_inv₀ h6t h4s]
      exact h4s6
    rw [neg_div, neg_div]
    linarith
  have h2 : Real.sqrt (2 * Real.pi * t) ≤ Real.sqrt (4 * Real.pi * s) := by
    apply Real.sqrt_le_sqrt
    nlinarith [hs.1, Real.pi_pos]
  have hs4 : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
  have ht2 : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  calc heatKernel s (x - y)
      = Real.exp (-((x - y) ^ 2) / (4 * s)) / Real.sqrt (4 * Real.pi * s) := rfl
    _ ≤ Real.exp (-((x - y) ^ 2) / (6 * t)) / Real.sqrt (4 * Real.pi * s) :=
        div_le_div_of_nonneg_right h1 hs4.le
    _ ≤ Real.exp (-((x - y) ^ 2) / (6 * t)) / Real.sqrt (2 * Real.pi * t) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [inv_le_inv₀ hs4 ht2]
        exact h2
    _ ≤ (Real.exp (x ^ 2 / (6 * t)) * Real.exp (-(y ^ 2) / (12 * t)))
          / Real.sqrt (2 * Real.pi * t) := by
        apply div_le_div_of_nonneg_right _ ht2.le
        have hshift := exp_shift_bound (3 * t / 2) x y (by positivity : (0:ℝ) < 3 * t / 2)
        rw [show 4 * (3 * t / 2) = 6 * t by ring,
             show 8 * (3 * t / 2) = 12 * t by ring] at hshift
        exact hshift
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem aestronglyMeasurable_heatSolution_tIntegrand (f : ℝ → ℝ) (hf : Continuous f)
    (t x : ℝ) :
    AEStronglyMeasurable (fun y : ℝ => heatSolution_tIntegrand f t x y) :=
  (continuous_heatSolution_tIntegrand_y f hf t x).aestronglyMeasurable
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem timeCoeff_le (t s z : ℝ) (ht : 0 < t) (hs : s ∈ Set.Icc (t / 2) (3 * t / 2)) :
    z ^ 2 / (4 * s ^ 2) + 1 / (2 * s) ≤ z ^ 2 / t ^ 2 + 1 / t := by
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith : (0:ℝ) < t / 2) hs.1
  have ht2 : (0:ℝ) < t ^ 2 := by positivity
  have h4s2 : (0:ℝ) < 4 * s ^ 2 := by positivity
  have h2s : (0:ℝ) < 2 * s := by positivity
  have hz : (0:ℝ) ≤ z ^ 2 := sq_nonneg z
  have ht2s : t ≤ 2 * s := by linarith [hs.1]
  have ht24s2 : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith [ht, ht2s, hs0]
  have hinv1 : (4 * s ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ h4s2 ht2]
    exact ht24s2
  have hc1 : z ^ 2 / (4 * s ^ 2) ≤ z ^ 2 / t ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv1 hz
  have hinv2 : (2 * s)⁻¹ ≤ t⁻¹ := by
    rw [inv_le_inv₀ h2s ht]
    exact ht2s
  have hc2 : 1 / (2 * s) ≤ 1 / t := by
    simpa [div_eq_mul_inv] using hinv2
  linarith
theorem timeTri_le (s z : ℝ) (hs0 : 0 < s) :
    |z ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ z ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
  have ha : (0:ℝ) ≤ z ^ 2 / (4 * s ^ 2) := by positivity
  have hb : (0:ℝ) ≤ 1 / (2 * s) := by positivity
  rw [abs_sub_le_iff]
  constructor <;> linarith
theorem timeFactor_le (t x y : ℝ) (ht : 0 < t) :
    (x - y) ^ 2 / t ^ 2 + 1 / t ≤ (2 * (1 + x ^ 2) / t ^ 2 + 1 / t) * (1 + y ^ 2) := by
  have ht2 : (0:ℝ) < t ^ 2 := by positivity
  have hz2 : (x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have h1 : (x - y) ^ 2 / t ^ 2 ≤ (2 * (1 + x ^ 2) / t ^ 2) * (1 + y ^ 2) := by
    calc (x - y) ^ 2 / t ^ 2 ≤ (2 * (1 + x ^ 2) * (1 + y ^ 2)) / t ^ 2 :=
          div_le_div_of_nonneg_right hz2 ht2.le
      _ = (2 * (1 + x ^ 2) / t ^ 2) * (1 + y ^ 2) := by ring
  have h2 : 1 / t ≤ (1 / t) * (1 + y ^ 2) := by
    have htinv : (0:ℝ) ≤ 1 / t := by positivity
    nlinarith [sq_nonneg y, htinv]
  nlinarith [h1, h2, ht2]
theorem tIntegrand_dominating_sUniform (t x : ℝ) (ht : 0 < t) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ s ∈ Set.Icc (t / 2) (3 * t / 2), ∀ y : ℝ,
      |((x - y) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (x - y)|
        ≤ C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2)) := by
  refine ⟨(2 * (1 + x ^ 2) / t ^ 2 + 1 / t) * Real.exp (x ^ 2 / (6 * t))
      * (1 / Real.sqrt (2 * Real.pi * t)), by positivity, 1 / (12 * t), by positivity, ?_⟩
  intro s hs y
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith : (0:ℝ) < t / 2) hs.1
  have hK0 : 0 ≤ heatKernel s (x - y) := (heatKernel_pos s (x - y) hs0).le
  have hKle := heatKernel_bound_sUniform t x y ht hs
  have htri := timeTri_le s (x - y) hs0
  have hcoef := timeCoeff_le t s (x - y) ht hs
  have hfac := timeFactor_le t x y ht
  calc |((x - y) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (x - y)|
      = |(x - y) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| * heatKernel s (x - y) := by
        rw [abs_mul, abs_of_nonneg hK0]
    _ ≤ ((x - y) ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) * heatKernel s (x - y) :=
        mul_le_mul_of_nonneg_right htri hK0
    _ ≤ ((x - y) ^ 2 / t ^ 2 + 1 / t) * heatKernel s (x - y) :=
        mul_le_mul_of_nonneg_right hcoef hK0
    _ ≤ ((x - y) ^ 2 / t ^ 2 + 1 / t)
          * (Real.exp (x ^ 2 / (6 * t)) * Real.exp (-(y ^ 2) / (12 * t))
              / Real.sqrt (2 * Real.pi * t)) :=
        mul_le_mul_of_nonneg_left hKle (by positivity)
    _ ≤ ((2 * (1 + x ^ 2) / t ^ 2 + 1 / t) * (1 + y ^ 2))
          * (Real.exp (x ^ 2 / (6 * t)) * Real.exp (-(y ^ 2) / (12 * t))
              / Real.sqrt (2 * Real.pi * t)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (2 * (1 + x ^ 2) / t ^ 2 + 1 / t) * Real.exp (x ^ 2 / (6 * t))
          * (1 / Real.sqrt (2 * Real.pi * t)) * (1 + y ^ 2)
          * Real.exp (-(1 / (12 * t) * y ^ 2)) := by
        rw [show -(1 / (12 * t) * y ^ 2) = -(y ^ 2) / (12 * t) by ring]
        rw [div_eq_mul_inv]
        ring
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_hasDerivAt_t (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatSolution f s x)
      (∫ y, heatSolution_tIntegrand f t x y) t := by
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  obtain ⟨C, hC, c, hc, hbound⟩ := tIntegrand_dominating_sUniform t x ht
  have hs : Set.Icc (t / 2) (3 * t / 2) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun y : ℝ => heatKernel s (x - y) * f y) :=
    Eventually.of_forall fun s => aestronglyMeasurable_heatSolution_integrand f hf s x
  have hF_int : Integrable (fun y : ℝ => heatKernel t (x - y) * f y) :=
    heatSolution_integrand_integrable f hf M hM t x ht
  have hF'_meas : AEStronglyMeasurable (fun y : ℝ => heatSolution_tIntegrand f t x y) :=
    aestronglyMeasurable_heatSolution_tIntegrand f hf t x
  have hbound_int : Integrable (fun y : ℝ => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) :=
    integrable_dominating_const_mul (C * M) c hc
  have hbound' : ∀ᵐ y : ℝ, ∀ s ∈ Set.Icc (t / 2) (3 * t / 2),
      ‖heatSolution_tIntegrand f s x y‖ ≤ (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by
    apply Filter.Eventually.of_forall
    intro y s hs
    have hd := hbound s hs y
    have hf' : |f y| ≤ M := hM y
    unfold heatSolution_tIntegrand
    rw [Real.norm_eq_abs, abs_mul]
    calc |((x - y) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (x - y)| * |f y|
        ≤ (C * (1 + y ^ 2) * Real.exp (-(c * y ^ 2))) * M :=
          mul_le_mul hd hf' (abs_nonneg _) (by positivity)
      _ = (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
  have hdiff : ∀ᵐ y : ℝ, ∀ s ∈ Set.Icc (t / 2) (3 * t / 2),
      HasDerivAt (fun s => heatKernel s (x - y) * f y) (heatSolution_tIntegrand f s x y) s := by
    apply Filter.Eventually.of_forall
    intro y s hs
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith : (0:ℝ) < t / 2) hs.1
    exact heatSolution_tIntegrand_hasDerivAt f s x hs0 y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => heatKernel s (x - y) * f y)
    (F' := fun s y => heatSolution_tIntegrand f s x y)
    (bound := fun y => (C * M) * ((1 + y ^ 2) * Real.exp (-c * y ^ 2)))
    hs hF_meas hF_int hF'_meas hbound' hbound_int hdiff).2
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_heat_equation (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => heatSolution f s x) t
      = deriv (deriv (fun z => heatSolution f t z)) x :=
  heatSolution_heat_equation_of_diff f t x ht
    (fun z => heatSolution_hasDerivAt_x f hf M hM t z ht)
    (heatSolution_hasDerivAt_xx f hf M hM t x ht)
    (heatSolution_hasDerivAt_t f hf M hM t x ht)
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_abs_le (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ y, |f y| ≤ M) (t x : ℝ) (ht : 0 < t) :
    |heatSolution f t x| ≤ M := by
  unfold heatSolution
  have hM0 : (0:ℝ) ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  have hKint : Integrable (fun y : ℝ => heatKernel t (x - y)) :=
    heatKernel_translate_integrable t x ht
  have hfint : Integrable (fun y : ℝ => heatKernel t (x - y) * f y) :=
    heatSolution_integrand_integrable f hf M hM t x ht
  have hbound : Integrable (fun y : ℝ => M * |heatKernel t (x - y)|) :=
    hKint.norm.const_mul M
  have hle : ∀ y : ℝ, |heatKernel t (x - y) * f y| ≤ M * |heatKernel t (x - y)| := by
    intro y
    rw [abs_mul]
    calc |heatKernel t (x - y)| * |f y| ≤ |heatKernel t (x - y)| * M :=
          mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
      _ = M * |heatKernel t (x - y)| := by ring
  calc |∫ y, heatKernel t (x - y) * f y|
      ≤ ∫ y, |heatKernel t (x - y) * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |heatKernel t (x - y)| :=
        integral_mono hfint.abs hbound hle
    _ = M * ∫ y, |heatKernel t (x - y)| := by rw [integral_const_mul]
    _ = M * 1 := by rw [abs_heatKernel_integral_sub_left t x ht]
    _ = M := mul_one M
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem pi_sq_mul_inv_const (t : ℝ) (ht : 0 < t) :
    Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * t)) = 1 / (4 * t) := by
  field_simp
theorem sqrt_pi_mul_inv_const (t : ℝ) (ht : 0 < t) :
    Real.sqrt (Real.pi * (1 / (4 * Real.pi ^ 2 * t))) = 1 / Real.sqrt (4 * Real.pi * t) := by
  have h : Real.pi * (1 / (4 * Real.pi ^ 2 * t)) = 1 / (4 * Real.pi * t) := by
    field_simp
  rw [h, show (1:ℝ) / (4 * Real.pi * t) = (4 * Real.pi * t)⁻¹ by rw [one_div],
    Real.sqrt_inv, one_div]
theorem heatKernel_eq_gaussianScalar (t z : ℝ) (ht : 0 < t) :
    heatKernel t z = Real.sqrt (Real.pi * (1 / (4 * Real.pi ^ 2 * t)))
      * Real.exp (-(Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * t)) * z ^ 2)) := by
  unfold heatKernel
  have hc := pi_sq_mul_inv_const t ht
  have hsqrt := sqrt_pi_mul_inv_const t ht
  have hexp : Real.exp (-(z ^ 2) / (4 * t))
      = Real.exp (-(Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * t)) * z ^ 2)) := by
    rw [hc]
    congr 1
    ring
  rw [hexp, hsqrt, div_eq_mul_inv]
  simp only [one_div]
  ring
theorem heatSolution_eq_gaussianScalar (f : ℝ → ℝ) (t x : ℝ) (ht : 0 < t) :
    heatSolution f t x
      = ∫ w, Real.sqrt (Real.pi * (1 / (4 * Real.pi ^ 2 * t)))
          * Real.exp (-(Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * t)) * (x - w) ^ 2)) * f w := by
  unfold heatSolution
  apply integral_congr_ae
  filter_upwards with w
  rw [heatKernel_eq_gaussianScalar t (x - w) ht]
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_nonneg (f : ℝ → ℝ) (hfn : ∀ y, 0 ≤ f y) (t x : ℝ) (ht : 0 < t) :
    0 ≤ heatSolution f t x := by
  unfold heatSolution
  apply integral_nonneg
  intro y
  exact mul_nonneg (heatKernel_nonneg t (x - y) ht) (hfn y)
theorem heatSolution_mono (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, f y ≤ g y) (M N : ℝ) (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N)
    (t x : ℝ) (ht : 0 < t) :
    heatSolution f t x ≤ heatSolution g t x := by
  unfold heatSolution
  apply integral_mono (heatSolution_integrand_integrable f hf M hM t x ht)
    (heatSolution_integrand_integrable g hg N hN t x ht)
  intro y
  exact mul_le_mul_of_nonneg_left (h y) (heatKernel_nonneg t (x - y) ht)
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatSolution_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (M N : ℝ) (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) (ht : 0 < t) :
    heatSolution (fun y => f y + g y) t x = heatSolution f t x + heatSolution g t x := by
  unfold heatSolution
  rw [show (fun y : ℝ => heatKernel t (x - y) * (f y + g y))
      = fun y => heatKernel t (x - y) * f y + heatKernel t (x - y) * g y from by
    funext y; ring]
  rw [integral_add (heatSolution_integrand_integrable f hf M hM t x ht)
    (heatSolution_integrand_integrable g hg N hN t x ht)]
theorem heatSolution_smul (c : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    heatSolution (fun y => c * f y) t x = c * heatSolution f t x := by
  unfold heatSolution
  rw [show (fun y : ℝ => heatKernel t (x - y) * (c * f y))
      = fun y => c * (heatKernel t (x - y) * f y) from by
    funext y; ring]
  rw [integral_const_mul]
theorem heatSolution_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (M N : ℝ) (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) (ht : 0 < t) :
    heatSolution (fun y => f y - g y) t x = heatSolution f t x - heatSolution g t x := by
  unfold heatSolution
  rw [show (fun y : ℝ => heatKernel t (x - y) * (f y - g y))
      = fun y => heatKernel t (x - y) * f y - heatKernel t (x - y) * g y from by
    funext y; ring]
  rw [integral_sub (heatSolution_integrand_integrable f hf M hM t x ht)
    (heatSolution_integrand_integrable g hg N hN t x ht)]
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
noncomputable def Pzero : PaperEquation where
  Am := fun _ _ _ _ => 0
  Ap := fun _ _ _ _ => 0
  fm := fun _ _ _ _ => 0
  fp := fun _ _ _ _ => 0
  x0 := fun _ => 0
  uMinus := fun _ => 0
  uPlus := fun _ => 0
  T := 1
  n := 1
theorem Pzero_classical_zero (ε : ℝ) : Pzero.IsClassical ε (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t; rfl
  · exact continuous_const.continuousOn
  · exact contDiff_const.contDiffOn
  · exact contDiff_const.contDiffOn
  · exact contDiff_const.contDiffOn
  · intro p hp
    by_cases h : p.1 < 0
    · simp [ux, uxx, ut, Pzero, pieced, h]
    · simp [ux, uxx, ut, Pzero, pieced, h]
  · intro p hp
    by_cases h : p.1 < 0
    · simp [ux, uxx, ut, Pzero, pieced, h]
    · simp [ux, uxx, ut, Pzero, pieced, h]
  · intro t; rfl
  · intro t; rfl
theorem solvable_model_zero :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, ∃ u, Pzero.IsClassical ε u :=
  ⟨1, one_pos, fun ε _ => ⟨fun _ _ => 0, Pzero_classical_zero ε⟩⟩
theorem solvable_model_zero_obligation (U : ℝ → ℝ → ℝ → ℝ) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, ∃ u, Pzero.IsClassical ε u :=
  solvable_model_zero
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem Pzero_lower_zero (ε : ℝ) :
    IsLowerSolutionB (pieced Pzero.Am Pzero.Ap Pzero.x0) (pieced Pzero.fm Pzero.fp Pzero.x0)
      Pzero.x0 Pzero.uMinus Pzero.uPlus Pzero.T ε (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t; rfl
  · exact continuous_const.continuousOn
  · exact contDiff_const.contDiffOn
  · intro t
    exact ⟨⟨0, by simpa using (hasDerivWithinAt_const (s := Set.Iio (Pzero.x0 t))
        (c := (0:ℝ)) (x := Pzero.x0 t))⟩,
      ⟨0, by simpa using (hasDerivWithinAt_const (s := Set.Ioi (Pzero.x0 t))
        (c := (0:ℝ)) (x := Pzero.x0 t))⟩⟩
  · intro p hp
    have hval : NOpB (pieced Pzero.Am Pzero.Ap Pzero.x0) (pieced Pzero.fm Pzero.fp Pzero.x0) ε
        (fun _ _ => (0:ℝ)) p.1 p.2 = 0 := by
      unfold NOpB ux uxx ut pieced Pzero
      split_ifs <;> simp [ux]
    rw [hval]
  · intro t; exact ⟨le_refl 0, le_refl 0⟩
  · intro t
    simp [xDerivRightB, xDerivLeftB]
theorem Pzero_upper_zero (ε : ℝ) :
    IsUpperSolutionB (pieced Pzero.Am Pzero.Ap Pzero.x0) (pieced Pzero.fm Pzero.fp Pzero.x0)
      Pzero.x0 Pzero.uMinus Pzero.uPlus Pzero.T ε (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t; rfl
  · exact continuous_const.continuousOn
  · exact contDiff_const.contDiffOn
  · intro t
    exact ⟨⟨0, by simpa using (hasDerivWithinAt_const (s := Set.Iio (Pzero.x0 t))
        (c := (0:ℝ)) (x := Pzero.x0 t))⟩,
      ⟨0, by simpa using (hasDerivWithinAt_const (s := Set.Ioi (Pzero.x0 t))
        (c := (0:ℝ)) (x := Pzero.x0 t))⟩⟩
  · intro p hp
    have hval : NOpB (pieced Pzero.Am Pzero.Ap Pzero.x0) (pieced Pzero.fm Pzero.fp Pzero.x0) ε
        (fun _ _ => (0:ℝ)) p.1 p.2 = 0 := by
      unfold NOpB ux uxx ut pieced Pzero
      split_ifs <;> simp [ux]
    rw [hval]
  · intro t; exact ⟨le_refl 0, le_refl 0⟩
  · intro t
    simp [xDerivRightB, xDerivLeftB]
theorem Pzero_barrier_zero (ε : ℝ) : Pzero.IsBarrier ε (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨Pzero_lower_zero ε, Pzero_upper_zero ε, ?_⟩
  intro p hp
  exact le_refl 0
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
def PzeroBarriersObligation : Prop :=
  ∀ U, FirstOrderConstruction Pzero.Am Pzero.Ap Pzero.fm Pzero.fp Pzero.x0 Pzero.uMinus
      Pzero.uPlus Pzero.T U →
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ α β, Pzero.IsBarrier ε α β ∧
        (∀ p ∈ OmegaBar, |α p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2) ∧
        (∀ p ∈ OmegaBar, |β p.1 p.2 - U p.1 p.2 ε| < C * ε ^ 2)
def PzeroSqueezeObligation : Prop :=
  ∀ U, FirstOrderConstruction Pzero.Am Pzero.Ap Pzero.fm Pzero.fp Pzero.x0 Pzero.uMinus
      Pzero.uPlus Pzero.T U →
    ∀ (ε : ℝ) (α β u : ℝ → ℝ → ℝ),
      Pzero.IsClassical ε u → Pzero.IsBarrier ε α β →
        ∀ p ∈ OmegaBar, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2
theorem obligations_Pzero_of (hbar : PzeroBarriersObligation) (hsq : PzeroSqueezeObligation) :
    Theorem1Obligations Pzero := by
  refine ⟨?_, hbar, hsq⟩
  intro U hU
  exact solvable_model_zero
theorem obligations_Pzero_solvable :
    ∀ U, FirstOrderConstruction Pzero.Am Pzero.Ap Pzero.fm Pzero.fp Pzero.x0 Pzero.uMinus
      Pzero.uPlus Pzero.T U →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ u, Pzero.IsClassical ε u := by
  intro U hU
  exact solvable_model_zero
end DiplomEngine
namespace DiplomEngine
open Filter Topology MeasureTheory Diplom DiplomRepair
open scoped Topology NNReal
theorem heatKernel_shift_heat_equation (a t x : ℝ) (ht : 0 < t) :
    deriv (fun s => heatKernel s (x + a)) t
      = deriv (deriv (fun y => heatKernel t (y + a))) x := by
  rw [heatKernel_heat_equation t (x + a) ht]
  rw [show deriv (fun y => heatKernel t (y + a))
      = fun y => deriv (heatKernel t) (y + a) from
    funext (fun y => deriv_comp_add_const (heatKernel t) a y)]
  rw [deriv_comp_add_const (deriv (heatKernel t))]
end DiplomEngine
open Filter MeasureTheory
open scoped Topology
namespace DiplomEngine
theorem gaussian_real_factor (c z : ℝ) (hc : 0 < c) :
    ((Real.pi * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
      Complex.exp (-Real.pi ^ 2 * c * ‖z‖ ^ 2)) =
    ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c * z ^ 2)) : ℝ) : ℂ) := by
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs]
  simp only [← Complex.ofReal_pow, sq_abs]
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (mul_nonneg Real.pi_pos.le hc.le)]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
theorem tendsto_integral_gaussian_real (f : ℝ → ℝ) (hf : Integrable f)
    (x : ℝ) (hfx : ContinuousAt f x) :
    Tendsto (fun c : ℝ => ∫ y : ℝ, Real.sqrt (Real.pi * c) *
      Real.exp (-(Real.pi ^ 2 * c * (x-y)^2)) * f y) atTop (𝓝 (f x)) := by
  have h := Real.tendsto_integral_gaussian_smul' hf.ofReal
    (Complex.continuous_ofReal.continuousAt.comp hfx)
  have heq : (fun c : ℝ => ∫ y : ℝ,
      ((Real.pi * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
        Complex.exp (-Real.pi ^ 2 * c * ‖x-y‖ ^ 2)) • (Complex.ofReal ∘ f) y)
      =ᶠ[atTop] (fun c : ℝ => ((∫ y : ℝ, Real.sqrt (Real.pi * c) *
        Real.exp (-(Real.pi ^ 2 * c * (x-y)^2)) * f y : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    rw [gaussian_real_factor c (x-y) hc]
    simp only [smul_eq_mul, Function.comp_apply, Complex.ofReal_mul]
  convert! Complex.continuous_re.continuousAt.tendsto.comp (h.congr' heq) using 1
theorem heat_gaussian_parameter_tendsto :
    Tendsto (fun t : ℝ => 1 / (4 * Real.pi ^ 2 * t)) (𝓝[>] 0) atTop := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop
    (by positivity : (0 : ℝ) < (4 * Real.pi ^ 2)⁻¹)
  simpa only [one_div, mul_inv_rev, mul_comm] using h
theorem heatSolution_tendsto_initial (f : ℝ → ℝ) (hf : Integrable f)
    (x : ℝ) (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => heatSolution f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := (tendsto_integral_gaussian_real f hf x hfx).comp heat_gaussian_parameter_tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heatSolution_eq_gaussianScalar f t x ht).symm
end DiplomEngine
open MeasureTheory Filter
open scoped Topology
namespace DiplomEngine
theorem summable_heatKernel_lattice (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    Summable (fun n : ℤ => heatKernel t (x + L * n)) := by
  have h := (HurwitzKernelBounds.summable_f_int 0 (x/L)
    (by positivity : (0 : ℝ) < L^2 / (4*Real.pi*t))).div_const (Real.sqrt (4*Real.pi*t))
  apply h.congr
  intro n
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, heatKernel]
  congr 2
  field_simp
  ring
theorem heatKernel_finset_hasDerivAt_x {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => ∑ i ∈ s, heatKernel t (y + a i))
      (∑ i ∈ s, deriv (heatKernel t) (x + a i)) x := by
  have h := HasDerivAt.sum (u := s) (fun i _ =>
    ((heatKernel_hasDerivAt_x t (x + a i) ht).differentiableAt.hasDerivAt).comp x
      ((hasDerivAt_id x).add_const (a i)))
  convert! h using 1
  · funext y
    simp only [Finset.sum_apply, Function.comp_apply, id_eq]
  · simp only [mul_one]
theorem heatKernel_finset_hasDerivAt_xx {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => ∑ i ∈ s, deriv (heatKernel t) (y + a i))
      (∑ i ∈ s, deriv (deriv (heatKernel t)) (x + a i)) x := by
  rw [show deriv (heatKernel t) = (fun y => -(y / (2*t)) * heatKernel t y) from
    funext (fun y => (heatKernel_hasDerivAt_x t y ht).deriv)]
  have h := HasDerivAt.sum (u := s) (fun i _ =>
    ((heatKernel_hasDerivAt_xx t (x + a i) ht).differentiableAt.hasDerivAt).comp x
      ((hasDerivAt_id x).add_const (a i)))
  convert! h using 1
  · funext y
    simp only [Finset.sum_apply, Function.comp_apply, id_eq]
  · simp only [mul_one]
end DiplomEngine
namespace DiplomEngine
theorem heatKernel_finset_hasDerivAt_t {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => ∑ i ∈ s, heatKernel r (x + a i))
      (∑ i ∈ s, deriv (fun r => heatKernel r (x + a i)) t) t := by
  have h := HasDerivAt.sum (u := s) (fun i _ =>
    (heatKernel_hasDerivAt_t t (x + a i) ht).differentiableAt.hasDerivAt)
  convert! h using 1
  funext r
  simp only [Finset.sum_apply]
theorem heatKernel_finset_sum_heat_equation {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t x : ℝ) (ht : 0 < t) :
    deriv (fun r => ∑ i ∈ s, heatKernel r (x + a i)) t =
      deriv (deriv (fun y => ∑ i ∈ s, heatKernel t (y + a i))) x := by
  rw [(heatKernel_finset_hasDerivAt_t s a t x ht).deriv]
  rw [show deriv (fun y => ∑ i ∈ s, heatKernel t (y + a i)) =
    (fun y => ∑ i ∈ s, deriv (heatKernel t) (y + a i)) from
    funext (fun y => (heatKernel_finset_hasDerivAt_x s a t y ht).deriv)]
  rw [(heatKernel_finset_hasDerivAt_xx s a t x ht).deriv]
  exact Finset.sum_congr rfl (fun i _ => heatKernel_heat_equation t (x + a i) ht)
end DiplomEngine
namespace DiplomEngine
open Filter MeasureTheory
open scoped Topology
theorem summable_lattice_bound (L c C : ℝ) (hL : 0 < L) (hc : 0 < c) :
    Summable (fun n : ℤ => C * (1 + (L*n)^2) * Real.exp (-(c*(L*n)^2))) := by
  have h0 := HurwitzKernelBounds.summable_f_int 0 0
    (by positivity : (0 : ℝ) < c * L^2 / Real.pi)
  have h2 := HurwitzKernelBounds.summable_f_int 2 0
    (by positivity : (0 : ℝ) < c * L^2 / Real.pi)
  have he (n : ℤ) : Real.exp (-Real.pi * (n : ℝ)^2 * (c*L^2/Real.pi)) =
      Real.exp (-(c*(L*n)^2)) := by
    congr 1
    field_simp
  have h := (h0.add (h2.mul_left (L^2))).mul_left C
  apply h.congr
  intro n
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, add_zero, he, sq_abs]
  ring
theorem thetaKernel_hasDerivAt_x (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (thetaKernel L t)
      (∑' n : ℤ, deriv (heatKernel t) (x+L*n)) x := by
  obtain ⟨C, _hC, c, hc, hbound⟩ := deriv_x_dominating_uniform t (|x|+1) ht (by positivity)
  have hb := summable_lattice_bound L c C hL hc
  have hd (n : ℤ) (y : ℝ) (_hy : y ∈ Set.Ioo (x-1) (x+1)) :
      HasDerivAt (fun z => heatKernel t (z+L*n)) (deriv (heatKernel t) (y+L*n)) y := by
    convert! ((heatKernel_hasDerivAt_x t (y+L*n) ht).differentiableAt.hasDerivAt).comp y
      ((hasDerivAt_id y).add_const (L*n)) using 1
    simp only [mul_one]
  have hnorm (n : ℤ) (y : ℝ) (hy : y ∈ Set.Ioo (x-1) (x+1)) :
      ‖deriv (heatKernel t) (y+L*n)‖ ≤ C * (1+(L*n)^2) * Real.exp (-(c*(L*n)^2)) := by
    have hyR : y ∈ Set.Icc (-(|x|+1)) (|x|+1) := by
      constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x]
    simpa only [sub_neg_eq_add, neg_sq, Real.norm_eq_abs] using hbound y hyR (-(L*n))
  exact hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioo isPreconnected_Ioo hd hnorm
    (by constructor <;> linarith : x ∈ Set.Ioo (x-1) (x+1))
    (summable_heatKernel_lattice L t x hL ht)
    (by constructor <;> linarith : x ∈ Set.Ioo (x-1) (x+1))
theorem summable_heatKernel_lattice_dx (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    Summable (fun n : ℤ => deriv (heatKernel t) (x+L*n)) := by
  obtain ⟨C, _hC, c, hc, hbound⟩ := deriv_x_dominating_uniform t (|x|+1) ht (by positivity)
  apply (summable_lattice_bound L c C hL hc).of_norm_bounded
  intro n
  have hxR : x ∈ Set.Icc (-(|x|+1)) (|x|+1) := by
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  simpa only [sub_neg_eq_add, neg_sq, Real.norm_eq_abs] using hbound x hxR (-(L*n))
theorem heatKernel_hasDerivAt_deriv (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (deriv (heatKernel t)) (deriv (deriv (heatKernel t)) x) x := by
  rw [show deriv (heatKernel t) = (fun y => -(y / (2*t)) * heatKernel t y) from
    funext (fun y => (heatKernel_hasDerivAt_x t y ht).deriv)]
  exact (heatKernel_hasDerivAt_xx t x ht).differentiableAt.hasDerivAt
theorem thetaKernel_hasDerivAt_xx (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (fun y => ∑' n : ℤ, deriv (heatKernel t) (y+L*n))
      (∑' n : ℤ, deriv (deriv (heatKernel t)) (x+L*n)) x := by
  obtain ⟨C, _hC, c, hc, hbound⟩ := deriv_xx_dominating_uniform t (|x|+1) ht (by positivity)
  have hb := summable_lattice_bound L c C hL hc
  have hd (n : ℤ) (y : ℝ) (_hy : y ∈ Set.Ioo (x-1) (x+1)) :
      HasDerivAt (fun z => deriv (heatKernel t) (z+L*n))
        (deriv (deriv (heatKernel t)) (y+L*n)) y := by
    convert! (heatKernel_hasDerivAt_deriv t (y+L*n) ht).comp y
      ((hasDerivAt_id y).add_const (L*n)) using 1
    simp only [mul_one]
  have hnorm (n : ℤ) (y : ℝ) (hy : y ∈ Set.Ioo (x-1) (x+1)) :
      ‖deriv (deriv (heatKernel t)) (y+L*n)‖ ≤
        C * (1+(L*n)^2) * Real.exp (-(c*(L*n)^2)) := by
    have hyR : y ∈ Set.Icc (-(|x|+1)) (|x|+1) := by
      constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x]
    simpa only [sub_neg_eq_add, neg_sq, Real.norm_eq_abs] using hbound y hyR (-(L*n))
  exact hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioo isPreconnected_Ioo hd hnorm
    (by constructor <;> linarith : x ∈ Set.Ioo (x-1) (x+1))
    (summable_heatKernel_lattice_dx L t x hL ht)
    (by constructor <;> linarith : x ∈ Set.Ioo (x-1) (x+1))
theorem thetaKernel_hasDerivAt_t (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (fun s => thetaKernel L s x)
      (∑' n : ℤ, deriv (fun s => heatKernel s (x+L*n)) t) t := by
  obtain ⟨C, _hC, c, hc, hbound⟩ := tIntegrand_dominating_sUniform t x ht
  have hb := summable_lattice_bound L c C hL hc
  have hd (n : ℤ) (s : ℝ) (hs : s ∈ Set.Ioo (t/2) (3*t/2)) :
      HasDerivAt (fun r => heatKernel r (x+L*n))
        (deriv (fun r => heatKernel r (x+L*n)) s) s := by
    exact (heatKernel_hasDerivAt_t s (x+L*n) (by linarith [hs.1])).differentiableAt.hasDerivAt
  have hnorm (n : ℤ) (s : ℝ) (hs : s ∈ Set.Ioo (t/2) (3*t/2)) :
      ‖deriv (fun r => heatKernel r (x+L*n)) s‖ ≤
        C * (1+(L*n)^2) * Real.exp (-(c*(L*n)^2)) := by
    rw [(heatKernel_hasDerivAt_t s (x+L*n) (by linarith [hs.1])).deriv]
    simpa only [sub_neg_eq_add, neg_sq, Real.norm_eq_abs] using
      hbound s ⟨hs.1.le, hs.2.le⟩ (-(L*n))
  exact hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioo isPreconnected_Ioo hd hnorm
    (by constructor <;> linarith : t ∈ Set.Ioo (t/2) (3*t/2))
    (summable_heatKernel_lattice L t x hL ht)
    (by constructor <;> linarith : t ∈ Set.Ioo (t/2) (3*t/2))
theorem thetaKernel_heat_equation (L t x : ℝ) (hL : 0 < L) (ht : 0 < t) :
    deriv (fun s => thetaKernel L s x) t =
      deriv (deriv (thetaKernel L t)) x := by
  rw [(thetaKernel_hasDerivAt_t L t x hL ht).deriv]
  rw [show deriv (thetaKernel L t) =
    (fun y => ∑' n : ℤ, deriv (heatKernel t) (y+L*n)) from
    funext (fun y => (thetaKernel_hasDerivAt_x L t y hL ht).deriv)]
  rw [(thetaKernel_hasDerivAt_xx L t x hL ht).deriv]
  exact tsum_congr (fun n => heatKernel_heat_equation t (x+L*n) ht)
end DiplomEngine
namespace DiplomEngine.F01Model
open Diplom DiplomRepair
noncomputable def b (s : ℝ) := (1-s)/2
noncomputable def regular (s : ℝ) (k : ℕ) (_x _t : ℝ) := if k=0 then b s else 0
noncomputable def layer (s : ℝ) (k : ℕ) (ξ _t : ℝ) :=
  if k=0 then s/2*Real.exp (s*ξ) else if k=1 then ξ/2*Real.exp (s*ξ) else 0
noncomputable def level (k : ℕ) (_t : ℝ) : ℝ := if k=0 then 1/2 else 0
noncomputable def V (s ε ξ : ℝ) := b s + (s+ε*ξ)/2 * Real.exp (s*ξ)
noncomputable def Vx (s ε ξ : ℝ) := (ε/2 + s*(s+ε*ξ)/2) * Real.exp (s*ξ)
noncomputable def Vxx (s ε ξ : ℝ) := (s*ε + s^2*(s+ε*ξ)/2) * Real.exp (s*ξ)
theorem V_hasDerivAt (s ε ξ : ℝ) : HasDerivAt (V s ε) (Vx s ε ξ) ξ := by
  have h := (hasDerivAt_const ξ (b s)).add
    (((hasDerivAt_const ξ s).add ((hasDerivAt_id ξ).const_mul ε)).div_const 2 |>.mul
      (((hasDerivAt_id ξ).const_mul s).exp))
  convert! h using 1
  dsimp [Vx]
  ring
theorem Vx_hasDerivAt (s ε ξ : ℝ) : HasDerivAt (Vx s ε) (Vxx s ε ξ) ξ := by
  have h := ((hasDerivAt_const ξ (ε/2)).add
    (((hasDerivAt_const ξ s).add ((hasDerivAt_id ξ).const_mul ε)).const_mul s |>.div_const 2)).mul
      (((hasDerivAt_id ξ).const_mul s).exp)
  convert! h using 1
  dsimp [Vxx]
  ring
theorem UintFun_eq_V (s ξ t ε : ℝ) :
    UintFun (regular s) (layer s) 1 (fun _ => 0) ξ t ε = V s ε ξ := by
  simp [UintFun, regular, layer, V, Finset.sum_range_succ]
  ring
theorem Uxi_eq_Vx (s ξ t ε : ℝ) :
    Uxi (regular s) (layer s) 1 (fun _ => 0) ξ t ε = Vx s ε ξ := by
  unfold Uxi
  simp_rw [UintFun_eq_V]
  exact (V_hasDerivAt s ε ξ).deriv
theorem Uxixi_eq_Vxx (s ξ t ε : ℝ) :
    Uxixi (regular s) (layer s) 1 (fun _ => 0) ξ t ε = Vxx s ε ξ := by
  unfold Uxixi
  simp_rw [UintFun_eq_V]
  rw [show deriv (V s ε) = Vx s ε from funext (fun y => (V_hasDerivAt s ε y).deriv)]
  exact (Vx_hasDerivAt s ε ξ).deriv
theorem Ut2_eq_zero (s ξ t ε : ℝ) :
    Ut2 (regular s) (layer s) 1 (fun _ => 0) ξ t ε = 0 := by
  unfold Ut2
  simp_rw [UintFun_eq_V]
  exact deriv_const t _
theorem G2_eq (s ξ t ε : ℝ) :
    G2 (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (regular s) (layer s) 1 (fun _ => 0) ξ t ε =
      -(ε^2 * ξ / 2 * Real.exp (s*ξ)) := by
  unfold G2
  rw [UintFun_eq_V, Uxi_eq_Vx, Uxixi_eq_Vxx, Ut2_eq_zero]
  simp only [deriv_const, mul_zero, zero_mul, add_zero, sub_zero]
  dsimp [V, Vx, Vxx]
  ring
theorem regularResidual_eq_zero (s x t ε : ℝ) :
    regularResidual (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (regular s) x t ε = 0 := by
  simp [regularResidual, regularTruncation, regular, Uxx, Ux, Ut]
theorem profile_match (s : ℝ) (k : ℕ) (t : ℝ) :
    layer s k 0 t + regular s k 0 t = level k t := by
  by_cases hk : k=0
  · subst k
    simp [layer, regular, level, b]
    ring
  · simp [layer, regular, level, hk]
theorem regular_contDiff (s : ℝ) (k : ℕ) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ => regular s k p.1 p.2) := by
  unfold regular
  split_ifs <;> fun_prop
theorem layer_contDiff (s : ℝ) (k : ℕ) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ => layer s k p.1 p.2) := by
  unfold layer
  split_ifs <;> fun_prop
theorem residualCurve_contDiff (s ξ t : ℝ) :
    ContDiff ℝ 2 (G2 (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (regular s) (layer s) 1 (fun _ => 0) ξ t) := by
  have heq := funext (G2_eq s ξ t)
  rw [heq]
  fun_prop
theorem layer_cancel (s : ℝ) (j : ℕ) (hj : j ≤ 1) (ξ t : ℝ) :
    iteratedDeriv j (G2 (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (regular s) (layer s) 1 (fun _ => 0) ξ t) 0 = 0 := by
  rw [funext (G2_eq s ξ t)]
  interval_cases j
  · simp
  · rw [iteratedDeriv_one]
    have hd := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const ξ).div_const 2 |>.mul_const
      (Real.exp (s*ξ))).neg
    convert! hd.deriv using 1
    norm_num
theorem regular_cancel (s : ℝ) (j : ℕ) (x t : ℝ) :
    iteratedDeriv j (regularResidual (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (regular s) x t) 0 = 0 := by
  rw [show regularResidual (fun _ _ _ _ => s) (fun u _ _ _ => u-b s) (regular s) x t =
    (fun _ => 0) from funext (regularResidual_eq_zero s x t)]
  simp
theorem layer_deriv_zero (s t : ℝ) :
    deriv (fun ξ => layer s 0 ξ t) 0 = s^2/2 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul s).exp).const_mul (s/2)
  convert! h.deriv using 1
  norm_num
  ring
theorem layer_deriv_one (s t : ℝ) :
    deriv (fun ξ => layer s 1 ξ t) 0 = 1/2 := by
  have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).mul
    (((hasDerivAt_id (0 : ℝ)).const_mul s).exp)
  convert! h.deriv using 1
  norm_num
theorem half_mul_exp_neg_le (u : ℝ) : u/2 * Real.exp (-u) ≤ Real.exp (-u/2) := by
  calc
    u/2 * Real.exp (-u) ≤ Real.exp (u/2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith : u/2 ≤ u/2+1) (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ = Real.exp (-u/2) := by rw [← Real.exp_add]; congr 1; ring
theorem layer_decay_minus (k : ℕ) (hk : k ≤ 1) (ξ : ℝ) (hξ : ξ ≤ 0) (t : ℝ) :
    |layer 1 k ξ t| ≤ Real.exp (ξ/2) := by
  interval_cases k
  · norm_num [layer, abs_mul, Real.abs_exp]
    have h := Real.exp_le_exp.mpr (by linarith : ξ ≤ ξ/2)
    nlinarith [Real.exp_pos ξ]
  · simpa [layer, abs_mul, abs_div, Real.abs_exp, abs_of_nonpos hξ] using half_mul_exp_neg_le (-ξ)
theorem layer_decay_plus (k : ℕ) (hk : k ≤ 1) (ξ : ℝ) (hξ : 0 ≤ ξ) (t : ℝ) :
    |layer (-1) k ξ t| ≤ Real.exp (-ξ/2) := by
  interval_cases k
  · norm_num [layer, abs_mul, Real.abs_exp]
    have h := Real.exp_le_exp.mpr (by linarith : -ξ ≤ -ξ/2)
    nlinarith [Real.exp_pos (-ξ)]
  · simpa [layer, abs_mul, abs_div, Real.abs_exp, abs_of_nonneg hξ] using half_mul_exp_neg_le ξ
noncomputable def modelU (x t ε : ℝ) : ℝ :=
  Un2 (regular 1) (regular (-1)) (layer 1) (layer (-1)) 1 (fun _ => 0) ε x t
noncomputable def model_valid : IsPaperNthApproxUn2Valid
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 1 modelU where
  phiM := fun _ _ => 0
  phiP := fun _ _ => 1
  reduced := (anchored_zero 1).reduced
  ubarM := regular 1
  ubarP := regular (-1)
  QM := layer 1
  QP := layer (-1)
  p := level
  assembly2 := by intros; rfl
  match_minus := by intro k t; exact profile_match 1 k t
  match_plus := by intro k t; exact profile_match (-1) k t
  periodic := by intros; rfl
  anchorM := by intros; simp [regular, b]
  anchorP := by intros; simp [regular, b]
theorem interfaceDerivative0 (t : ℝ) :
    deriv (fun ξ => layer 1 0 ξ t) 0 = deriv (fun ξ => layer (-1) 0 ξ t) 0 := by
  rw [layer_deriv_zero, layer_deriv_zero]
  norm_num
theorem interfaceDerivative1 (t : ℝ) :
    deriv (fun x => regular 1 0 x t) 0 + deriv (fun ξ => layer 1 1 ξ t) 0 =
      deriv (fun x => regular (-1) 0 x t) 0 + deriv (fun ξ => layer (-1) 1 ξ t) 0 := by
  rw [layer_deriv_one, layer_deriv_one]
  simp [regular]
end DiplomEngine.F01Model
namespace DiplomEngine.F01Model
open Diplom DiplomRepair Filter
open scoped Topology
noncomputable def W (s ε x : ℝ) : ℝ := V s ε (x/ε)
theorem paper_value (s ε x t : ℝ) :
    PaperUint (regular s) (layer s) 1 (fun _ => 0) ε x t = W s ε x := by
  simp [PaperUint, regular, layer, W, V, xi, Finset.sum_range_succ]
  ring
theorem model_value (ε x t : ℝ) :
    modelU x t ε = if x < 0 then W 1 ε x else W (-1) ε x := by
  unfold modelU Un2
  simp only [paper_value]
theorem W_contDiff (s ε : ℝ) : ContDiff ℝ 2 (fun p : ℝ × ℝ => W s ε p.1) := by
  unfold W V
  fun_prop
theorem W_zero (s ε : ℝ) : W s ε 0 = 1/2 := by
  simp [W, V, b]
  ring
theorem model_continuous (ε : ℝ) : Continuous (fun p : ℝ × ℝ => modelU p.1 p.2 ε) := by
  have h := ((W_contDiff (-1) ε).continuous).if_le ((W_contDiff 1 ε).continuous)
    (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_fst
    (by intro p hp; rw [← hp, W_zero, W_zero])
  convert! h using 1
  funext p
  rw [model_value]
  by_cases hp : p.1 < 0
  · simp [hp, not_le_of_gt hp]
  · simp [hp, le_of_not_gt hp]
theorem model_smooth_minus (ε : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => modelU p.1 p.2 ε) (OmegaMinus (fun _ => 0)) := by
  apply (W_contDiff 1 ε).contDiffOn.congr
  intro p hp
  simp only [model_value, ite_eq_left_iff]
  exact fun h => False.elim (h hp.1)
theorem model_smooth_plus (ε : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => modelU p.1 p.2 ε) (OmegaPlus (fun _ => 0)) := by
  apply (W_contDiff (-1) ε).contDiffOn.congr
  intro p hp
  simp only [model_value, ite_eq_right_iff]
  exact fun h => False.elim (not_lt_of_gt hp.1 h)
theorem model_boundary (ε : ℝ) (hε : ε ≠ 0) (t : ℝ) :
    modelU (-1) t ε = 0 ∧ modelU 1 t ε = 1 := by
  norm_num [model_value, W, V, b, hε]
  field_simp
  norm_num
theorem paper_residual (s ξ t ε : ℝ) (hε : ε ≠ 0) :
    ResidualSide (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
      (fun x t e => PaperUint (regular s) (layer s) 1 (fun _ => 0) e x t)
      ε (ε*ξ) t = -ε * layer s 1 ξ t := by
  have hd1 (y : ℝ) : DifferentiableAt ℝ
      (fun z => UintFun (regular s) (layer s) 1 (fun _ => 0) z t ε) y := by
    simp_rw [UintFun_eq_V]
    exact (V_hasDerivAt s ε y).differentiableAt
  have hd2 : DifferentiableAt ℝ
      (fun y => deriv (fun z => UintFun (regular s) (layer s) 1 (fun _ => 0) z t ε) y) ξ := by
    simp_rw [UintFun_eq_V]
    rw [show deriv (V s ε) = Vx s ε from funext (fun y => (V_hasDerivAt s ε y).deriv)]
    exact (Vx_hasDerivAt s ε ξ).differentiableAt
  have hcont : ContDiff ℝ 2
      (fun p : ℝ × ℝ => UintFun (regular s) (layer s) 1 (fun _ => 0) p.1 p.2 ε) := by
    simp_rw [UintFun_eq_V]
    unfold V
    fun_prop
  have h := ResidualSide_PaperUint_G2 (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
    (regular s) (layer s) 1 (fun _ => 0) ξ t ε hε hd1 hd2 hcont
    (by simpa using hasDerivAt_const t (0 : ℝ))
  calc
    _ = G2 (fun _ _ _ _ => s) (fun u _ _ _ => u-b s)
        (regular s) (layer s) 1 (fun _ => 0) ξ t ε / ε := by simpa only [zero_add] using h
    _ = -ε * layer s 1 ξ t := by
      rw [G2_eq]
      simp only [layer, ite_false, ite_true, Nat.one_ne_zero]
      field_simp
theorem model_residual_minus (ε x t : ℝ) (hε : ε ≠ 0) (hx : x < 0) :
    ResidualSide (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
      (pieced (fun u _ _ _ => u) (fun u _ _ _ => u-1) (fun _ => 0))
      modelU ε x t = -ε * layer 1 1 (x/ε) t := by
  have hUx : Ux modelU ε x t =
      Ux (fun x t e => PaperUint (regular 1) (layer 1) 1 (fun _ => 0) e x t) ε x t :=
    Ux_piece_left (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx
  have hUxx : Uxx modelU ε x t =
      Uxx (fun x t e => PaperUint (regular 1) (layer 1) 1 (fun _ => 0) e x t) ε x t :=
    Uxx_piece_left (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx
  have hUt : Ut modelU ε x t =
      Ut (fun x t e => PaperUint (regular 1) (layer 1) 1 (fun _ => 0) e x t) ε x t :=
    Ut_piece_left (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx continuous_const.continuousAt
  have hv : modelU x t ε = PaperUint (regular 1) (layer 1) 1 (fun _ => 0) ε x t := by
    simp [modelU, Un2, hx]
  have h := paper_residual 1 (x/ε) t ε hε
  rw [show ε*(x/ε) = x by field_simp] at h
  simpa [ResidualSide, pieced, hx, b, hUx, hUxx, hUt, hv] using h
theorem model_residual_plus (ε x t : ℝ) (hε : ε ≠ 0) (hx : 0 < x) :
    ResidualSide (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
      (pieced (fun u _ _ _ => u) (fun u _ _ _ => u-1) (fun _ => 0))
      modelU ε x t = -ε * layer (-1) 1 (x/ε) t := by
  have hUx : Ux modelU ε x t =
      Ux (fun x t e => PaperUint (regular (-1)) (layer (-1)) 1 (fun _ => 0) e x t) ε x t :=
    Ux_piece_right (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx
  have hUxx : Uxx modelU ε x t =
      Uxx (fun x t e => PaperUint (regular (-1)) (layer (-1)) 1 (fun _ => 0) e x t) ε x t :=
    Uxx_piece_right (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx
  have hUt : Ut modelU ε x t =
      Ut (fun x t e => PaperUint (regular (-1)) (layer (-1)) 1 (fun _ => 0) e x t) ε x t :=
    Ut_piece_right (ubarM := regular 1) (ubarP := regular (-1))
      (QM := layer 1) (QP := layer (-1)) (p := (x,t)) ε hx continuous_const.continuousAt
  have hv : modelU x t ε = PaperUint (regular (-1)) (layer (-1)) 1 (fun _ => 0) ε x t := by
    simp [modelU, Un2, not_lt_of_gt hx]
  have h := paper_residual (-1) (x/ε) t ε hε
  rw [show ε*(x/ε) = x by field_simp] at h
  simpa [ResidualSide, pieced, not_lt_of_gt hx, b, hUx, hUxx, hUt, hv] using h
theorem model_residual_bound (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ)
    (hp : p ∈ OmegaMinus (fun _ => 0) ∪ OmegaPlus (fun _ => 0)) :
    |ResidualSide (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
      (pieced (fun u _ _ _ => u) (fun u _ _ _ => u-1) (fun _ => 0)) modelU ε p.1 p.2| ≤ ε := by
  rcases hp with hm | hp
  · rw [model_residual_minus ε p.1 p.2 hε.ne' hm.1, abs_mul, abs_neg, abs_of_pos hε]
    have hξ : p.1/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hm.1.le hε.le
    have hdec := (layer_decay_minus 1 (by norm_num) (p.1/ε) hξ p.2).trans
      (Real.exp_le_one_iff.mpr (by linarith : (p.1/ε)/2 ≤ 0))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdec hε.le
  · rw [model_residual_plus ε p.1 p.2 hε.ne' hp.1, abs_mul, abs_neg, abs_of_pos hε]
    have hξ : 0 ≤ p.1/ε := div_nonneg hp.1.le hε.le
    have hdec := (layer_decay_plus 1 (by norm_num) (p.1/ε) hξ p.2).trans
      (Real.exp_le_one_iff.mpr (by linarith : -(p.1/ε)/2 ≤ 0))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdec hε.le
theorem model_approximation : IsNthOrderAsymptotic
    (pieced (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun _ => 0))
    (pieced (fun u _ _ _ => u) (fun u _ _ _ => u-1) (fun _ => 0))
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 1 modelU where
  periodic := model_valid.periodic
  continuous := ⟨1, by norm_num, fun ε _ => (model_continuous ε).continuousOn⟩
  smooth_minus := model_smooth_minus
  smooth_plus := model_smooth_plus
  residual := by
    refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro ε hε p hp
    simpa only [ResidualSide, pow_one, one_mul] using model_residual_bound ε hε.1 p hp
  boundary := by
    refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro ε hε t
    obtain ⟨hm, hp⟩ := model_boundary ε hε.1.ne' t
    rw [hm, hp]
    constructor <;> simpa using sq_nonneg ε
noncomputable def model_certificate : FirstOrderConstruction
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 modelU where
  toIsPaperNthApproxUn2Valid := model_valid
  coefficientSmoothM := fun k _ => regular_contDiff 1 k
  coefficientSmoothP := fun k _ => regular_contDiff (-1) k
  layerSmoothM := fun k _ => layer_contDiff 1 k
  layerSmoothP := fun k _ => layer_contDiff (-1) k
  residualCurveSmoothM := by
    refine ⟨1, by norm_num, ?_⟩
    intro ξ t
    simpa [model_valid, b] using (residualCurve_contDiff 1 ξ t).contDiffOn
  residualCurveSmoothP := by
    refine ⟨1, by norm_num, ?_⟩
    intro ξ t
    simpa [model_valid, b] using (residualCurve_contDiff (-1) ξ t).contDiffOn
  regularCancelM := by
    intro j _ x t
    simpa [model_valid, b] using regular_cancel 1 j x t
  regularCancelP := by
    intro j _ x t
    simpa [model_valid, b] using regular_cancel (-1) j x t
  layerCancelM := by
    intro j hj ξ t
    simpa [model_valid, b] using layer_cancel 1 j hj ξ t
  layerCancelP := by
    intro j hj ξ t
    simpa [model_valid, b] using layer_cancel (-1) j hj ξ t
  decayM := by
    intro k hk
    refine ⟨1, by norm_num, 1/2, by norm_num, ?_⟩
    intro ξ hξ t
    simpa only [model_valid, one_mul, one_div, inv_mul_eq_div] using layer_decay_minus k hk ξ hξ t
  decayP := by
    intro k hk
    refine ⟨1, by norm_num, 1/2, by norm_num, ?_⟩
    intro ξ hξ t
    simpa only [model_valid, one_mul, neg_mul, one_div, inv_mul_eq_div, neg_div] using layer_decay_plus k hk ξ hξ t
  interfaceDerivative0 := interfaceDerivative0
  interfaceDerivative1 := interfaceDerivative1
  approximation := model_approximation
theorem model_certificate_nonempty : Nonempty (FirstOrderConstruction
    (fun _ _ _ _ => 1) (fun _ _ _ _ => -1) (fun u _ _ _ => u) (fun u _ _ _ => u-1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 modelU) := ⟨model_certificate⟩
end DiplomEngine.F01Model
namespace DiplomEngine.Stability
open Diplom
noncomputable def relax (u β : ℝ → ℝ → ℝ) (lam x t : ℝ) : ℝ :=
  u x t + Real.exp (-lam*t) * (β x t-u x t)
theorem relax_ux (u β : ℝ → ℝ → ℝ) (lam x t : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t)) :
    ux (relax u β lam) x t = ux u x t + Real.exp (-lam*t)*(ux β x t-ux u x t) := by
  have hs : ContDiffAt ℝ 2 (fun y : ℝ => (y,t)) x := by fun_prop
  have huX : ContDiffAt ℝ 2 (fun y => u y t) x := by convert! hu.comp x hs using 1
  have hβX : ContDiffAt ℝ 2 (fun y => β y t) x := by convert! hβ.comp x hs using 1
  dsimp only [ux, relax]
  rw [deriv_fun_add (huX.differentiableAt (by norm_num))
    ((hβX.sub huX).differentiableAt (by norm_num) |>.const_mul _),
    deriv_const_mul_field, deriv_fun_sub (hβX.differentiableAt (by norm_num)) (huX.differentiableAt (by norm_num))]
theorem relax_uxx (u β : ℝ → ℝ → ℝ) (lam x t : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t)) :
    uxx (relax u β lam) x t = uxx u x t + Real.exp (-lam*t)*(uxx β x t-uxx u x t) := by
  have hs : ContDiffAt ℝ 2 (fun y : ℝ => (y,t)) x := by fun_prop
  have huX : ContDiffAt ℝ 2 (fun y => u y t) x := by convert! hu.comp x hs using 1
  have hβX : ContDiffAt ℝ 2 (fun y => β y t) x := by convert! hβ.comp x hs using 1
  have hprod : ContDiffAt ℝ 2 (fun y => Real.exp (-lam*t)*(β y t-u y t)) x :=
    contDiffAt_const.mul (hβX.sub huX)
  have h := iteratedDeriv_add (n := 2) huX hprod
  have hsub : iteratedDeriv 2 (fun y => β y t-u y t) x =
      iteratedDeriv 2 (fun y => β y t) x-iteratedDeriv 2 (fun y => u y t) x := by
    convert! iteratedDeriv_sub hβX huX using 1
  rw [iteratedDeriv_const_mul_field, hsub] at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  convert! h using 1
theorem relax_ut (u β : ℝ → ℝ → ℝ) (lam x t : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t)) :
    ut (relax u β lam) x t = ut u x t + Real.exp (-lam*t)*(ut β x t-ut u x t)
      - lam * Real.exp (-lam*t)*(β x t-u x t) := by
  have hs : ContDiffAt ℝ 2 (fun r : ℝ => (x,r)) t := by fun_prop
  have huT : ContDiffAt ℝ 2 (fun r => u x r) t := by convert! hu.comp t hs using 1
  have hβT : ContDiffAt ℝ 2 (fun r => β x r) t := by convert! hβ.comp t hs using 1
  have h := (huT.differentiableAt (by norm_num)).hasDerivAt.add
    ((((hasDerivAt_id t).const_mul (-lam)).exp).mul
      ((hβT.differentiableAt (by norm_num)).hasDerivAt.sub
        (huT.differentiableAt (by norm_num)).hasDerivAt))
  convert! h.deriv using 1
  dsimp [ut]
  ring
theorem relax_operator (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u β : ℝ → ℝ → ℝ) (ε lam x t : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t)) :
    NOpB A f ε (relax u β lam) x t =
      Real.exp (-lam*t) * NOpB A f ε β x t +
      (1-Real.exp (-lam*t)) * NOpB A f ε u x t +
      lam * ε * Real.exp (-lam*t) * (β x t-u x t) +
      (Real.exp (-lam*t) * A (β x t) x t ε + (1-Real.exp (-lam*t)) * A (u x t) x t ε
        - A (relax u β lam x t) x t ε) * ux β x t +
      (Real.exp (-lam*t)-1) * (A (u x t) x t ε-A (relax u β lam x t) x t ε)
        * (ux β x t-ux u x t) +
      (Real.exp (-lam*t) * f (β x t) x t ε + (1-Real.exp (-lam*t)) * f (u x t) x t ε
        - f (relax u β lam x t) x t ε) := by
  unfold NOpB
  rw [relax_ux u β lam x t hu hβ, relax_uxx u β lam x t hu hβ, relax_ut u β lam x t hu hβ]
  ring
theorem relax_initial (u β : ℝ → ℝ → ℝ) (lam x : ℝ) : relax u β lam x 0 = β x 0 := by
  simp [relax]
theorem relax_abs_sub_le (u β : ℝ → ℝ → ℝ) (lam x t M : ℝ)
    (hwidth : |β x t-u x t| ≤ M) :
    |relax u β lam x t-u x t| ≤ M * Real.exp (-lam*t) := by
  have heq : relax u β lam x t-u x t = Real.exp (-lam*t)*(β x t-u x t) := by
    unfold relax
    ring
  rw [heq, abs_mul, Real.abs_exp, mul_comm M]
  exact mul_le_mul_of_nonneg_left hwidth (Real.exp_pos _).le
theorem converges_of_relax_trap (u α β v : ℝ → ℝ → ℝ) (lam M : ℝ) (hlam : 0 < lam)
    (hwidth : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t, 0 ≤ t →
      |α x t-u x t| ≤ M ∧ |β x t-u x t| ≤ M)
    (htrap : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t, 0 ≤ t →
      relax u α lam x t ≤ v x t ∧ v x t ≤ relax u β lam x t) :
    ConvergesUniformlyToB v u := by
  have he : Filter.Tendsto (fun t : ℝ => Real.exp (-lam*t)) Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hlam).mpr Filter.tendsto_id)
  have hlim : Filter.Tendsto (fun t : ℝ => M * Real.exp (-lam*t)) Filter.atTop (𝓝 0) := by
    simpa using he.const_mul M
  intro η hη
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hη))
  refine ⟨max T 0, ?_⟩
  intro t ht x hx
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hsmall := hT t (le_trans (le_max_left _ _) ht)
  have ha := (relax_abs_sub_le u α lam x t M (hwidth x hx t ht0).1).trans_lt hsmall
  have hb := (relax_abs_sub_le u β lam x t M (hwidth x hx t ht0).2).trans_lt hsmall
  obtain ⟨hl, hr⟩ := htrap x hx t ht0
  rw [abs_lt] at ha hb ⊢
  constructor <;> linarith [ha.1, hb.2]
theorem periodic_eq_of_convergence (u v : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hup : TPeriodic T u) (hvp : TPeriodic T v) (hconv : ConvergesUniformlyToB v u) :
    ∀ p ∈ OmegaBar, v p.1 p.2 = u p.1 p.2 := by
  intro p hp
  by_contra hne
  have hη : 0 < |v p.1 p.2-u p.1 p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨τ, hτ⟩ := hconv _ hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ-p.2)/T)
  have htime : τ ≤ p.2 + (n : ℝ)*T := by
    have hn' := (div_lt_iff₀ hT).mp hn
    linarith
  have hsmall := hτ (p.2 + (n : ℝ)*T) htime p.1 hp.1
  have hux : Function.Periodic (u p.1) T := hup p.1
  have hvx : Function.Periodic (v p.1) T := hvp p.1
  rw [hvx.nat_mul n p.2, hux.nat_mul n p.2] at hsmall
  exact lt_irrefl _ hsmall
end DiplomEngine.Stability
namespace DiplomEngine.Stability
open Set Filter
open scoped Topology
theorem taylor_bound_segment (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (a b C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Set.uIcc a b, |deriv (deriv g) z| ≤ C) :
    |g b-g a-(b-a)*deriv g a| ≤ C*(b-a)^2 := by
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg' : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hdr (z : ℝ) : deriv (fun y => g y-g a-(y-a)*deriv g a) z = deriv g z-deriv g a := by
    have h := (hdg z).hasDerivAt.sub_const (g a) |>.sub
      (((hasDerivAt_id z).sub_const a).mul_const (deriv g a))
    convert! h.deriv using 1
    ring
  have hfirst (z : ℝ) (hz : z ∈ Set.uIcc a b) :
      |deriv g z-deriv g a| ≤ C*|z-a| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (x := a) (y := z) (C := C)
      (fun y _ => hdg' y) (fun y hy => by simpa only [Real.norm_eq_abs] using hbound y hy)
      (convex_uIcc a b) left_mem_uIcc hz
    simpa only [Real.norm_eq_abs] using h
  have hdbound (z : ℝ) (hz : z ∈ Set.uIcc a b) :
      ‖deriv (fun y => g y-g a-(y-a)*deriv g a) z‖ ≤ C*|b-a| := by
    rw [hdr, Real.norm_eq_abs]
    exact (hfirst z hz).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hC)
  have hdrdiff : Differentiable ℝ (fun y => g y-g a-(y-a)*deriv g a) :=
    (hdg.sub_const (g a)).sub ((differentiable_id.sub_const a).mul_const (deriv g a))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun y => g y-g a-(y-a)*deriv g a) (x := a) (y := b) (C := C*|b-a|)
    (fun y _ => hdrdiff y) hdbound (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  simpa only [sub_self, zero_mul, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using h
theorem blend_defect_bound (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (u b θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Set.uIcc u b, |deriv (deriv g) z| ≤ C) :
    |θ*g b+(1-θ)*g u-g (u+θ*(b-u))| ≤ C*θ*(1-θ)*(b-u)^2 := by
  let v := u+θ*(b-u)
  have hv0 : (1-θ)*u+θ*b ∈ Set.uIcc u b := by
    simpa only [smul_eq_mul] using (convex_uIcc u b) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hθ1) hθ0 (by ring : 1-θ+θ=1)
  have hv : v ∈ Set.uIcc u b := by
    convert! hv0 using 1
    dsimp [v]
    ring
  have hb := taylor_bound_segment g hg v b C hC
    (fun z hz => hbound z (uIcc_subset_uIcc hv right_mem_uIcc hz))
  have hu := taylor_bound_segment g hg v u C hC
    (fun z hz => hbound z (uIcc_subset_uIcc hv left_mem_uIcc hz))
  have hid : θ*g b+(1-θ)*g u-g v =
      θ*(g b-g v-(b-v)*deriv g v)+(1-θ)*(g u-g v-(u-v)*deriv g v) := by
    dsimp [v]
    ring
  change |θ*g b+(1-θ)*g u-g v| ≤ _
  rw [hid]
  calc
    _ ≤ |θ*(g b-g v-(b-v)*deriv g v)|+|(1-θ)*(g u-g v-(u-v)*deriv g v)| := abs_add_le _ _
    _ = θ*|g b-g v-(b-v)*deriv g v|+(1-θ)*|g u-g v-(u-v)*deriv g v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)]
    _ ≤ θ*(C*(b-v)^2)+(1-θ)*(C*(u-v)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hb hθ0)
        (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ1))
    _ = C*θ*(1-θ)*(b-u)^2 := by dsimp [v]; ring
theorem blend_first_difference_bound (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (u b θ L : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbound : ∀ z ∈ Set.uIcc u b, |deriv g z| ≤ L) :
    |g u-g (u+θ*(b-u))| ≤ L*θ*|b-u| := by
  let v := u+θ*(b-u)
  have hv0 : (1-θ)*u+θ*b ∈ Set.uIcc u b := by
    simpa only [smul_eq_mul] using (convex_uIcc u b) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hθ1) hθ0 (by ring : 1-θ+θ=1)
  have hv : v ∈ Set.uIcc u b := by
    convert! hv0 using 1
    dsimp [v]
    ring
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := g) (x := u) (y := v) (C := L)
    (fun y _ => hg y) (fun y hy => by simpa only [Real.norm_eq_abs] using hbound y hy)
    (convex_uIcc u b) left_mem_uIcc hv
  have habs : |v-u| = θ*|b-u| := by
    rw [show v-u=θ*(b-u) by dsimp [v]; ring, abs_mul, abs_of_nonneg hθ0]
  calc
    _ = |g v-g u| := abs_sub_comm _ _
    _ ≤ L*|v-u| := by simpa only [Real.norm_eq_abs] using h
    _ = L*θ*|b-u| := by rw [habs]; ring
theorem blend_defect_bound_simple (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (u b θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Set.uIcc u b, |deriv (deriv g) z| ≤ C) :
    |θ*g b+(1-θ)*g u-g (u+θ*(b-u))| ≤ C*θ*(b-u)^2 := by
  have h := blend_defect_bound g hg u b θ C hθ0 hθ1 hC hbound
  refine h.trans ?_
  calc
    _ ≤ C*θ*1*(b-u)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self 1 hθ0) (mul_nonneg hC hθ0)) (sq_nonneg _)
    _ = _ := by ring
theorem relax_operator_error_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u β : ℝ → ℝ → ℝ) (ε lam x t CA LA CF : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t))
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hCA : 0 ≤ CA) (hLA : 0 ≤ LA) (hCF : 0 ≤ CF)
    (hA : ContDiff ℝ 2 (fun z => A z x t ε)) (hf : ContDiff ℝ 2 (fun z => f z x t ε))
    (hA2 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (deriv (fun q => A q x t ε)) z| ≤ CA)
    (hA1 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (fun q => A q x t ε) z| ≤ LA)
    (hf2 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (deriv (fun q => f q x t ε)) z| ≤ CF) :
    |NOpB A f ε (relax u β lam) x t - Real.exp (-lam*t)*NOpB A f ε β x t
      - (1-Real.exp (-lam*t))*NOpB A f ε u x t| ≤
    Real.exp (-lam*t) * (|lam*ε| * |β x t-u x t| + CA*(β x t-u x t)^2*|ux β x t| +
      LA*|β x t-u x t| * |ux β x t-ux u x t| + CF*(β x t-u x t)^2) := by
  let θ := Real.exp (-lam*t)
  let d := β x t-u x t
  let da := θ*A (β x t) x t ε+(1-θ)*A (u x t) x t ε-A (relax u β lam x t) x t ε
  let df := θ*f (β x t) x t ε+(1-θ)*f (u x t) x t ε-f (relax u β lam x t) x t ε
  have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hlam ht])
  have hda := blend_defect_bound_simple (fun z => A z x t ε) hA (u x t) (β x t) θ CA hθ0 hθ1 hCA hA2
  have hdf := blend_defect_bound_simple (fun z => f z x t ε) hf (u x t) (β x t) θ CF hθ0 hθ1 hCF hf2
  change |da| ≤ CA*θ*d^2 at hda
  change |df| ≤ CF*θ*d^2 at hdf
  have hfirst := blend_first_difference_bound (fun z => A z x t ε)
    (hA.differentiable (by norm_num)) (u x t) (β x t) θ LA hθ0 hθ1 hA1
  change |A (u x t) x t ε-A (relax u β lam x t) x t ε| ≤ LA*θ*|d| at hfirst
  have hθabs : |θ-1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hθ1)]; linarith
  have hid : NOpB A f ε (relax u β lam) x t-θ*NOpB A f ε β x t-(1-θ)*NOpB A f ε u x t =
      lam*ε*θ*d + da*ux β x t +
      (θ-1)*(A (u x t) x t ε-A (relax u β lam x t) x t ε)*(ux β x t-ux u x t) + df := by
    rw [relax_operator A f u β ε lam x t hu hβ]
    dsimp [θ, d, da, df]
    ring
  have h1 : |lam*ε*θ*d| = θ*(|lam*ε| * |d|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0]
    ring
  have h2 : |da*ux β x t| ≤ θ*(CA*d^2*|ux β x t|) := by
    rw [abs_mul]
    calc
      _ ≤ (CA*θ*d^2)*|ux β x t| := mul_le_mul_of_nonneg_right hda (abs_nonneg _)
      _ = _ := by ring
  have h3 : |(θ-1)*(A (u x t) x t ε-A (relax u β lam x t) x t ε)*(ux β x t-ux u x t)| ≤
      θ*(LA*|d| * |ux β x t-ux u x t|) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 1*(LA*θ*|d|)*|ux β x t-ux u x t| := mul_le_mul_of_nonneg_right
        (mul_le_mul hθabs hfirst (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  change |NOpB A f ε (relax u β lam) x t-θ*NOpB A f ε β x t-(1-θ)*NOpB A f ε u x t| ≤ _
  rw [hid]
  calc
    _ ≤ |lam*ε*θ*d|+|da*ux β x t|+
        |(θ-1)*(A (u x t) x t ε-A (relax u β lam x t) x t ε)*(ux β x t-ux u x t)|+|df| := by
      linarith [abs_add_le (lam*ε*θ*d+da*ux β x t+
        (θ-1)*(A (u x t) x t ε-A (relax u β lam x t) x t ε)*(ux β x t-ux u x t)) df,
        abs_add_le (lam*ε*θ*d+da*ux β x t)
          ((θ-1)*(A (u x t) x t ε-A (relax u β lam x t) x t ε)*(ux β x t-ux u x t)),
        abs_add_le (lam*ε*θ*d) (da*ux β x t)]
    _ ≤ θ*(|lam*ε| * |d|)+θ*(CA*d^2*|ux β x t|)+
        θ*(LA*|d| * |ux β x t-ux u x t|)+θ*(CF*d^2) := by
      rw [h1]
      have h4 : |df| ≤ θ*(CF*d^2) := by nlinarith [hdf]
      exact add_le_add (add_le_add (add_le_add le_rfl h2) h3) h4
    _ = _ := by ring
theorem scaled_error_bound (ε lam CA LA CF B D K d g dx : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam)
    (hCA : 0 ≤ CA) (hLA : 0 ≤ LA) (hCF : 0 ≤ CF) (hB : 0 ≤ B)
    (hwidth : |d| ≤ B*ε^2) (hgrad : |g| ≤ K/ε) (hdiff : |dx| ≤ D*ε) :
    |lam*ε| * |d| + CA*d^2*|g| + LA*|d| * |dx| + CF*d^2 ≤
      (lam*B+CA*B^2*K+LA*B*D+CF*B^2)*ε^3 := by
  have hd2 : d^2 ≤ B^2*ε^4 := by
    calc
      _ = |d|^2 := (sq_abs d).symm
      _ ≤ (B*ε^2)^2 := pow_le_pow_left₀ (abs_nonneg d) hwidth 2
      _ = _ := by ring
  have h1 : |lam*ε| * |d| ≤ lam*B*ε^3 := by
    rw [abs_of_nonneg (mul_nonneg hlam hε.le)]
    calc
      _ ≤ (lam*ε)*(B*ε^2) := mul_le_mul_of_nonneg_left hwidth (mul_nonneg hlam hε.le)
      _ = _ := by ring
  have h2 : CA*d^2*|g| ≤ CA*B^2*K*ε^3 := by
    calc
      _ ≤ (CA*(B^2*ε^4))*(K/ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd2 hCA) hgrad (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h3 : LA*|d| * |dx| ≤ LA*B*D*ε^3 := by
    calc
      _ ≤ (LA*(B*ε^2))*(D*ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwidth hLA) hdiff (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : ε^4 ≤ ε^3 := by
    calc
      _ = ε^3*ε := by ring
      _ ≤ ε^3*1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
      _ = _ := mul_one _
  have h4 : CF*d^2 ≤ CF*B^2*ε^3 := by
    calc
      _ ≤ CF*(B^2*ε^4) := mul_le_mul_of_nonneg_left hd2 hCF
      _ = (CF*B^2)*ε^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg hCF (sq_nonneg B))
  nlinarith [h1,h2,h3,h4]
theorem relax_operator_negative_of_error_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u β : ℝ → ℝ → ℝ) (ε lam x t R E : ℝ) (hε : 0 < ε)
    (hsol : NOpB A f ε u x t = 0) (hupper : NOpB A f ε β x t ≤ -R*ε^2)
    (herror : |NOpB A f ε (relax u β lam) x t-Real.exp (-lam*t)*NOpB A f ε β x t
      -(1-Real.exp (-lam*t))*NOpB A f ε u x t| ≤ Real.exp (-lam*t)*E*ε^3)
    (hsmall : E*ε < R) : NOpB A f ε (relax u β lam) x t < 0 := by
  rw [hsol, mul_zero, sub_zero] at herror
  have hle := (le_abs_self _).trans herror
  have hup := mul_le_mul_of_nonneg_left hupper (Real.exp_pos (-lam*t)).le
  have hgap : 0 < Real.exp (-lam*t)*ε^2*(R-E*ε) :=
    mul_pos (mul_pos (Real.exp_pos _) (pow_pos hε 2)) (sub_pos.mpr hsmall)
  nlinarith [hgap, hup, hle]
theorem relax_operator_positive_of_error_bound (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u α : ℝ → ℝ → ℝ) (ε lam x t R E : ℝ) (hε : 0 < ε)
    (hsol : NOpB A f ε u x t = 0) (hlower : R*ε^2 ≤ NOpB A f ε α x t)
    (herror : |NOpB A f ε (relax u α lam) x t-Real.exp (-lam*t)*NOpB A f ε α x t
      -(1-Real.exp (-lam*t))*NOpB A f ε u x t| ≤ Real.exp (-lam*t)*E*ε^3)
    (hsmall : E*ε < R) : 0 < NOpB A f ε (relax u α lam) x t := by
  rw [hsol, mul_zero, sub_zero] at herror
  have hle := (abs_le.mp herror).1
  have hlo := mul_le_mul_of_nonneg_left hlower (Real.exp_pos (-lam*t)).le
  have hgap : 0 < Real.exp (-lam*t)*ε^2*(R-E*ε) :=
    mul_pos (mul_pos (Real.exp_pos _) (pow_pos hε 2)) (sub_pos.mpr hsmall)
  nlinarith [hgap, hlo, hle]
theorem relax_operator_negative (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u β : ℝ → ℝ → ℝ) (ε lam x t CA LA CF B D K R : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hβ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (x,t))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hCA : 0 ≤ CA) (hLA : 0 ≤ LA) (hCF : 0 ≤ CF) (hB : 0 ≤ B)
    (hA : ContDiff ℝ 2 (fun z => A z x t ε)) (hf : ContDiff ℝ 2 (fun z => f z x t ε))
    (hA2 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (deriv (fun q => A q x t ε)) z| ≤ CA)
    (hA1 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (fun q => A q x t ε) z| ≤ LA)
    (hf2 : ∀ z ∈ Set.uIcc (u x t) (β x t), |deriv (deriv (fun q => f q x t ε)) z| ≤ CF)
    (hwidth : |β x t-u x t| ≤ B*ε^2) (hgrad : |ux β x t| ≤ K/ε)
    (hdiff : |ux β x t-ux u x t| ≤ D*ε)
    (hsol : NOpB A f ε u x t = 0) (hupper : NOpB A f ε β x t ≤ -R*ε^2)
    (hsmall : (lam*B+CA*B^2*K+LA*B*D+CF*B^2)*ε < R) :
    NOpB A f ε (relax u β lam) x t < 0 := by
  have hraw := relax_operator_error_bound A f u β ε lam x t CA LA CF
    hu hβ hlam ht hCA hLA hCF hA hf hA2 hA1 hf2
  have hscaled := scaled_error_bound ε lam CA LA CF B D K (β x t-u x t)
    (ux β x t) (ux β x t-ux u x t) hε hε1 hlam hCA hLA hCF hB hwidth hgrad hdiff
  have herr := hraw.trans (mul_le_mul_of_nonneg_left hscaled (Real.exp_pos (-lam*t)).le)
  exact relax_operator_negative_of_error_bound A f u β ε lam x t R
    (lam*B+CA*B^2*K+LA*B*D+CF*B^2) hε hsol hupper
    (by simpa only [mul_assoc] using herr) hsmall
theorem relax_operator_positive (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u α : ℝ → ℝ → ℝ) (ε lam x t CA LA CF B D K R : ℝ)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (x,t))
    (hα : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => α p.1 p.2) (x,t))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hCA : 0 ≤ CA) (hLA : 0 ≤ LA) (hCF : 0 ≤ CF) (hB : 0 ≤ B)
    (hA : ContDiff ℝ 2 (fun z => A z x t ε)) (hf : ContDiff ℝ 2 (fun z => f z x t ε))
    (hA2 : ∀ z ∈ Set.uIcc (u x t) (α x t), |deriv (deriv (fun q => A q x t ε)) z| ≤ CA)
    (hA1 : ∀ z ∈ Set.uIcc (u x t) (α x t), |deriv (fun q => A q x t ε) z| ≤ LA)
    (hf2 : ∀ z ∈ Set.uIcc (u x t) (α x t), |deriv (deriv (fun q => f q x t ε)) z| ≤ CF)
    (hwidth : |α x t-u x t| ≤ B*ε^2) (hgrad : |ux α x t| ≤ K/ε)
    (hdiff : |ux α x t-ux u x t| ≤ D*ε)
    (hsol : NOpB A f ε u x t = 0) (hlower : R*ε^2 ≤ NOpB A f ε α x t)
    (hsmall : (lam*B+CA*B^2*K+LA*B*D+CF*B^2)*ε < R) :
    0 < NOpB A f ε (relax u α lam) x t := by
  have hraw := relax_operator_error_bound A f u α ε lam x t CA LA CF
    hu hα hlam ht hCA hLA hCF hA hf hA2 hA1 hf2
  have hscaled := scaled_error_bound ε lam CA LA CF B D K (α x t-u x t)
    (ux α x t) (ux α x t-ux u x t) hε hε1 hlam hCA hLA hCF hB hwidth hgrad hdiff
  have herr := hraw.trans (mul_le_mul_of_nonneg_left hscaled (Real.exp_pos (-lam*t)).le)
  exact relax_operator_positive_of_error_bound A f u α ε lam x t R
    (lam*B+CA*B^2*K+LA*B*D+CF*B^2) hε hsol hlower
    (by simpa only [mul_assoc] using herr) hsmall
theorem exists_uniform_stability_window (R E : ℝ) (hR : 0 < R) (hE : 0 ≤ E) :
    ∃ ε0 > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε0, ε ≤ 1 ∧ E*ε < R := by
  refine ⟨min 1 (R/(E+1)), lt_min one_pos (div_pos hR (by linarith)), ?_⟩
  intro ε hε
  have he1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have heR : ε < R/(E+1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hm := (lt_div_iff₀ (by linarith : 0 < E+1)).mp heR
  exact ⟨he1.le, by nlinarith [hε.1]⟩
end DiplomEngine.Stability
namespace DiplomEngine.Stability
open Diplom Set
open scoped Topology
theorem relax_continuousOn (u β : ℝ → ℝ → ℝ) (lam : ℝ) (S : Set (ℝ × ℝ))
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) S)
    (hβ : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) S) :
    ContinuousOn (fun p : ℝ × ℝ => relax u β lam p.1 p.2) S := by
  have hθ : Continuous (fun p : ℝ × ℝ => Real.exp (-lam*p.2)) := by fun_prop
  convert! hu.add (hθ.continuousOn.mul (hβ.sub hu)) using 1
theorem relax_contDiffOn (u β : ℝ → ℝ → ℝ) (lam : ℝ) (S : Set (ℝ × ℝ))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) S)
    (hβ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) S) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => relax u β lam p.1 p.2) S := by
  have hθ : ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.exp (-lam*p.2)) := by fun_prop
  convert! hu.add (hθ.contDiffOn.mul (hβ.sub hu)) using 1
theorem relax_hasDerivWithinAt (u β : ℝ → ℝ → ℝ) (lam x t du dβ : ℝ) (S : Set ℝ)
    (hu : HasDerivWithinAt (fun y => u y t) du S x)
    (hβ : HasDerivWithinAt (fun y => β y t) dβ S x) :
    HasDerivWithinAt (fun y => relax u β lam y t)
      (du+Real.exp (-lam*t)*(dβ-du)) S x := by
  convert! hu.add ((hβ.sub hu).const_mul (Real.exp (-lam*t))) using 1
theorem relax_derivWithin (u β : ℝ → ℝ → ℝ) (lam x t : ℝ) (S : Set ℝ)
    (hS : UniqueDiffWithinAt ℝ S x)
    (hu : DifferentiableWithinAt ℝ (fun y => u y t) S x)
    (hβ : DifferentiableWithinAt ℝ (fun y => β y t) S x) :
    derivWithin (fun y => relax u β lam y t) S x =
      derivWithin (fun y => u y t) S x + Real.exp (-lam*t)*
        (derivWithin (fun y => β y t) S x-derivWithin (fun y => u y t) S x) :=
  (relax_hasDerivWithinAt u β lam x t _ _ S hu.hasDerivWithinAt hβ.hasDerivWithinAt).derivWithin hS
end DiplomEngine.Stability
