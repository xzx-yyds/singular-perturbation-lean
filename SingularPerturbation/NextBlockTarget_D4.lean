import SingularPerturbation.Physical

set_option autoImplicit false
open Set
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

abbrev Function2 := ℝ → ℝ → ℝ

noncomputable def linearOp (ε : ℝ) (b c w : Function2) (x t : ℝ) : ℝ :=
  ε * (dxx w x t - dt w x t) - b x t * dx w x t - c x t * w x t

noncomputable def interfaceJump (P : EquationData) (w : Function2) (t : ℝ) : ℝ :=
  derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) -
    derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t)

structure FutureTraces (P : EquationData) (τ : ℝ) (w : Function2) : Prop where
  left : ∀ t : ℝ, τ < t → HasDerivWithinAt (fun x => w x t)
    (derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t))
    (Iio (P.x0 t)) (P.x0 t)
  right : ∀ t : ℝ, τ < t → HasDerivWithinAt (fun x => w x t)
    (derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t))
    (Ioi (P.x0 t)) (P.x0 t)

structure IBClass (P : EquationData) (τ : ℝ) (w : Function2) : Prop where
  continuous : ContinuousOn (Function.uncurry w) (futureClosed τ)
  parabolic_m : ParabolicC21On w (leftOpen P.x0 ∩ futureOpen τ)
  parabolic_p : ParabolicC21On w (rightOpen P.x0 ∩ futureOpen τ)
  traces : FutureTraces P τ w

structure PeriodicClass (P : EquationData) (w : Function2) : Prop where
  continuous : ContinuousOn (Function.uncurry w) closedStrip
  parabolic_m : ParabolicC21On w (leftOpen P.x0)
  parabolic_p : ParabolicC21On w (rightOpen P.x0)
  traces : InterfaceTraces w P.x0
  periodic : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, w x (t + P.T) = w x t

def NegativeJumpOn (P : EquationData) (w : Function2) (times : Set ℝ) : Prop :=
  ∀ t ∈ times, w (P.x0 t) t < 0 → interfaceJump P w t ≤ 0

def FiniteHorizonBounds (P : EquationData) (τ : ℝ)
    (bm bp cm cp : Function2) : Prop :=
  ∀ S : ℝ, τ < S → ∃ M ≥ 0,
    (∀ p ∈ leftOpen P.x0 ∩ futureOpen τ, p.2 ≤ S →
      |bm p.1 p.2| ≤ M ∧ -M ≤ cm p.1 p.2) ∧
    (∀ p ∈ rightOpen P.x0 ∩ futureOpen τ, p.2 ≤ S →
      |bp p.1 p.2| ≤ M ∧ -M ≤ cp p.1 p.2)

def PeriodicDriftBound (P : EquationData) (bm bp : Function2) : Prop :=
  ∃ M ≥ 0,
    (∀ p ∈ leftOpen P.x0, |bm p.1 p.2| ≤ M) ∧
    (∀ p ∈ rightOpen P.x0, |bp p.1 p.2| ≤ M)

def PositiveZeroOrder (P : EquationData) (cm cp : Function2) : Prop :=
  ∃ γ > 0,
    (∀ p ∈ leftOpen P.x0, γ ≤ cm p.1 p.2) ∧
    (∀ p ∈ rightOpen P.x0, γ ≤ cp p.1 p.2)

structure PeriodicWeight (P : EquationData) (ε : ℝ)
    (bm bp cm cp θ : Function2) : Prop where
  regular : PeriodicClass P θ
  positive : ∃ m > 0, ∀ p ∈ closedStrip, m ≤ θ p.1 p.2
  spatial_bound : ∃ K ≥ 0, ∀ p ∈ leftOpen P.x0 ∪ rightOpen P.x0,
    |dx θ p.1 p.2| ≤ K
  jump : ∀ t : ℝ, interfaceJump P θ t ≤ 0
  coercive : ∃ γ > 0,
    (∀ p ∈ leftOpen P.x0,
      linearOp ε bm cm θ p.1 p.2 ≤ -γ * θ p.1 p.2) ∧
    (∀ p ∈ rightOpen P.x0,
      linearOp ε bp cp θ p.1 p.2 ≤ -γ * θ p.1 p.2)

noncomputable def stateMean (P : EquationData) (A : Coeff) (ε : ℝ)
    (lo hi : Function2) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
      (lo x t + s * (hi x t - lo x t))

noncomputable def drift (A : Coeff) (ε : ℝ) (u : Function2) : Function2 :=
  fun x t => A (u x t) x t ε

noncomputable def secantZero (P : EquationData) (A f : Coeff) (ε : ℝ)
    (lo hi ref : Function2) : Function2 :=
  fun x t => stateMean P A ε lo hi x t * dx ref x t +
    stateMean P f ε lo hi x t

def FiniteHorizonGradientBound (P : EquationData) (τ : ℝ) (v : Function2) : Prop :=
  ∀ S : ℝ, τ < S → ∃ K ≥ 0,
    ∀ p ∈ (leftOpen P.x0 ∪ rightOpen P.x0) ∩ futureOpen τ, p.2 ≤ S →
      |dx v p.1 p.2| ≤ K

def BarrierGradientBound (P : EquationData) (α β : Function2) : Prop :=
  ∃ K ≥ 0, ∀ p ∈ leftOpen P.x0 ∪ rightOpen P.x0,
    |dx α p.1 p.2| ≤ K ∧ |dx β p.1 p.2| ≤ K

def StrictResidualBudget (P : EquationData) (ε : ℝ) (α β : Function2) : Prop :=
  ∃ c > 0, ∃ C ≥ 0, ∃ Rαm Rαp Rβm Rβp : Function2,
    C * ε ≤ c / 2 ∧
    (∀ p ∈ leftOpen P.x0,
      c ≤ Rαm p.1 p.2 ∧ c ≤ Rβm p.1 p.2 ∧
      |physicalResidual P.Am P.fm ε α p.1 p.2 - ε ^ 2 * Rαm p.1 p.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Am P.fm ε β p.1 p.2 + ε ^ 2 * Rβm p.1 p.2| ≤ C * ε ^ 3) ∧
    (∀ p ∈ rightOpen P.x0,
      c ≤ Rαp p.1 p.2 ∧ c ≤ Rβp p.1 p.2 ∧
      |physicalResidual P.Ap P.fp ε α p.1 p.2 - ε ^ 2 * Rαp p.1 p.2| ≤ C * ε ^ 3 ∧
      |physicalResidual P.Ap P.fp ε β p.1 p.2 + ε ^ 2 * Rβp p.1 p.2| ≤ C * ε ^ 3)

structure D4Target : Prop where
  ib_weak : ∀ (P : EquationData) (ε τ : ℝ) (bm bp cm cp w : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    IBClass P τ w → FiniteHorizonBounds P τ bm bp cm cp →
    NegativeJumpOn P w (Ioi τ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ w x τ) →
    (∀ t : ℝ, τ ≤ t → 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0 ∩ futureOpen τ, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0 ∩ futureOpen τ, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ futureClosed τ, 0 ≤ w p.1 p.2

  periodic_damped : ∀ (P : EquationData) (ε : ℝ) (bm bp cm cp w : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    PeriodicClass P w → PeriodicDriftBound P bm bp → PositiveZeroOrder P cm cp →
    NegativeJumpOn P w univ →
    (∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ closedStrip, 0 ≤ w p.1 p.2

  periodic_weighted : ∀ (P : EquationData) (ε : ℝ)
    (bm bp cm cp w θ : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    PeriodicClass P w → PeriodicDriftBound P bm bp →
    PeriodicWeight P ε bm bp cm cp θ → NegativeJumpOn P w univ →
    (∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ closedStrip, 0 ≤ w p.1 p.2

  ib_nonlinear_weak : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε τ : ℝ) (lo hi : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    IBClass P τ lo → IBClass P τ hi →
    StateRangeOn P lo (futureClosed τ) → StateRangeOn P hi (futureClosed τ) →
    (FiniteHorizonGradientBound P τ lo ∨ FiniteHorizonGradientBound P τ hi) →
    NegativeJumpOn P (fun x t => hi x t - lo x t) (Ioi τ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, lo x τ ≤ hi x τ) →
    (∀ t : ℝ, τ ≤ t → lo (-1) t ≤ hi (-1) t ∧ lo 1 t ≤ hi 1 t) →
    (∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Am P.fm ε hi p.1 p.2 ≤ physicalResidual P.Am P.fm ε lo p.1 p.2) →
    (∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Ap P.fp ε hi p.1 p.2 ≤ physicalResidual P.Ap P.fp ε lo p.1 p.2) →
    ∀ p ∈ futureClosed τ, lo p.1 p.2 ≤ hi p.1 p.2

  ib_barrier_enclosure : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε τ : ℝ) (u0 : ℝ → ℝ) (u α β : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    OrderedBarrierPair P ε α β → BarrierGradientBound P α β →
    IBSolutionAt P ε τ u0 u →
    (∀ x ∈ Icc (-1 : ℝ) 1, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    ∀ p ∈ futureClosed τ, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2

  periodic_barrier_enclosure : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε : ℝ) (u α β θlo θhi : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    OrderedBarrierPair P ε α β → PeriodicSolution P ε u →
    PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (secantZero P P.Am P.fm ε α u α)
      (secantZero P P.Ap P.fp ε α u α) θlo →
    PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (secantZero P P.Am P.fm ε u β β)
      (secantZero P P.Ap P.fp ε u β β) θhi →
    ∀ p ∈ closedStrip, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2

  strict_budget_signs : ∀ (P : EquationData) (ε : ℝ) (α β : Function2),
    0 < ε → StrictResidualBudget P ε α β →
    (∀ p ∈ leftOpen P.x0,
      0 < physicalResidual P.Am P.fm ε α p.1 p.2 ∧
      physicalResidual P.Am P.fm ε β p.1 p.2 < 0) ∧
    (∀ p ∈ rightOpen P.x0,
      0 < physicalResidual P.Ap P.fp ε α p.1 p.2 ∧
      physicalResidual P.Ap P.fp ε β p.1 p.2 < 0)

end Rev126ReviewPlanD4
