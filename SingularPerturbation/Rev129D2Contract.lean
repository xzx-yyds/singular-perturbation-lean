import SingularPerturbation.Rev127D4ComparisonPackage

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData
open Rev126ReviewPlanD4

namespace Rev129PeriodicTransmission

abbrev Field := ℝ → ℝ → ℝ

noncomputable def combinedSide (x0 : ℝ → ℝ) (fm fp : Field) : Field :=
  fun x t =>
    if (x, t) ∈ leftOpen x0 then fm x t
    else if (x, t) ∈ rightOpen x0 then fp x t
    else 0

noncomputable def parabolicDist (p q : ℝ × ℝ) : ℝ :=
  |p.1 - q.1| + Real.sqrt |p.2 - q.2|

def ParabolicHolderOn (f : Field) (η : ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ L ≥ 0, ∀ p ∈ S, ∀ q ∈ S, |f p.1 p.2 - f q.1 q.2| ≤ L * (parabolicDist p q) ^ η

noncomputable def stripSupNorm (f : Field) (S : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun p : ℝ × ℝ => |f p.1 p.2|) '' S)

noncomputable def affineLift (P : EquationData) : Field :=
  fun x t => ((1 - x) * P.um t + (1 + x) * P.up t) / 2

noncomputable def affineLiftDx (P : EquationData) : Field :=
  fun _ t => (P.up t - P.um t) / 2

noncomputable def affineLiftDt (P : EquationData) : Field :=
  fun x t => ((1 - x) * deriv P.um t + (1 + x) * deriv P.up t) / 2

noncomputable def affineLiftRHS (P : EquationData) (bm bp hm hp : Field) (lam : ℝ) : Field :=
  fun x t =>
    combinedSide P.x0 hm hp x t - affineLiftDt P x t
      - combinedSide P.x0 bm bp x t * affineLiftDx P x t - lam * affineLift P x t

structure LinMeasData (P : EquationData) (bm bp hm hp : Field) (Bdr : ℝ) : Prop where
  geometry : PhysicalGeometry P
  x0_c1 : ContDiff ℝ 1 P.x0
  um_c2 : ContDiff ℝ 2 P.um
  up_c2 : ContDiff ℝ 2 P.up
  um_periodic : ∀ t, P.um (t + P.T) = P.um t
  up_periodic : ∀ t, P.up (t + P.T) = P.up t
  bm_periodic : ∀ p ∈ leftOpen P.x0, bm p.1 (p.2 + P.T) = bm p.1 p.2
  bp_periodic : ∀ p ∈ rightOpen P.x0, bp p.1 (p.2 + P.T) = bp p.1 p.2
  hm_periodic : ∀ p ∈ leftOpen P.x0, hm p.1 (p.2 + P.T) = hm p.1 p.2
  hp_periodic : ∀ p ∈ rightOpen P.x0, hp p.1 (p.2 + P.T) = hp p.1 p.2
  b_meas : AEStronglyMeasurable (Function.uncurry (combinedSide P.x0 bm bp))
    (volume.restrict closedStrip)
  h_meas : AEStronglyMeasurable (Function.uncurry (combinedSide P.x0 hm hp))
    (volume.restrict closedStrip)
  Bdr_nonneg : 0 ≤ Bdr
  bm_bound : ∀ p ∈ leftOpen P.x0, |bm p.1 p.2| ≤ Bdr
  bp_bound : ∀ p ∈ rightOpen P.x0, |bp p.1 p.2| ≤ Bdr
  h_bound : ∃ Mh ≥ 0,
    (∀ p ∈ leftOpen P.x0, |hm p.1 p.2| ≤ Mh) ∧
    (∀ p ∈ rightOpen P.x0, |hp p.1 p.2| ≤ Mh)

structure LinData (P : EquationData) (bm bp hm hp : Field) (Bdr : ℝ) : Prop
    extends LinMeasData P bm bp hm hp Bdr where
  local_holder : ∃ η ∈ Ioo (0 : ℝ) 1,
    ∀ a₁ a₂ t₁ t₂ : ℝ, a₁ ≤ a₂ → t₁ ≤ t₂ →
      (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftOpen P.x0 →
        ParabolicHolderOn bm η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) ∧
        ParabolicHolderOn hm η (Icc a₁ a₂ ×ˢ Icc t₁ t₂)) ∧
      (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightOpen P.x0 →
        ParabolicHolderOn bp η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) ∧
        ParabolicHolderOn hp η (Icc a₁ a₂ ×ˢ Icc t₁ t₂))

structure LinPeriodic (P : EquationData) (bm bp hm hp : Field) (lam : ℝ) (u : Field) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) closedStrip
  periodic : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t
  spatial : SpatialC1On u openStrip
  parabolic_m : ParabolicC21On u (leftOpen P.x0)
  parabolic_p : ParabolicC21On u (rightOpen P.x0)
  equation_m : ∀ p ∈ leftOpen P.x0,
    dt u p.1 p.2 - dxx u p.1 p.2 + bm p.1 p.2 * dx u p.1 p.2 + lam * u p.1 p.2 = hm p.1 p.2
  equation_p : ∀ p ∈ rightOpen P.x0,
    dt u p.1 p.2 - dxx u p.1 p.2 + bp p.1 p.2 * dx u p.1 p.2 + lam * u p.1 p.2 = hp p.1 p.2
  boundary_m : ∀ t, u (-1) t = P.um t
  boundary_p : ∀ t, u 1 t = P.up t

def GradEstimate (P : EquationData) (bm bp hm hp : Field) (Bdr lam : ℝ) (u : Field) : Prop :=
  stripSupNorm (dx u) openStrip ≤
    stripSupNorm (affineLiftDx P) closedStrip +
      stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr)

structure D2Target : Prop where
  solve_unique : ∀ (P : EquationData) (bm bp hm hp : Field) (Bdr lam : ℝ),
    LinData P bm bp hm hp Bdr → 0 < lam → 2 * Bdr ≤ Real.sqrt lam →
    ∃ u : Field,
      LinPeriodic P bm bp hm hp lam u ∧
      GradEstimate P bm bp hm hp Bdr lam u ∧
      ∀ w : Field, LinPeriodic P bm bp hm hp lam w →
        Set.EqOn (Function.uncurry w) (Function.uncurry u) closedStrip

def Trapped (a u b : Field) : Prop :=
  ∀ p ∈ closedStrip, a p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ b p.1 p.2

structure SideSmoothInputs (P : EquationData) (E ε : ℝ) : Prop where
  geometry : PhysicalGeometry P
  eps_pos : 0 < ε
  eps_le : ε ≤ E
  x0_c1 : ContDiff ℝ 1 P.x0
  um_c2 : ContDiff ℝ 2 P.um
  up_c2 : ContDiff ℝ 2 P.up
  um_periodic : ∀ t, P.um (t + P.T) = P.um t
  up_periodic : ∀ t, P.up (t + P.T) = P.up t
  Am_c1 : ContDiffOn ℝ 1 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0))
  fm_c1 : ContDiffOn ℝ 1 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0))
  Ap_c1 : ContDiffOn ℝ 1 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0))
  fp_c1 : ContDiffOn ℝ 1 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0))
  Am_per : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0)
  fm_per : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0)
  Ap_per : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0)
  fp_per : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0)

structure D3Target : Prop where
  periodic_exists_trapped : ∀ (P : EquationData) (E ε : ℝ) (α β : Field),
    SideSmoothInputs P E ε →
    OrderedBarrierPair P ε α β →
    BarrierGradientBound P α β →
    ∃ u : Field, PeriodicSolution P ε u ∧ Trapped α u β

end Rev129PeriodicTransmission
