import SingularPerturbation.FirstOrder.Rev15FarNear

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointCThree
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
def leftPeriodSet (P : EquationData) : Set (ℝ × ℝ) :=
  (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) ∩ {p : ℝ × ℝ | p.1 ≤ P.x0 p.2}
def rightPeriodSet (P : EquationData) : Set (ℝ × ℝ) :=
  (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) ∩ {p : ℝ × ℝ | P.x0 p.2 ≤ p.1}
theorem leftPeriodSet_isCompact (i : Inputs P φm φp p₀ E) : IsCompact (leftPeriodSet P) := by
  have hrect : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ≤ P.x0 p.2} :=
    isClosed_le continuous_fst (i.h.geometry.interface_continuous.comp continuous_snd)
  exact hrect.inter_right hclosed
theorem rightPeriodSet_isCompact (i : Inputs P φm φp p₀ E) : IsCompact (rightPeriodSet P) := by
  have hrect : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {p : ℝ × ℝ | P.x0 p.2 ≤ p.1} :=
    isClosed_le (i.h.geometry.interface_continuous.comp continuous_snd) continuous_fst
  exact hrect.inter_right hclosed
theorem leftPeriodSet_subset_closed (P : EquationData) {p : ℝ × ℝ}
    (hp : p ∈ leftPeriodSet P) : p ∈ leftClosed P.x0 := by
  obtain ⟨⟨hx1, -⟩, hx2⟩ := hp
  exact ⟨hx1.1, hx2⟩
theorem rightPeriodSet_subset_closed (P : EquationData) {p : ℝ × ℝ}
    (hp : p ∈ rightPeriodSet P) : p ∈ rightClosed P.x0 := by
  obtain ⟨⟨hx1, -⟩, hx2⟩ := hp
  exact ⟨hx2, hx1.2⟩
theorem left_uniform_modulus_period (i : Inputs P φm φp p₀ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x y : ℝ,
      (x, t) ∈ leftPeriodSet P → (y, t) ∈ leftPeriodSet P →
      |x - y| ≤ δ → |φm x t - φm y t| ≤ η := by
  have h3 := JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hcont : ContinuousOn (fun p : ℝ × ℝ => φm p.1 p.2) (leftPeriodSet P) :=
    h3.continuousOn.mono (fun p hp => leftPeriodSet_subset_closed P hp)
  obtain ⟨δ, hδ, hδmod⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((leftPeriodSet_isCompact (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
        |>.uniformContinuousOn_of_continuous hcont) η hη
  refine ⟨δ / 2, by linarith, ?_⟩
  intro t ht x y hx hy hxy
  have hdist : dist (x, t) (y, t) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
    linarith
  have h := hδmod (x, t) hx (y, t) hy hdist
  rw [Real.dist_eq] at h
  exact le_of_lt h
theorem right_uniform_modulus_period (i : Inputs P φm φp p₀ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x y : ℝ,
      (x, t) ∈ rightPeriodSet P → (y, t) ∈ rightPeriodSet P →
      |x - y| ≤ δ → |φp x t - φp y t| ≤ η := by
  have h3 := JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hcont : ContinuousOn (fun p : ℝ × ℝ => φp p.1 p.2) (rightPeriodSet P) :=
    h3.continuousOn.mono (fun p hp => rightPeriodSet_subset_closed P hp)
  obtain ⟨δ, hδ, hδmod⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((rightPeriodSet_isCompact (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
        |>.uniformContinuousOn_of_continuous hcont) η hη
  refine ⟨δ / 2, by linarith, ?_⟩
  intro t ht x y hx hy hxy
  have hdist : dist (x, t) (y, t) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
    linarith
  have h := hδmod (x, t) hx (y, t) hy hdist
  rw [Real.dist_eq] at h
  exact le_of_lt h
end DiplomPhysical.Pullback.Rev15
