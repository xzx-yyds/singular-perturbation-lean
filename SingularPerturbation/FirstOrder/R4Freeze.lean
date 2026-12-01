import SingularPerturbation.Archive.Matching

open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.JointCThree
open MeasureTheory
namespace DiplomPhysical.Pullback.ProtoR4
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def mixedLevel (A : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (φ Q : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  let e : ℝ := φ (x₀ t) t
  let u : ℝ := e + Q ξ t
  let A₂ : ℝ → ℝ → ℝ := fun v z => A v (x₀ z) z 0
  A₂ u t * deriv (Q ξ) t + (A₂ u t - A₂ e t) * deriv (fun z => φ (x₀ z) z) t
    + ∫ v in e..u, deriv (fun z => A₂ v z) t
def R4Statement (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp),
    ∃ C > 0, ∃ κ > 0, ∀ t,
      (∀ ξ, ξ ≤ 0 →
        HasDerivAt (fun s => deriv (fun z => Qm z s) ξ)
            (mixedLevel P.Am P.x0 φm Qm ξ t) t ∧
          |mixedLevel P.Am P.x0 φm Qm ξ t| ≤ C * Real.exp (-κ * |ξ|)) ∧
      (∀ ξ, 0 ≤ ξ →
        HasDerivAt (fun s => deriv (fun z => Qp z s) ξ)
            (mixedLevel P.Ap P.x0 φp Qp ξ t) t ∧
          |mixedLevel P.Ap P.x0 φp Qp ξ t| ≤ C * Real.exp (-κ * |ξ|))
end DiplomPhysical.Pullback.ProtoR4
