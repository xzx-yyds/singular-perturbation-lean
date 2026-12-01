import SingularPerturbation.Archive.Matching

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.JointCThree
namespace DiplomPhysical.Pullback.ProtoR7
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
def R7Statement (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ (_i : Inputs P φm φp p₀ E),
    ∃ Dm Dp : ℝ → ℝ, ∃ C > 0, ∀ t,
      HasDerivAt (fun s => Vm P E φm s) (Dm t) t ∧
      HasDerivAt (fun s => Vp P E φp s) (Dp t) t ∧
      |Dm t| ≤ C ∧ |Dp t| ≤ C
end DiplomPhysical.Pullback.ProtoR7
