import SingularPerturbation.FirstOrder.R63BoundFinal
import SingularPerturbation.FirstOrder.R64SegEndpoints
import SingularPerturbation.FirstOrder.Rev125BothSidesResidual

set_option autoImplicit false
open Set Diplom
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace Rev125ReviewPlan
def CorrectedCenterTarget (P : EquationData)
    (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ)
    (Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : Prop :=
  let U : ℝ → ℝ → ℝ → ℝ := fun x t e =>
    Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t
  let V : ℝ → ℝ → ℝ → ℝ := fun x t e =>
    DiplomPhysical.Pullback.ProtoR30.Un2corr P φm φp Qm Qp E e x t
  ∃ ε₀ > 0, ε₀ < min (1 : ℝ) E ∧ ∃ ρ > 0, ∃ B > 0, ∃ C > 0,
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ t : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1,
        uIcc (U x t ε) (V x t ε) ⊆ Icc (P.stateLo + ρ) (P.stateHi - ρ) ∧
        |V x t ε - U x t ε| ≤ B * ε ^ 2) ∧
      (∀ t : ℝ,
        (∀ x ∈ Ioo (-1 : ℝ) (P.x0 t),
          |Diplom.ResidualSide P.Am P.fm V ε x t| ≤ C * ε) ∧
        (∀ x ∈ Ioo (P.x0 t) (1 : ℝ),
          |Diplom.ResidualSide P.Ap P.fp V ε x t| ≤ C * ε)) ∧
      (∀ t : ℝ,
        |V (-1) t ε - P.um t| ≤ C * ε ^ 2 ∧
        |V 1 t ε - P.up t| ≤ C * ε ^ 2 ∧
        V (P.x0 t) t ε = p₀ t + ε * physicalLevel P E φm φp Qm Qp t ∧
        HasDerivWithinAt (fun x => V x t ε)
          (DiplomPhysical.Pullback.ProtoR27.Wm P φm φp Qm Qp E ε t)
          (Icc (-1 : ℝ) (P.x0 t)) (P.x0 t) ∧
        HasDerivWithinAt (fun x => V x t ε)
          (DiplomPhysical.Pullback.ProtoR27.Wm P φm φp Qm Qp E ε t)
          (Icc (P.x0 t) (1 : ℝ)) (P.x0 t))
end Rev125ReviewPlan
