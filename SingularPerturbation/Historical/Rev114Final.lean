import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev112BGroup
import SingularPerturbation.FirstOrder.Rev113DeltaCoeff
import SingularPerturbation.FirstOrder.Rev91V1
import SingularPerturbation.FirstOrder.Rev97OuterHessian

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.Rev98JcCompare
namespace DiplomPhysical.Pullback.Rev114
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
lemma five_abs_le (T1 T2 T3 T4 T5 C1 C2 C3 C4 C5 s : ℝ)
    (h1 : |T1| ≤ C1 * s ^ 2) (h2 : |T2| ≤ C2 * s ^ 2)
    (h3 : |T3| ≤ C3 * s ^ 2) (h4 : |T4| ≤ C4 * s ^ 2)
    (h5 : |T5| ≤ C5 * s ^ 2) :
    |T1 - T2 - T3 - T4 - T5| ≤ (C1 + C2 + C3 + C4 + C5) * s ^ 2 := by
  have h12 : |T1 - T2| ≤ |T1| + |T2| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le T1 (-T2)
  have h123 : |T1 - T2 - T3| ≤ |T1 - T2| + |T3| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (T1 - T2) (-T3)
  have h1234 : |T1 - T2 - T3 - T4| ≤ |T1 - T2 - T3| + |T4| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (T1 - T2 - T3) (-T4)
  have h12345 : |T1 - T2 - T3 - T4 - T5| ≤ |T1 - T2 - T3 - T4| + |T5| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (T1 - T2 - T3 - T4) (-T5)
  have hsum : |T1 - T2 - T3 - T4 - T5| ≤ |T1| + |T2| + |T3| + |T4| + |T5| := by linarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  nlinarith [h1, h2, h3, h4, h5, hsum, hs2]
end DiplomPhysical.Pullback.Rev114
