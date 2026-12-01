import SingularPerturbation.SecondOrder.Rev128SecQ1PlusData

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem layerA_bound_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t z, 0 ≤ z →
      |DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t| ≤ A := by
  obtain ⟨A, hA, hbound⟩ := (DiplomPhysical.Pullback.FirstMatch.right_facts i.toInputs qf).bound
  exact ⟨A, hA, fun t z hz => hbound t z hz⟩
theorem layerA_dx_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : 0 ≤ z) :
    HasDerivWithinAt (fun w => DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp w t)
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t)
      (Ici 0) z :=
  (DiplomPhysical.Pullback.FirstMatch.right_facts i.toInputs qf).dx t z hz
theorem familyXi_Q0_p0_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : 0 ≤ z) :
    familyXi (Ici 0) (Q0cand P φm φp .plus) z t (p₀ t) = deriv (fun w => Qp w t) z := by
  have hEq : ∀ w ∈ Ici (0 : ℝ), Q0cand P φm φp .plus w t (p₀ t) = Qp w t := by
    intro w hw
    exact (Q0cand_identify i qf w t).2 hw
  have h1 : derivWithin (fun w => Q0cand P φm φp .plus w t (p₀ t)) (Ici 0) z
      = derivWithin (fun w => Qp w t) (Ici 0) z := derivWithin_congr hEq (hEq z hz)
  have h2 : derivWithin (fun w => Qp w t) (Ici 0) z = deriv (fun w => Qp w t) z := by
    rw [derivWithin_Ici_eq_of_hasDerivAt hz ((qf.R t).first_integral z hz)]
    exact ((qf.R t).first_integral z hz).deriv.symm
  simp only [familyXi]
  exact h1.trans h2
theorem pDeriv_Q0_jet_p0_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : 0 ≤ z) :
    HasDerivWithinAt (fun w => familyP (Q0cand P φm φp .plus) w t (p₀ t))
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
        * familyP (Q0cand P φm φp .plus) z t (p₀ t)) (Ici 0) z := by
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have h := pDeriv_Q0_hasDerivWithin_plus i t hp₀ hz
  have hcoef : P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus z t (p₀ t)) (P.x0 t) t 0
      = DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t := by
    have h1 := (Q0cand_identify i qf z t).2 hz
    simp only [DiplomPhysical.Pullback.FirstMatch.layerA, h1]
  rw [hcoef] at h
  exact h
end Rev128SecondOrderBarrier
