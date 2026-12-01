import SingularPerturbation.SecondOrder.Rev128SecRightPhysical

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
noncomputable def dOneP (P : EquationData) (φm φp : Field) (E : ℝ) : ℝ → ℝ :=
  fun t => -regular1 P φm φp E .plus (P.x0 t) t
theorem dOneP_eq (P : EquationData) (φm φp : Field) (E : ℝ) :
    dOneP P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) := rfl
noncomputable def Q1coefR (P : EquationData) (φm φp : Field) (q q' : ℝ) (p : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp
    (fun ξ t => Qcl P φm φp q q' .plus ξ t p)
noncomputable def Q1coefXR (P : EquationData) (φm φp : Field) (q q' : ℝ) (p : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp
    (fun ξ t => Qcl P φm φp q q' .plus ξ t p)
noncomputable def Q1R (P : EquationData) (φm φp : Field) (q q' : ℝ) (E : ℝ) (p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ t => DiplomPhysical.Pullback.HalfLineResponse.outwardY
    (Q1coefR P φm φp q q' p) (HfamP P φm φp q q' E p) (dOneP P φm φp E) ξ t
theorem dOneP_continuous (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    Continuous (dOneP P φm φp E) := by
  have h := (sideFacts_plus i hq hq' hgap p).cv
  have heq : dOneP P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) := rfl
  rw [heq]
  exact h.neg
theorem dOneP_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    Function.Periodic (dOneP P φm φp E) P.T := by
  have h := (sideFacts_plus i hq hq' hgap p).pv
  have heq : dOneP P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) := rfl
  rw [heq]
  intro t
  simp only [h t]
theorem Q1R_jets (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ContinuousOn (Function.uncurry (Q1R P φm φp q q' E p)) halfStrip ∧
      ContinuousOn (Function.uncurry (fun ξ t =>
        DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' p)
          (HfamP P φm φp q q' E p) (dOneP P φm φp E) ξ t)) halfStrip ∧
      (∀ ξ ≥ 0, Function.Periodic ((Q1R P φm φp q q' E p) ξ) P.T ∧
        Function.Periodic (fun t => DiplomPhysical.Pullback.HalfLineResponse.outwardV
          (Q1coefR P φm φp q q' p) (HfamP P φm φp q q' E p) (dOneP P φm φp E) ξ t) P.T) ∧
      (∀ t, (Q1R P φm φp q q' E p) 0 t = dOneP P φm φp E t) ∧
      (∀ t ξ, 0 ≤ ξ → HasDerivWithinAt (fun z => (Q1R P φm φp q q' E p) z t)
        (DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' p)
          (HfamP P φm φp q q' E p) (dOneP P φm φp E) ξ t) (Ici 0) ξ) := by
  have h := sideFacts_plus i hq hq' hgap p
  have := DiplomPhysical.Pullback.HalfLineResponse.outward_jet h.coeff.cont h.rhs.cont
    (dOneP_continuous i hq hq' hgap p) h.coeff.per h.rhs.per (dOneP_periodic i hq hq' hgap p)
    h.dx hk hbd
  refine ⟨this.1, this.2.1, this.2.2.1, fun t => (this.2.2.2.1 t).1, fun t ξ hξ => (this.2.2.2.2 t ξ hξ).1⟩
theorem Q1R_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    DiplomPhysical.Pullback.FirstMatch.Field (Ici 0) P.T (Q1R P φm φp q q' E p) := by
  obtain ⟨h1, -, h3, -, -⟩ := Q1R_jets i hq hq' hgap p _hC hk hbd
  exact ⟨h1, fun ξ hξ => (h3 ξ hξ).1⟩
theorem Q1R_value (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∀ t, Q1R P φm φp q q' E p 0 t = -regular1 P φm φp E .plus (P.x0 t) t := by
  obtain ⟨-, -, -, h4, -⟩ := Q1R_jets i hq hq' hgap p _hC hk hbd
  intro t
  rw [h4 t]
  rfl
theorem Q1R_equation (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∀ t ξ, 0 ≤ ξ → layerOp (Ici 0) (Q1coefR P φm φp q q' p) (Q1coefXR P φm φp q q' p)
      (fun ξ t => Q1R P φm φp q q' E p ξ t) ξ t
        = HfamP P φm φp q q' E p ξ t := by
  have h := sideFacts_plus i hq hq' hgap p
  exact outwardY_layerOp h.coeff.cont h.rhs.cont (dOneP_continuous i hq hq' hgap p) h.coeff.per
    h.rhs.per (dOneP_periodic i hq hq' hgap p) h.dx hk hbd
end Rev128SecondOrderBarrier
