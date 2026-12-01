import SingularPerturbation.SecondOrder.Rev128SecMuPos
import SingularPerturbation.SecondOrder.Rev128SecQ0Barrier
import SingularPerturbation.SecondOrder.Rev128SecQ0Reg

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem muSol_contDiffOn_one (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (muSol P φm φp E side)) strip := by
  obtain ⟨hA1, hW1, -⟩ := frozen_triple_c1 i side
  exact sol_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := muSource P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    hA1 hW1 (muSource_contDiffOn_one i side) (u1A_ne i side)
    (i.toInputs.hx.of_le (by norm_num))
theorem chart_interface (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    (P.x0 t - outerEndpoint side) / (P.x0 t - outerEndpoint side) = 1 :=
  div_self (x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t)
theorem muSide_interface_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    muSide P φm φp E side (P.x0 t) t = muSol P φm φp E side 1 t + 1 := by
  have hw := chart_interface i side t
  simp only [muSide, muU, muSol, physical_chart_eq, hw]
theorem muTrace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (fun t => muSide P φm φp E side (P.x0 t) t) := by
  have hsol := muSol_contDiffOn_one i side
  have hcurve : ContDiff ℝ 1 (fun t : ℝ => ((1 : ℝ), t)) := by fun_prop
  have hmem : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => by
    refine ⟨?_, mem_univ t⟩
    simp only [spatialInterval]
    exact ⟨by norm_num, le_rfl⟩
  have hcomp : ContDiff ℝ 1 (fun t => muSol P φm φp E side 1 t) :=
    hsol.comp_contDiff hcurve hmem
  have hfun : (fun t => muSide P φm φp E side (P.x0 t) t)
      = fun t => muSol P φm φp E side 1 t + 1 := by
    funext t
    exact muSide_interface_eq i side t
  rw [hfun]
  exact hcomp.add contDiff_const
theorem hasDerivAt_axis3 {G : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hG : DifferentiableAt ℝ G z) :
    HasDerivAt (fun q : ℝ => G (z.1, (z.2.1, q))) (fderiv ℝ G z (0, (0, 1))) z.2.2 := by
  have hinj : HasDerivAt (fun q : ℝ => (z.1, (z.2.1, q))) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z.2.2 :=
    (hasDerivAt_const z.2.2 z.1).prodMk
      ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
  exact hG.hasFDerivAt.comp_hasDerivAt z.2.2 hinj
theorem familyP_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hF : DifferentiableAt ℝ F z) :
    familyP (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2 = fderiv ℝ F z (0, (0, 1)) := by
  have h := hasDerivAt_axis3 hF
  simpa only [familyP] using h.deriv
theorem familyP_Q0cand_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) =>
      familyP (Q0cand P φm φp side) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  have h3 : ∀ w ∈ layerDomain side ×ˢ parameterDomain p₀ r,
      ContDiffAt ℝ 3 (fun v : ℝ × (ℝ × ℝ) =>
        Q0cand P φm φp side v.1 v.2.1 v.2.2) w := by
    rintro ⟨ξ, t, p⟩ ⟨hξ, hp⟩
    exact Q0cand_contDiffAt i hξ (htube t p hp)
  intro z hz
  have hcd : ContDiffAt ℝ 2 (fun w : ℝ × (ℝ × ℝ) =>
      fderiv ℝ (fun v : ℝ × (ℝ × ℝ) => Q0cand P φm φp side v.1 v.2.1 v.2.2) w
        (0, (0, 1))) z :=
    ((h3 z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := (0, (0 : ℝ), (1 : ℝ))))
  exact hcd.contDiffWithinAt.congr
    (fun w hw => familyP_eq_fderiv ((h3 w hw).differentiableAt (by norm_num)))
    (familyP_eq_fderiv ((h3 z hz).differentiableAt (by norm_num)))
theorem q0cand_regular (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q0cand P φm φp E side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  have hmu : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => muSide P φm φp E side (P.x0 z.2.1) z.2.1)
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    (muTrace_contDiff i side).contDiffOn.comp (by fun_prop) (fun z _ => mem_univ z.2.1)
  have hP : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      familyP (Q0cand P φm φp side) z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    (familyP_Q0cand_contDiffOn i htube side).of_le (by norm_num)
  exact hmu.neg.mul hP
end Rev128SecondOrderBarrier
