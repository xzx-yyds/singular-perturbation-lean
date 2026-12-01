import SingularPerturbation.SecondOrder.Rev128SecMassAE
import SingularPerturbation.SecondOrder.Rev128SecP1Parts
import SingularPerturbation.SecondOrder.Rev128SecU1C2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem Qm_zero_eq (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Qm 0 t = p₀ t - φm (P.x0 t) t := by
  have hind := (Q0cand_identify i q 0 t).1 le_rfl
  have hb := Q0cand_boundary i .minus t (p₀ t) (i.tr.in_interval t).1 (i.tr.in_interval t).2
  rw [← hind, hb]
  simp only [outer]
theorem Qp_zero_eq (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Qp 0 t = p₀ t - φp (P.x0 t) t := by
  have hind := (Q0cand_identify i q 0 t).2 le_rfl
  have hb := Q0cand_boundary i .plus t (p₀ t) (i.tr.in_interval t).1 (i.tr.in_interval t).2
  rw [← hind, hb]
  simp only [outer]
theorem levelDen_c2_of_parts (P : EquationData) (φm φp Qm Qp : Field)
    (hap : ContDiff ℝ 2 (fun t => layerA P.Ap P.x0 φp Qp 0 t))
    (ham : ContDiff ℝ 2 (fun t => layerA P.Am P.x0 φm Qm 0 t)) :
    ContDiff ℝ 2 (levelDen P φm φp Qm Qp) := by
  have h : levelDen P φm φp Qm Qp
      = fun t => layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t := rfl
  rw [h]
  exact hap.sub ham
theorem levelNum_c2_of_parts (P : EquationData) (E : ℝ) (φm φp Qm Qp : Field)
    (htsm : ContDiff ℝ 2 (fun t => traceS P.Am P.fm P.x0 φm t))
    (htsp : ContDiff ℝ 2 (fun t => traceS P.Ap P.fp P.x0 φp t))
    (hap : ContDiff ℝ 2 (fun t => layerA P.Ap P.x0 φp Qp 0 t))
    (ham : ContDiff ℝ 2 (fun t => layerA P.Am P.x0 φm Qm 0 t))
    (hvm : ContDiff ℝ 2 (fun t => Vm P E φm t))
    (hvp : ContDiff ℝ 2 (fun t => Vp P E φp t))
    (hmm : ContDiff ℝ 2 (fun t => massM (Hm P E φm Qm) t))
    (hmp : ContDiff ℝ 2 (fun t => massP (Hp P E φp Qp) t)) :
    ContDiff ℝ 2 (levelNum P E φm φp Qm Qp) := by
  have h : levelNum P E φm φp Qm Qp
      = fun t => traceS P.Am P.fm P.x0 φm t - traceS P.Ap P.fp P.x0 φp t
          + layerA P.Ap P.x0 φp Qp 0 t * Vp P E φp t
          - layerA P.Am P.x0 φm Qm 0 t * Vm P E φm t
          + massM (Hm P E φm Qm) t + massP (Hp P E φp Qp) t := rfl
  rw [h]
  exact ((((htsm.sub htsp).add (hap.mul hvp)).sub (ham.mul hvm)).add hmm).add hmp
theorem p1_c2_of_masses (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp)
    (hmm : ContDiff ℝ 2 (fun t => massM (Hm P E φm Qm) t))
    (hmp : ContDiff ℝ 2 (fun t => massP (Hp P E φp Qp) t))
    (hne : ∀ t, levelDen P φm φp Qm Qp t ≠ 0) :
    ContDiff ℝ 2 (p1 P φm φp Qm Qp E) := by
  have htube : ∀ t, φm (P.x0 t) t < p₀ t ∧ p₀ t < φp (P.x0 t) t := fun t => i.tr.in_interval t
  refine p1_c2_of_parts P E φm φp Qm Qp ?_ ?_ hne
  · exact levelNum_c2_of_parts P E φm φp Qm Qp
      (traceS_contDiff_minus i) (traceS_contDiff_plus i)
      (layerA_zero_contDiff_plus (p₀ := p₀) i (Qp_zero_eq i q) htube)
      (layerA_zero_contDiff_minus (p₀ := p₀) i (Qm_zero_eq i q) htube)
      (Vm_contDiff_two i) (Vp_contDiff_two i) hmm hmp
  · exact levelDen_c2_of_parts P φm φp Qm Qp
      (layerA_zero_contDiff_plus (p₀ := p₀) i (Qp_zero_eq i q) htube)
      (layerA_zero_contDiff_minus (p₀ := p₀) i (Qm_zero_eq i q) htube)
end Rev128SecondOrderBarrier
