import SingularPerturbation.FirstOrder.R10Scalar

open Set Filter
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR10
namespace DiplomPhysical.Pullback.ProtoR10Gap
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem left_zero_continuous_periodic (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    Continuous (fun t => layerA P.Am P.x0 φm Qm 0 t) ∧
    Function.Periodic (fun t => layerA P.Am P.x0 φm Qm 0 t) P.T := by
  have hf := (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff
  refine ⟨hf.cont.comp_continuous (continuous_const.prodMk continuous_id)
    (fun t => ⟨by simp, trivial⟩), hf.per 0 (by simp)⟩
theorem right_zero_continuous_periodic (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    Continuous (fun t => layerA P.Ap P.x0 φp Qp 0 t) ∧
    Function.Periodic (fun t => layerA P.Ap P.x0 φp Qp 0 t) P.T := by
  have hf := (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff
  refine ⟨hf.cont.comp_continuous (continuous_const.prodMk continuous_id)
    (fun t => ⟨by simp, trivial⟩), hf.per 0 (by simp)⟩
theorem r10_physical (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ δ > 0, ∀ t,
      layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t ≤ -δ := by
  obtain ⟨hcM, hpM⟩ := left_zero_continuous_periodic i q
  obtain ⟨hcP, hpP⟩ := right_zero_continuous_periodic i q
  exact exists_neg_gap i.h.geometry.period_pos (hcP.sub hcM) (hpP.sub hpM)
    (fun t => (negative_denominator i q t).2)
end DiplomPhysical.Pullback.ProtoR10Gap
