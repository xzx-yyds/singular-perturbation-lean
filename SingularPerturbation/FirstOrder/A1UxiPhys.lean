import SingularPerturbation.FirstOrder.A1UxiPos
import SingularPerturbation.FirstOrder.R37FullUn2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR37
namespace DiplomPhysical.Pullback.A1UxiPhys
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_eq_Un2_comp {s ξ' t : ℝ} (hs : 0 < s) (hξ' : ξ' < 0) :
    UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s
      = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ') t := by
  have hlt : P.x0 t + s * ξ' < P.x0 t := by
    nlinarith [mul_neg_of_pos_of_neg hs hξ']
  have harg : (P.x0 t + s * ξ' - P.x0 t) / s = ξ' := by
    rw [add_sub_cancel_left]
    field_simp
  simp only [Diplom.Un2, hlt, ite_true]
  rw [Diplom.PaperUint_apply _ _ _ _ (ne_of_gt hs), harg]
theorem Uxi_eq_smul_deriv_Un2 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = s * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t)
          (P.x0 t + s * ξ) := by
  unfold Uxi

  have heq : (fun ξ' => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s)
      =ᶠ[𝓝 ξ] (fun ξ' => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ') t) := by
    filter_upwards [Iio_mem_nhds hξ] with ξ' hξ'
    exact UintFun_eq_Un2_comp (P := P) (φm := φm) (φp := φp) (Qm := Qm)
      (Qp := Qp) (E := E) (s := s) (ξ' := ξ') (t := t) hs hξ'
  rw [heq.deriv_eq]

  have hG : DifferentiableAt ℝ (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t) (P.x0 t + s * ξ) :=
    (Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hs hx).differentiableAt
  have hinner : DifferentiableAt ℝ (fun ξ' : ℝ => P.x0 t + s * ξ') ξ := by
    fun_prop
  have hinner' : HasDerivAt (fun ξ' : ℝ => P.x0 t + s * ξ') s ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul s).const_add (P.x0 t)
  have hchain := hG.hasDerivAt.comp ξ hinner'
  change deriv ((fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t)
        ∘ (fun ξ' : ℝ => P.x0 t + s * ξ')) ξ
      = s * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t) (P.x0 t + s * ξ)
  rw [hchain.deriv]
  ring
end DiplomPhysical.Pullback.A1UxiPhys
