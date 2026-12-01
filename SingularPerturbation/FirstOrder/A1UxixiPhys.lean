import SingularPerturbation.FirstOrder.A1UxiPhys
import SingularPerturbation.FirstOrder.R49RegPiece

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.A1UxiPhys
namespace DiplomPhysical.Pullback.A1UxixiPhys
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Uxixi_eq_smul_sq_deriv2_Un2 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hx : P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = s ^ 2 * deriv (fun y => Diplom.Ux (fun x t ε => Diplom.Un2 (ubarM P φm E)
          (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          s y t) (P.x0 t + s * ξ) := by
  unfold Uxixi

  have heq : (fun ξ' => deriv (fun ξ'' => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E)
        1 P.x0 ξ'' t s) ξ')
      =ᶠ[𝓝 ξ] (fun ξ' => s * Diplom.Ux (fun x t ε => Diplom.Un2 (ubarM P φm E)
          (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          s (P.x0 t + s * ξ') t) := by
    have hcont : ContinuousAt (fun ξ' : ℝ => P.x0 t + s * ξ') ξ := by fun_prop
    filter_upwards [Iio_mem_nhds hξ, hcont.eventually (Ioo_mem_nhds hx.1 hx.2)] with ξ' hξ' hx'
    exact Uxi_eq_smul_deriv_Un2 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hs hξ' hx'
  rw [heq.deriv_eq]

  have hUx : DifferentiableAt ℝ (fun y => Diplom.Ux (fun x t ε => Diplom.Un2
      (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E)
      1 P.x0 ε x t) s y t) (P.x0 t + s * ξ) :=
    (hUxx_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hs hx).differentiableAt
  have hinner' : HasDerivAt (fun ξ' : ℝ => P.x0 t + s * ξ') s ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul s).const_add (P.x0 t)
  have hchain := ((hUx.hasDerivAt.const_mul s)).comp ξ hinner'
  change deriv ((fun y => s * Diplom.Ux (fun x t ε => Diplom.Un2 (ubarM P φm E)
      (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      s y t) ∘ (fun ξ' : ℝ => P.x0 t + s * ξ')) ξ
      = s ^ 2 * deriv (fun y => Diplom.Ux (fun x t ε => Diplom.Un2 (ubarM P φm E)
          (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          s y t) (P.x0 t + s * ξ)
  rw [hchain.deriv]
  ring
end DiplomPhysical.Pullback.A1UxixiPhys
