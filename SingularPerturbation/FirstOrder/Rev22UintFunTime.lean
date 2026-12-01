import SingularPerturbation.FirstOrder.A1RightBase
import SingularPerturbation.FirstOrder.R22Both
import SingularPerturbation.FirstOrder.Rev19TimeDeriv

open Set
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev22
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_time_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ : ℝ} (hξ : 0 < ξ) {ε t : ℝ} (hε : 0 < ε)
    (hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    ∃ dQ : ℝ, HasDerivAt
      (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε)
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0)
            (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
          + deriv (fun s => Qp ξ s) t
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1) + dQ)) t := by
  obtain ⟨C, hC, lam, hlam, hfin⟩ := DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨dQ, hdQ, -⟩ := (hfin t).2 ξ hξ.le
  have hdQ' : HasDerivAt (fun τ => QlayP P φm φp Qm Qp E 1 ξ τ) dQ t := hdQ
  have hL := DiplomPhysical.Pullback.Rev19.zero_slot_time_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hξ hi
  have hS := DiplomPhysical.Pullback.A1RightTime.strip_path_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hε hξ hi
  refine ⟨dQ, ?_⟩

  have hfun : (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε)
      = (fun τ => (φp (P.x0 τ + ε * ξ) τ + Qp ξ τ)
          + ε * (regP P φp E (P.x0 τ + ε * ξ) τ + QlayP P φm φp Qm Qp E 1 ξ τ)) := by
    funext τ
    exact DiplomPhysical.Pullback.A1RightBase.UintFun_actual_expand_right (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q τ ε
  rw [hfun]
  refine hL.add ?_
  simpa only [Pi.add_apply, Pi.mul_apply] using (hS.add hdQ').const_mul ε
end DiplomPhysical.Pullback.Rev22
