import SingularPerturbation.FirstOrder.Rev125BothSidesResidual

open Set DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23

example {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (sm : Rev15.StrictSideMargin P φm φp) :
    ∃ e₀ > 0, e₀ ≤ E ∧ ∃ C > 0, ∀ e, 0 < e → e ≤ e₀ → ∀ t x, x ∈ Ioo (P.x0 t) 1 →
        |Diplom.ResidualSide P.Ap P.fp
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) e x t| ≤ C * e := by
  obtain ⟨e₀, hp, hE, C, hC, both⟩ := Rev125BothSidesResidual.both_sides_residual_uniform_bound i q sm
  exact ⟨e₀, hp, hE, C, hC, fun e he hle t => (both e he hle t).2⟩
