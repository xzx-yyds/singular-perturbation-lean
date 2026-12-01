import SingularPerturbation.Archive.Matching

open DiplomPhysical DiplomPhysical.Pullback.FirstMatch

example {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) :
    ∃ Qm Qp, Fixed P φm φp p₀ Qm Qp ∧
      ∃ z Ym Yp Wm Wp, PhysicalMatched P E φm φp Qm Qp z Ym Yp Wm Wp := by
  obtain ⟨Qm, Qp, fixed, z, Ym, Yp, Wm, Wp, matched⟩ := physical_first_order i
  exact ⟨Qm, Qp, fixed, z, Ym, Yp, Wm, Wp, matched⟩
