import SingularPerturbation.FirstOrder.R22Both

open DiplomPhysical DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR22
namespace A1Review
theorem timed_pair {P : EquationData} {m p Q R : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {E : ℝ}
    (i : Inputs P m p z E) (q : Fixed P m p z Q R) :
    let Yminus := leftY (layerA P.Am P.x0 m Q) (Hm P E m Q) (fun t => physicalLevel P E m p Q R t - Vm P E m t)
    let Yplus := outwardY (layerA P.Ap P.x0 p R) (Hp P E p R) (fun t => physicalLevel P E m p Q R t - Vp P E p t)
    ∃ Dm Dp : ℝ → ℝ → ℝ, ∃ C > 0, ∃ k > 0, ∀ t : ℝ,
      (∀ x ≤ 0, HasDerivAt (Yminus x) (Dm x t) t ∧ |Dm x t| ≤ C * Real.exp (-k * |x|)) ∧
      (∀ x ≥ 0, HasDerivAt (Yplus x) (Dp x t) t ∧ |Dp x t| ≤ C * Real.exp (-k * |x|)) := by
  intro Ym Yp
  obtain ⟨C,hC,k,hk,h⟩ := a1_half_axes_prototype i q
  refine ⟨fun x => deriv (Ym x),fun x => deriv (Yp x),C,hC,k,hk,?_⟩
  intro t
  constructor
  · intro x hx
    obtain ⟨d,hd,bd⟩ := (h t).1 x hx
    change HasDerivAt (Ym x) (deriv (Ym x) t) t ∧ |deriv (Ym x) t| ≤ C * Real.exp (-k * |x|)
    have h' : HasDerivAt (Ym x) d t := hd
    rw [h'.deriv]
    exact ⟨h', bd⟩
  · intro x hx
    obtain ⟨d,hd,bd⟩ := (h t).2 x hx
    change HasDerivAt (Yp x) (deriv (Yp x) t) t ∧ |deriv (Yp x) t| ≤ C * Real.exp (-k * |x|)
    have h' : HasDerivAt (Yp x) d t := hd
    rw [h'.deriv]
    exact ⟨h', bd⟩
end A1Review
