import SingularPerturbation.FirstOrder.Limits
import SingularPerturbation.FirstOrder.R22Both

open Set Filter Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.ProtoR22 DiplomPhysical.Pullback.ProtoR23 DiplomPhysical.Pullback.ProtoR57
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Ut2_left_limit (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (𝓝[>] 0) (𝓝 (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t,t) (deriv P.x0 t,1) + deriv (Qm ξ) t)) := by
  have hQ0 := Q0_fixed_time_left i q hξ.le t
  obtain ⟨_, _, _, _, hq1⟩ := a1_half_axes_prototype i q
  obtain ⟨d1, h1, _⟩ := (hq1 t).1 ξ hξ.le
  have h1' : HasDerivAt (fun τ => QlayM P φm φp Qm Qp E 1 ξ τ) d1 t := h1
  have hS : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hT := ((outer_deriv_limit i t hξ).add_const (deriv (Qm ξ) t)).add (hS.mul ((strip_deriv_limit i t hξ).add_const d1))
  simp only [zero_mul, add_zero] at hT
  apply hT.congr'
  filter_upwards [eventually_strict i t hξ] with s hs
  have ho := (outer_path i hs).differentiableAt.hasDerivAt
  have hr := (strip_path i hs).differentiableAt.hasDerivAt
  have H := (ho.add hQ0).add ((hr.add h1').const_mul s)
  symm
  unfold Ut2
  have he : (fun τ => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ s) =
      (fun τ => (φm (P.x0 τ+s*ξ) τ + Qm ξ τ) + s * (regM P φm E (P.x0 τ+s*ξ) τ + QlayM P φm φp Qm Qp E 1 ξ τ)) := by
    funext τ
    simp [UintFun, Finset.sum_range_succ, ubarM, QlayM]
  rw [he]
  exact H.deriv
theorem sUt2_left_tendsto_zero (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => s * Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) (𝓝[>] 0) (𝓝 0) := by
  have hS : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul] using hS.mul (Ut2_left_limit i q t hξ)
end DiplomPhysical.Pullback.Ut2Probe
