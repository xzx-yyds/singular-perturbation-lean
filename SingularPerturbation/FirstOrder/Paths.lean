import SingularPerturbation.FirstOrder.Outer
import SingularPerturbation.FirstOrder.Strip

open Set Filter
open scoped Topology
open DiplomPhysical.Pullback.JointVariation DiplomPhysical.Pullback.FirstMatch DiplomPhysical.FiniteInterval ParameterDerivativeContract
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem x_limit (P : EquationData) (t ξ : ℝ) :
    Tendsto (fun s : ℝ => P.x0 t + s*ξ) (𝓝[>] 0) (𝓝 (P.x0 t)) := by
  have h : ContinuousAt (fun s : ℝ => P.x0 t + s*ξ) 0 := by fun_prop
  simpa using h.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
theorem eventually_strict (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, P.x0 t + s*ξ ∈ Ioo (-1) (P.x0 t) := by
  have h := (x_limit P t ξ).eventually (Ioi_mem_nhds (i.h.geometry.interface_inside t).1)
  filter_upwards [h, self_mem_nhdsWithin] with s hl hs
  have hn := mul_neg_of_pos_of_neg (show 0 < s from hs) hξ
  exact ⟨hl, by linarith⟩
theorem physical_limit (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => (P.x0 t + s*ξ,t)) (𝓝[>] 0) (𝓝[leftClosed P.x0] (P.x0 t,t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(x_limit P t ξ).prodMk_nhds tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_strict i t hξ] with s hs
  exact ⟨hs.1.le,hs.2.le⟩
theorem strip_location_limit (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => (1+s*ξ/(P.x0 t+1),t)) (𝓝[>] 0) (𝓝[strip] (1,t)) := by
  have h : ContinuousAt (fun s : ℝ => (1+s*ξ/(P.x0 t+1),t)) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (h.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto, ?_⟩
  have hd : 0 < P.x0 t+1 := by linarith [(i.h.geometry.interface_inside t).1]
  filter_upwards [eventually_strict i t hξ] with s hs
  refine ⟨⟨?_,?_⟩,trivial⟩
  · have := (le_div_iff₀ hd).mpr (show (-1)*(P.x0 t+1) ≤ s*ξ by linarith [hs.1]); linarith
  · have := div_nonpos_of_nonpos_of_nonneg (show s*ξ ≤ 0 by linarith [hs.2]) hd.le; linarith
end DiplomPhysical.Pullback.Ut2Probe
