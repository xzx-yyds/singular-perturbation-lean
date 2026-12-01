import SingularPerturbation.FirstOrder.Paths

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.JointCThree DiplomPhysical.Pullback.SideJets DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.ProtoR23 DiplomPhysical.Pullback.ProtoR7 DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.FiniteInterval ParameterDerivativeContract
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outer_deriv_limit (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => deriv (fun τ => φm (P.x0 τ+s*ξ) τ) t) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t,t) (deriv P.x0 t,1))) := by
  have h3 := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hu := uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hD := (direction_smooth (n := 2) hu h3 (deriv P.x0 t,1)).continuousOn
  have hp : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have h := (hD _ hp).tendsto.comp (physical_limit i t hξ)
  apply h.congr'
  filter_upwards [eventually_strict i t hξ] with s hs
  exact (outer_path i hs).deriv.symm
theorem strip_deriv_limit (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => deriv (fun τ => regM P φm E (P.x0 τ+s*ξ) τ) t) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ (V P E φm) strip (1,t) (0,1))) := by
  have hC : ContDiffOn ℝ 1 (V P E φm) strip :=
    variation_c1 0 (left_alpha_beta_c1' i).1 (left_alpha_beta_c1' i).2
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hf : ContDiffOn ℝ 0 (fun p => fderivWithin ℝ (V P E φm) strip p) strip := hC.fderivWithin hu (by norm_num)
  have hp : ((1:ℝ),t) ∈ strip := ⟨⟨zero_le_one,le_rfl⟩,trivial⟩
  have H := (hf.continuousOn _ hp).tendsto.comp (strip_location_limit i t hξ)
  have hvel : ContinuousAt (fun s : ℝ => (-(s*ξ)*deriv P.x0 t/(P.x0 t+1)^2,(1:ℝ))) 0 := by fun_prop
  have hv : Tendsto (fun s : ℝ => (-(s*ξ)*deriv P.x0 t/(P.x0 t+1)^2,(1:ℝ))) (𝓝[>] 0) (𝓝 (0,1)) := by
    simpa using (hvel.continuousWithinAt (s := Ioi 0)).tendsto
  have hc : Continuous (fun p : ((ℝ × ℝ) →L[ℝ] ℝ) × (ℝ × ℝ) => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have h := hc.continuousAt.tendsto.comp (H.prodMk_nhds hv)
  apply h.congr'
  filter_upwards [eventually_strict i t hξ] with s hs
  exact (strip_path i hs).deriv.symm
end DiplomPhysical.Pullback.Ut2Probe
