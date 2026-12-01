import SingularPerturbation.FirstOrder.R60RegTime

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.LayerSourceJet DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.JointVariation DiplomPhysical.FiniteInterval ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7 DiplomPhysical.Pullback.ProtoR7Phys DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26 DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def V (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  variation (fun z => alphaL P E φ z p.2) (fun z => betaL P E φ z p.2) 0 p.1
theorem strip_path (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hi : P.x0 t + s*ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    HasDerivAt (fun τ => regM P φm E (P.x0 τ+s*ξ) τ)
      (fderivWithin ℝ (V P E φm) strip (1+s*ξ/(P.x0 t+1),t)
        (-(s*ξ)*deriv P.x0 t/(P.x0 t+1)^2,1)) t := by
  have hC : ContDiffOn ℝ 1 (V P E φm) strip :=
    variation_c1 0 (left_alpha_beta_c1' i).1 (left_alpha_beta_c1' i).2
  have hd (τ : ℝ) : 0 < P.x0 τ + 1 := by linarith [(i.h.geometry.interface_inside τ).1]
  have hh : 0 < 1+s*ξ/(P.x0 t+1) ∧ 1+s*ξ/(P.x0 t+1) < 1 := by
    constructor
    · have := (lt_div_iff₀ (hd t)).mpr (show (-1)*(P.x0 t+1) < s*ξ by linarith [hi.1]); linarith
    · have := div_neg_of_neg_of_pos (show s*ξ < 0 by linarith [hi.2]) (hd t); linarith
  have hN : strip ∈ 𝓝 (1+s*ξ/(P.x0 t+1),t) := prod_mem_nhds (Icc_mem_nhds hh.1 hh.2) univ_mem
  have H := ((hC.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  have hz : HasDerivAt (fun τ => 1+s*ξ/(P.x0 τ+1)) (-(s*ξ)*deriv P.x0 t/(P.x0 t+1)^2) t := by
    convert! (((hasDerivAt_const t (s*ξ)).div (hX.add_const 1) (hd t).ne').const_add 1) using 1
    ring
  have H' := H.comp_hasDerivAt_of_eq (l := V P E φm) t (hz.prodMk (hasDerivAt_id t)) rfl
  refine H'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  change regM P φm E (P.x0 τ+s*ξ) τ = V P E φm (1+s*ξ/(P.x0 τ+1),τ)
  rw [regM_eq_regSolM, regSolM_eq_variation]
  unfold V
  congr 1
  field_simp [(hd τ).ne']
  ring
end DiplomPhysical.Pullback.Ut2Probe
