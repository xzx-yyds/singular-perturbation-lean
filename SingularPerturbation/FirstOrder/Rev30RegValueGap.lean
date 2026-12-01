import SingularPerturbation.FirstOrder.Rev29RegGap

open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev30
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regP_eventuallyEq_VRight (_i : Inputs P φm φp p₀ E) {x t : ℝ} :
    (fun τ => regP P φp E x τ) =ᶠ[𝓝 t]
      (fun τ => DiplomPhysical.Pullback.A1RightTime.VRight P E φp
        ((x - 1) / (P.x0 τ - 1), τ)) := by
  filter_upwards with τ
  show regP P φp E x τ
    = DiplomPhysical.FiniteInterval.variation (fun z => DiplomPhysical.Pullback.ProtoR7Phys.alphaR P E φp z τ) (fun z => DiplomPhysical.Pullback.ProtoR7Phys.betaR P E φp z τ) 0
        ((x - 1) / (P.x0 τ - 1))
  rw [DiplomPhysical.Pullback.ProtoR26.regP_eq_regSolP]
  exact DiplomPhysical.Pullback.ProtoR52.regSolP_eq_variation (P := P) (φp := φp) (E := E) _ τ
theorem regP_fixed_deriv (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t)
    (hb : P.x0 t - 1 ≠ 0) :
    HasDerivAt (fun τ => regP P φp E x τ)
      ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip ((x - 1) / (P.x0 t - 1), t))
        (-(x - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)) t := by
  have hV : ContDiffOn ℝ 1 (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      DiplomPhysical.Pullback.JointVariation.strip :=
    DiplomPhysical.Pullback.ProtoR7.variation_c1 0
      (DiplomPhysical.Pullback.ProtoR7Phys.right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).1
      (DiplomPhysical.Pullback.ProtoR7Phys.right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).2
  have hz := DiplomPhysical.Pullback.Rev29.z_mem_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hx
  have hN := DiplomPhysical.Pullback.Rev29.strip_nhds_right (z := (x - 1) / (P.x0 t - 1))
    (t := t) hz
  have hD : HasFDerivAt (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip ((x - 1) / (P.x0 t - 1), t))
      ((x - 1) / (P.x0 t - 1), t) :=
    ((hV.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN

  have hden : HasDerivAt (fun τ => P.x0 τ - 1) (deriv P.x0 t) t := hx0.sub_const 1
  have hinv := hden.inv hb
  have hmul : HasDerivAt (fun τ => (x - 1) * (P.x0 τ - 1)⁻¹)
      ((x - 1) * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2)) t := hinv.const_mul (x - 1)
  have hcur_mul : HasDerivAt (fun τ => ((x - 1) * (P.x0 τ - 1)⁻¹, τ))
      ((x - 1) * (-(deriv P.x0 t) / (P.x0 t - 1) ^ 2), 1) t :=
    hmul.prodMk (hasDerivAt_id t)
  have hcur : HasDerivAt (fun τ => ((x - 1) / (P.x0 τ - 1), τ))
      (-(x - 1) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1) t := by
    have hcongr := hcur_mul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by
        show ((x - 1) * (P.x0 τ - 1)⁻¹, τ) = ((x - 1) / (P.x0 τ - 1), τ)
        rw [div_eq_mul_inv])
    refine hcongr.congr_deriv ?_
    ring
  have hcomp := hD.comp_hasDerivAt_of_eq t hcur rfl
  exact hcomp.congr_of_eventuallyEq
    (regP_eventuallyEq_VRight (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).symm
theorem regP_value_gap (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ξ ε t : ℝ} (hξ : 0 < ξ) (hε : 0 < ε)
    (hi : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1)
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - 1 ≠ 0) :
    deriv (fun τ => regP P φp E (P.x0 τ + ε * ξ) τ) t
        - deriv (fun τ => regP P φp E (P.x0 t + ε * ξ) τ) t
      = deriv P.x0 t / (P.x0 t - 1)
        * (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
            DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
          (1, 0) := by

  have hz : ((P.x0 t + ε * ξ) - 1) / (P.x0 t - 1) = 1 + ε * ξ / (P.x0 t - 1) := by
    field_simp
    ring

  have hM := DiplomPhysical.Pullback.A1RightTime.strip_path_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (s := ε) (ξ := ξ) (t := t) hε hξ hi

  have hF := regP_fixed_deriv (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    (x := P.x0 t + ε * ξ) (t := t) hi hx0 hb
  rw [hz] at hF
  rw [hM.deriv, hF.deriv]
  rw [DiplomPhysical.Pullback.Rev27.clm_pair_same_time]
  congr 1
  field_simp
  ring
end DiplomPhysical.Pullback.Rev30
