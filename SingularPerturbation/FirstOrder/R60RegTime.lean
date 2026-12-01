import SingularPerturbation.FirstOrder.R59PhiTime

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR52
namespace DiplomPhysical.Pullback.ProtoR60
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem regM_fixed_x_time (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    ∃ D : ℝ, HasDerivAt (fun s => regM P φm E x s) D t := by

  have hα1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) strip :=
    (left_alpha_beta_c1' (P := P) (φm := φm) (E := E) i).1
  have hβ1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaL P E φm p.1 p.2) strip :=
    (left_alpha_beta_c1' (P := P) (φm := φm) (E := E) i).2
  have hV : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1) strip :=
    variation_c1 (α := fun z τ => alphaL P E φm z τ) (β := fun z τ => betaL P E φm z τ) 0 hα1 hβ1

  have hd1 : 0 < P.x0 t - (-1) := by
    have hi := (i.h.geometry.interface_inside t).1
    linarith
  have hs0 : 0 < (x - (-1)) / (P.x0 t - (-1)) := div_pos (by linarith [hx.1]) hd1
  have hs1 : (x - (-1)) / (P.x0 t - (-1)) < 1 := by
    rw [div_lt_one hd1]; linarith [hx.2]
  have hnhds : strip ∈ 𝓝 (((x - (-1)) / (P.x0 t - (-1))), t) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds hs0 hs1
    · exact univ_mem
  have hVd : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
      ((x - (-1)) / (P.x0 t - (-1)), t) :=
    (hV.contDiffAt hnhds).differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)

  have hx0d : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hden : (P.x0 t - (-1)) ≠ 0 := hd1.ne'
  have hgd : DifferentiableAt ℝ (fun s : ℝ => (x - (-1)) / (P.x0 s - (-1))) t :=
    (differentiableAt_const (x - (-1))).div (hx0d.differentiableAt.sub_const (-1)) hden
  have hPd : DifferentiableAt ℝ (fun s : ℝ => ((x - (-1)) / (P.x0 s - (-1)), s)) t :=
    DifferentiableAt.prodMk hgd differentiableAt_id
  have hcomp : DifferentiableAt ℝ (fun s => variation (fun z => alphaL P E φm z s)
      (fun z => betaL P E φm z s) 0 ((x - (-1)) / (P.x0 s - (-1)))) t :=
    hVd.comp (x := t) (f := fun s : ℝ => ((x - (-1)) / (P.x0 s - (-1)), s)) hPd

  have hfin : DifferentiableAt ℝ (fun s => regM P φm E x s) t := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show regM P φm E x s = variation (fun z => alphaL P E φm z s) (fun z => betaL P E φm z s) 0
      ((x - (-1)) / (P.x0 s - (-1)))
    rw [regM_eq_regSolM]
    exact regSolM_eq_variation (P := P) (φm := φm) (E := E) _ s
  exact ⟨_, hfin.hasDerivAt⟩
set_option maxHeartbeats 16000000 in
theorem regP_fixed_x_time (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    ∃ D : ℝ, HasDerivAt (fun s => regP P φp E x s) D t := by
  have hα1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) strip :=
    (right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).1
  have hβ1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaR P E φp p.1 p.2) strip :=
    (right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).2
  have hV : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1) strip :=
    variation_c1 (α := fun z τ => alphaR P E φp z τ) (β := fun z τ => betaR P E φp z τ) 0 hα1 hβ1

  have hd1 : P.x0 t - 1 < 0 := by
    have hi := (i.h.geometry.interface_inside t).2
    linarith
  have hs0 : 0 < (x - 1) / (P.x0 t - 1) := div_pos_of_neg_of_neg (by linarith [hx.2]) hd1
  have hs1 : (x - 1) / (P.x0 t - 1) < 1 := by
    rw [div_lt_one_of_neg hd1]; linarith [hx.1]
  have hnhds : strip ∈ 𝓝 (((x - 1) / (P.x0 t - 1)), t) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds hs0 hs1
    · exact univ_mem
  have hVd : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
      ((x - 1) / (P.x0 t - 1), t) :=
    (hV.contDiffAt hnhds).differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hx0d : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hden : (P.x0 t - 1) ≠ 0 := hd1.ne
  have hgd : DifferentiableAt ℝ (fun s : ℝ => (x - 1) / (P.x0 s - 1)) t :=
    (differentiableAt_const (x - 1)).div (hx0d.differentiableAt.sub_const 1) hden
  have hPd : DifferentiableAt ℝ (fun s : ℝ => ((x - 1) / (P.x0 s - 1), s)) t :=
    DifferentiableAt.prodMk hgd differentiableAt_id
  have hcomp : DifferentiableAt ℝ (fun s => variation (fun z => alphaR P E φp z s)
      (fun z => betaR P E φp z s) 0 ((x - 1) / (P.x0 s - 1))) t :=
    hVd.comp (x := t) (f := fun s : ℝ => ((x - 1) / (P.x0 s - 1), s)) hPd
  have hfin : DifferentiableAt ℝ (fun s => regP P φp E x s) t := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show regP P φp E x s = variation (fun z => alphaR P E φp z s) (fun z => betaR P E φp z s) 0
      ((x - 1) / (P.x0 s - 1))
    rw [regP_eq_regSolP]
    exact regSolP_eq_variation (P := P) (φp := φp) (E := E) _ s
  exact ⟨_, hfin.hasDerivAt⟩
end DiplomPhysical.Pullback.ProtoR60
