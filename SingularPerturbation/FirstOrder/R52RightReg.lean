import SingularPerturbation.FirstOrder.R51RightPieces

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.MatchingIntegral
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR32
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR41
open DiplomPhysical.Pullback.ProtoR42
open DiplomPhysical.Pullback.ProtoR43
open DiplomPhysical.Pullback.ProtoR44
open DiplomPhysical.Pullback.ProtoR45
open DiplomPhysical.Pullback.ProtoR46
open DiplomPhysical.Pullback.ProtoR47
open DiplomPhysical.Pullback.ProtoR48
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR50
open DiplomPhysical.Pullback.ProtoR51
namespace DiplomPhysical.Pullback.ProtoR52
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regSolP_eq_sol (P : EquationData) (φp : ℝ → ℝ → ℝ) (E s t : ℝ) :
    regSolP P φp E s t
      = variation
          (fun z => -(P.x0 t - 1) * regWP P φp E z t / regAP P φp z t)
          (fun z => (P.x0 t - 1) * regHP P φp E z t / regAP P φp z t) 0 s := rfl
theorem regSolP_eq_variation (P : EquationData) (φp : ℝ → ℝ → ℝ) (E s t : ℝ) :
    regSolP P φp E s t
      = variation (fun z => alphaR P E φp z t) (fun z => betaR P E φp z t) 0 s := by
  rw [regSolP_eq_sol]
  have hα : (fun z => -(P.x0 t - 1) * regWP P φp E z t / regAP P φp z t)
      = (fun z => alphaR P E φp z t) := by
    funext z
    simp only [alphaR, regWP, regAP]
  have hβ : (fun z => (P.x0 t - 1) * regHP P φp E z t / regAP P φp z t)
      = (fun z => betaR P E φp z t) := by
    funext z
    simp only [betaR, regHP, regAP]
  rw [hα, hβ]
set_option maxHeartbeats 16000000 in
theorem reg_quot_chart_right (i : Inputs P φm φp p₀ E) {y t : ℝ} (hy : y ∈ Ioo (P.x0 t) 1) :
    (RegularData.source P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (y, t)
        - RegularData.weightW P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (y, t) * regP P φp E y t)
        / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)
      = (alphaR P E φp ((y - 1) / (P.x0 t - 1)) t
            * regSolP P φp E ((y - 1) / (P.x0 t - 1)) t
          + betaR P E φp ((y - 1) / (P.x0 t - 1)) t)
        / (P.x0 t - 1) := by
  obtain ⟨-, hcoord⟩ := chartR_mem (P := P) (E := E) i hy
  have hx1 : P.x0 t - 1 ≠ 0 := by
    have h := (i.h.geometry.interface_inside t).2
    linarith
  have hpos := i.h.sign_p (y, t) ⟨hy.1.le, hy.2.le⟩
  have hAne : RegularData.weightA P.Ap (Function.uncurry φp) (y, t) ≠ 0 := by
    simpa only [RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
      using hpos.ne
  have hα : alphaR P E φp ((y - 1) / (P.x0 t - 1)) t
      = -(P.x0 t - 1)
          * RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (y, t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t) := by
    simp only [alphaR, hcoord]
  have hβ : betaR P E φp ((y - 1) / (P.x0 t - 1)) t
      = (P.x0 t - 1)
          * RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (y, t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t) := by
    simp only [betaR, hcoord]
  have hV : regSolP P φp E ((y - 1) / (P.x0 t - 1)) t = regP P φp E y t :=
    (regP_eq_regSolP P φp E y t).symm
  rw [hα, hβ, hV]
  field_simp
  ring
set_option maxHeartbeats 16000000 in
theorem reg_right_piece (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (y, t)
          - RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (y, t) * regP P φp E y t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)) x := by
  have hxit := (i.h.geometry.interface_inside t).2
  have hd1 : P.x0 t - 1 < 0 := by linarith

  have hs0 : 0 < (x - 1) / (P.x0 t - 1) := div_pos_of_neg_of_neg (by linarith [hx.2]) hd1
  have hs1 : (x - 1) / (P.x0 t - 1) < 1 := by
    rw [div_lt_one_of_neg hd1]; linarith [hx.1]
  have hα1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) strip :=
    (right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).1
  have hβ1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaR P E φp p.1 p.2) strip :=
    (right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).2
  have hV1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1) strip :=
    variation_c1 (α := fun z τ => alphaR P E φp z τ) (β := fun z τ => betaR P E φp z τ) 0 hα1 hβ1
  have sliceC1 : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f strip →
      ContDiffOn ℝ 1 (fun u : ℝ => f (u, t)) spatialInterval := by
    intro f hf
    have hgc : ContDiffOn ℝ 1 (fun u : ℝ => (u, t)) spatialInterval := by fun_prop
    have h := hf.comp hgc (fun u hu => (⟨hu, trivial⟩ : ((u, t) : ℝ × ℝ) ∈ strip))
    simpa only [Function.comp_def] using h
  have hsub : spatialInterval ∈ 𝓝 ((x - 1) / (P.x0 t - 1)) := Icc_mem_nhds hs0 hs1
  have hαd : DifferentiableAt ℝ (fun u => alphaR P E φp u t) ((x - 1) / (P.x0 t - 1)) :=
    ((sliceC1 _ hα1).contDiffAt hsub).differentiableAt (by norm_num)
  have hβd : DifferentiableAt ℝ (fun u => betaR P E φp u t) ((x - 1) / (P.x0 t - 1)) :=
    ((sliceC1 _ hβ1).contDiffAt hsub).differentiableAt (by norm_num)
  have hVd : DifferentiableAt ℝ (fun u => variation (fun z => alphaR P E φp z t)
      (fun z => betaR P E φp z t) 0 u) ((x - 1) / (P.x0 t - 1)) :=
    ((sliceC1 _ hV1).contDiffAt hsub).differentiableAt (by norm_num)
  have hqd : DifferentiableAt ℝ (fun u => (alphaR P E φp u t
        * variation (fun z => alphaR P E φp z t) (fun z => betaR P E φp z t) 0 u
        + betaR P E φp u t) / (P.x0 t - 1)) ((x - 1) / (P.x0 t - 1)) :=
    (((hαd.mul hVd).add hβd).div_const (P.x0 t - 1))
  have haff : DifferentiableAt ℝ (fun y : ℝ => (y - 1) / (P.x0 t - 1)) x := by fun_prop
  have hcomp : DifferentiableAt ℝ ((fun u => (alphaR P E φp u t
        * variation (fun z => alphaR P E φp z t) (fun z => betaR P E φp z t) 0 u
        + betaR P E φp u t) / (P.x0 t - 1))
      ∘ fun y : ℝ => (y - 1) / (P.x0 t - 1)) x :=
    hqd.comp x haff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [Function.comp_def]
  simp only []
  rw [← regSolP_eq_variation (P := P) (φp := φp) (E := E) ((y - 1) / (P.x0 t - 1)) t]
  exact reg_quot_chart_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
set_option maxHeartbeats 16000000 in
theorem hUxx_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      (deriv (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) x) x :=
  hUxx_right_of_pieces (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx (phi_right_piece (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
    (Q0_right_second (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx) (reg_right_piece (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
set_option maxHeartbeats 16000000 in
theorem Res_sub_right3 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) {ut : ℝ}
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_right'' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx (phi_right_piece (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
    (Q0_right_second (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx) (reg_right_piece (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx) hUt
end DiplomPhysical.Pullback.ProtoR52
