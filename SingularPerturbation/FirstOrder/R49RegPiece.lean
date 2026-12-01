import SingularPerturbation.FirstOrder.R48PhiPiece

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.MatchingIntegral
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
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
namespace DiplomPhysical.Pullback.ProtoR49
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regSolM_eq_sol (P : EquationData) (φm : ℝ → ℝ → ℝ) (E s t : ℝ) :
    regSolM P φm E s t
      = variation
          (fun z => -(P.x0 t - (-1)) * regWM P φm E z t / regAM P φm z t)
          (fun z => (P.x0 t - (-1)) * regHM P φm E z t / regAM P φm z t) 0 s := rfl
theorem regSolM_eq_variation (P : EquationData) (φm : ℝ → ℝ → ℝ) (E s t : ℝ) :
    regSolM P φm E s t
      = variation (fun z => alphaL P E φm z t) (fun z => betaL P E φm z t) 0 s := by
  rw [regSolM_eq_sol]
  have hα : (fun z => -(P.x0 t - (-1)) * regWM P φm E z t / regAM P φm z t)
      = (fun z => alphaL P E φm z t) := by
    funext z
    simp only [alphaL, regWM, regAM]
    ring_nf
  have hβ : (fun z => (P.x0 t - (-1)) * regHM P φm E z t / regAM P φm z t)
      = (fun z => betaL P E φm z t) := by
    funext z
    simp only [betaL, regHM, regAM]
    ring_nf
  rw [hα, hβ]
set_option maxHeartbeats 16000000 in
theorem reg_quot_chart (i : Inputs P φm φp p₀ E) {y t : ℝ} (hy : y ∈ Ioo (-1) (P.x0 t)) :
    (RegularData.source P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (y, t)
        - RegularData.weightW P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t) * regM P φm E y t)
        / RegularData.weightA P.Am (Function.uncurry φm) (y, t)
      = (alphaL P E φm ((y - (-1)) / (P.x0 t - (-1))) t
            * regSolM P φm E ((y - (-1)) / (P.x0 t - (-1))) t
          + betaL P E φm ((y - (-1)) / (P.x0 t - (-1))) t)
        / (P.x0 t + 1) := by
  obtain ⟨-, hcoord⟩ := chartL_mem (P := P) (E := E) i hy
  have hx1 : P.x0 t + 1 ≠ 0 := by
    have h := (i.h.geometry.interface_inside t).1
    linarith
  have hpos := i.h.sign_m (y, t) ⟨hy.1.le, hy.2.le⟩
  have hAne : RegularData.weightA P.Am (Function.uncurry φm) (y, t) ≠ 0 := by
    simpa only [RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
      using hpos.ne'
  have hα : alphaL P E φm ((y - (-1)) / (P.x0 t - (-1))) t
      = -(P.x0 t + 1)
          * RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t) := by
    simp only [alphaL, hcoord]
  have hβ : betaL P E φm ((y - (-1)) / (P.x0 t - (-1))) t
      = (P.x0 t + 1)
          * RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t) := by
    simp only [betaL, hcoord]
  have hV : regSolM P φm E ((y - (-1)) / (P.x0 t - (-1))) t = regM P φm E y t :=
    (regM_eq_regSolM P φm E y t).symm
  rw [hα, hβ, hV]
  field_simp
  ring
set_option maxHeartbeats 16000000 in
theorem reg_piece_diff (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t) * regM P φm E y t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t)) x := by
  have hxint := (i.h.geometry.interface_inside t).1
  have hd1 : 0 < P.x0 t - (-1) := by linarith

  have hs0 : 0 < (x - (-1)) / (P.x0 t - (-1)) := div_pos (by linarith [hx.1]) hd1
  have hs1 : (x - (-1)) / (P.x0 t - (-1)) < 1 := by
    rw [div_lt_one hd1]; linarith [hx.2]
  have hmem : (x - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩

  have hα1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) strip :=
    (left_alpha_beta_c1' (P := P) (φm := φm) (E := E) i).1
  have hβ1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaL P E φm p.1 p.2) strip :=
    (left_alpha_beta_c1' (P := P) (φm := φm) (E := E) i).2
  have hV1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1) strip :=
    variation_c1 (α := fun z τ => alphaL P E φm z τ) (β := fun z τ => betaL P E φm z τ) 0 hα1 hβ1

  have sliceC1 : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f strip →
      ContDiffOn ℝ 1 (fun u : ℝ => f (u, t)) spatialInterval := by
    intro f hf
    have hgc : ContDiffOn ℝ 1 (fun u : ℝ => (u, t)) spatialInterval := by fun_prop
    have h := hf.comp hgc (fun u hu => (⟨hu, trivial⟩ : ((u, t) : ℝ × ℝ) ∈ strip))
    simpa only [Function.comp_def] using h
  have hsub : Icc (0 : ℝ) 1 ∈ 𝓝 ((x - (-1)) / (P.x0 t - (-1))) := Icc_mem_nhds hs0 hs1
  have hαd : DifferentiableAt ℝ (fun u => alphaL P E φm u t) ((x - (-1)) / (P.x0 t - (-1))) :=
    ((sliceC1 _ hα1).contDiffAt hsub).differentiableAt (by norm_num)
  have hβd : DifferentiableAt ℝ (fun u => betaL P E φm u t) ((x - (-1)) / (P.x0 t - (-1))) :=
    ((sliceC1 _ hβ1).contDiffAt hsub).differentiableAt (by norm_num)
  have hVd : DifferentiableAt ℝ (fun u => variation (fun z => alphaL P E φm z t)
      (fun z => betaL P E φm z t) 0 u) ((x - (-1)) / (P.x0 t - (-1))) :=
    ((sliceC1 _ hV1).contDiffAt hsub).differentiableAt (by norm_num)
  have hden : P.x0 t + 1 ≠ 0 := by linarith
  have hqd : DifferentiableAt ℝ (fun u => (alphaL P E φm u t
        * variation (fun z => alphaL P E φm z t) (fun z => betaL P E φm z t) 0 u
        + betaL P E φm u t) / (P.x0 t + 1)) ((x - (-1)) / (P.x0 t - (-1))) :=
    (((hαd.mul hVd).add hβd).div_const (P.x0 t + 1))

  have haff : DifferentiableAt ℝ (fun y : ℝ => (y - (-1)) / (P.x0 t - (-1))) x := by fun_prop
  have hcomp : DifferentiableAt ℝ ((fun u => (alphaL P E φm u t
        * variation (fun z => alphaL P E φm z t) (fun z => betaL P E φm z t) 0 u
        + betaL P E φm u t) / (P.x0 t + 1))
      ∘ fun y : ℝ => (y - (-1)) / (P.x0 t - (-1))) x :=
    hqd.comp x haff

  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [Function.comp_def]
  simp only []
  rw [← regSolM_eq_variation (P := P) (φm := φm) (E := E)
    ((y - (-1)) / (P.x0 t - (-1))) t]
  exact reg_quot_chart (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
set_option maxHeartbeats 16000000 in
theorem hUxx_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      (deriv (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) x) x :=
  hUxx_left_of_reg (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx (reg_piece_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
set_option maxHeartbeats 16000000 in
theorem Res_sub_left4 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) {ut : ℝ}
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_left'' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx (phi_piece_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
    (Q0_second_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx) (reg_piece_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx) hUt
end DiplomPhysical.Pullback.ProtoR49
