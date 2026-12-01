import SingularPerturbation.FirstOrder.A1RightBase

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1UxixiLimit
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.A1RightSlope
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem chartMapR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      ((φp (coordinate 1 P.x0 p.1 p.2) p.2, coordinate 1 P.x0 p.1 p.2, p.2),
        (0 : ℝ))) strip := by
  have hφ1 : ContDiffOn ℝ 1 (Function.uncurry φp) (rightClosed P.x0) :=
    (JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup).of_le (by norm_num)
  have hcoord : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinate 1 P.x0 p.1 p.2) strip := by
    have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le (by norm_num)
    unfold coordinate
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.x0 p.2) strip :=
      (hx1.comp contDiff_snd).contDiffOn
    exact contDiffOn_const.add (contDiffOn_fst.mul (h1.sub contDiffOn_const))
  have hmap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2)) strip :=
    hcoord.prodMk contDiffOn_snd
  have hmem : MapsTo (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2)) strip
      (rightClosed P.x0) :=
    fun p hp => coordinate_right_closed P.x0 p.1 p.2 (i.h.geometry.interface_inside p.2).2 hp.1
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φp (coordinate 1 P.x0 p.1 p.2) p.2) strip :=
    hφ1.comp hmap hmem
  exact (h1.prodMk (hcoord.prodMk contDiffOn_snd)).prodMk contDiffOn_const
theorem FR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => FR P φp p.1 p.2) strip :=
  (i.hfp.of_le (by norm_num)).comp (chartMapR_contDiffOn_one i) (chartMapR_mem i)
theorem AR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => AR P φp p.1 p.2) strip :=
  (i.hAp.of_le (by norm_num)).comp (chartMapR_contDiffOn_one i) (chartMapR_mem i)
theorem chartRatioR_contDiffOn_one (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2) strip :=
  (FR_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).neg.div
    (AR_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
    (fun p hp => AR_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i p.1 hp.1 p.2)
theorem slopeRight_continuousOn_strip (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2) strip :=
  (FR_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).neg.div
    (AR_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
    (fun p hp => AR_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i p.1 hp.1 p.2)
theorem right_slope_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x : ℝ => -P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0)
      (𝓝[>] (P.x0 t)) (𝓝 (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)) := by
  have hx0lt : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
  have hden : P.x0 t - 1 < 0 := by linarith

  have hxI : ∀ᶠ x in 𝓝[>] (P.x0 t), x ∈ Ioo (P.x0 t) 1 := by
    filter_upwards [Ioo_mem_nhdsGT hx0lt] with x hx
    exact hx

  have hχ1 : Tendsto (fun x : ℝ => ((x - 1) / (P.x0 t - 1), t)) (𝓝[>] (P.x0 t))
      (𝓝 (((P.x0 t - 1) / (P.x0 t - 1)), t)) := by
    have hc : Continuous fun x : ℝ => (x - 1) / (P.x0 t - 1) := by fun_prop
    have h := ((hc.tendsto (P.x0 t)).mono_left nhdsWithin_le_nhds).prodMk
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[>] (P.x0 t)) (𝓝 t))
    simpa only [nhds_prod_eq] using h
  have hχstrip : ∀ᶠ x in 𝓝[>] (P.x0 t), ((x - 1) / (P.x0 t - 1), t) ∈ strip := by
    filter_upwards [hxI] with x hx
    exact ⟨(chartR_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1, trivial⟩
  have hχ : Tendsto (fun x : ℝ => ((x - 1) / (P.x0 t - 1), t)) (𝓝[>] (P.x0 t))
      (𝓝[strip] (((P.x0 t - 1) / (P.x0 t - 1)), t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hχ1, hχstrip⟩
  have hmem : (((P.x0 t - 1) / (P.x0 t - 1)), t) ∈ strip := by
    have h1 : (P.x0 t - 1) / (P.x0 t - 1) = 1 := div_self (ne_of_lt hden)
    rw [h1]
    exact ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hS : ContinuousWithinAt (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2)
      strip (((P.x0 t - 1) / (P.x0 t - 1)), t) :=
    slopeRight_continuousOn_strip (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i _ hmem
  have hcomp := hS.tendsto.comp hχ
  have heq : ((fun s : ℝ => -(FR P φp s t) / (AR P φp s t))
      ∘ fun x : ℝ => (x - 1) / (P.x0 t - 1))
      =ᶠ[𝓝[>] (P.x0 t)] (fun x => -P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0) := by
    filter_upwards [hxI] with x hx
    have h := chartR_phiRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx
    show -(FR P φp ((x - 1) / (P.x0 t - 1)) t) / (AR P φp ((x - 1) / (P.x0 t - 1)) t)
      = -P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0
    rw [neg_div, neg_div, h]
  have h1 : (P.x0 t - 1) / (P.x0 t - 1) = 1 := div_self (ne_of_lt hden)
  have hcoord1 : coordinate 1 P.x0 1 t = P.x0 t := by
    simp only [coordinate]; ring
  have hval : -(FR P φp 1 t) / (AR P φp 1 t)
      = slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t := by
    simp only [FR, AR, RegularData.full, LayerSourceJet.slope]
    rw [hcoord1]
  rw [h1] at hcomp
  rw [hval] at hcomp
  exact hcomp.congr' heq
theorem physRatioRight_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y : ℝ => -P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)
      (direction strip (fun p : ℝ × ℝ => -(FR P φp p.1 p.2) / AR P φp p.1 p.2)
        ((1 : ℝ), (0 : ℝ)) (((x - 1) / (P.x0 t - 1)), t) * (1 / (P.x0 t - 1))) x := by
  have hden : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  have hχ : HasDerivAt (fun y : ℝ => (y - 1) / (P.x0 t - 1))
      (1 / (P.x0 t - 1)) x :=
    ((hasDerivAt_id x).sub_const 1).div_const _
  have hs : ((x - 1) / (P.x0 t - 1)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos_of_neg_of_neg (by linarith [hx.2]) hden, ?_⟩
    rw [div_lt_one_of_neg hden]; linarith [hx.1]
  have hsec := strip_section_hasDerivAt (chartRatioR_contDiffOn_one (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i) hs t
  refine (hsec.comp x hχ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hh := chartR_phiRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hy
  show -P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0
      = -(FR P φp ((y - 1) / (P.x0 t - 1)) t) / (AR P φp ((y - 1) / (P.x0 t - 1)) t)
  rw [neg_div, neg_div, ← hh]
theorem firstTermRight_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => -P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        / P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)) :=
  (right_slope_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_right P t hξ)
end DiplomPhysical.Pullback.A1RightSlope
