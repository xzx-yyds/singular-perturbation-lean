import SingularPerturbation.FirstOrder.A1UxixiPhys
import SingularPerturbation.FirstOrder.R39FinalBound

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.JointVariation
namespace DiplomPhysical.Pullback.A1Slope
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem slope_continuousOn_strip (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => -FL P φm p.1 p.2 / AL P φm p.1 p.2) strip := by
  have hF : ContinuousOn (fun p : ℝ × ℝ => FL P φm p.1 p.2) strip :=
    FL_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hA : ContinuousOn (fun p : ℝ × ℝ => AL P φm p.1 p.2) strip :=
    AL_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact hF.neg.div hA (fun p hp => AL_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i p.1 hp.1 p.2)
theorem left_slope_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x : ℝ => -P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0)
      (𝓝[<] (P.x0 t)) (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)) := by
  have hx0gt : (-1 : ℝ) < P.x0 t := (i.h.geometry.interface_inside t).1
  have hden : 0 < P.x0 t - (-1) := by linarith

  have hxI : ∀ᶠ x in 𝓝[<] (P.x0 t), x ∈ Ioo (-1) (P.x0 t) := by
    filter_upwards [Ioo_mem_nhdsLT hx0gt] with x hx
    exact hx

  have hχ1 : Tendsto (fun x : ℝ => ((x - (-1)) / (P.x0 t - (-1)), t)) (𝓝[<] (P.x0 t))
      (𝓝 (((P.x0 t - (-1)) / (P.x0 t - (-1)), t))) := by
    have hc : Continuous fun x : ℝ => (x - (-1)) / (P.x0 t - (-1)) := by fun_prop
    have h := ((hc.tendsto (P.x0 t)).mono_left nhdsWithin_le_nhds).prodMk
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[<] (P.x0 t)) (𝓝 t))
    simpa only [nhds_prod_eq] using h
  have hχstrip : ∀ᶠ x in 𝓝[<] (P.x0 t),
      ((x - (-1)) / (P.x0 t - (-1)), t) ∈ strip := by
    filter_upwards [hxI] with x hx
    exact ⟨(chartL_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1, trivial⟩
  have hχ : Tendsto (fun x : ℝ => ((x - (-1)) / (P.x0 t - (-1)), t)) (𝓝[<] (P.x0 t))
      (𝓝[strip] (((P.x0 t - (-1)) / (P.x0 t - (-1)), t))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hχ1, hχstrip⟩

  have hmem : (((P.x0 t - (-1)) / (P.x0 t - (-1)), t)) ∈ strip := by
    have h1 : (P.x0 t - (-1)) / (P.x0 t - (-1)) = 1 := by field_simp
    rw [h1]
    exact ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hS : ContinuousWithinAt (fun p : ℝ × ℝ => -FL P φm p.1 p.2 / AL P φm p.1 p.2)
      strip (((P.x0 t - (-1)) / (P.x0 t - (-1)), t)) :=
    slope_continuousOn_strip (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i _ hmem
  have hcomp := hS.tendsto.comp hχ

  have heq : (fun x : ℝ => -FL P φm ((x - (-1)) / (P.x0 t - (-1))) t
        / AL P φm ((x - (-1)) / (P.x0 t - (-1))) t)
      =ᶠ[𝓝[<] (P.x0 t)] (fun x => -P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0) := by
    filter_upwards [hxI] with x hx
    have h := chartL_phiRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx
    rw [neg_div, neg_div, ← h]

  have h1 : (P.x0 t - (-1)) / (P.x0 t - (-1)) = 1 := by field_simp
  have hcoord1 : coordinate (-1) P.x0 1 t = P.x0 t := by
    simp only [coordinate]
    ring
  have hval : -FL P φm 1 t / AL P φm 1 t
      = slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t := by
    simp only [FL, AL, RegularData.full, LayerSourceJet.slope]
    rw [hcoord1]
  rw [h1] at hcomp
  rw [hval] at hcomp
  exact hcomp.congr' heq
end DiplomPhysical.Pullback.A1Slope
