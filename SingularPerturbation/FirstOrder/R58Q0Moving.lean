import SingularPerturbation.FirstOrder.R57Q0MovingPrep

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
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR57
namespace DiplomPhysical.Pullback.ProtoR58
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem movingQ0_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun s => Qm ((x - P.x0 s) / ε) s)
      (deriv (fun s => Qm ((x - P.x0 s) / ε) s) t) t := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R

  set ξ₀ : ℝ := (x - P.x0 t) / ε with hξ₀def
  have hξ₀ : ξ₀ < 0 := by
    rw [hξ₀def]
    exact div_neg_of_neg_of_pos (by linarith [hx.2]) hε
  have hXle : (2 * ξ₀) ≤ 0 := by linarith
  have hXne : (2 * ξ₀) ≠ 0 := by
    have : (2 : ℝ) * ξ₀ < 0 := by linarith
    exact ne_of_lt this

  have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qm ((2 * ξ₀) * z.1) z.2) strip := seg.1 (2 * ξ₀) hXle
  have hmem : ((1 / 2 : ℝ), t) ∈ strip := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hnhds : strip ∈ 𝓝 (((1 / 2 : ℝ), t) : ℝ × ℝ) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds (by norm_num) (by norm_num)
    · exact univ_mem
  have hΦd : DifferentiableAt ℝ (fun z : ℝ × ℝ => Qm ((2 * ξ₀) * z.1) z.2) ((1 / 2 : ℝ), t) :=
    (hΦ.contDiffAt hnhds).differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)

  have hx0d : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hgd : DifferentiableAt ℝ (fun s : ℝ => (x - P.x0 s) / ε) t :=
    ((differentiableAt_const x).sub hx0d.differentiableAt).div_const ε
  have hPd : DifferentiableAt ℝ (fun s : ℝ => ((x - P.x0 s) / ε / (2 * ξ₀), s)) t :=
    DifferentiableAt.prodMk (hgd.div_const (2 * ξ₀)) differentiableAt_id

  have hPt : ((x - P.x0 t) / ε / (2 * ξ₀), t) = ((1 / 2 : ℝ), t) := by
    have h1 : (x - P.x0 t) / ε / (2 * ξ₀) = 1 / 2 := by
      rw [hξ₀def.symm]
      field_simp
      exact div_self hξ₀.ne
    rw [h1]
  have hΦd' : DifferentiableAt ℝ (fun z : ℝ × ℝ => Qm ((2 * ξ₀) * z.1) z.2)
      ((x - P.x0 t) / ε / (2 * ξ₀), t) := hPt ▸ hΦd

  have hcomp : DifferentiableAt ℝ
      (fun s => Qm ((2 * ξ₀) * ((x - P.x0 s) / ε / (2 * ξ₀))) s) t :=
    hΦd'.comp (x := t) (f := fun s : ℝ => ((x - P.x0 s) / ε / (2 * ξ₀), s)) hPd

  have hfin : DifferentiableAt ℝ (fun s => Qm ((x - P.x0 s) / ε) s) t := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show Qm ((x - P.x0 s) / ε) s = Qm ((2 * ξ₀) * ((x - P.x0 s) / ε / (2 * ξ₀))) s
    rw [mul_div_cancel₀ _ hXne]
  exact hfin.hasDerivAt
set_option maxHeartbeats 16000000 in
theorem movingQ0_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun s => Qp ((x - P.x0 s) / ε) s)
      (deriv (fun s => Qp ((x - P.x0 s) / ε) s) t) t := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  set ξ₀ : ℝ := (x - P.x0 t) / ε with hξ₀def
  have hξ₀ : 0 < ξ₀ := by
    rw [hξ₀def]
    exact div_pos (by linarith [hx.1]) hε
  have hXge : (0 : ℝ) ≤ 2 * ξ₀ := by linarith
  have hXne : (2 * ξ₀) ≠ 0 := by
    have : (0 : ℝ) < 2 * ξ₀ := by linarith
    exact ne_of_gt this
  have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qp ((2 * ξ₀) * z.1) z.2) strip := seg.2 (2 * ξ₀) hXge
  have hmem : ((1 / 2 : ℝ), t) ∈ strip := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hnhds : strip ∈ 𝓝 (((1 / 2 : ℝ), t) : ℝ × ℝ) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds (by norm_num) (by norm_num)
    · exact univ_mem
  have hΦd : DifferentiableAt ℝ (fun z : ℝ × ℝ => Qp ((2 * ξ₀) * z.1) z.2) ((1 / 2 : ℝ), t) :=
    (hΦ.contDiffAt hnhds).differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hx0d : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hgd : DifferentiableAt ℝ (fun s : ℝ => (x - P.x0 s) / ε) t :=
    ((differentiableAt_const x).sub hx0d.differentiableAt).div_const ε
  have hPd : DifferentiableAt ℝ (fun s : ℝ => ((x - P.x0 s) / ε / (2 * ξ₀), s)) t :=
    DifferentiableAt.prodMk (hgd.div_const (2 * ξ₀)) differentiableAt_id
  have hPt : ((x - P.x0 t) / ε / (2 * ξ₀), t) = ((1 / 2 : ℝ), t) := by
    have h1 : (x - P.x0 t) / ε / (2 * ξ₀) = 1 / 2 := by
      rw [hξ₀def.symm]
      field_simp
    rw [h1]
  have hΦd' : DifferentiableAt ℝ (fun z : ℝ × ℝ => Qp ((2 * ξ₀) * z.1) z.2)
      ((x - P.x0 t) / ε / (2 * ξ₀), t) := hPt ▸ hΦd
  have hcomp : DifferentiableAt ℝ
      (fun s => Qp ((2 * ξ₀) * ((x - P.x0 s) / ε / (2 * ξ₀))) s) t :=
    hΦd'.comp (x := t) (f := fun s : ℝ => ((x - P.x0 s) / ε / (2 * ξ₀), s)) hPd
  have hfin : DifferentiableAt ℝ (fun s => Qp ((x - P.x0 s) / ε) s) t := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show Qp ((x - P.x0 s) / ε) s = Qp ((2 * ξ₀) * ((x - P.x0 s) / ε / (2 * ξ₀))) s
    rw [mul_div_cancel₀ _ hXne]
  exact hfin.hasDerivAt
end DiplomPhysical.Pullback.ProtoR58
