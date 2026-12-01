import SingularPerturbation.FirstOrder.Rev30RegValueGap
import SingularPerturbation.FirstOrder.Rev37UxPieces

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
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
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev39
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_spatial_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ξ t : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun u => Qp u t)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp ((2 * ξ) * z.1) z.2)
        strip ((1 / 2 : ℝ), t)) (1 / (2 * ξ), 0)) ξ := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hXpos : 0 < 2 * ξ := by linarith
  have hXne : (2 * ξ) ≠ 0 := ne_of_gt hXpos
  have hXge : (0 : ℝ) ≤ 2 * ξ := le_of_lt hXpos
  have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qp ((2 * ξ) * z.1) z.2) strip :=
    seg.2 (2 * ξ) hXge
  have hnhds : strip ∈ 𝓝 (((1 / 2 : ℝ), t) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) univ_mem
  have hD : HasFDerivAt (fun z : ℝ × ℝ => Qp ((2 * ξ) * z.1) z.2)
      (fderivWithin ℝ (fun z : ℝ × ℝ => Qp ((2 * ξ) * z.1) z.2) strip ((1 / 2 : ℝ), t))
      ((1 / 2 : ℝ), t) :=
    ((hΦ.differentiableOn one_ne_zero _ (mem_of_mem_nhds hnhds)).hasFDerivWithinAt).hasFDerivAt
      hnhds

  have hbase : ξ / (2 * ξ) = 1 / 2 := by
    field_simp
  have hcurve : HasDerivAt (fun u : ℝ => (u / (2 * ξ), t)) (1 / (2 * ξ), (0 : ℝ)) ξ :=
    ((hasDerivAt_id ξ).div_const (2 * ξ)).prodMk (hasDerivAt_const (x := ξ) (c := t))
  have hcomp : HasDerivAt (fun u => Qp ((2 * ξ) * (u / (2 * ξ))) t)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp ((2 * ξ) * z.1) z.2) strip ((1 / 2 : ℝ), t))
        (1 / (2 * ξ), 0)) ξ :=
    hD.comp_hasDerivAt_of_eq ξ hcurve (by rw [hbase])
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [mul_div_cancel₀ u hXne]
theorem regP_spatial_right (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => regP P φp E y t)
      ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip ((x - 1) / (P.x0 t - 1), t)) (1, 0)
        / (P.x0 t - 1)) x := by
  have hV : ContDiffOn ℝ 1 (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      DiplomPhysical.Pullback.JointVariation.strip :=
    DiplomPhysical.Pullback.ProtoR7.variation_c1 0
      (DiplomPhysical.Pullback.ProtoR7Phys.right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) i).1
      (DiplomPhysical.Pullback.ProtoR7Phys.right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) i).2
  have hz := DiplomPhysical.Pullback.Rev29.z_mem_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hx
  have hN := DiplomPhysical.Pullback.Rev29.strip_nhds_right (z := (x - 1) / (P.x0 t - 1))
    (t := t) hz
  have hD : HasFDerivAt (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
        DiplomPhysical.Pullback.JointVariation.strip ((x - 1) / (P.x0 t - 1), t))
      ((x - 1) / (P.x0 t - 1), t) :=
    ((hV.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hcurve : HasDerivAt (fun y : ℝ => ((y - 1) / (P.x0 t - 1), t))
      ((1 / (P.x0 t - 1)), (0 : ℝ)) x :=
    DiplomPhysical.Pullback.Rev37.curve_reg (P := P) (x := x) (t := t)
      (by have := (i.h.geometry.interface_inside t).2; linarith)
  have hcomp : HasDerivAt
      (fun y => DiplomPhysical.Pullback.A1RightTime.VRight P E φp ((y - 1) / (P.x0 t - 1), t))
      ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip ((x - 1) / (P.x0 t - 1), t))
        (1 / (P.x0 t - 1), 0)) x :=
    hD.comp_hasDerivAt_of_eq x hcurve rfl

  have hcongr := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      show regP P φp E y t
        = DiplomPhysical.Pullback.A1RightTime.VRight P E φp ((y - 1) / (P.x0 t - 1), t)
      show regP P φp E y t
        = DiplomPhysical.FiniteInterval.variation
            (fun z => DiplomPhysical.Pullback.ProtoR7Phys.alphaR P E φp z t)
            (fun z => DiplomPhysical.Pullback.ProtoR7Phys.betaR P E φp z t) 0
            ((y - 1) / (P.x0 t - 1))
      rw [DiplomPhysical.Pullback.ProtoR26.regP_eq_regSolP]
      exact DiplomPhysical.Pullback.ProtoR52.regSolP_eq_variation (P := P) (φp := φp) (E := E) _ t)
  refine hcongr.congr_deriv ?_
  have hsm : ((1 / (P.x0 t - 1)), (0 : ℝ)) = (1 / (P.x0 t - 1)) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hsm, map_smul]
  ring
end DiplomPhysical.Pullback.Rev39
