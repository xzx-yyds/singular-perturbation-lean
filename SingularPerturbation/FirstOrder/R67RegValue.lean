import SingularPerturbation.FirstOrder.R66Coeff

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR66
open DiplomPhysical.Pullback.ProtoR65Scratch
namespace DiplomPhysical.Pullback.ProtoR67
noncomputable def coefA : ℝ → ℝ := fun z =>
  -(d425.x0 0 - (-1)) *
      weightW d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
        (Function.uncurry phiM) (coordinate (-1) d425.x0 z 0, 0) /
    weightA d425.Am (Function.uncurry phiM) (coordinate (-1) d425.x0 z 0, 0)
noncomputable def coefB : ℝ → ℝ := fun z =>
  (d425.x0 0 - (-1)) *
      source d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
        (Function.uncurry phiM) (coordinate (-1) d425.x0 z 0, 0) /
    weightA d425.Am (Function.uncurry phiM) (coordinate (-1) d425.x0 z 0, 0)
theorem coordinate_mem (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (coordinate (-1) d425.x0 z 0, (0 : ℝ)) ∈ leftClosed d425.x0 := by
  have hc : coordinate (-1) d425.x0 z 0 = z - 1 := by
    simp [coordinate, d425]; ring
  rw [hc]
  have h0 : d425.x0 0 = 0 := rfl
  refine ⟨by linarith [hz.1], ?_⟩
  rw [h0]
  linarith [hz.2]
theorem coefA_eq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : coefA z = 0 := by
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hp := coordinate_mem z hz1
  have hx0 : d425.x0 0 = 0 := rfl
  unfold coefA
  rw [hx0, weightW_val _ hp, weightA_val]
  ring
theorem coefB_eq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : coefB z = -1 := by
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hp := coordinate_mem z hz1
  have hx0 : d425.x0 0 = 0 := rfl
  unfold coefB
  rw [hx0, source_val _ hp, weightA_val]
  ring
theorem factorA_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : factor coefA x = 1 := by
  have hint : (∫ s in (0 : ℝ)..x, coefA s) = 0 := by
    have h : (∫ s in (0 : ℝ)..x, coefA s) = (∫ s in (0 : ℝ)..x, (0 : ℝ)) :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le hx.1] at hs
        exact coefA_eq s ⟨hs.1, hs.2.trans hx.2⟩)
    rw [h, intervalIntegral.integral_const]
    simp
  rw [factor, hint]
  simp
theorem regM_half : regM d425 phiM 1 (-1 / 2) 0 = -1 / 2 := by
  unfold ProtoR23.regM RegularData.correction RegularSideSolver.physical
    RegularSideSolver.sol
  show variation coefA coefB 0 ((-1 / 2 - (-1)) / (d425.x0 0 - (-1))) = -1 / 2
  have hs : (-1 / 2 - (-1)) / (d425.x0 0 - (-1)) = 1 / 2 := by
    have h0 : d425.x0 0 = 0 := rfl
    rw [h0]; norm_num
  rw [hs]
  rw [variation, factorA_eq (1 / 2) (by norm_num)]
  have hInt : (∫ s in (0 : ℝ)..(1 / 2), coefB s / factor coefA s)
      = (∫ s in (0 : ℝ)..(1 / 2), (-1 : ℝ)) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
    rw [coefB_eq s ⟨hs.1, hs.2⟩, factorA_eq s ⟨hs.1, hs.2⟩]
    norm_num
  rw [hInt, intervalIntegral.integral_const]
  norm_num
end DiplomPhysical.Pullback.ProtoR67
