import SingularPerturbation.FirstOrder.R65Scratch

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR65Scratch
namespace DiplomPhysical.Pullback.ProtoR66
theorem leftClosed_eq :
    leftClosed d425.x0 = Icc (-1 : ℝ) 0 ×ˢ (univ : Set ℝ) := by
  ext p
  simp [leftClosed, d425]
theorem box_uniqueDiff (p : ℝ × ℝ) (hp : p ∈ leftClosed d425.x0) :
    UniqueDiffWithinAt ℝ (box 0 2 1 (leftClosed d425.x0))
      (graph (Function.uncurry phiM) p) := by
  have hz : graph (Function.uncurry phiM) p = (((0 : ℝ), p.1, p.2), 0) := rfl
  have hp' : p ∈ Icc (-1 : ℝ) 0 ×ˢ (univ : Set ℝ) := by
    rw [← leftClosed_eq]; exact hp
  rw [leftClosed_eq, hz]
  refine UniqueDiffWithinAt.prod ?_ (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) 0 (by norm_num))
  refine UniqueDiffWithinAt.prod (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 2) 0 (by norm_num)) ?_
  refine UniqueDiffWithinAt.prod ?_ (isOpen_univ.uniqueDiffWithinAt (mem_univ _))
  exact uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0) p.1 hp'.1
theorem weightA_val (p : ℝ × ℝ) :
    weightA d425.Am (Function.uncurry phiM) p = 1 := by
  simp [weightA, full, graph, d425, phiM, Function.uncurry]
theorem Am_direction_state (p : ℝ × ℝ) (_hp : p ∈ leftClosed d425.x0) :
    SideJets.direction (box 0 2 1 (leftClosed d425.x0)) (full d425.Am) ((1, 0, 0), 0)
      (graph (Function.uncurry phiM) p) = 0 := by
  rw [SideJets.direction]
  have hf : full d425.Am = fun _ : BoxPoint => (1 : ℝ) := rfl
  rw [hf, fderivWithin_const_apply]
  simp
theorem Am_direction_eps (p : ℝ × ℝ) (_hp : p ∈ leftClosed d425.x0) :
    SideJets.direction (box 0 2 1 (leftClosed d425.x0)) (full d425.Am) (0, 1)
      (graph (Function.uncurry phiM) p) = 0 := by
  rw [SideJets.direction]
  have hf : full d425.Am = fun _ : BoxPoint => (1 : ℝ) := rfl
  rw [hf, fderivWithin_const_apply]
  simp
theorem fm_direction_state (p : ℝ × ℝ) (hp : p ∈ leftClosed d425.x0) :
    SideJets.direction (box 0 2 1 (leftClosed d425.x0)) (full d425.fm) ((1, 0, 0), 0)
      (graph (Function.uncurry phiM) p) = 0 := by
  rw [SideJets.direction]
  have hf : full d425.fm = fun z : BoxPoint => z.2 := rfl
  rw [hf, fderivWithin_snd (box_uniqueDiff p hp)]
  simp
theorem fm_direction_eps (p : ℝ × ℝ) (hp : p ∈ leftClosed d425.x0) :
    SideJets.direction (box 0 2 1 (leftClosed d425.x0)) (full d425.fm) (0, 1)
      (graph (Function.uncurry phiM) p) = 1 := by
  rw [SideJets.direction]
  have hf : full d425.fm = fun z : BoxPoint => z.2 := rfl
  rw [hf, fderivWithin_snd (box_uniqueDiff p hp)]
  simp
theorem g_direction_zero (v p : ℝ × ℝ) :
    SideJets.direction (leftClosed d425.x0) (Function.uncurry phiM) v p = 0 := by
  rw [SideJets.direction]
  have hf : Function.uncurry phiM = fun _ : ℝ × ℝ => (0 : ℝ) := rfl
  rw [hf, fderivWithin_const_apply]
  simp
theorem weightW_val (p : ℝ × ℝ) (hp : p ∈ leftClosed d425.x0) :
    weightW d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
      (Function.uncurry phiM) p = 0 := by
  rw [weightW]
  rw [Am_direction_state p hp, fm_direction_state p hp, g_direction_zero]
  ring
theorem source_val (p : ℝ × ℝ) (hp : p ∈ leftClosed d425.x0) :
    source d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
      (Function.uncurry phiM) p = -1 := by
  rw [source]
  have h2 : SideJets.direction (leftClosed d425.x0)
      (SideJets.direction (leftClosed d425.x0) (Function.uncurry phiM) (1, 0)) (1, 0) p = 0 := by
    have hc : SideJets.direction (leftClosed d425.x0) (Function.uncurry phiM) (1, 0)
        = fun _ : ℝ × ℝ => (0 : ℝ) := by
      funext q
      exact g_direction_zero _ q
    rw [SideJets.direction, hc, fderivWithin_const_apply]
    simp
  rw [h2, g_direction_zero, g_direction_zero, Am_direction_eps p hp, fm_direction_eps p hp]
  ring
theorem regM_solves :
    Solves d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
      (Function.uncurry phiM) (-1) d425.T d425.x0 (regM d425 phiM 1) :=
  left_correction reducedOnSides (by norm_num) contDiff_const
    (by fun_prop : ContDiff ℝ 2 d425.um)
    (by unfold full; fun_prop) (by unfold full; fun_prop)
    (by intro z hz; rfl) (by intro z hz; rfl)
theorem regM_hasDerivAt (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 0) :
    HasDerivAt (fun y => regM d425 phiM 1 y 0) (-1) x := by
  have hp : (x, (0 : ℝ)) ∈ leftClosed d425.x0 := by
    refine ⟨hx.1.le, ?_⟩
    have h : d425.x0 0 = 0 := rfl
    rw [h]
    linarith [hx.2]
  have hr : (x - (-1)) / (d425.x0 0 - (-1)) ∈ Ioo (0 : ℝ) 1 := by
    have h : (x - (-1)) / (d425.x0 0 - (-1)) = x + 1 := by
      simp [d425]
    rw [h]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd := regM_solves.2.2.2 x 0 hr
  have hcoef : (source d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
        (Function.uncurry phiM) (x, 0)
      - weightW d425.Am d425.fm (box 0 2 1 (leftClosed d425.x0)) (leftClosed d425.x0)
        (Function.uncurry phiM) (x, 0) * regM d425 phiM 1 x 0)
      / weightA d425.Am (Function.uncurry phiM) (x, 0) = -1 := by
    rw [source_val (x, 0) hp, weightW_val (x, 0) hp, weightA_val (x, 0)]
    ring
  rw [hcoef] at hd
  exact hd
end DiplomPhysical.Pullback.ProtoR66
