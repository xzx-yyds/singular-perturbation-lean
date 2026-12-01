import SingularPerturbation.SecondOrder.Rev128SecQ2PrimC1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
noncomputable def hestenesExt {H' : Type*} (side : Side) (h : ℝ → H' → ℝ) (q : ℝ × H') : ℝ := by
  classical
  exact if hq : q.1 ∈ layerDomain side then h q.1 q.2
    else 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2
theorem hestenesExt_eq_on {H' : Type*} (side : Side) (h : ℝ → H' → ℝ) {q : ℝ × H'}
    (hq : q.1 ∈ layerDomain side) : hestenesExt side h q = h q.1 q.2 := by
  classical
  rw [hestenesExt]
  exact dite_eq_left hq
theorem neg_mem_of_notMem (side : Side) {x : ℝ} (hx : x ∉ layerDomain side) :
    -x ∈ layerDomain side := by
  cases side with
  | minus =>
    simp only [layerDomain, mem_Iic, not_le] at hx ⊢
    linarith
  | plus =>
    simp only [layerDomain, mem_Ici, not_le] at hx ⊢
    linarith
theorem neg_two_mem_of_notMem (side : Side) {x : ℝ} (hx : x ∉ layerDomain side) :
    -(2 * x) ∈ layerDomain side := by
  cases side with
  | minus =>
    simp only [layerDomain, mem_Iic, not_le] at hx ⊢
    linarith
  | plus =>
    simp only [layerDomain, mem_Ici, not_le] at hx ⊢
    linarith
noncomputable def hExtL1 : (ℝ × H) →L[ℝ] (ℝ × H) :=
  ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ H).prod (ContinuousLinearMap.snd ℝ ℝ H)
noncomputable def hExtL2 : (ℝ × H) →L[ℝ] (ℝ × H) :=
  ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ H).prod (ContinuousLinearMap.snd ℝ ℝ H)
theorem hestenes_lin_id (F : (ℝ × H) →L[ℝ] ℝ) :
    (3 : ℝ) • (F.comp hExtL1) - (2 : ℝ) • (F.comp hExtL2) = F := by
  have hL1 : ∀ v : ℝ × H, hExtL1 v = (-v.1, v.2) := by
    intro v; simp [hExtL1]
  have hL2 : ∀ v : ℝ × H, hExtL2 v = (-(2 * v.1), v.2) := by
    intro v; simp [hExtL2]
  have hdecomp : ∀ v : ℝ × H, v = ((v.1, 0) : ℝ × H) + ((0, v.2) : ℝ × H) := by
    intro v; simp
  have Fneg : ∀ (a : ℝ) (x : H), F ((-a, x) : ℝ × H) = -F ((a, 0) : ℝ × H) + F ((0, x) : ℝ × H) := by
    intro a x
    have h : ((-a, x) : ℝ × H) = -((a, 0) : ℝ × H) + ((0, x) : ℝ × H) := by simp
    rw [h, map_add, map_neg]
  refine ContinuousLinearMap.ext (fun v => ?_)
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, hL1, hL2]
  rw [Fneg v.1 v.2, Fneg (2 * v.1) v.2]
  have hsmul : F ((2 * v.1, 0) : ℝ × H) = 2 * F ((v.1, 0) : ℝ × H) := by
    have h : ((2 * v.1, 0) : ℝ × H) = (2 : ℝ) • ((v.1, 0) : ℝ × H) := by simp
    rw [h, map_smul, smul_eq_mul]
  rw [hsmul, hdecomp v, map_add]
  norm_num
  ring
theorem hestenesExt_eq_off {H' : Type*} (side : Side) (h : ℝ → H' → ℝ) {q : ℝ × H'}
    (hq : q.1 ∉ layerDomain side) :
    hestenesExt side h q = 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2 := by
  rw [hestenesExt]
  exact dite_eq_right hq
theorem isClosed_layerDomain (side : Side) : IsClosed (layerDomain side) := by
  cases side with
  | minus => exact isClosed_Iic
  | plus => exact isClosed_Ici
theorem nhds_layerDomain_neg (side : Side) {x : ℝ} (hx : x ∉ layerDomain side) :
    layerDomain side ∈ 𝓝 (-x) := by
  cases side with
  | minus =>
    simp only [layerDomain, mem_Iic, not_le] at hx ⊢
    exact Iic_mem_nhds (by linarith)
  | plus =>
    simp only [layerDomain, mem_Ici, not_le] at hx ⊢
    exact Ici_mem_nhds (by linarith)
theorem nhds_layerDomain_neg_two (side : Side) {x : ℝ} (hx : x ∉ layerDomain side) :
    layerDomain side ∈ 𝓝 (-(2 * x)) := by
  cases side with
  | minus =>
    simp only [layerDomain, mem_Iic, not_le] at hx ⊢
    exact Iic_mem_nhds (by linarith)
  | plus =>
    simp only [layerDomain, mem_Ici, not_le] at hx ⊢
    exact Ici_mem_nhds (by linarith)
theorem contDiffOn_hestenesExt_Ioi {h : ℝ → H → ℝ} {side : Side} {W : Set H}
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W)) :
    ContDiffOn ℝ 1 (fun q : ℝ × H => hestenesExt side h q) (Ioi (0 : ℝ) ×ˢ W) := by
  classical
  cases side with
  | plus =>
    refine hh.mono (fun q hq => ⟨le_of_lt (mem_Ioi.mp hq.1), hq.2⟩) |>.congr (fun q hq => ?_)
    exact hestenesExt_eq_on .plus h (le_of_lt (mem_Ioi.mp hq.1))
  | minus =>
    have hmaps1 : MapsTo (fun q : ℝ × H => (-q.1, q.2)) (Ioi (0 : ℝ) ×ˢ W)
        (layerDomain .minus ×ˢ W) := by
      rintro ⟨x, w'⟩ ⟨hx, hw'⟩
      have hx' : (0 : ℝ) < x := mem_Ioi.mp hx
      refine ⟨?_, hw'⟩
      simp only [layerDomain, mem_Iic]
      linarith
    have hmaps2 : MapsTo (fun q : ℝ × H => (-(2 * q.1), q.2)) (Ioi (0 : ℝ) ×ˢ W)
        (layerDomain .minus ×ˢ W) := by
      rintro ⟨x, w'⟩ ⟨hx, hw'⟩
      have hx' : (0 : ℝ) < x := mem_Ioi.mp hx
      refine ⟨?_, hw'⟩
      simp only [layerDomain, mem_Iic]
      linarith
    have hc1 : ContDiffOn ℝ 1 (fun q : ℝ × H => (-q.1, q.2)) (Ioi (0 : ℝ) ×ˢ W) := by fun_prop
    have hc2 : ContDiffOn ℝ 1 (fun q : ℝ × H => (-(2 * q.1), q.2)) (Ioi (0 : ℝ) ×ˢ W) := by fun_prop
    have hA : ContDiffOn ℝ 1 (fun q : ℝ × H => 3 * h (-q.1) q.2) (Ioi (0 : ℝ) ×ˢ W) :=
      (contDiffOn_const (c := (3 : ℝ))).mul (hh.comp hc1 hmaps1)
    have hB : ContDiffOn ℝ 1 (fun q : ℝ × H => 2 * h (-(2 * q.1)) q.2) (Ioi (0 : ℝ) ×ˢ W) :=
      (contDiffOn_const (c := (2 : ℝ))).mul (hh.comp hc2 hmaps2)
    have hAB : ContDiffOn ℝ 1
        (fun q : ℝ × H => 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2) (Ioi (0 : ℝ) ×ˢ W) :=
      hA.sub hB
    refine hAB.congr (fun q hq => ?_)
    exact hestenesExt_eq_off .minus h (by simp only [layerDomain, mem_Iic, not_le]; exact mem_Ioi.mp hq.1)
end Rev128SecondOrderBarrier
