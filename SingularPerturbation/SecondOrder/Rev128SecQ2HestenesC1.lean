import SingularPerturbation.SecondOrder.Rev128SecQ2Hestenes

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem hasFDerivWithinAt_phi (q : ℝ × H) (u : Set (ℝ × H)) :
    HasFDerivWithinAt (fun z : ℝ × H => (-z.1, z.2)) hExtL1 u q := by
  have hfun : (fun z : ℝ × H => (-z.1, z.2)) = ⇑hExtL1 := by
    funext z; simp [hExtL1]
  rw [hfun, hasFDerivWithinAt_iff_isLittleO]
  have hzero : (fun x' : ℝ × H => hExtL1 x' - hExtL1 q - hExtL1 (x' - q)) = fun _ => (0 : ℝ × H) := by
    funext x'; rw [map_sub, sub_self]
  rw [hzero]
  exact isLittleO_zero _ _
theorem hasFDerivWithinAt_phi2 (q : ℝ × H) (u : Set (ℝ × H)) :
    HasFDerivWithinAt (fun z : ℝ × H => (-(2 * z.1), z.2)) hExtL2 u q := by
  have hfun : (fun z : ℝ × H => (-(2 * z.1), z.2)) = ⇑hExtL2 := by
    funext z; simp [hExtL2]
  rw [hfun, hasFDerivWithinAt_iff_isLittleO]
  have hzero : (fun x' : ℝ × H => hExtL2 x' - hExtL2 q - hExtL2 (x' - q)) = fun _ => (0 : ℝ × H) := by
    funext x'; rw [map_sub, sub_self]
  rw [hzero]
  exact isLittleO_zero _ _
theorem contDiff_phi : ContDiff ℝ 1 (fun z : ℝ × H => (-z.1, z.2)) := by fun_prop
theorem contDiff_phi2 : ContDiff ℝ 1 (fun z : ℝ × H => (-(2 * z.1), z.2)) := by fun_prop
variable {h : ℝ → H → ℝ} {side : Side} {W : Set H}
theorem contDiffAt_hestenesExt_interior (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hz : z.2 ∈ W) (hint : layerDomain side ∈ 𝓝 z.1) :
    ContDiffAt ℝ 1 (fun q : ℝ × H => hestenesExt side h q) z := by
  have hmem : layerDomain side ×ˢ W ∈ 𝓝 z := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hint (hW.mem_nhds hz)
  have hH2 : ContDiffAt ℝ 1 (fun q : ℝ × H => h q.1 q.2) z := hh.contDiffAt hmem
  have hev : (fun q : ℝ × H => hestenesExt side h q) =ᶠ[𝓝 z] (fun q : ℝ × H => h q.1 q.2) :=
    Filter.eventually_of_mem hmem (fun q hq => hestenesExt_eq_on side h hq.1)
  have hz' : z ∈ layerDomain side ×ˢ W := mem_of_mem_nhds hmem
  have hx : hestenesExt side h z = h z.1 z.2 := hestenesExt_eq_on side h hz'.1
  exact contDiffWithinAt_univ.mp
    (ContDiffWithinAt.congr_of_eventuallyEq hH2.contDiffWithinAt (by simpa using hev) (by simpa using hx))
theorem contDiffAt_hestenesExt_exterior (hW : IsOpen W)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × H => h q.1 q.2) (layerDomain side ×ˢ W))
    {z : ℝ × H} (hz : z.2 ∈ W) (hx : z.1 ∉ layerDomain side) :
    ContDiffAt ℝ 1 (fun q : ℝ × H => hestenesExt side h q) z := by
  have hint1 : layerDomain side ∈ 𝓝 (-z.1) := nhds_layerDomain_neg side hx
  have hint2 : layerDomain side ∈ 𝓝 (-(2 * z.1)) := nhds_layerDomain_neg_two side hx
  have hmem1 : layerDomain side ×ˢ W ∈ 𝓝 (-z.1, z.2) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hint1 (hW.mem_nhds hz)
  have hmem2 : layerDomain side ×ˢ W ∈ 𝓝 (-(2 * z.1), z.2) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hint2 (hW.mem_nhds hz)
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × H => h q.1 q.2) (-z.1, z.2) := hh.contDiffAt hmem1
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × H => h q.1 q.2) (-(2 * z.1), z.2) := hh.contDiffAt hmem2
  have hc1 : ContDiffAt ℝ 1 ((fun q : ℝ × H => h q.1 q.2) ∘ fun q : ℝ × H => (-q.1, q.2)) z :=
    h1.comp z contDiff_phi.contDiffAt
  have hc2 : ContDiffAt ℝ 1 ((fun q : ℝ × H => h q.1 q.2) ∘ fun q : ℝ × H => (-(2 * q.1), q.2)) z :=
    h2.comp z contDiff_phi2.contDiffAt
  have hcomb : ContDiffAt ℝ 1
      (fun q : ℝ × H => 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2) z :=
    ((contDiffAt_const (c := (3 : ℝ))).mul hc1).sub ((contDiffAt_const (c := (2 : ℝ))).mul hc2)
  have hout : (layerDomain side)ᶜ ×ˢ (univ : Set H) ∈ 𝓝 z := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isClosed_layerDomain side).isOpen_compl.mem_nhds hx) univ_mem
  have hev : (fun q : ℝ × H => hestenesExt side h q)
      =ᶠ[𝓝 z] (fun q : ℝ × H => 3 * h (-q.1) q.2 - 2 * h (-(2 * q.1)) q.2) :=
    Filter.eventually_of_mem hout (fun q hq => hestenesExt_eq_off side h hq.1)
  have hx0 : hestenesExt side h z = 3 * h (-z.1) z.2 - 2 * h (-(2 * z.1)) z.2 :=
    hestenesExt_eq_off side h hx
  exact contDiffWithinAt_univ.mp
    (ContDiffWithinAt.congr_of_eventuallyEq hcomb.contDiffWithinAt (by simpa using hev) (by simpa using hx0))
theorem eq_zero_of_mem_not_nhds (side : Side) {x : ℝ} (hx : x ∈ layerDomain side)
    (hnh : layerDomain side ∉ 𝓝 x) : x = 0 := by
  cases side with
  | minus =>
    simp only [layerDomain, mem_Iic] at hx
    by_contra hne
    exact hnh (Iic_mem_nhds (lt_of_le_of_ne hx hne))
  | plus =>
    simp only [layerDomain, mem_Ici] at hx
    by_contra hne
    exact hnh (Ici_mem_nhds (lt_of_le_of_ne hx (Ne.symm hne)))
end Rev128SecondOrderBarrier
