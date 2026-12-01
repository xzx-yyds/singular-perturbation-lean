import SingularPerturbation.FirstOrder.R4Freeze

open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR4
namespace DiplomPhysical.Pullback.ProtoR4Fix
variable {l r : ℝ} {f : ℝ → ℝ → ℝ}
theorem sampled_time_c1 (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {y : ℝ} (hy : y ∈ Icc l r) : ContDiff ℝ 1 (fun s => f y s) := by
  apply contDiffOn_univ.mp
  exact hf.comp (f := fun s : ℝ => (y, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun s _ => ⟨hy, trivial⟩)
theorem sampled_time_hasDerivAt (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {y : ℝ} (hy : y ∈ Icc l r) (t : ℝ) :
    HasDerivAt (fun s => f y s) (deriv (fun s => f y s) t) t :=
  ((sampled_time_c1 hf hy).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0) t).hasDerivAt
theorem sampled_time_deriv_continuousOn (hl : l < r)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => f p.1 s) p.2) (Icc l r ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc l r ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hl).prod uniqueDiffOn_univ
  have hc : ContinuousOn
      (fun p : ℝ × ℝ => fderivWithin ℝ (Function.uncurry f) (Icc l r ×ˢ univ) p (0, 1))
      (Icc l r ×ˢ univ) :=
    (hf.continuousOn_fderivWithin hu (by norm_num : (1 : ℕ∞ω) ≤ 1)).clm_apply continuousOn_const
  refine hc.congr ?_
  intro p hp
  have hD := (hf.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0) p hp).hasFDerivWithinAt
  have hcr : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have H : HasDerivAt (Function.uncurry f ∘ fun s : ℝ => (p.1, s))
      ((fderivWithin ℝ (Function.uncurry f) (Icc l r ×ˢ univ) p) (0, 1)) p.2 :=
    HasFDerivWithinAt.comp_hasDerivAt (x := p.2) (f := fun s : ℝ => (p.1, s)) hD hcr
      (Eventually.of_forall fun s =>
        (show (p.1, s) ∈ Icc l r ×ˢ univ from ⟨hp.1, trivial⟩))
  have Hd := H.deriv
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using Hd
theorem frozen_endpoint_hasDerivAt (hl : l < r)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Icc l r ×ˢ univ))
    {α β : ℝ} (hα : α ∈ Icc l r) (hβ : β ∈ Icc l r) (t : ℝ) :
    HasDerivAt (fun s => ∫ v in α..β, f v s)
      (∫ v in α..β, deriv (fun s => f v s) t) t := by
  let Rl : ℝ → ℝ := fun y => (projIcc l r hl.le y : ℝ)
  have hRl : ∀ y, Rl y ∈ Icc l r := fun y => (projIcc l r hl.le y).property
  have hRl_eq : ∀ {y : ℝ}, y ∈ Icc l r → Rl y = y := by
    intro y hy
    simp only [Rl, projIcc_of_mem hl.le hy]
  have hcr : Continuous (fun p : ℝ × ℝ => (Rl p.1, p.2)) :=
    ((continuous_subtype_val.comp (continuous_projIcc (h := hl.le))).comp continuous_fst).prodMk
      continuous_snd
  have hmem : ∀ p : ℝ × ℝ, (Rl p.1, p.2) ∈ Icc l r ×ˢ univ := fun p => ⟨hRl p.1, trivial⟩
  have hF : Continuous (fun p : ℝ × ℝ => f (Rl p.1) p.2) :=
    hf.continuousOn.comp_continuous hcr hmem
  have hFt : Continuous (fun p : ℝ × ℝ => deriv (fun s => f (Rl p.1) s) p.2) :=
    (sampled_time_deriv_continuousOn hl hf).comp_continuous hcr hmem
  have hd : ∀ y t, HasDerivAt (fun s => f (Rl y) s) (deriv (fun s => f (Rl y) s) t) t :=
    fun y t => sampled_time_hasDerivAt hf (hRl y) t
  have H := DiplomEngine.FirstOrderGeneral.integral_hasDerivAt_of_continuous_partial
    (F := fun y s => f (Rl y) s) (Ft := fun y s => deriv (fun z => f (Rl y) z) s)
    hF hFt hd α β t
  have e1 : (fun s => ∫ v in α..β, f (Rl v) s) = (fun s => ∫ v in α..β, f v s) := by
    funext s
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hRl_eq (uIcc_subset_Icc hα hβ hv)]
  have e2 : (∫ v in α..β, deriv (fun s => f (Rl v) s) t)
      = ∫ v in α..β, deriv (fun s => f v s) t := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hRl_eq (uIcc_subset_Icc hα hβ hv)]
  simpa only [e1, e2] using H
theorem sampled_Am_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => P.Am p.1 (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) := by
  have hg : ContDiff ℝ 3 (fun q : ℝ × ℝ => (q.1, P.x0 q.2, q.2)) :=
    contDiff_fst.prodMk ((i.hx.comp contDiff_snd).prodMk contDiff_snd)
  exact i.sAm.comp hg.contDiffOn
    (fun q hq => ⟨hq.1, ⟨(i.h.geometry.interface_inside q.2).1.le, le_rfl⟩⟩)
theorem sampled_Ap_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => P.Ap p.1 (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) := by
  have hg : ContDiff ℝ 3 (fun q : ℝ × ℝ => (q.1, P.x0 q.2, q.2)) :=
    contDiff_fst.prodMk ((i.hx.comp contDiff_snd).prodMk contDiff_snd)
  exact i.sAp.comp hg.contDiffOn
    (fun q hq => ⟨hq.1, ⟨le_rfl, (i.h.geometry.interface_inside q.2).2.le⟩⟩)
end DiplomPhysical.Pullback.ProtoR4Fix
