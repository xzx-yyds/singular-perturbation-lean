import SingularPerturbation.FirstOrder.R46HuxxReduce

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.MatchingIntegral
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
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
namespace DiplomPhysical.Pullback.ProtoR47
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Q0_second_diff (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    DifferentiableAt ℝ (fun y => deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε)) x := by
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num

  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ s in P.stateLo..p.1, P.Am s (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) :=
    state_primitive 1 hl (f := fun y τ => P.Am y (P.x0 τ) τ 0)
      ((sampled_Am_c3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le h13)

  have hrm := i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hrp := i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hmem : ∀ ξ : ℝ, ξ ≤ 0 → φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := by
    intro ξ hξ
    obtain ⟨hz1, hz2⟩ := (q.L t).amplitude ξ hξ
    have hz0 : Qm 0 t = p₀ t - φm (P.x0 t) t := by
      have := (q.L t).match_value
      linarith [this]
    constructor
    · linarith [hrm.1, hz1]
    · have : Qm ξ t ≤ Qm 0 t := by rw [hz0]; linarith [hz2]
      have hp : p₀ t ≤ P.stateHi := by
        have h1 := (i.tr.in_interval t).2
        linarith [hrp.2, h1]
      linarith [this, hp]

  have hslice_cont : ContinuousOn (fun s => P.Am s (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := by
    have hcont := (sampled_Am_c3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (s, t)) (Icc P.stateLo P.stateHi) (Icc P.stateLo P.stateHi ×ˢ univ) :=
      fun s hs => ⟨hs, trivial⟩
    exact hcont.comp (by fun_prop) hmaps
  have hφmem : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi := hrm
  have hsplit : ∀ u ∈ Icc P.stateLo P.stateHi,
      (∫ s in (φm (P.x0 t) t)..u, P.Am s (P.x0 t) t 0)
        = (∫ s in P.stateLo..u, P.Am s (P.x0 t) t 0)
          - ∫ s in P.stateLo..(φm (P.x0 t) t), P.Am s (P.x0 t) t 0 := by
    intro u hu
    have h1i : IntervalIntegrable (fun s => P.Am s (P.x0 t) t 0) volume P.stateLo (φm (P.x0 t) t) :=
      (hslice_cont.mono (uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hφmem)).intervalIntegrable
    have h2i : IntervalIntegrable (fun s => P.Am s (P.x0 t) t 0) volume (φm (P.x0 t) t) u :=
      (hslice_cont.mono (uIcc_subset_Icc hφmem hu)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1i h2i
    linarith [hadd]
  have hderiv : ∀ ξ : ℝ, ξ ≤ 0 → deriv (fun ξ => Qm ξ t) ξ
      = (∫ s in P.stateLo..(φm (P.x0 t) t + Qm ξ t), P.Am s (P.x0 t) t 0)
        - (∫ s in P.stateLo..(φm (P.x0 t) t), P.Am s (P.x0 t) t 0) := by
    intro ξ hξ
    have hff : deriv (fun ξ => Qm ξ t) ξ
        = ∫ s in (φm (P.x0 t) t)..(φm (P.x0 t) t + Qm ξ t), P.Am s (P.x0 t) t 0 :=
      ((q.L t).first_integral ξ hξ).deriv
    exact hff.trans (hsplit _ (hmem ξ hξ))

  have hξ₀ : (x - P.x0 t) / ε < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hε
  have hdu : DifferentiableWithinAt ℝ (fun u => ∫ s in P.stateLo..u, P.Am s (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (φm (P.x0 t) t + Qm ((x - P.x0 t) / ε) t) := by
    have hpt : ((φm (P.x0 t) t + Qm ((x - P.x0 t) / ε) t, t) : ℝ × ℝ)
        ∈ Icc P.stateLo P.stateHi ×ˢ univ := ⟨hmem _ hξ₀.le, trivial⟩
    have h1 := hF.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)
      (φm (P.x0 t) t + Qm ((x - P.x0 t) / ε) t, t) hpt
    have hg : DifferentiableWithinAt ℝ (fun u : ℝ => (u, t)) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Qm ((x - P.x0 t) / ε) t) :=
      differentiableAt_id.differentiableWithinAt.prodMk
        (differentiableAt_const t).differentiableWithinAt
    exact h1.comp (φm (P.x0 t) t + Qm ((x - P.x0 t) / ε) t) hg
      (fun u hu => (⟨hu, trivial⟩ : ((u, t) : ℝ × ℝ) ∈ Icc P.stateLo P.stateHi ×ˢ univ))
  have hQξ : DifferentiableWithinAt ℝ (fun ξ => φm (P.x0 t) t + Qm ξ t) (Iic 0)
      ((x - P.x0 t) / ε) :=
    DifferentiableWithinAt.add (differentiableWithinAt_const (c := φm (P.x0 t) t))
      (((q.L t).first_integral ((x - P.x0 t) / ε) hξ₀.le).differentiableAt.differentiableWithinAt)
  have hcomp' : DifferentiableWithinAt ℝ ((fun u => ∫ s in P.stateLo..u, P.Am s (P.x0 t) t 0)
      ∘ fun ξ => φm (P.x0 t) t + Qm ξ t) (Iic 0) ((x - P.x0 t) / ε) :=
    DifferentiableWithinAt.comp (x := (x - P.x0 t) / ε) hdu hQξ (fun ξ hξ => hmem ξ hξ)
  have hcomp : DifferentiableWithinAt ℝ
      (fun ξ => ∫ s in P.stateLo..(φm (P.x0 t) t + Qm ξ t), P.Am s (P.x0 t) t 0) (Iic 0)
      ((x - P.x0 t) / ε) := by
    simpa only [Function.comp_def] using hcomp'
  have hconst : DifferentiableWithinAt ℝ
      (fun _ : ℝ => ∫ s in P.stateLo..(φm (P.x0 t) t), P.Am s (P.x0 t) t 0) (Iic 0)
      ((x - P.x0 t) / ε) :=
    differentiableWithinAt_const (c := ∫ s in P.stateLo..(φm (P.x0 t) t), P.Am s (P.x0 t) t 0)
  have heq : (fun ξ => deriv (fun ξ => Qm ξ t) ξ)
      =ᶠ[𝓝[Iic (0:ℝ)] ((x - P.x0 t) / ε)]
      (fun ξ => (∫ s in P.stateLo..(φm (P.x0 t) t + Qm ξ t), P.Am s (P.x0 t) t 0)
        - (∫ s in P.stateLo..(φm (P.x0 t) t), P.Am s (P.x0 t) t 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact hderiv ξ hξ
  have hpt_mem : ((x - P.x0 t) / ε) ∈ Iic (0 : ℝ) := hξ₀.le
  have hwithin : DifferentiableWithinAt ℝ (fun ξ => deriv (fun ξ => Qm ξ t) ξ) (Iic 0)
      ((x - P.x0 t) / ε) :=
    (hcomp.sub hconst).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hpt_mem)

  have hnhds : Iic (0 : ℝ) ∈ 𝓝 ((x - P.x0 t) / ε) := Iic_mem_nhds hξ₀
  have hat : DifferentiableAt ℝ (fun ξ => deriv (fun ξ => Qm ξ t) ξ) ((x - P.x0 t) / ε) :=
    hwithin.differentiableAt hnhds
  have hinner : DifferentiableAt ℝ (fun y : ℝ => (y - P.x0 t) / ε) x :=
    (differentiableAt_id.sub_const (P.x0 t)).div_const ε
  have hfin := hat.comp x hinner

  have : (fun y : ℝ => deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε))
      = ((fun ξ => deriv (fun ξ => Qm ξ t) ξ) ∘ fun y : ℝ => (y - P.x0 t) / ε) := rfl
  rw [this]
  exact hfin
end DiplomPhysical.Pullback.ProtoR47
