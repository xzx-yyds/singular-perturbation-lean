import SingularPerturbation.FirstOrder.R50RightHuxx

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.MatchingIntegral
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR7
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
open DiplomPhysical.Pullback.ProtoR47
open DiplomPhysical.Pullback.ProtoR48
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR50
namespace DiplomPhysical.Pullback.ProtoR51
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem rightClosed_mem_nhds (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    rightClosed P.x0 ∈ 𝓝 (x, t) := by
  have hcont : Continuous (fun p : ℝ × ℝ => P.x0 p.2 - p.1) :=
    (i.h.geometry.interface_continuous.comp continuous_snd).sub continuous_fst
  have hneg : (fun p : ℝ × ℝ => P.x0 p.2 - p.1) (x, t) < 0 := by
    simpa using sub_neg.mpr hx.1
  have h1 : {p : ℝ × ℝ | P.x0 p.2 - p.1 < 0} ∈ 𝓝 (x, t) :=
    hcont.isOpen_preimage _ isOpen_Iio |>.mem_nhds hneg
  have h2 : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝 (x, t) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hx.2
  have hsub : {p : ℝ × ℝ | P.x0 p.2 - p.1 < 0} ∩ {p : ℝ × ℝ | p.1 < 1} ⊆ rightClosed P.x0 := by
    rintro ⟨a, b⟩ ⟨hlt, hlt2⟩
    exact ⟨sub_neg.mp hlt |>.le, hlt2.le⟩
  exact mem_of_superset (inter_mem h1 h2) hsub
set_option maxHeartbeats 16000000 in
theorem phi_right_piece (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    DifferentiableAt ℝ (fun y => -(P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)) x := by
  have h2n : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let D := rightClosed P.x0
  let K := box P.stateLo P.stateHi E D
  have hDnhds : D ∈ 𝓝 (x, t) := rightClosed_mem_nhds (P := P) (φm := φm) (φp := φp) (E := E) i hx
  have hφd : DifferentiableAt ℝ (fun y : ℝ => φp y t) x :=
    (i.h.ode_p (x, t) ⟨hx.1, hx.2⟩).differentiableAt
  let path : ℝ → BoxPoint := fun y => ((φp y t, y, t), 0)
  have hpathd : DifferentiableAt ℝ path x := by
    unfold path
    fun_prop
  have hA : {y : ℝ | φp y t ∈ Icc P.stateLo P.stateHi} ∈ 𝓝 x := by
    refine mem_of_superset (Ioo_mem_nhds hx.1 hx.2) ?_
    intro y hy
    exact i.h.range_p (y, t) ⟨hy.1.le, hy.2.le⟩
  have hB : {y : ℝ | (y, t) ∈ D} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun y : ℝ => (y, t)) x := by fun_prop
    exact hc.preimage_mem_nhds hDnhds
  have hpre : path ⁻¹' K ∈ 𝓝 x := by
    refine mem_of_superset (inter_mem hA hB) ?_
    rintro y ⟨hy1, hy2⟩
    exact ⟨⟨⟨hy1.1, hy1.2⟩, hy2⟩, le_rfl, i.hE.le⟩
  have hmemK : ((φp x t, x, t), 0) ∈ K :=
    ⟨⟨i.h.range_p (x, t) ⟨hx.1.le, hx.2.le⟩, ⟨hx.1.le, hx.2.le⟩⟩, le_rfl, i.hE.le⟩
  have hfpd : DifferentiableWithinAt ℝ (full P.fp) K ((φp x t, x, t), 0) :=
    (i.hfp.differentiableOn h2n) _ hmemK
  have hApd : DifferentiableWithinAt ℝ (full P.Ap) K ((φp x t, x, t), 0) :=
    (i.hAp.differentiableOn h2n) _ hmemK
  have hfp_path : DifferentiableAt ℝ (fun y => P.fp (φp y t) y t 0) x := by
    have hc := DifferentiableWithinAt.comp (x := x) hfpd hpathd.differentiableWithinAt
      (fun y hy => hy)
    exact hc.differentiableAt hpre
  have hAp_path : DifferentiableAt ℝ (fun y => P.Ap (φp y t) y t 0) x := by
    have hc := DifferentiableWithinAt.comp (x := x) hApd hpathd.differentiableWithinAt
      (fun y hy => hy)
    exact hc.differentiableAt hpre
  have hne : P.Ap (φp x t) x t 0 ≠ 0 :=
    (i.h.sign_p (x, t) ⟨hx.1.le, hx.2.le⟩).ne
  exact (hfp_path.div hAp_path hne).neg
set_option maxHeartbeats 16000000 in
theorem Q0_right_second (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    DifferentiableAt ℝ (fun y => deriv (fun ξ => Qp ξ t) ((y - P.x0 t) / ε)) x := by
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ s in P.stateLo..p.1, P.Ap s (P.x0 p.2) p.2 0)
      (Icc P.stateLo P.stateHi ×ˢ univ) :=
    state_primitive 1 hl (f := fun y τ => P.Ap y (P.x0 τ) τ 0)
      ((sampled_Ap_c3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le h13)
  have hrm := i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hrp := i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩

  have hmem : ∀ ξ : ℝ, 0 ≤ ξ → φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := by
    intro ξ hξ
    obtain ⟨hz1, hz2⟩ := (q.R t).amplitude ξ hξ
    have hz0 : Qp 0 t = p₀ t - φp (P.x0 t) t := by
      have h := (q.R t).match_value
      linarith
    have hp₀lo : P.stateLo < p₀ t := by
      have h1 := (i.tr.in_interval t).1
      linarith [hrm.1, h1]
    constructor
    · have : p₀ t - φp (P.x0 t) t ≤ Qp ξ t := by linarith [hz0 ▸ hz1]
      linarith
    · linarith [hz2, hrp.2]
  have hslice_cont : ContinuousOn (fun s => P.Ap s (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := by
    have hcont := (sampled_Ap_c3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (s, t)) (Icc P.stateLo P.stateHi)
        (Icc P.stateLo P.stateHi ×ˢ univ) := fun s hs => ⟨hs, trivial⟩
    exact hcont.comp (by fun_prop) hmaps
  have hφmem : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi := hrp
  have hsplit : ∀ u ∈ Icc P.stateLo P.stateHi,
      (∫ s in (φp (P.x0 t) t)..u, P.Ap s (P.x0 t) t 0)
        = (∫ s in P.stateLo..u, P.Ap s (P.x0 t) t 0)
          - ∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0 := by
    intro u hu
    have h1i : IntervalIntegrable (fun s => P.Ap s (P.x0 t) t 0) volume P.stateLo (φp (P.x0 t) t) :=
      (hslice_cont.mono (uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hφmem)).intervalIntegrable
    have h2i : IntervalIntegrable (fun s => P.Ap s (P.x0 t) t 0) volume (φp (P.x0 t) t) u :=
      (hslice_cont.mono (uIcc_subset_Icc hφmem hu)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1i h2i
    have hBA : (∫ s in P.stateLo..u, P.Ap s (P.x0 t) t 0)
        = (∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0)
          + ∫ s in (φp (P.x0 t) t)..u, P.Ap s (P.x0 t) t 0 := hadd.symm
    rw [hBA]
    ring
  have hderiv : ∀ ξ : ℝ, 0 ≤ ξ → deriv (fun ξ => Qp ξ t) ξ
      = (∫ s in P.stateLo..(φp (P.x0 t) t + Qp ξ t), P.Ap s (P.x0 t) t 0)
        - (∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0) := by
    intro ξ hξ
    have hff : deriv (fun ξ => Qp ξ t) ξ
        = ∫ s in (φp (P.x0 t) t)..(φp (P.x0 t) t + Qp ξ t), P.Ap s (P.x0 t) t 0 :=
      ((q.R t).first_integral ξ hξ).deriv
    exact hff.trans (hsplit _ (hmem ξ hξ))
  have hξ₀ : 0 < (x - P.x0 t) / ε := div_pos (by linarith [hx.1]) hε
  have hdu : DifferentiableWithinAt ℝ (fun u => ∫ s in P.stateLo..u, P.Ap s (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (φp (P.x0 t) t + Qp ((x - P.x0 t) / ε) t) := by
    have hpt : ((φp (P.x0 t) t + Qp ((x - P.x0 t) / ε) t, t) : ℝ × ℝ)
        ∈ Icc P.stateLo P.stateHi ×ˢ univ := ⟨hmem _ hξ₀.le, trivial⟩
    have h1 := hF.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)
      (φp (P.x0 t) t + Qp ((x - P.x0 t) / ε) t, t) hpt
    have hg : DifferentiableWithinAt ℝ (fun u : ℝ => (u, t)) (Icc P.stateLo P.stateHi)
        (φp (P.x0 t) t + Qp ((x - P.x0 t) / ε) t) :=
      differentiableAt_id.differentiableWithinAt.prodMk
        (differentiableAt_const t).differentiableWithinAt
    exact h1.comp (φp (P.x0 t) t + Qp ((x - P.x0 t) / ε) t) hg
      (fun u hu => (⟨hu, trivial⟩ : ((u, t) : ℝ × ℝ) ∈ Icc P.stateLo P.stateHi ×ˢ univ))
  have hQξ : DifferentiableWithinAt ℝ (fun ξ => φp (P.x0 t) t + Qp ξ t) (Ici 0)
      ((x - P.x0 t) / ε) :=
    DifferentiableWithinAt.add (differentiableWithinAt_const (c := φp (P.x0 t) t))
      (((q.R t).first_integral ((x - P.x0 t) / ε) hξ₀.le).differentiableAt.differentiableWithinAt)
  have hcomp' : DifferentiableWithinAt ℝ ((fun u => ∫ s in P.stateLo..u, P.Ap s (P.x0 t) t 0)
      ∘ fun ξ => φp (P.x0 t) t + Qp ξ t) (Ici 0) ((x - P.x0 t) / ε) :=
    DifferentiableWithinAt.comp (x := (x - P.x0 t) / ε) hdu hQξ (fun ξ hξ => hmem ξ hξ)
  have hcomp : DifferentiableWithinAt ℝ
      (fun ξ => ∫ s in P.stateLo..(φp (P.x0 t) t + Qp ξ t), P.Ap s (P.x0 t) t 0) (Ici 0)
      ((x - P.x0 t) / ε) := by
    simpa only [Function.comp_def] using hcomp'
  have hconst : DifferentiableWithinAt ℝ
      (fun _ : ℝ => ∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0) (Ici 0)
      ((x - P.x0 t) / ε) :=
    differentiableWithinAt_const (c := ∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0)
  have heq : (fun ξ => deriv (fun ξ => Qp ξ t) ξ)
      =ᶠ[𝓝[Ici (0:ℝ)] ((x - P.x0 t) / ε)]
      (fun ξ => (∫ s in P.stateLo..(φp (P.x0 t) t + Qp ξ t), P.Ap s (P.x0 t) t 0)
        - (∫ s in P.stateLo..(φp (P.x0 t) t), P.Ap s (P.x0 t) t 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact hderiv ξ hξ
  have hpt_mem : ((x - P.x0 t) / ε) ∈ Ici (0 : ℝ) := hξ₀.le
  have hwithin : DifferentiableWithinAt ℝ (fun ξ => deriv (fun ξ => Qp ξ t) ξ) (Ici 0)
      ((x - P.x0 t) / ε) :=
    (hcomp.sub hconst).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hpt_mem)
  have hat : DifferentiableAt ℝ (fun ξ => deriv (fun ξ => Qp ξ t) ξ) ((x - P.x0 t) / ε) :=
    hwithin.differentiableAt (Ici_mem_nhds hξ₀)
  have hinner : DifferentiableAt ℝ (fun y : ℝ => (y - P.x0 t) / ε) x :=
    (differentiableAt_id.sub_const (P.x0 t)).div_const ε
  have hfin : DifferentiableAt ℝ ((fun ξ => deriv (fun ξ => Qp ξ t) ξ)
      ∘ fun y : ℝ => (y - P.x0 t) / ε) x := hat.comp x hinner
  simpa only [Function.comp_def] using hfin
end DiplomPhysical.Pullback.ProtoR51
