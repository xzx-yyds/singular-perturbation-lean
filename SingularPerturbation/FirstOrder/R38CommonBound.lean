import SingularPerturbation.FirstOrder.R37FullUn2

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.InterfaceJets
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR32
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR6D
namespace DiplomPhysical.Pullback.ProtoR38
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def AL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.Am
    ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
noncomputable def FL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.fm
    ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
noncomputable def SL (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.source P.Am P.fm
    (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
    (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def WL (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightW P.Am P.fm
    (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
    (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
theorem chartMapL_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((φm (coordinate (-1) P.x0 p.1 p.2) p.2, coordinate (-1) P.x0 p.1 p.2, p.2), (0:ℝ))) strip := by
  have hφ := chart_continuous_phi (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hcoord : Continuous (fun p : ℝ × ℝ => coordinate (-1) P.x0 p.1 p.2) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))
  have ht : ContinuousOn (fun p : ℝ × ℝ => p.2) strip :=
    (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
  have htriple : ContinuousOn (fun p : ℝ × ℝ =>
      (φm (coordinate (-1) P.x0 p.1 p.2) p.2, coordinate (-1) P.x0 p.1 p.2, p.2)) strip :=
    hφ.prodMk (hcoord.continuousOn.prodMk ht)
  exact htriple.prodMk continuousOn_const
theorem chartMapL_mem (i : Inputs P φm φp p₀ E) :
    MapsTo (fun p : ℝ × ℝ =>
      ((φm (coordinate (-1) P.x0 p.1 p.2) p.2, coordinate (-1) P.x0 p.1 p.2, p.2), (0:ℝ)))
      strip (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) := by
  intro p hp
  have hcl : (coordinate (-1) P.x0 p.1 p.2, p.2) ∈ leftClosed P.x0 :=
    coordinate_left_closed _ p.1 p.2 (i.h.geometry.interface_inside p.2).1 hp.1
  exact ⟨⟨i.h.range_m (coordinate (-1) P.x0 p.1 p.2, p.2) hcl, hcl⟩, le_rfl, i.hE.le⟩
theorem AL_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => AL P φm p.1 p.2) strip := by
  have h := (i.hAm.continuousOn).comp (chartMapL_continuous (P := P) (E := E) i)
    (chartMapL_mem (P := P) (E := E) i)
  simpa only [Function.comp_def, AL] using h
theorem FL_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => FL P φm p.1 p.2) strip := by
  have h := (i.hfm.continuousOn).comp (chartMapL_continuous (P := P) (E := E) i)
    (chartMapL_mem (P := P) (E := E) i)
  simpa only [Function.comp_def, FL] using h
set_option maxHeartbeats 8000000 in
theorem dataL_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => SL P φm E p.1 p.2) strip ∧
    ContinuousOn (fun p : ℝ × ℝ => WL P φm E p.1 p.2) strip := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
    (left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le h23
  have hud : UniqueDiffOn ℝ (leftClosed P.x0) := SideJets.uniqueDiff_left i.h.geometry (i.hx.of_le h13)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm)
    (state_interval_nondegenerate i.h) i.hE hud hg
    (fun _ hp => i.h.range_m _ hp) (i.hAm.of_le h12) (i.hfm.of_le h12)
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate (-1) P.x0 q.1 q.2, q.2)) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    fun s hs t => coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have hcw : ContinuousOn (fun p : ℝ × ℝ => WL P φm E p.1 p.2) strip := by
    have h := cw.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, WL] using h
  have hch : ContinuousOn (fun p : ℝ × ℝ => SL P φm E p.1 p.2) strip := by
    have h := ch.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, SL] using h
  exact ⟨hch, hcw⟩
theorem UL_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => regSolM P φm E p.1 p.2) strip := by
  have h := regM_strip_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine h.congr (fun p _ => ?_)
  have hne : P.x0 p.2 - (-1) ≠ 0 := by linarith [(i.h.geometry.interface_inside p.2).1]
  have harg : (coordinate (-1) P.x0 p.1 p.2 - (-1)) / (P.x0 p.2 - (-1)) = p.1 := by
    simp only [coordinate]
    field_simp
    ring
  rw [← harg]
  exact (regM_eq_regSolM (P := P) (φm := φm) (E := E) (coordinate (-1) P.x0 p.1 p.2) p.2).symm
end DiplomPhysical.Pullback.ProtoR38
