import SingularPerturbation.FirstOrder.R38CommonBound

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
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR6D
namespace DiplomPhysical.Pullback.ProtoR39
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem regSolM_periodic (i : Inputs P φm φp p₀ E) :
    ∀ s ∈ spatialInterval, Function.Periodic (fun t => regSolM P φm E s t) P.T := by
  let D : Set (ℝ × ℝ) := leftClosed P.x0
  let K : Set (RegularData.BoxPoint) := RegularData.box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φm
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 g D :=
    left_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAm)
      (sliceC2_of_data i.hE.le i.hfm) (i.hum.of_le h23)
  have hud : UniqueDiffOn ℝ D := SideJets.uniqueDiff_left i.h.geometry (i.hx.of_le h13)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := D) (A := P.Am) (f := P.fm) (g := g) (state_interval_nondegenerate i.h) i.hE hud hg
    (fun _ hp => i.h.range_m _ hp) (i.hAm.of_le h12) (i.hfm.of_le h12)
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D := fun p => by
    simp only [D, leftClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := D) (A := P.Am) (f := P.fm) (g := g) i.hE.le hd i.h.periodic_m
    (fun _ hp => i.h.range_m _ hp) i.pAm i.pfm
  let lift := fun (F : ℝ × ℝ → ℝ) (s t : ℝ) => F (coordinate (-1) P.x0 s t, t)
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate (-1) P.x0 s t, t) ∈ D :=
    fun s hs t => coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate (-1) P.x0 q.1 q.2, q.2)) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
  have cont (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F D) :
      ContinuousOn (Function.uncurry (lift F)) strip := by
    have h := hF.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    exact h.congr (fun q _ => rfl)
  have pp (s : ℝ) (hs : s ∈ spatialInterval) :
      Function.Periodic (lift (RegularData.weightA P.Am g) s) P.T ∧
      Function.Periodic (lift (RegularData.weightW P.Am P.fm K D g) s) P.T ∧
      Function.Periodic (lift (RegularData.source P.Am P.fm K D g) s) P.T := by
    have eqc (t : ℝ) : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).1
      simp only [lift]; rw [eqc t]; exact this
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).2.1
      simp only [lift]; rw [eqc t]; exact this
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).2.2
      simp only [lift]; rw [eqc t]; exact this
  obtain ⟨-, -, hzp, -, -⟩ := RegularSideSolver.solve_on_strip
    (a := lift (RegularData.weightA P.Am g))
    (W := lift (RegularData.weightW P.Am P.fm K D g))
    (h := lift (RegularData.source P.Am P.fm K D g))
    (b := -1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 := hm s hs t
      exact (i.h.sign_m _ hb).ne') pp
  intro s hs
  exact hzp s hs
theorem FL_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => FL P φm s t) P.T := by
  intro t
  have hcl : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have hz : ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
      ∈ RegularData.box P.stateLo P.stateHi E (leftClosed P.x0) :=
    ⟨⟨i.h.range_m _ hcl, hcl⟩, le_rfl, i.hE.le⟩
  have h1 : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
    simp only [coordinate, i.h.geometry.interface_periodic]
  have h2 : φm (coordinate (-1) P.x0 s t) (t + P.T) = φm (coordinate (-1) P.x0 s t) t :=
    i.h.periodic_m _ hcl
  simp only [FL, h1, h2, RegularData.full]
  exact i.pfm _ hz
set_option maxHeartbeats 8000000 in
theorem AL_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => AL P φm s t) P.T := by
  intro t
  have hcl : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have hz : ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
      ∈ RegularData.box P.stateLo P.stateHi E (leftClosed P.x0) :=
    ⟨⟨i.h.range_m _ hcl, hcl⟩, le_rfl, i.hE.le⟩
  have h1 : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
    simp only [coordinate, i.h.geometry.interface_periodic]
  have h2 : φm (coordinate (-1) P.x0 s t) (t + P.T) = φm (coordinate (-1) P.x0 s t) t :=
    i.h.periodic_m _ hcl
  simp only [AL, h1, h2, RegularData.full]
  exact i.pAm _ hz
set_option maxHeartbeats 8000000 in
theorem dataL_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => SL P φm E s t) P.T ∧
    Function.Periodic (fun t => WL P φm E s t) P.T := by
  have hcl : ∀ t, (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    fun t => coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := fun p => by
    simp only [leftClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := leftClosed P.x0) (A := P.Am) (f := P.fm) (g := Function.uncurry φm) i.hE.le hd
    i.h.periodic_m (fun _ hp => i.h.range_m _ hp) i.pAm i.pfm
  constructor
  · intro t
    have h1 : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    simp only [SL, h1]
    exact (hper (coordinate (-1) P.x0 s t, t) (hcl t)).2.2
  · intro t
    have h1 : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    simp only [WL, h1]
    exact (hper (coordinate (-1) P.x0 s t, t) (hcl t)).2.1
set_option maxHeartbeats 8000000 in
theorem strip_quotient_bound {T : ℝ} (hT : 0 < T) {A f S W u : ℝ → ℝ → ℝ}
    (hA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) strip)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) strip)
    (hS : ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) strip)
    (hW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) strip)
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) strip)
    (pA : ∀ s ∈ spatialInterval, Function.Periodic (A s) T)
    (pf : ∀ s ∈ spatialInterval, Function.Periodic (f s) T)
    (pS : ∀ s ∈ spatialInterval, Function.Periodic (S s) T)
    (pW : ∀ s ∈ spatialInterval, Function.Periodic (W s) T)
    (pu : ∀ s ∈ spatialInterval, Function.Periodic (u s) T)
    (hne : ∀ s ∈ spatialInterval, ∀ t, A s t ≠ 0) :
    ∃ M ≥ 0, ∀ s ∈ spatialInterval, ∀ t,
      |f s t / A s t| + |((S s t - W s t * u s t) / A s t)| ≤ M := by
  set F : ℝ → ℝ → ℝ := fun s t =>
    |f s t / A s t| + |((S s t - W s t * u s t) / A s t)| with hF
  have hcont : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ univ) := by
    have hsl : strip = Icc (0:ℝ) 1 ×ˢ univ := rfl
    rw [← hsl]
    have hdiv1 : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2 / A p.1 p.2) strip :=
      hf.div hA (fun p hp => hne p.1 hp.1 p.2)
    have hdiv2 : ContinuousOn (fun p : ℝ × ℝ => (S p.1 p.2 - W p.1 p.2 * u p.1 p.2) / A p.1 p.2) strip :=
      (hS.sub (hW.mul hu)).div hA (fun p hp => hne p.1 hp.1 p.2)
    have h := (hdiv1.abs).add hdiv2.abs
    refine h.congr (fun p _ => ?_)
    simp only [Pi.add_apply, Function.uncurry, hF]
  have hper : ∀ s ∈ Icc (0:ℝ) 1, Function.Periodic (F s) T := by
    intro s hs t
    have hs' : s ∈ spatialInterval := hs
    show |f s (t + T) / A s (t + T)| + |((S s (t + T) - W s (t + T) * u s (t + T)) / A s (t + T))|
      = |f s t / A s t| + |((S s t - W s t * u s t) / A s t)|
    rw [pA s hs' t, pf s hs' t, pS s hs' t, pW s hs' t, pu s hs' t]
  obtain ⟨M, hM, hb⟩ := phase_bound (F := F) (l := 0) (r := 1) hT hcont hper
  exact ⟨M, hM, fun s hs t => by
    have := hb s hs t
    rwa [hF, abs_of_nonneg (by positivity : (0:ℝ) ≤
      |f s t / A s t| + |((S s t - W s t * u s t) / A s t)|)] at this⟩
theorem AL_ne (i : Inputs P φm φp p₀ E) :
    ∀ s ∈ spatialInterval, ∀ t, AL P φm s t ≠ 0 := by
  intro s hs t
  have hcl : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
    coordinate_left_closed _ s t (i.h.geometry.interface_inside t).1 hs
  have h : (0:ℝ) < P.Am (φm (coordinate (-1) P.x0 s t) t) (coordinate (-1) P.x0 s t) t 0 :=
    i.h.sign_m _ hcl
  simpa only [AL, RegularData.full] using h.ne'
set_option maxHeartbeats 16000000 in
theorem GL_bound (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ s ∈ spatialInterval, ∀ t,
      |-(FL P φm s t / AL P φm s t)|
        + |((SL P φm E s t - WL P φm E s t * regSolM P φm E s t) / AL P φm s t)| ≤ M := by
  have h := strip_quotient_bound (T := P.T) i.h.geometry.period_pos
    (A := AL P φm) (f := FL P φm) (S := SL P φm E) (W := WL P φm E) (u := regSolM P φm E)
    (AL_continuous (P := P) (E := E) i) (FL_continuous (P := P) (E := E) i)
    (dataL_continuous (P := P) (E := E) i).1 (dataL_continuous (P := P) (E := E) i).2
    (UL_continuous (P := P) (E := E) i)
    (AL_periodic (P := P) (E := E) i) (FL_periodic (P := P) (E := E) i)
    (fun s hs => (dataL_periodic (P := P) (E := E) i s hs).1)
    (fun s hs => (dataL_periodic (P := P) (E := E) i s hs).2)
    (regSolM_periodic (P := P) (E := E) i)
    (AL_ne (P := P) (E := E) i)
  simpa only [abs_neg] using h
noncomputable def AR (P : EquationData) (φp : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.Ap
    ((φp (coordinate 1 P.x0 s t) t, coordinate 1 P.x0 s t, t), (0:ℝ))
noncomputable def FR (P : EquationData) (φp : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.fp
    ((φp (coordinate 1 P.x0 s t) t, coordinate 1 P.x0 s t, t), (0:ℝ))
noncomputable def SR (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.source P.Ap P.fp
    (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
    (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def WR (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightW P.Ap P.fp
    (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
    (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
theorem chartMapR_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((φp (coordinate 1 P.x0 p.1 p.2) p.2, coordinate 1 P.x0 p.1 p.2, p.2), (0:ℝ))) strip := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hφ : ContinuousOn (fun p : ℝ × ℝ => φp (coordinate 1 P.x0 p.1 p.2) p.2) strip := by
    have hg : ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) :=
      (right_physical_c3 i.h i.hx i.sAp i.sfp i.hup).of_le h23
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2)) strip := by
      have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
        i.h.geometry.interface_continuous.comp continuous_snd
      have : Continuous (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2)) := by
        unfold coordinate
        exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
      exact this.continuousOn
    have hmem : ∀ p ∈ strip, (coordinate 1 P.x0 p.1 p.2, p.2) ∈ rightClosed P.x0 := by
      intro p hp
      exact coordinate_right_closed _ p.1 p.2 (i.h.geometry.interface_inside p.2).2 hp.1
    have h := hg.continuousOn.comp hmap hmem
    exact h
  have hcoord : Continuous (fun p : ℝ × ℝ => coordinate 1 P.x0 p.1 p.2) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))
  have ht : ContinuousOn (fun p : ℝ × ℝ => p.2) strip :=
    (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
  have htriple : ContinuousOn (fun p : ℝ × ℝ =>
      (φp (coordinate 1 P.x0 p.1 p.2) p.2, coordinate 1 P.x0 p.1 p.2, p.2)) strip :=
    hφ.prodMk (hcoord.continuousOn.prodMk ht)
  exact htriple.prodMk continuousOn_const
theorem chartMapR_mem (i : Inputs P φm φp p₀ E) :
    MapsTo (fun p : ℝ × ℝ =>
      ((φp (coordinate 1 P.x0 p.1 p.2) p.2, coordinate 1 P.x0 p.1 p.2, p.2), (0:ℝ)))
      strip (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) := by
  intro p hp
  have hcl : (coordinate 1 P.x0 p.1 p.2, p.2) ∈ rightClosed P.x0 :=
    coordinate_right_closed _ p.1 p.2 (i.h.geometry.interface_inside p.2).2 hp.1
  exact ⟨⟨i.h.range_p (coordinate 1 P.x0 p.1 p.2, p.2) hcl, hcl⟩, le_rfl, i.hE.le⟩
theorem AR_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => AR P φp p.1 p.2) strip := by
  have h := (i.hAp.continuousOn).comp (chartMapR_continuous (P := P) (E := E) i)
    (chartMapR_mem (P := P) (E := E) i)
  simpa only [Function.comp_def, AR] using h
theorem FR_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => FR P φp p.1 p.2) strip := by
  have h := (i.hfp.continuousOn).comp (chartMapR_continuous (P := P) (E := E) i)
    (chartMapR_mem (P := P) (E := E) i)
  simpa only [Function.comp_def, FR] using h
set_option maxHeartbeats 8000000 in
theorem dataR_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => SR P φp E p.1 p.2) strip ∧
    ContinuousOn (fun p : ℝ × ℝ => WR P φp E p.1 p.2) strip := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) :=
    (right_physical_c3 i.h i.hx i.sAp i.sfp i.hup).of_le h23
  have hud : UniqueDiffOn ℝ (rightClosed P.x0) := SideJets.uniqueDiff_right i.h.geometry (i.hx.of_le h13)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp)
    (state_interval_nondegenerate i.h) i.hE hud hg
    (fun _ hp => i.h.range_p _ hp) (i.hAp.of_le h12) (i.hfp.of_le h12)
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate 1 P.x0 q.1 q.2, q.2)) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    fun s hs t => coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have hcw : ContinuousOn (fun p : ℝ × ℝ => WR P φp E p.1 p.2) strip := by
    have h := cw.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, WR] using h
  have hch : ContinuousOn (fun p : ℝ × ℝ => SR P φp E p.1 p.2) strip := by
    have h := ch.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, SR] using h
  exact ⟨hch, hcw⟩
set_option maxHeartbeats 8000000 in
theorem UR_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => regSolP P φp E p.1 p.2) strip := by
  have h := regP_strip_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine h.congr (fun p _ => ?_)
  have hne : P.x0 p.2 - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside p.2).2]
  have harg : (coordinate 1 P.x0 p.1 p.2 - 1) / (P.x0 p.2 - 1) = p.1 := by
    simp only [coordinate]
    field_simp
    ring
  rw [← harg]
  exact (regP_eq_regSolP (P := P) (φp := φp) (E := E) (coordinate 1 P.x0 p.1 p.2) p.2).symm
set_option maxHeartbeats 16000000 in
theorem regSolP_periodic (i : Inputs P φm φp p₀ E) :
    ∀ s ∈ spatialInterval, Function.Periodic (fun t => regSolP P φp E s t) P.T := by
  let D : Set (ℝ × ℝ) := rightClosed P.x0
  let K : Set (RegularData.BoxPoint) := RegularData.box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φp
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 g D :=
    right_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAp)
      (sliceC2_of_data i.hE.le i.hfp) (i.hup.of_le h23)
  have hud : UniqueDiffOn ℝ D := SideJets.uniqueDiff_right i.h.geometry (i.hx.of_le h13)
  obtain ⟨ca, cw, ch⟩ := RegularData.data_continuous (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := D) (A := P.Ap) (f := P.fp) (g := g) (state_interval_nondegenerate i.h) i.hE hud hg
    (fun _ hp => i.h.range_p _ hp) (i.hAp.of_le h12) (i.hfp.of_le h12)
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D := fun p => by
    simp only [D, rightClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := D) (A := P.Ap) (f := P.fp) (g := g) i.hE.le hd i.h.periodic_p
    (fun _ hp => i.h.range_p _ hp) i.pAp i.pfp
  let lift := fun (F : ℝ × ℝ → ℝ) (s t : ℝ) => F (coordinate 1 P.x0 s t, t)
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ D :=
    fun s hs t => coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate 1 P.x0 q.1 q.2, q.2)) := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    unfold coordinate
    exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
  have cont (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F D) :
      ContinuousOn (Function.uncurry (lift F)) strip := by
    have h := hF.comp mapc.continuousOn (fun q (hq : q ∈ strip) => hm _ hq.1 _)
    exact h.congr (fun q _ => rfl)
  have pp (s : ℝ) (hs : s ∈ spatialInterval) :
      Function.Periodic (lift (RegularData.weightA P.Ap g) s) P.T ∧
      Function.Periodic (lift (RegularData.weightW P.Ap P.fp K D g) s) P.T ∧
      Function.Periodic (lift (RegularData.source P.Ap P.fp K D g) s) P.T := by
    have eqc (t : ℝ) : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have := (hper (coordinate 1 P.x0 s t, t) (hm s hs t)).1
      simp only [lift]; rw [eqc t]; exact this
    · have := (hper (coordinate 1 P.x0 s t, t) (hm s hs t)).2.1
      simp only [lift]; rw [eqc t]; exact this
    · have := (hper (coordinate 1 P.x0 s t, t) (hm s hs t)).2.2
      simp only [lift]; rw [eqc t]; exact this
  obtain ⟨-, -, hzp, -, -⟩ := RegularSideSolver.solve_on_strip
    (a := lift (RegularData.weightA P.Ap g))
    (W := lift (RegularData.weightW P.Ap P.fp K D g))
    (h := lift (RegularData.source P.Ap P.fp K D g))
    (b := 1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 := hm s hs t
      exact (i.h.sign_p _ hb).ne) pp
  intro s hs
  exact hzp s hs
theorem FR_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => FR P φp s t) P.T := by
  intro t
  have hcl : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have hz : ((φp (coordinate 1 P.x0 s t) t, coordinate 1 P.x0 s t, t), (0:ℝ))
      ∈ RegularData.box P.stateLo P.stateHi E (rightClosed P.x0) :=
    ⟨⟨i.h.range_p _ hcl, hcl⟩, le_rfl, i.hE.le⟩
  have h1 : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
    simp only [coordinate, i.h.geometry.interface_periodic]
  have h2 : φp (coordinate 1 P.x0 s t) (t + P.T) = φp (coordinate 1 P.x0 s t) t :=
    i.h.periodic_p _ hcl
  simp only [FR, h1, h2, RegularData.full]
  exact i.pfp _ hz
theorem AR_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => AR P φp s t) P.T := by
  intro t
  have hcl : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have hz : ((φp (coordinate 1 P.x0 s t) t, coordinate 1 P.x0 s t, t), (0:ℝ))
      ∈ RegularData.box P.stateLo P.stateHi E (rightClosed P.x0) :=
    ⟨⟨i.h.range_p _ hcl, hcl⟩, le_rfl, i.hE.le⟩
  have h1 : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
    simp only [coordinate, i.h.geometry.interface_periodic]
  have h2 : φp (coordinate 1 P.x0 s t) (t + P.T) = φp (coordinate 1 P.x0 s t) t :=
    i.h.periodic_p _ hcl
  simp only [AR, h1, h2, RegularData.full]
  exact i.pAp _ hz
set_option maxHeartbeats 8000000 in
theorem dataR_periodic (i : Inputs P φm φp p₀ E) (s : ℝ) (hs : s ∈ spatialInterval) :
    Function.Periodic (fun t => SR P φp E s t) P.T ∧
    Function.Periodic (fun t => WR P φp E s t) P.T := by
  have hcl : ∀ t, (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    fun t => coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := fun p => by
    simp only [rightClosed, mem_ofPred_eq, i.h.geometry.interface_periodic]
  have hper := RegularData.data_periodic (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    (D := rightClosed P.x0) (A := P.Ap) (f := P.fp) (g := Function.uncurry φp) i.hE.le hd
    i.h.periodic_p (fun _ hp => i.h.range_p _ hp) i.pAp i.pfp
  constructor
  · intro t
    have h1 : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    simp only [SR, h1]
    exact (hper (coordinate 1 P.x0 s t, t) (hcl t)).2.2
  · intro t
    have h1 : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    simp only [WR, h1]
    exact (hper (coordinate 1 P.x0 s t, t) (hcl t)).2.1
theorem AR_ne (i : Inputs P φm φp p₀ E) :
    ∀ s ∈ spatialInterval, ∀ t, AR P φp s t ≠ 0 := by
  intro s hs t
  have hcl : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    coordinate_right_closed _ s t (i.h.geometry.interface_inside t).2 hs
  have h : P.Ap (φp (coordinate 1 P.x0 s t) t) (coordinate 1 P.x0 s t) t 0 < 0 :=
    i.h.sign_p _ hcl
  simpa only [AR, RegularData.full] using h.ne
set_option maxHeartbeats 16000000 in
theorem GR_bound (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ s ∈ spatialInterval, ∀ t,
      |-(FR P φp s t / AR P φp s t)|
        + |((SR P φp E s t - WR P φp E s t * regSolP P φp E s t) / AR P φp s t)| ≤ M := by
  have h := strip_quotient_bound (T := P.T) i.h.geometry.period_pos
    (A := AR P φp) (f := FR P φp) (S := SR P φp E) (W := WR P φp E) (u := regSolP P φp E)
    (AR_continuous (P := P) (E := E) i) (FR_continuous (P := P) (E := E) i)
    (dataR_continuous (P := P) (E := E) i).1 (dataR_continuous (P := P) (E := E) i).2
    (UR_continuous (P := P) (E := E) i)
    (AR_periodic (P := P) (E := E) i) (FR_periodic (P := P) (E := E) i)
    (fun s hs => (dataR_periodic (P := P) (E := E) i s hs).1)
    (fun s hs => (dataR_periodic (P := P) (E := E) i s hs).2)
    (regSolP_periodic (P := P) (E := E) i)
    (AR_ne (P := P) (E := E) i)
  simpa only [abs_neg] using h
theorem chartL_mem (_i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    (x - (-1)) / (P.x0 t - (-1)) ∈ spatialInterval
      ∧ coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t = x := by
  have hx1 : (-1 : ℝ) < x := hx.1
  have hx2 : x < P.x0 t := hx.2
  have hd : (0:ℝ) < P.x0 t - (-1) := by linarith
  refine ⟨⟨div_nonneg (by linarith) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]; linarith
  · have h1 : ((x - (-1)) / (P.x0 t - (-1))) * (P.x0 t - (-1)) = x - (-1) :=
      div_mul_cancel₀ _ hd.ne'
    simp only [coordinate]
    rw [h1]
    ring
theorem chartR_mem (_i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    (x - 1) / (P.x0 t - 1) ∈ spatialInterval
      ∧ coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t = x := by
  have hx1 : P.x0 t < x := hx.1
  have hx2 : x < 1 := hx.2
  have hd : P.x0 t - 1 < 0 := by linarith
  refine ⟨⟨div_nonneg_of_nonpos (by linarith) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one_of_neg hd]; linarith
  · have h1 : ((x - 1) / (P.x0 t - 1)) * (P.x0 t - 1) = x - 1 :=
      div_mul_cancel₀ _ hd.ne
    simp only [coordinate]
    rw [h1]
    ring
set_option maxHeartbeats 8000000 in
theorem chartL_phiRat (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0
      = FL P φm ((x - (-1)) / (P.x0 t - (-1))) t / AL P φm ((x - (-1)) / (P.x0 t - (-1))) t := by
  obtain ⟨-, hcoord⟩ := chartL_mem (P := P) (E := E) i hx
  simp only [FL, AL, hcoord, RegularData.full]
set_option maxHeartbeats 8000000 in
theorem chartL_regRat (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    (RegularData.source P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
          (leftClosed P.x0) (Function.uncurry φm) (x, t)
        - RegularData.weightW P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
            (leftClosed P.x0) (Function.uncurry φm) (x, t) * regM P φm E x t)
        / RegularData.weightA P.Am (Function.uncurry φm) (x, t)
      = (SL P φm E ((x - (-1)) / (P.x0 t - (-1))) t
          - WL P φm E ((x - (-1)) / (P.x0 t - (-1))) t
              * regSolM P φm E ((x - (-1)) / (P.x0 t - (-1))) t)
        / AL P φm ((x - (-1)) / (P.x0 t - (-1))) t := by
  obtain ⟨-, hcoord⟩ := chartL_mem (P := P) (E := E) i hx
  have hx1 : (-1 : ℝ) < x := hx.1
  have hx2 : x < P.x0 t := hx.2
  have hne : P.x0 t - (-1) ≠ 0 := by linarith
  have harg : (coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t - (-1))
      / (P.x0 t - (-1)) = (x - (-1)) / (P.x0 t - (-1)) := by rw [hcoord]
  have hreg : regSolM P φm E ((x - (-1)) / (P.x0 t - (-1))) t = regM P φm E x t := by
    rw [← harg, ← regM_eq_regSolM (P := P) (φm := φm) (E := E)
      (coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t) t, hcoord]
  simp only [SL, WL, AL, hcoord, hreg, RegularData.full, RegularData.weightA, RegularData.graph,
    Function.uncurry_apply_pair]
end DiplomPhysical.Pullback.ProtoR39
