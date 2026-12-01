import SingularPerturbation.FirstOrder.R24A2ii

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
namespace DiplomPhysical.Pullback.ProtoR25
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem tendsto_xi_left {x₀ : ℝ → ℝ} (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x => (x - x₀ t) / ε) (𝓝[<] (x₀ t)) (𝓝[<] (0:ℝ)) := by
  have h : Tendsto (fun x => (x - x₀ t) / ε) (𝓝 (x₀ t)) (𝓝 ((x₀ t - x₀ t) / ε)) :=
    ((continuous_id.sub continuous_const).div_const ε).continuousAt
  have h0 : (x₀ t - x₀ t) / ε = 0 := by simp
  rw [h0] at h
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_neg_of_neg_of_pos (sub_neg.mpr hx) hε
theorem tendsto_xi_right {x₀ : ℝ → ℝ} (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x => (x - x₀ t) / ε) (𝓝[>] (x₀ t)) (𝓝[>] (0:ℝ)) := by
  have h : Tendsto (fun x => (x - x₀ t) / ε) (𝓝 (x₀ t)) (𝓝 ((x₀ t - x₀ t) / ε)) :=
    ((continuous_id.sub continuous_const).div_const ε).continuousAt
  have h0 : (x₀ t - x₀ t) / ε = 0 := by simp
  rw [h0] at h
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_pos (sub_pos.mpr hx) hε
set_option maxHeartbeats 16000000 in
theorem regM_strip_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (Function.uncurry (fun s t =>
      regM P φm E (coordinate (-1) P.x0 s t) t)) strip := by
  let D : Set (ℝ × ℝ) := leftClosed P.x0
  let K : Set (RegularData.BoxPoint) := RegularData.box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φm
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 g D :=
    left_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAm) (sliceC2_of_data i.hE.le i.hfm) (i.hum.of_le h23)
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
    have hp := hper (coordinate (-1) P.x0 s 0, 0) (hm s hs 0)
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).1
      simp only [lift]
      rw [eqc t]; exact this
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).2.1
      simp only [lift]
      rw [eqc t]; exact this
    · have := (hper (coordinate (-1) P.x0 s t, t) (hm s hs t)).2.2
      simp only [lift]
      rw [eqc t]; exact this
  obtain ⟨-, hcu, -, -, -⟩ := RegularSideSolver.solve_on_strip (a := lift (RegularData.weightA P.Am g))
    (W := lift (RegularData.weightW P.Am P.fm K D g)) (h := lift (RegularData.source P.Am P.fm K D g))
    (b := -1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 := hm s hs t
      exact (i.h.sign_m _ hb).ne') pp

  have heq : Function.uncurry (fun s t => regM P φm E (coordinate (-1) P.x0 s t) t)
      = Function.uncurry (RegularSideSolver.sol (lift (RegularData.weightA P.Am g))
          (lift (RegularData.weightW P.Am P.fm K D g)) (lift (RegularData.source P.Am P.fm K D g))
          (-1) P.x0) := by
    funext p
    have harg : (coordinate (-1) P.x0 p.1 p.2 - (-1)) / (P.x0 p.2 - (-1)) = p.1 := by
      have hne : P.x0 p.2 - (-1) ≠ 0 := by linarith [(i.h.geometry.interface_inside p.2).1]
      simp only [coordinate]
      field_simp
      ring
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    simp only [regM, RegularData.correction, lift, RegularSideSolver.physical, harg]
    rfl
  rw [heq]
  exact hcu
set_option maxHeartbeats 4000000 in
theorem regM_tendsto_left (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x => regM P φm E x t) (𝓝[<] (P.x0 t)) (𝓝 (Vm P E φm t)) := by
  have hstrip := regM_strip_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hd : (0:ℝ) < P.x0 t - (-1) := by linarith [(i.h.geometry.interface_inside t).1]
  have hslice : ContinuousWithinAt (fun s => regM P φm E (coordinate (-1) P.x0 s t) t)
      (Icc 0 1) 1 := by
    have hmaps : MapsTo (fun s : ℝ => (s, t)) (Icc 0 1) strip := fun s hs => ⟨hs, trivial⟩
    exact ((hstrip.comp (continuousOn_id.prodMk continuousOn_const) hmaps)).continuousWithinAt
      ⟨zero_le_one, le_rfl⟩
  have hy : ContinuousWithinAt (fun x : ℝ => (x - (-1)) / (P.x0 t - (-1)))
      (Icc (-1) (P.x0 t)) (P.x0 t) :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt.continuousWithinAt
  have hmaps2 : MapsTo (fun x : ℝ => (x - (-1)) / (P.x0 t - (-1)))
      (Icc (-1) (P.x0 t)) (Icc 0 1) := by
    intro x hx
    refine ⟨div_nonneg (by linarith [hx.1]) hd.le, ?_⟩
    rw [div_le_one hd]
    linarith [hx.2]
  have hslice' : ContinuousWithinAt (fun s => regM P φm E (coordinate (-1) P.x0 s t) t)
      (Icc 0 1) ((P.x0 t - (-1)) / (P.x0 t - (-1))) := by
    have h1 : (P.x0 t - (-1)) / (P.x0 t - (-1)) = 1 := div_self hd.ne'
    rw [h1]
    exact hslice
  have hcomp : ContinuousWithinAt
      (fun x => regM P φm E (coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t) t)
      (Icc (-1) (P.x0 t)) (P.x0 t) :=
    hslice'.comp (g := fun s => regM P φm E (coordinate (-1) P.x0 s t) t) (x := P.x0 t) hy hmaps2
  have heq : (fun x => regM P φm E (coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t) t)
      = fun x => regM P φm E x t := by
    funext x
    have hx : coordinate (-1) P.x0 ((x - (-1)) / (P.x0 t - (-1))) t = x := by
      have hne : P.x0 t - (-1) ≠ 0 := hd.ne'
      have h1 : ((x - (-1)) / (P.x0 t - (-1))) * (P.x0 t - (-1)) = x - (-1) :=
        div_mul_cancel₀ _ hne
      simp only [coordinate]
      rw [h1]
      ring
    rw [hx]
  rw [heq] at hcomp
  have hfin : Tendsto (fun x => regM P φm E x t) (𝓝[<] (P.x0 t)) (𝓝 (regM P φm E (P.x0 t) t)) := by
    refine hcomp.mono_left ?_
    refine nhdsWithin_le_iff.mpr ?_
    rw [mem_nhdsWithin]
    exact ⟨Ioi (-1), isOpen_Ioi, (i.h.geometry.interface_inside t).1,
      fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
  rwa [regM_interface] at hfin
set_option maxHeartbeats 16000000 in
theorem regP_strip_continuous (i : Inputs P φm φp p₀ E) :
    ContinuousOn (Function.uncurry (fun s t =>
      regP P φp E (coordinate 1 P.x0 s t) t)) strip := by
  let D : Set (ℝ × ℝ) := rightClosed P.x0
  let K : Set (RegularData.BoxPoint) := RegularData.box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φp
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hg : ContDiffOn ℝ 2 g D :=
    right_physical_c2 i.h (i.hx.of_le h23) (sliceC2_of_data i.hE.le i.hAp) (sliceC2_of_data i.hE.le i.hfp) (i.hup.of_le h23)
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
      simp only [lift]
      rw [eqc t]; exact this
    · have := (hper (coordinate 1 P.x0 s t, t) (hm s hs t)).2.1
      simp only [lift]
      rw [eqc t]; exact this
    · have := (hper (coordinate 1 P.x0 s t, t) (hm s hs t)).2.2
      simp only [lift]
      rw [eqc t]; exact this
  obtain ⟨-, hcu, -, -, -⟩ := RegularSideSolver.solve_on_strip (a := lift (RegularData.weightA P.Ap g))
    (W := lift (RegularData.weightW P.Ap P.fp K D g)) (h := lift (RegularData.source P.Ap P.fp K D g))
    (b := 1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 := hm s hs t
      exact (i.h.sign_p _ hb).ne) pp
  have heq : Function.uncurry (fun s t => regP P φp E (coordinate 1 P.x0 s t) t)
      = Function.uncurry (RegularSideSolver.sol (lift (RegularData.weightA P.Ap g))
          (lift (RegularData.weightW P.Ap P.fp K D g)) (lift (RegularData.source P.Ap P.fp K D g))
          (1) P.x0) := by
    funext p
    have harg : (coordinate 1 P.x0 p.1 p.2 - 1) / (P.x0 p.2 - 1) = p.1 := by
      have hne : P.x0 p.2 - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside p.2).2]
      simp only [coordinate]
      field_simp
      ring
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    simp only [regP, RegularData.correction, lift, RegularSideSolver.physical, harg]
    rfl
  rw [heq]
  exact hcu
set_option maxHeartbeats 4000000 in
theorem regP_tendsto_right (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x => regP P φp E x t) (𝓝[>] (P.x0 t)) (𝓝 (Vp P E φp t)) := by
  have hstrip := regP_strip_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hd : P.x0 t - 1 < 0 := by linarith [(i.h.geometry.interface_inside t).2]
  have hslice : ContinuousWithinAt (fun s => regP P φp E (coordinate 1 P.x0 s t) t)
      (Icc 0 1) 1 := by
    have hmaps : MapsTo (fun s : ℝ => (s, t)) (Icc 0 1) strip := fun s hs => ⟨hs, trivial⟩
    exact ((hstrip.comp (continuousOn_id.prodMk continuousOn_const) hmaps)).continuousWithinAt
      ⟨zero_le_one, le_rfl⟩
  have hy : ContinuousWithinAt (fun x : ℝ => (x - 1) / (P.x0 t - 1))
      (Icc (P.x0 t) 1) (P.x0 t) :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt.continuousWithinAt
  have hmaps2 : MapsTo (fun x : ℝ => (x - 1) / (P.x0 t - 1)) (Icc (P.x0 t) 1) (Icc 0 1) := by
    intro x hx
    refine ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hd.le, ?_⟩
    rw [div_le_one_of_neg hd]
    linarith [hx.1]
  have hslice' : ContinuousWithinAt (fun s => regP P φp E (coordinate 1 P.x0 s t) t)
      (Icc 0 1) ((P.x0 t - 1) / (P.x0 t - 1)) := by
    have h1 : (P.x0 t - 1) / (P.x0 t - 1) = 1 := div_self hd.ne
    rw [h1]
    exact hslice
  have hcomp : ContinuousWithinAt
      (fun x => regP P φp E (coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t) t)
      (Icc (P.x0 t) 1) (P.x0 t) :=
    hslice'.comp (g := fun s => regP P φp E (coordinate 1 P.x0 s t) t) (x := P.x0 t) hy hmaps2
  have heq : (fun x => regP P φp E (coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t) t)
      = fun x => regP P φp E x t := by
    funext x
    have hx : coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t = x := by
      have h1 : ((x - 1) / (P.x0 t - 1)) * (P.x0 t - 1) = x - 1 :=
        div_mul_cancel₀ _ hd.ne
      simp only [coordinate]
      rw [h1]
      ring
    rw [hx]
  rw [heq] at hcomp
  have hfin : Tendsto (fun x => regP P φp E x t) (𝓝[>] (P.x0 t)) (𝓝 (regP P φp E (P.x0 t) t)) := by
    refine hcomp.mono_left ?_
    refine nhdsWithin_le_iff.mpr ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio (1:ℝ), isOpen_Iio, (i.h.geometry.interface_inside t).2,
      fun y hy => ⟨le_of_lt hy.2, le_of_lt hy.1⟩⟩
  rwa [regP_interface] at hfin
theorem phiM_tendsto_left (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x => φm x t) (𝓝[<] (P.x0 t)) (𝓝 (φm (P.x0 t) t)) := by
  have hcw : ContinuousWithinAt (fun x => φm x t) (Icc (-1) (P.x0 t)) (P.x0 t) :=
    (i.h.continuous_m t).continuousWithinAt ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  refine hcw.mono_left ?_
  refine nhdsWithin_le_iff.mpr ?_
  rw [mem_nhdsWithin]
  exact ⟨Ioi (-1), isOpen_Ioi, (i.h.geometry.interface_inside t).1,
    fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
theorem phiP_tendsto_right (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Tendsto (fun x => φp x t) (𝓝[>] (P.x0 t)) (𝓝 (φp (P.x0 t) t)) := by
  have hcw : ContinuousWithinAt (fun x => φp x t) (Icc (P.x0 t) 1) (P.x0 t) :=
    (i.h.continuous_p t).continuousWithinAt ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  refine hcw.mono_left ?_
  refine nhdsWithin_le_iff.mpr ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (1:ℝ), isOpen_Iio, (i.h.geometry.interface_inside t).2,
    fun y hy => ⟨le_of_lt hy.2, le_of_lt hy.1⟩⟩
theorem Qm_continuousAt_zero (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    ContinuousAt (fun ξ => Qm ξ t) 0 :=
  ((q.L t).first_integral 0 le_rfl).continuousAt
theorem Qp_continuousAt_zero (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    ContinuousAt (fun ξ => Qp ξ t) 0 :=
  ((q.R t).first_integral 0 le_rfl).continuousAt
theorem leftY_tendsto_zero_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Tendsto (fun ξ => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ξ t) (𝓝[<] (0:ℝ))
      (𝓝 (leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t)) := by
  have hcont : ContinuousOn (Function.uncurry (leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E))) (Iic 0 ×ˢ univ) :=
    ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus).value.cont
  have hcw : ContinuousWithinAt (fun ξ => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ t) (Iic 0) 0 :=
    (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, trivial⟩)).continuousWithinAt (by simp)
  exact hcw.mono_left (nhdsWithin_mono 0 (fun y hy => mem_Iic.mpr (le_of_lt hy)))
theorem outwardY_tendsto_zero_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) :
    Tendsto (fun ξ => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ξ t) (𝓝[>] (0:ℝ))
      (𝓝 (outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t)) := by
  have hcont : ContinuousOn (Function.uncurry (outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E))) (Ici 0 ×ˢ univ) :=
    ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus).value.cont
  have hcw : ContinuousWithinAt (fun ξ => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ξ t) (Ici 0) 0 :=
    (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, trivial⟩)).continuousWithinAt (by simp)
  exact hcw.mono_left (nhdsWithin_mono 0 (fun y hy => mem_Ici.mpr (le_of_lt hy)))
set_option maxHeartbeats 8000000 in
theorem Un2_tendsto_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Tendsto (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (𝓝[<] (P.x0 t)) (𝓝 (p₀ t + ε * physicalLevel P E φm φp Qm Qp t)) := by
  have hev : (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      =ᶠ[𝓝[<] (P.x0 t)]
      (fun x => φm x t + Qm ((x - P.x0 t) / ε) t
        + ε * (regM P φm E x t
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x < P.x0 t := hx
    rw [Diplom.Un2_one_eq_Upiece]
    simp only [Diplom.Upiece, hx', ite_true]
    rw [PaperUint_one_zero]
    simp only [ubarM, QlayM, Diplom.xi]
  have h1 := phiM_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h2 : Tendsto (fun x => Qm ((x - P.x0 t) / ε) t) (𝓝[<] (P.x0 t)) (𝓝 (Qm 0 t)) :=
    (Qm_continuousAt_zero (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      q t).tendsto.comp
      ((tendsto_xi_left (x₀ := P.x0) t hε).mono_right nhdsWithin_le_nhds)
  have h3 := regM_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h4 : Tendsto (fun x => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / ε) t)
      (𝓝[<] (P.x0 t))
      (𝓝 (leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t)) :=
    (leftY_tendsto_zero_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q t).comp (tendsto_xi_left (x₀ := P.x0) t hε)
  have htend := ((h1.add h2).add ((h3.add h4).const_mul ε))
  have hval : φm (P.x0 t) t + Qm 0 t
        + ε * (Vm P E φm t
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t)
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
    rw [ProtoR23.zero_layer_interface_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) q t,
      ProtoR23.interface_value_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
        (Qp := Qp) (E := E) i q t]
  rw [hval] at htend
  exact Tendsto.congr' hev.symm htend
set_option maxHeartbeats 8000000 in
theorem Un2_tendsto_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Tendsto (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (𝓝[>] (P.x0 t)) (𝓝 (p₀ t + ε * physicalLevel P E φm φp Qm Qp t)) := by
  have hev : (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      =ᶠ[𝓝[>] (P.x0 t)]
      (fun x => φp x t + Qp ((x - P.x0 t) / ε) t
        + ε * (regP P φp E x t
            + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : ¬ (x < P.x0 t) := not_lt.mpr (le_of_lt hx)
    rw [Diplom.Un2_one_eq_Upiece]
    simp only [Diplom.Upiece, hx', ite_false]
    rw [PaperUint_one_zero]
    simp only [ubarP, QlayP, Diplom.xi]
  have h1 := phiP_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h2 : Tendsto (fun x => Qp ((x - P.x0 t) / ε) t) (𝓝[>] (P.x0 t)) (𝓝 (Qp 0 t)) :=
    (Qp_continuousAt_zero (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      q t).tendsto.comp
      ((tendsto_xi_right (x₀ := P.x0) t hε).mono_right nhdsWithin_le_nhds)
  have h3 := regP_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h4 : Tendsto (fun x => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / ε) t)
      (𝓝[>] (P.x0 t))
      (𝓝 (outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t)) :=
    (outwardY_tendsto_zero_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q t).comp (tendsto_xi_right (x₀ := P.x0) t hε)
  have htend := ((h1.add h2).add ((h3.add h4).const_mul ε))
  have hval : φp (P.x0 t) t + Qp 0 t
        + ε * (Vp P E φp t
            + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t)
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
    rw [ProtoR23.zero_layer_interface_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) q t,
      ProtoR23.interface_value_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
        (Qp := Qp) (E := E) i q t]
  rw [hval] at htend
  exact Tendsto.congr' hev.symm htend
set_option maxHeartbeats 8000000 in
theorem Un2_continuousAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ContinuousAt (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t) ∧
      Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
        = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
  refine ⟨?_, ProtoR23.Un2_interface (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q ε t⟩
  have hval := ProtoR23.Un2_interface (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q ε t
  have hL : ContinuousWithinAt (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (Iio (P.x0 t)) (P.x0 t) := by
    change Tendsto _ (𝓝[Iio (P.x0 t)] (P.x0 t)) (𝓝 ((fun x => Diplom.Un2 (ubarM P φm E)
      (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t)))
    rw [show (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t)
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t from hval]
    exact Un2_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t
  have hR : ContinuousWithinAt (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (Ioi (P.x0 t)) (P.x0 t) := by
    change Tendsto _ (𝓝[Ioi (P.x0 t)] (P.x0 t)) (𝓝 ((fun x => Diplom.Un2 (ubarM P φm E)
      (ubarP P φp E) (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t)))
    rw [show (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (P.x0 t)
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t from hval]
    exact Un2_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hL, hR⟩
end DiplomPhysical.Pullback.ProtoR25
