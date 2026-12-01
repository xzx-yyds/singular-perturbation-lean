import SingularPerturbation.FirstOrder.R25A2iii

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
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
namespace DiplomPhysical.Pullback.ProtoR26
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def regAM (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def regWM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightW P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
    (leftClosed P.x0) (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def regHM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.source P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
    (leftClosed P.x0) (Function.uncurry φm) (coordinate (-1) P.x0 s t, t)
noncomputable def regSolM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  RegularSideSolver.sol (regAM P φm) (regWM P φm E) (regHM P φm E) (-1) P.x0
noncomputable def wLeft (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t) / regAM P φm 1 t
theorem regM_eq_regSolM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (x t : ℝ) :
    regM P φm E x t = regSolM P φm E ((x - (-1)) / (P.x0 t - (-1))) t := rfl
set_option maxHeartbeats 16000000 in
theorem regSolM_ode (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivWithinAt (fun z => regSolM P φm E z t)
      ((P.x0 t - (-1)) * (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t)
        / regAM P φm 1 t) spatialInterval 1 := by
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
  obtain ⟨-, -, -, hode, -⟩ := RegularSideSolver.solve_on_strip
    (a := lift (RegularData.weightA P.Am g))
    (W := lift (RegularData.weightW P.Am P.fm K D g))
    (h := lift (RegularData.source P.Am P.fm K D g))
    (b := -1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 := hm s hs t
      exact (i.h.sign_m _ hb).ne') pp
  have h1 : (1:ℝ) ∈ spatialInterval := ⟨zero_le_one, le_rfl⟩
  have h := hode t 1 h1
  convert h using 2 <;> rfl
set_option maxHeartbeats 8000000 in
theorem regM_hasDerivWithinAt_left (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivWithinAt (fun x => regM P φm E x t) (wLeft P φm E t) (Icc (-1) (P.x0 t)) (P.x0 t) := by
  have hsol := regSolM_ode (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hd : P.x0 t - (-1) ≠ 0 := by linarith [(i.h.geometry.interface_inside t).1]
  have hinner : HasDerivAt (fun x : ℝ => (x - (-1)) / (P.x0 t - (-1)))
      (1 / (P.x0 t - (-1))) (P.x0 t) := by
    have := ((hasDerivAt_id (P.x0 t)).sub_const (-1)).div_const (P.x0 t - (-1))
    simpa using this
  have hmaps : MapsTo (fun x : ℝ => (x - (-1)) / (P.x0 t - (-1))) (Icc (-1) (P.x0 t)) spatialInterval := by
    intro x hx
    refine ⟨div_nonneg (by linarith [hx.1]) (by linarith [(i.h.geometry.interface_inside t).1]), ?_⟩
    rw [div_le_one (by linarith [(i.h.geometry.interface_inside t).1])]
    linarith [hx.2]
  have hsol' : HasDerivWithinAt (fun z => regSolM P φm E z t)
      ((P.x0 t - (-1)) * (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t)
        / regAM P φm 1 t) spatialInterval ((P.x0 t - (-1)) / (P.x0 t - (-1))) := by
    rw [div_self hd]
    exact hsol
  have hcomp := hsol'.comp (x := P.x0 t) hinner.hasDerivWithinAt hmaps
  have hcomp' : HasDerivWithinAt (fun x => regM P φm E x t)
      (((P.x0 t - (-1)) * (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t)
        / regAM P φm 1 t) * (1 / (P.x0 t - (-1)))) (Icc (-1) (P.x0 t)) (P.x0 t) := by
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with x
      exact regM_eq_regSolM P φm E x t
    · exact regM_eq_regSolM P φm E (P.x0 t) t
  have hv : ((P.x0 t - (-1)) * (regHM P φm E 1 t - regWM P φm E 1 t * regSolM P φm E 1 t)
        / regAM P φm 1 t) * (1 / (P.x0 t - (-1))) = wLeft P φm E t := by
    simp only [wLeft]
    field_simp
  rwa [hv] at hcomp'
noncomputable def regAP (P : EquationData) (φp : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightA P.Ap (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def regWP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
    (rightClosed P.x0) (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def regHP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
    (rightClosed P.x0) (Function.uncurry φp) (coordinate 1 P.x0 s t, t)
noncomputable def regSolP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  RegularSideSolver.sol (regAP P φp) (regWP P φp E) (regHP P φp E) 1 P.x0
noncomputable def wRight (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t) / regAP P φp 1 t
theorem regP_eq_regSolP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (x t : ℝ) :
    regP P φp E x t = regSolP P φp E ((x - 1) / (P.x0 t - 1)) t := rfl
set_option maxHeartbeats 16000000 in
theorem regSolP_ode (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivWithinAt (fun z => regSolP P φp E z t)
      ((P.x0 t - 1) * (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t)
        / regAP P φp 1 t) spatialInterval 1 := by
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
  obtain ⟨-, -, -, hode, -⟩ := RegularSideSolver.solve_on_strip
    (a := lift (RegularData.weightA P.Ap g))
    (W := lift (RegularData.weightW P.Ap P.fp K D g))
    (h := lift (RegularData.source P.Ap P.fp K D g))
    (b := 1) (x₀ := P.x0) (T := P.T) i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic (cont _ ca) (cont _ cw) (cont _ ch)
    (fun s hs t => by
      have hb : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 := hm s hs t
      exact (i.h.sign_p _ hb).ne) pp
  have h1 : (1:ℝ) ∈ spatialInterval := ⟨zero_le_one, le_rfl⟩
  have h := hode t 1 h1
  convert h using 2 <;> rfl
set_option maxHeartbeats 8000000 in
theorem regP_hasDerivWithinAt_right (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivWithinAt (fun x => regP P φp E x t) (wRight P φp E t) (Icc (P.x0 t) 1) (P.x0 t) := by
  have hsol := regSolP_ode (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hd : P.x0 t - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).2]
  have hinner : HasDerivAt (fun x : ℝ => (x - 1) / (P.x0 t - 1))
      (1 / (P.x0 t - 1)) (P.x0 t) := by
    have := ((hasDerivAt_id (P.x0 t)).sub_const 1).div_const (P.x0 t - 1)
    simpa using this
  have hmaps : MapsTo (fun x : ℝ => (x - 1) / (P.x0 t - 1)) (Icc (P.x0 t) 1) spatialInterval := by
    intro x hx
    refine ⟨div_nonneg_of_nonpos (by linarith [hx.2]) (by linarith [(i.h.geometry.interface_inside t).2]), ?_⟩
    rw [div_le_one_of_neg (by linarith [(i.h.geometry.interface_inside t).2])]
    linarith [hx.1]
  have hsol' : HasDerivWithinAt (fun z => regSolP P φp E z t)
      ((P.x0 t - 1) * (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t)
        / regAP P φp 1 t) spatialInterval ((P.x0 t - 1) / (P.x0 t - 1)) := by
    rw [div_self hd]
    exact hsol
  have hcomp := hsol'.comp (x := P.x0 t) hinner.hasDerivWithinAt hmaps
  have hcomp' : HasDerivWithinAt (fun x => regP P φp E x t)
      (((P.x0 t - 1) * (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t)
        / regAP P φp 1 t) * (1 / (P.x0 t - 1))) (Icc (P.x0 t) 1) (P.x0 t) := by
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with x
      exact regP_eq_regSolP P φp E x t
    · exact regP_eq_regSolP P φp E (P.x0 t) t
  have hv : ((P.x0 t - 1) * (regHP P φp E 1 t - regWP P φp E 1 t * regSolP P φp E 1 t)
        / regAP P φp 1 t) * (1 / (P.x0 t - 1)) = wRight P φp E t := by
    simp only [wRight]
    field_simp
  rwa [hv] at hcomp'
end DiplomPhysical.Pullback.ProtoR26
