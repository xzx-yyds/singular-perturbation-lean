import SingularPerturbation.Archive.Matching
import SingularPerturbation.FirstOrder.R7C1
import SingularPerturbation.FirstOrder.R7Freeze

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.ProtoR7Phys
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem left_alpha_beta_c1 (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
        (-(P.x0 p.2 + 1)) * weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
            (leftClosed P.x0) (Function.uncurry φm) (coordinate (-1) P.x0 p.1 p.2, p.2) /
          weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 p.1 p.2, p.2)) strip ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
        (P.x0 p.2 + 1) * source P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
            (leftClosed P.x0) (Function.uncurry φm) (coordinate (-1) P.x0 p.1 p.2, p.2) /
          weightA P.Am (Function.uncurry φm) (coordinate (-1) P.x0 p.1 p.2, p.2)) strip := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hl := state_interval_nondegenerate i.h
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  let D := leftClosed P.x0
  let K := box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φm
  have huD : UniqueDiffOn ℝ D := uniqueDiff_left i.h.geometry hx1
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc i.hE)

  have hg3 : ContDiffOn ℝ 3 g D := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hg2 : ContDiffOn ℝ 2 g D := hg3.of_le (by norm_num)
  have hgraph : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => graph g p) D := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g p) D := hg3.of_le h13
    unfold graph
    fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ => graph g p) D K := fun p hp =>
    ⟨⟨i.h.range_m p hp, hp⟩, le_rfl, i.hE.le⟩

  have hA1 : ContDiffOn ℝ 1 (direction K (full P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hAm _
  have hf1 : ContDiffOn ℝ 1 (direction K (full P.fm) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hfm _
  have hAe : ContDiffOn ℝ 1 (direction K (full P.Am) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hAm _
  have hfe : ContDiffOn ℝ 1 (direction K (full P.fm) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hfm _
  have hgx : ContDiffOn ℝ 1 (direction D g ((1 : ℝ), (0 : ℝ))) D :=
    direction_smooth (n := 1) huD hg2 _
  have hgt : ContDiffOn ℝ 1 (direction D g ((0 : ℝ), (1 : ℝ))) D :=
    direction_smooth (n := 1) huD hg2 _

  have hgxx : ContDiffOn ℝ 1 (direction D (direction D g ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ))) D :=
    direction_smooth (n := 1) huD (direction_smooth (n := 2) huD hg3 _) _

  have hwA : ContDiffOn ℝ 1 (weightA P.Am g) D :=
    (i.hAm.of_le h12).comp hgraph hmap
  have hwWG : ContDiffOn ℝ 1
      (fun p => direction K (full P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (graph g p)) D :=
    hA1.comp hgraph hmap
  have hwWF : ContDiffOn ℝ 1
      (fun p => direction K (full P.fm) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (graph g p)) D :=
    hf1.comp hgraph hmap
  have hwW : ContDiffOn ℝ 1 (weightW P.Am P.fm K D g) D :=
    (hwWG.mul hgx).add hwWF
  have hsrcG : ContDiffOn ℝ 1
      (fun p => direction K (full P.Am) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ)) (graph g p)) D :=
    hAe.comp hgraph hmap
  have hsrcF : ContDiffOn ℝ 1
      (fun p => direction K (full P.fm) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ)) (graph g p)) D :=
    hfe.comp hgraph hmap
  have hsrc : ContDiffOn ℝ 1 (source P.Am P.fm K D g) D :=
    ((hgxx.sub hgt).sub (hsrcG.mul hgx)).sub hsrcF

  have hΦ : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2)) strip := by
    unfold coordinate
    fun_prop
  have hmapΦ : ∀ p : ℝ × ℝ, p ∈ strip →
      (coordinate (-1) P.x0 p.1 p.2, p.2) ∈ D := by
    intro p hp
    exact coordinate_left_closed P.x0 p.1 p.2 (i.h.geometry.interface_inside p.2).1 hp.1
  have pull (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) :
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => F (coordinate (-1) P.x0 p.1 p.2, p.2)) strip :=
    hF.comp hΦ hmapΦ
  have hlen : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.x0 p.2 + 1) strip :=
    (hx1.comp contDiff_snd).add contDiff_const |>.contDiffOn
  have hAne : ∀ p : ℝ × ℝ, p ∈ strip → weightA P.Am g (coordinate (-1) P.x0 p.1 p.2, p.2) ≠ 0 := by
    intro p hp
    have hq : (coordinate (-1) P.x0 p.1 p.2, p.2) ∈ D := hmapΦ p hp
    have := i.h.sign_m _ hq
    simpa only [weightA, graph, full, g, Function.uncurry_apply_pair] using this.ne'
  exact ⟨((hlen.neg).mul (pull _ hwW)).div (pull _ hwA) hAne,
    (hlen.mul (pull _ hsrc)).div (pull _ hwA) hAne⟩
noncomputable def alphaL (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (-(P.x0 t + 1)) * weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
      (leftClosed P.x0) (Function.uncurry φ) (coordinate (-1) P.x0 z t, t) /
    weightA P.Am (Function.uncurry φ) (coordinate (-1) P.x0 z t, t)
noncomputable def betaL (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (P.x0 t + 1) * source P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
      (leftClosed P.x0) (Function.uncurry φ) (coordinate (-1) P.x0 z t, t) /
    weightA P.Am (Function.uncurry φ) (coordinate (-1) P.x0 z t, t)
theorem left_alpha_beta_c1' (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) strip ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaL P E φm p.1 p.2) strip := by
  have h := left_alpha_beta_c1 (φm := φm) i
  constructor
  · simpa only [alphaL] using h.1
  · simpa only [betaL] using h.2
theorem left_Vm_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (fun s => Vm P E φm s)
      (direction strip
        (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
        ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t := by
  have h := left_alpha_beta_c1' (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hv := varTrace_hasDerivAt (α := alphaL P E φm) (β := betaL P E φm) 0 h.1 h.2 t
  have key : ∀ s, Vm P E φm s = varTrace (alphaL P E φm) (betaL P E φm) 0 s := by
    intro s
    have hn : P.x0 s - (-1) ≠ 0 := by
      have hi := (i.h.geometry.interface_inside s).1
      intro h0; linarith
    simp only [Vm, traceV, correction, varTrace, sol, variation, alphaL, betaL,
      physical_anchors _ _ _ (-1) P.x0 s hn, sub_neg_eq_add]
  simpa only [key] using hv
theorem left_Vm_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (deriv (fun s => Vm P E φm s)) := by
  have h := left_alpha_beta_c1' (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hc := varTrace_deriv_continuous (α := alphaL P E φm) (β := betaL P E φm) 0 h.1 h.2
  have key : ∀ s, Vm P E φm s = varTrace (alphaL P E φm) (betaL P E φm) 0 s := by
    intro s
    have hn : P.x0 s - (-1) ≠ 0 := by
      have hi := (i.h.geometry.interface_inside s).1
      intro h0; linarith
    simp only [Vm, traceV, correction, varTrace, sol, variation, alphaL, betaL,
      physical_anchors _ _ _ (-1) P.x0 s hn, sub_neg_eq_add]
  have e : deriv (fun s => Vm P E φm s) = fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t) := by
    funext t
    exact (left_Vm_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv
  rw [e]
  exact hc
noncomputable def alphaR (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (-(P.x0 t - 1)) * weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0))
      (rightClosed P.x0) (Function.uncurry φ) (coordinate 1 P.x0 z t, t) /
    weightA P.Ap (Function.uncurry φ) (coordinate 1 P.x0 z t, t)
noncomputable def betaR (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (P.x0 t - 1) * source P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0))
      (rightClosed P.x0) (Function.uncurry φ) (coordinate 1 P.x0 z t, t) /
    weightA P.Ap (Function.uncurry φ) (coordinate 1 P.x0 z t, t)
theorem right_alpha_beta_c1 (i : Inputs P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) strip ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => betaR P E φp p.1 p.2) strip := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hl := state_interval_nondegenerate i.h
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  let D := rightClosed P.x0
  let K := box P.stateLo P.stateHi E D
  let g : ℝ × ℝ → ℝ := Function.uncurry φp
  have huD : UniqueDiffOn ℝ D := uniqueDiff_right i.h.geometry hx1
  have huK : UniqueDiffOn ℝ K := ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc i.hE)
  have hg3 : ContDiffOn ℝ 3 g D := right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hg2 : ContDiffOn ℝ 2 g D := hg3.of_le (by norm_num)
  have hgraph : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => graph g p) D := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g p) D := hg3.of_le h13
    unfold graph
    fun_prop
  have hmap : ∀ p : ℝ × ℝ, p ∈ D → graph g p ∈ K := fun p hp =>
    ⟨⟨i.h.range_p p hp, hp⟩, le_rfl, i.hE.le⟩
  have hA1 : ContDiffOn ℝ 1 (direction K (full P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hAp _
  have hf1 : ContDiffOn ℝ 1 (direction K (full P.fp) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hfp _
  have hAe : ContDiffOn ℝ 1 (direction K (full P.Ap) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hAp _
  have hfe : ContDiffOn ℝ 1 (direction K (full P.fp) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ))) K :=
    direction_smooth (n := 1) huK i.hfp _
  have hgx : ContDiffOn ℝ 1 (direction D g ((1 : ℝ), (0 : ℝ))) D :=
    direction_smooth (n := 1) huD hg2 _
  have hgt : ContDiffOn ℝ 1 (direction D g ((0 : ℝ), (1 : ℝ))) D :=
    direction_smooth (n := 1) huD hg2 _
  have hgxx : ContDiffOn ℝ 1 (direction D (direction D g ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ))) D :=
    direction_smooth (n := 1) huD (direction_smooth (n := 2) huD hg3 _) _
  have hwA : ContDiffOn ℝ 1 (weightA P.Ap g) D := (i.hAp.of_le h12).comp hgraph hmap
  have hwWG : ContDiffOn ℝ 1
      (fun p => direction K (full P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (graph g p)) D :=
    hA1.comp hgraph hmap
  have hwWF : ContDiffOn ℝ 1
      (fun p => direction K (full P.fp) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (graph g p)) D :=
    hf1.comp hgraph hmap
  have hwW : ContDiffOn ℝ 1 (weightW P.Ap P.fp K D g) D := (hwWG.mul hgx).add hwWF
  have hsrcG : ContDiffOn ℝ 1
      (fun p => direction K (full P.Ap) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ)) (graph g p)) D :=
    hAe.comp hgraph hmap
  have hsrcF : ContDiffOn ℝ 1
      (fun p => direction K (full P.fp) (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (1 : ℝ)) (graph g p)) D :=
    hfe.comp hgraph hmap
  have hsrc : ContDiffOn ℝ 1 (source P.Ap P.fp K D g) D :=
    ((hgxx.sub hgt).sub (hsrcG.mul hgx)).sub hsrcF
  have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2)) strip := by
    unfold coordinate
    fun_prop
  have hmapΦ : ∀ p : ℝ × ℝ, p ∈ strip → (coordinate 1 P.x0 p.1 p.2, p.2) ∈ D := by
    intro p hp
    exact coordinate_right_closed P.x0 p.1 p.2 (i.h.geometry.interface_inside p.2).2 hp.1
  have pull (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) :
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => F (coordinate 1 P.x0 p.1 p.2, p.2)) strip :=
    hF.comp hΦ hmapΦ
  have hlen : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => P.x0 p.2 - 1) strip :=
    ((hx1.comp contDiff_snd).sub contDiff_const).contDiffOn
  have hAne : ∀ p : ℝ × ℝ, p ∈ strip →
      weightA P.Ap g (coordinate 1 P.x0 p.1 p.2, p.2) ≠ 0 := by
    intro p hp
    have hq : (coordinate 1 P.x0 p.1 p.2, p.2) ∈ D := hmapΦ p hp
    have hs := i.h.sign_p _ hq
    simpa only [weightA, graph, full, g, Function.uncurry_apply_pair] using hs.ne
  constructor
  · change ContDiffOn ℝ 1
      (((fun x : ℝ × ℝ => -(P.x0 x.2 - 1)) * (fun x : ℝ × ℝ => weightW P.Ap P.fp K D g (coordinate 1 P.x0 x.1 x.2, x.2))) /
        (fun p : ℝ × ℝ => weightA P.Ap g (coordinate 1 P.x0 p.1 p.2, p.2))) strip
    exact ((hlen.neg).mul (pull _ hwW)).div (pull _ hwA) hAne
  · change ContDiffOn ℝ 1
      (((fun x : ℝ × ℝ => P.x0 x.2 - 1) * (fun x : ℝ × ℝ => source P.Ap P.fp K D g (coordinate 1 P.x0 x.1 x.2, x.2))) /
        (fun p : ℝ × ℝ => weightA P.Ap g (coordinate 1 P.x0 p.1 p.2, p.2))) strip
    exact (hlen.mul (pull _ hsrc)).div (pull _ hwA) hAne
theorem right_Vp_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (fun s => Vp P E φp s)
      (direction strip
        (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
        ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t := by
  have h := right_alpha_beta_c1 (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hv := varTrace_hasDerivAt (α := alphaR P E φp) (β := betaR P E φp) 0 h.1 h.2 t
  have key : ∀ s, Vp P E φp s = varTrace (alphaR P E φp) (betaR P E φp) 0 s := by
    intro s
    have hn : P.x0 s - 1 ≠ 0 := by
      have hi := (i.h.geometry.interface_inside s).2
      intro h0; linarith
    simp only [Vp, traceV, correction, varTrace, sol, variation, alphaR, betaR,
      physical_anchors _ _ _ 1 P.x0 s hn]
  simpa only [key] using hv
theorem right_Vp_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (deriv (fun s => Vp P E φp s)) := by
  have h := right_alpha_beta_c1 (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hc := varTrace_deriv_continuous (α := alphaR P E φp) (β := betaR P E φp) 0 h.1 h.2
  have e : deriv (fun s => Vp P E φp s) = fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t) := by
    funext t
    exact (right_Vp_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv
  rw [e]
  exact hc
theorem r7_bound (i : Inputs P φm φp p₀ E) :
    ∃ C > 0, ∀ t,
      |deriv (fun s => Vm P E φm s) t| ≤ C ∧ |deriv (fun s => Vp P E φp s) t| ≤ C := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have perM : Function.Periodic (fun s => Vm P E φm s) P.T := by
    have hs := (left_correction i.h i.hE (i.hx.of_le h23) (i.hum.of_le h23)
      i.hAm i.hfm i.pAm i.pfm).2.1
    simpa only [Vm, traceV] using hs
  have perP : Function.Periodic (fun s => Vp P E φp s) P.T := by
    have hs := (right_correction i.h i.hE (i.hx.of_le h23) (i.hup.of_le h23)
      i.hAp i.hfp i.pAp i.pfp).2.1
    simpa only [Vp, traceV] using hs
  obtain ⟨CM, hCM, bM⟩ := bounded_phase i.h.geometry.period_pos
    (left_Vm_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) (period_deriv perM)
  obtain ⟨CP, hCP, bP⟩ := bounded_phase i.h.geometry.period_pos
    (right_Vp_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) (period_deriv perP)
  refine ⟨max CM CP + 1, by positivity, fun t => ⟨?_, ?_⟩⟩
  · exact (bM t).trans (by linarith [le_max_left CM CP])
  · exact (bP t).trans (by linarith [le_max_right CM CP])
theorem r7_statement (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) :
    R7Statement P φm φp p₀ E := by
  intro i
  obtain ⟨C, hC, hb⟩ := r7_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t),
    fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t), C, hC, fun t => ?_⟩
  refine ⟨left_Vm_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t,
    right_Vp_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t, ?_, ?_⟩
  · simpa only [(left_Vm_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
      using (hb t).1
  · simpa only [(right_Vp_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
      using (hb t).2
end DiplomPhysical.Pullback.ProtoR7Phys
