import SingularPerturbation.Archive.Matching
import SingularPerturbation.FirstOrder.R6Phys
import SingularPerturbation.FirstOrder.R7Phys
import SingularPerturbation.FirstOrder.R8Phys

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.FirstLayerSource
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR8
open DiplomPhysical.Pullback.ProtoR6
namespace DiplomPhysical.Pullback.ProtoR6B
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def coefB (P : EquationData) (E : ℝ) (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ Q : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (corr : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  let e : ℝ := φ (P.x0 t) t
  let u : ℝ := e + Q ξ t
  let p : BoxPoint := (((u), P.x0 t, t), (0 : ℝ))
  let au : ℝ := direction (box P.stateLo P.stateHi E D) (full A) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) p
  let ax : ℝ := direction (box P.stateLo P.stateHi E D) (full A) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) p
  let ae : ℝ := direction (box P.stateLo P.stateHi E D) (full A) (0, 1) p
  au * (ξ * slope A f e (P.x0 t) t + corr t) + ax * ξ + ae - deriv P.x0 t
noncomputable abbrev coefBL (P : EquationData) (E : ℝ) (φm Qm : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  coefB P E P.Am P.fm φm Qm (leftClosed P.x0) (fun s => Vm P E φm s) ξ t
noncomputable abbrev coefBR (P : EquationData) (E : ℝ) (φp Qp : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  coefB P E P.Ap P.fp φp Qp (rightClosed P.x0) (fun s => Vp P E φp s) ξ t
theorem profileSource_left_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    Hm P E φm Qm ξ t
      = coefB P E P.Am P.fm φm Qm (leftClosed P.x0) (fun s => Vm P E φm s) ξ t * deriv (fun z => Qm z t) ξ
        + (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 - P.Am (φm (P.x0 t) t) (P.x0 t) t 0)
            * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + (P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 - P.fm (φm (P.x0 t) t) (P.x0 t) t 0) := by
  have hl := state_interval_nondegenerate i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hE := i.hE

  have hmem : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := by
    have hlo : P.stateLo ≤ φm (P.x0 t) t :=
      (i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 t) t ≤ P.stateHi :=
      (i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.L t).amplitude ξ hξ
    exact ⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval t).2, hhi]⟩
  have hxS : P.x0 t ∈ Icc (-1 : ℝ) (P.x0 t) := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have huS : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) (P.x0 t)) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 (P.x0 t)
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hmS : ∀ z ∈ Icc (-1 : ℝ) (P.x0 t), (z, t) ∈ leftClosed P.x0 := fun z hz => hz

  obtain ⟨s1, s2, s3⟩ := actual_slices (A := P.Am) (l := P.stateLo) (r := P.stateHi) (E := E)
    (x := P.x0 t) (t := t) (y := φm (P.x0 t) t + Qm ξ t) (D := leftClosed P.x0)
    (S := Icc (-1 : ℝ) (P.x0 t)) (i.hAm.of_le h12) hl hE hmem hxS huS hmS

  have hcorr : correction P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
      (Function.uncurry φm) (-1) P.x0 (P.x0 t) t = Vm P E φm t := rfl
  simp only [Hm, profileSource, sideSource, splitSource, coefB, hcorr, s1, s2, s3]
theorem profileSource_right_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    Hp P E φp Qp ξ t
      = coefB P E P.Ap P.fp φp Qp (rightClosed P.x0) (fun s => Vp P E φp s) ξ t
          * deriv (fun z => Qp z t) ξ
        + (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0)
            * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + (P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 - P.fp (φp (P.x0 t) t) (P.x0 t) t 0) := by
  have hl := state_interval_nondegenerate i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hE := i.hE
  have hmem : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := by
    have hlo : P.stateLo ≤ φm (P.x0 t) t :=
      (i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 t) t ≤ P.stateHi :=
      (i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.R t).amplitude ξ hξ
    exact ⟨by linarith only [lo, (i.tr.in_interval t).1, hlo], by linarith only [up, hhi]⟩
  have hxS : P.x0 t ∈ Icc (P.x0 t) (1 : ℝ) := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have huS : UniqueDiffWithinAt ℝ (Icc (P.x0 t) (1 : ℝ)) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t) ⟨le_rfl, hxS.2⟩
  have hmS : ∀ z ∈ Icc (P.x0 t) (1 : ℝ), (z, t) ∈ rightClosed P.x0 := fun z hz => hz
  obtain ⟨s1, s2, s3⟩ := actual_slices (A := P.Ap) (l := P.stateLo) (r := P.stateHi) (E := E)
    (x := P.x0 t) (t := t) (y := φp (P.x0 t) t + Qp ξ t) (D := rightClosed P.x0)
    (S := Icc (P.x0 t) (1 : ℝ)) (i.hAp.of_le h12) hl hE hmem hxS huS hmS
  have hcorr : correction P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
      (Function.uncurry φp) 1 P.x0 (P.x0 t) t = Vp P E φp t := rfl
  simp only [Hp, profileSource, sideSource, splitSource, coefB, hcorr, s1, s2, s3]
theorem coefB_scalar {ξ s v w u x e M : ℝ} (hM : 1 ≤ M)
    (hs : |s| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) (hu : |u| ≤ M) (hx : |x| ≤ M) (he : |e| ≤ M) :
    |u * (ξ * s + v) + x * ξ + e - w| ≤ (M * M + 3 * M) * (1 + |ξ|) := by
  have hm : 0 ≤ M := by linarith
  let n := 1 + |ξ|
  have hn : 1 ≤ n := by dsimp [n]; linarith [abs_nonneg ξ]
  have hx' : |ξ| ≤ n := by dsimp [n]; linarith
  have b1 : |ξ * s + v| ≤ M * n := calc
    _ ≤ |ξ * s| + |v| := abs_add_le ..
    _ ≤ |ξ| * M + M := by rw [abs_mul]; gcongr
    _ = _ := by dsimp [n]; ring
  have b2 : |u * (ξ * s + v) + x * ξ + e - w| ≤ (M * M + 3 * M) * n := calc
    _ ≤ |u * (ξ * s + v) + x * ξ + e| + |w| := abs_sub ..
    _ ≤ ((|u * (ξ * s + v)| + |x * ξ|) + |e|) + |w| := by
        linarith only [abs_add_le (u * (ξ * s + v) + x * ξ) e, abs_add_le (u * (ξ * s + v)) (x * ξ)]
    _ ≤ (M * (M * n) + M * n) + M + M := by simp only [abs_mul]; gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hn hm]
  exact b2.trans (le_of_eq (by dsimp [n]))
theorem coefB_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ K ≥ 0, ∀ t,
      (∀ ξ, ξ ≤ 0 → |coefBL P E φm Qm ξ t| ≤ K * (1 + |ξ|))
      ∧ (∀ ξ, 0 ≤ ξ → |coefBR P E φp Qp ξ t| ≤ K * (1 + |ξ|)) := by
  have hl := state_interval_nondegenerate i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  obtain ⟨Cx, hCx, bxp⟩ := bounded_phase i.h.geometry.period_pos
    (i.hx.continuous_deriv (by norm_num)) (period_deriv i.h.geometry.interface_periodic)
  have hdm : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [leftClosed, mem_ofPred_eq, hp]
  have hdp : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [rightClosed, mem_ofPred_eq, hp]

  obtain ⟨K1m, hK1m, b1m⟩ := direction_bound (A := P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_left i.h.geometry hx1) (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨K2m, hK2m, b2m⟩ := direction_bound (A := P.Am) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_left i.h.geometry hx1) (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨K3m, hK3m, b3m⟩ := direction_bound (A := P.Am) (0, 1)
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_left i.h.geometry hx1) (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨K1p, hK1p, c1p⟩ := direction_bound (A := P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_right i.h.geometry hx1) (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨K2p, hK2p, c2p⟩ := direction_bound (A := P.Ap) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_right i.h.geometry hx1) (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨K3p, hK3p, c3p⟩ := direction_bound (A := P.Ap) (0, 1)
    hl i.hE i.h.geometry.period_pos i.hx.continuous i.h.geometry.interface_periodic
    (uniqueDiff_right i.h.geometry hx1) (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    hdp (i.hAp.of_le h12) i.pAp

  have hem := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have hep := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  obtain ⟨Bs_m, hBs_m, bs_m⟩ := trace_slope_bound (A := P.Am) (f := P.fm) (e := fun t => φm (P.x0 t) t)
    (x₀ := P.x0) (D := leftClosed P.x0) (l := P.stateLo) (r := P.stateHi) (E := E)
    i.hE.le i.h.geometry.period_pos hem.continuous i.hx.continuous
    (left_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) i.h.geometry.interface_periodic
    (fun t => i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun t => (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne')
    i.hAm.continuousOn i.hfm.continuousOn i.pAm i.pfm
  obtain ⟨Bs_p, hBs_p, bs_p⟩ := trace_slope_bound (A := P.Ap) (f := P.fp) (e := fun t => φp (P.x0 t) t)
    (x₀ := P.x0) (D := rightClosed P.x0) (l := P.stateLo) (r := P.stateHi) (E := E)
    i.hE.le i.h.geometry.period_pos hep.continuous i.hx.continuous
    (right_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) i.h.geometry.interface_periodic
    (fun t => i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne)
    i.hAp.continuousOn i.hfp.continuousOn i.pAp i.pfp

  obtain ⟨Cm, hCm, bcm⟩ := (left_correction i.h i.hE (i.hx.of_le h23) (i.hum.of_le h23)
    i.hAm i.hfm i.pAm i.pfm).2.2.1
  obtain ⟨Cp, hCp, bcp⟩ := (right_correction i.h i.hE (i.hx.of_le h23) (i.hup.of_le h23)
    i.hAp i.hfp i.pAp i.pfp).2.2.1

  let M : ℝ := K1m + K2m + K3m + K1p + K2p + K3p + Bs_m + Bs_p + Cm + Cp + Cx + 1
  have hM1 : 1 ≤ M := by simp only [M]; linarith
  have hMm : 0 ≤ M := by linarith
  have e1m : K1m ≤ M := by simp only [M]; linarith
  have e2m : K2m ≤ M := by simp only [M]; linarith
  have e3m : K3m ≤ M := by simp only [M]; linarith
  have e1p : K1p ≤ M := by simp only [M]; linarith
  have e2p : K2p ≤ M := by simp only [M]; linarith
  have e3p : K3p ≤ M := by simp only [M]; linarith
  have esm : Bs_m ≤ M := by simp only [M]; linarith
  have esp : Bs_p ≤ M := by simp only [M]; linarith
  have ecm : Cm ≤ M := by simp only [M]; linarith
  have ecp : Cp ≤ M := by simp only [M]; linarith
  have ex : Cx ≤ M := by simp only [M]; linarith
  refine ⟨M * M + 3 * M, by positivity, fun t => ⟨?_, ?_⟩⟩
  · intro ξ hξ
    have hmem : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := by
      have hlo : P.stateLo ≤ φm (P.x0 t) t :=
        (i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi :=
        (i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.L t).amplitude ξ hξ
      exact ⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval t).2, hhi]⟩
    have hs : |slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t| ≤ M := (bs_m t).trans esm
    have hv : |Vm P E φm t| ≤ M := (bcm t).trans ecm
    have hw : |deriv P.x0 t| ≤ M := (bxp t).trans ex
    have hu : |direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (b1m _ hmem t).trans e1m
    have hxx : |direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (b2m _ hmem t).trans e2m
    have hee : |direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (0, 1)
        (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (b3m _ hmem t).trans e3m
    have := coefB_scalar (ξ := ξ) (s := slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
      (v := Vm P E φm t) (w := deriv P.x0 t) (u := direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)))
      (x := direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)))
      (e := direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (0, 1) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)))
      (M := M) hM1 hs hv hw hu hxx hee
    simpa only [coefBL, coefB] using this
  · intro ξ hξ
    have hmem : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := by
      have hlo : P.stateLo ≤ φm (P.x0 t) t :=
        (i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi :=
        (i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.R t).amplitude ξ hξ
      exact ⟨by linarith only [lo, (i.tr.in_interval t).1, hlo], by linarith only [up, hhi]⟩
    have hs : |slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ M := (bs_p t).trans esp
    have hv : |Vp P E φp t| ≤ M := (bcp t).trans ecp
    have hw : |deriv P.x0 t| ≤ M := (bxp t).trans ex
    have hu : |direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (c1p _ hmem t).trans e1p
    have hxx : |direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (c2p _ hmem t).trans e2p
    have hee : |direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (0, 1)
        (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))| ≤ M :=
      (c3p _ hmem t).trans e3p
    have := coefB_scalar (ξ := ξ) (s := slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)
      (v := Vp P E φp t) (w := deriv P.x0 t) (u := direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)))
      (x := direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)))
      (e := direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (0, 1) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)))
      (M := M) hM1 hs hv hw hu hxx hee
    simpa only [coefBR, coefB] using this
theorem dirfield_hasDerivAt (i : Inputs P φm φp p₀ E) (ξ t : ℝ)
    {A : ℝ → ℝ → ℝ → ℝ → ℝ} {φ Q : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (huD : UniqueDiffOn ℝ D)
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (hQ : HasDerivAt (fun s => Q ξ s) (deriv (Q ξ) t) t)
    (hpt : ∀ s, (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D)
    (v : BoxPoint) :
    HasDerivAt (fun s => direction (box P.stateLo P.stateHi E D) (full A) v
        (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ)))
      (direction (box P.stateLo P.stateHi E D)
        (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
        (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))) t := by
  let K := box P.stateLo P.stateHi E D
  let γ : ℝ → BoxPoint := fun s => (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ))
  have he' : HasDerivAt (fun s => φ (P.x0 s) s) (deriv (fun s => φ (P.x0 s) s) t) t :=
    (he.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hx' : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hγ : HasDerivAt γ ((((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t,
      (1 : ℝ)), (0 : ℝ))) t :=
    (((he'.add hQ).prodMk (hx'.prodMk (hasDerivAt_id t))).prodMk (hasDerivAt_const t 0))
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc (state_interval_nondegenerate i.h)).prod huD).prod (uniqueDiffOn_Icc i.hE)
  have hdir : ContDiffOn ℝ 1 (fun p : BoxPoint => direction K (full A) v p) K :=
    direction_smooth (n := 1) huK hA v
  have H : HasFDerivWithinAt (fun p : BoxPoint => direction K (full A) v p)
      (fderivWithin ℝ (fun p : BoxPoint => direction K (full A) v p) K (γ t)) K (γ t) :=
    (hdir.differentiableOn one_ne_zero _ (hpt t)).hasFDerivWithinAt
  have c := H.comp_hasDerivAt t hγ (Filter.Eventually.of_forall hpt)
  simpa only [direction, K, γ, Function.comp_def] using c
noncomputable def ddir (P : EquationData) (E : ℝ) (A : ℝ → ℝ → ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ))
    (φ Q : ℝ → ℝ → ℝ) (v : BoxPoint) (ξ t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E D) (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
    (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
    (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
noncomputable def rateB (P : EquationData) (E : ℝ) (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (φ Q : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (corr dcorr : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  let e : ℝ := φ (P.x0 t) t
  let p : BoxPoint := (((e + Q ξ t), P.x0 t, t), (0 : ℝ))
  let v1 : BoxPoint := (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  let v2 : BoxPoint := (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  let v3 : BoxPoint := (0, 1)
  ddir P E A D φ Q v1 ξ t * (ξ * slope A f e (P.x0 t) t + corr t)
    + direction (box P.stateLo P.stateHi E D) (full A) v1 p
        * (ξ * rate P E A f D φ t + dcorr t)
    + ddir P E A D φ Q v2 ξ t * ξ
    + ddir P E A D φ Q v3 ξ t
    - deriv (deriv P.x0) t
noncomputable abbrev dVm (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  direction strip
    (fun p : ℝ × ℝ => variation (fun z => alphaL P E φ z p.2) (fun z => betaL P E φ z p.2) 0 p.1)
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
noncomputable abbrev dVp (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  direction strip
    (fun p : ℝ × ℝ => variation (fun z => alphaR P E φ z p.2) (fun z => betaR P E φ z p.2) 0 p.1)
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
theorem coefBL_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (fun s => coefBL P E φm Qm ξ s)
      (rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t) t := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have he : ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qm ξ s) (deriv (Qm ξ) t) t :=
    ((endpoint_time_c1 (seg.1 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hpt : ∀ s, (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩,
      (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have hau := dirfield_hasDerivAt (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
    i ξ t i.hAm (uniqueDiff_left i.h.geometry hx1) he hQ hpt (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  have hax := dirfield_hasDerivAt (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
    i ξ t i.hAm (uniqueDiff_left i.h.geometry hx1) he hQ hpt (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  have hae := dirfield_hasDerivAt (A := P.Am) (D := leftClosed P.x0) (φ := φm) (Q := Qm)
    i ξ t i.hAm (uniqueDiff_left i.h.geometry hx1) he hQ hpt (0, 1)
  have hsl := left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hco := left_Vm_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hx2 : ContDiff ℝ 2 (deriv P.x0) := by
    have e : ((2 : ℕ∞ω) + 1) = 3 := by norm_num
    have h3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) P.x0 := e ▸ i.hx
    exact ContDiff.deriv' h3
  have hsp : HasDerivAt (fun s => deriv P.x0 s) (deriv (deriv P.x0) t) t :=
    ((hx2.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hξs : HasDerivAt (fun s => ξ * traceS P.Am P.fm P.x0 φm s + Vm P E φm s)
      (ξ * rate P E P.Am P.fm (leftClosed P.x0) φm t
        + direction strip
            (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
            ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t :=
    (hsl.const_mul ξ).add hco
  let F : ℝ → ℝ := fun s =>
      direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
          (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ))
        * (ξ * traceS P.Am P.fm P.x0 φm s + Vm P E φm s)
      + direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
          (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ)) * ξ
      + direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am) (0, 1)
          (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ))
      - deriv P.x0 s
  have hEq : coefBL P E φm Qm ξ = F := rfl
  have hfin : HasDerivAt F _ t :=
    (((hau.mul hξs).add (hax.mul (hasDerivAt_const t ξ))).add hae).sub hsp
  rw [hEq]
  simpa only [rateB, ddir, dVm, traceS, mul_zero, add_zero, zero_mul, zero_add] using hfin
theorem coefBR_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => coefBR P E φp Qp ξ s)
      (rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t) t := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have he : ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qp ξ s) (deriv (Qp ξ) t) t :=
    ((endpoint_time_c1 (seg.2 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hpt : ∀ s, (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φp (P.x0 s) s :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
    have hmem : P.stateLo ≤ φp (P.x0 s) s + Qp ξ s ∧ φp (P.x0 s) s + Qp ξ s ≤ P.stateHi :=
      ⟨by linarith only [(i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1,
          (i.tr.in_interval s).1, lo],
       by linarith only [up, hhi]⟩
    exact ⟨⟨hmem, le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have hau := dirfield_hasDerivAt (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
    i ξ t i.hAp (uniqueDiff_right i.h.geometry hx1) he hQ hpt (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  have hax := dirfield_hasDerivAt (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
    i ξ t i.hAp (uniqueDiff_right i.h.geometry hx1) he hQ hpt (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  have hae := dirfield_hasDerivAt (A := P.Ap) (D := rightClosed P.x0) (φ := φp) (Q := Qp)
    i ξ t i.hAp (uniqueDiff_right i.h.geometry hx1) he hQ hpt (0, 1)
  have hsl := right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hco := right_Vp_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hx2 : ContDiff ℝ 2 (deriv P.x0) := by
    have e : ((2 : ℕ∞ω) + 1) = 3 := by norm_num
    have h3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) P.x0 := e ▸ i.hx
    exact ContDiff.deriv' h3
  have hsp : HasDerivAt (fun s => deriv P.x0 s) (deriv (deriv P.x0) t) t :=
    ((hx2.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hξs : HasDerivAt (fun s => ξ * traceS P.Ap P.fp P.x0 φp s + Vp P E φp s)
      (ξ * rate P E P.Ap P.fp (rightClosed P.x0) φp t
        + direction strip
            (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
            ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t :=
    (hsl.const_mul ξ).add hco
  let F : ℝ → ℝ := fun s =>
      direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
          (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ))
        * (ξ * traceS P.Ap P.fp P.x0 φp s + Vp P E φp s)
      + direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
          (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ)) * ξ
      + direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) (0, 1)
          (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ))
      - deriv P.x0 s
  have hEq : coefBR P E φp Qp ξ = F := rfl
  have hfin : HasDerivAt F _ t :=
    (((hau.mul hξs).add (hax.mul (hasDerivAt_const t ξ))).add hae).sub hsp
  rw [hEq]
  simpa only [rateB, ddir, dVp, traceS, mul_zero, add_zero, zero_mul, zero_add] using hfin
noncomputable def Gv (P : EquationData) (E : ℝ) (A : ℝ → ℝ → ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ))
    (v : BoxPoint) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun u x t e => direction (box P.stateLo P.stateHi E D) (full A) v (((u, x, t), (e)))
theorem Gv_contDiff_one (i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (huD : UniqueDiffOn ℝ D) (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (v : BoxPoint) :
    ContDiffOn ℝ 1 (full (Gv P E A D v)) (box P.stateLo P.stateHi E D) := by
  have huK : UniqueDiffOn ℝ (box P.stateLo P.stateHi E D) :=
    ((uniqueDiffOn_Icc (state_interval_nondegenerate i.h)).prod huD).prod (uniqueDiffOn_Icc i.hE)
  exact direction_smooth (n := 1) huK hA v
theorem Gv_periodic (_i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pA : PeriodicData A P.stateLo P.stateHi E P.T D) (v : BoxPoint) :
    PeriodicData (Gv P E A D v) P.stateLo P.stateHi E P.T D := by
  intro z hz
  let K := box P.stateLo P.stateHi E D
  let a : BoxPoint := (((0 : ℝ), (0 : ℝ), P.T), (0 : ℝ))
  have eb (q : BoxPoint) : q + a = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by ext <;> simp [a]
  have db (q : BoxPoint) : q + a ∈ K ↔ q ∈ K := by
    rw [eb]; exact and_congr (and_congr_right (fun _ => hd q.1.2)) Iff.rfl
  have pb (q : BoxPoint) (hq : q ∈ K) : full A (q + a) = full A q := by
    rw [eb]; simpa only [full] using pA q hq
  simpa only [Gv, full, eb] using direction_shift db pb v z hz
theorem Gv_second_bound (i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (huD : UniqueDiffOn ℝ D) (hi : ∀ t, (P.x0 t, t) ∈ D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pA : PeriodicData A P.stateLo P.stateHi E P.T D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D)) (v e : BoxPoint) :
    ∃ C ≥ 0, ∀ y ∈ Icc P.stateLo P.stateHi, ∀ t,
      |direction (box P.stateLo P.stateHi E D) (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p) e
        (((y), P.x0 t, t), (0 : ℝ))| ≤ C := by
  have h1 : ContDiffOn ℝ 1 (full (Gv P E A D v)) (box P.stateLo P.stateHi E D) :=
    Gv_contDiff_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i huD hA v
  have h2 : PeriodicData (Gv P E A D v) P.stateLo P.stateHi E P.T D :=
    Gv_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hd pA v
  obtain ⟨C, hC, bC⟩ := direction_bound (A := Gv P E A D v) e
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic huD hi hd h1 h2
  exact ⟨C, hC, fun y hy t => bC y hy t⟩
theorem coefBL_hasDerivAt_exists (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    ∃ D, HasDerivAt (fun s => coefBL P E φm Qm ξ s) D t :=
  ⟨_, coefBL_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ⟩
theorem coefBR_hasDerivAt_exists (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    ∃ D, HasDerivAt (fun s => coefBR P E φp Qp ξ s) D t :=
  ⟨_, coefBR_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ⟩
theorem ddir_linear_bound (P : EquationData) (E : ℝ) (A : ℝ → ℝ → ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ))
    {φ Q : ℝ → ℝ → ℝ} {v : BoxPoint} {ξ t M : ℝ} (hM : 0 ≤ M)
    (_hpt : (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D)
    (h1 : abs (direction (box P.stateLo P.stateHi E D)
        (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
        (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))) ≤ M)
    (h2 : abs (direction (box P.stateLo P.stateHi E D)
        (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
        (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))) ≤ M)
    (h3 : abs (direction (box P.stateLo P.stateHi E D)
        (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
        (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))) ≤ M)
    (he' : |deriv (fun s => φ (P.x0 s) s) t| ≤ M) (hqt : |deriv (Q ξ) t| ≤ M)
    (hx' : |deriv P.x0 t| ≤ M) :
    |ddir P E A D φ Q v ξ t| ≤ M * (3 * M + 1) := by
  have hvel : (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      = (deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
        + (deriv P.x0 t) • (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
        + (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by ext <;> simp
  have hlin : direction (box P.stateLo P.stateHi E D)
        (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
        (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
      = (deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) *
          direction (box P.stateLo P.stateHi E D)
            (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
            (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
        + (deriv P.x0 t) *
          direction (box P.stateLo P.stateHi E D)
            (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
            (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
        + direction (box P.stateLo P.stateHi E D)
            (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
            (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)) := by
    simp only [direction, hvel, map_add, map_smul, smul_eq_mul]
  rw [ddir, hlin]
  have hab : |deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add he' hqt)
  calc |(deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          + (deriv P.x0 t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          + direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
      ≤ |(deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
        + |(deriv P.x0 t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
        + |direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))| := by
        have a1 := abs_add_le
          ((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)))
          ((deriv P.x0 t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)))
        have a2 := abs_add_le
          ((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          + (deriv P.x0 t) *
            direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)))
          (direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ)))
        linarith only [a1, a2]
    _ ≤ ((M + M) * M + M * M) + M := by
        rw [abs_mul, abs_mul]
        have b1 : |deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t| *
            |direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
            ≤ (M + M) * M := mul_le_mul hab h1 (abs_nonneg _) (by linarith only [hM])
        have b2 : |deriv P.x0 t| *
            |direction (box P.stateLo P.stateHi E D)
              (fun p : BoxPoint => direction (box P.stateLo P.stateHi E D) (full A) v p)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
            ≤ M * M := mul_le_mul hx' h2 (abs_nonneg _) hM
        linarith only [b1, b2, h3]
    _ = M * (3 * M + 1) := by ring
theorem abs_add_five (a b c d e : ℝ) : |a + b + c + d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_sub _ _).trans (add_le_add (abs_add_four a b c d) (le_refl |e|))
theorem rateB_scalar {ξ N a b c d e : ℝ}
    (ha : |a| ≤ N * N * (1 + |ξ|)) (hb : |b| ≤ N * N * (1 + |ξ|))
    (hc : |c| ≤ N * (1 + |ξ|)) (hd : |d| ≤ N * (1 + |ξ|)) (he : |e| ≤ N * (1 + |ξ|)) :
    |a + b + c + d - e| ≤ (2 * N * N + 3 * N) * (1 + |ξ|) := by
  refine (abs_add_five a b c d e).trans ?_
  calc |a| + |b| + |c| + |d| + |e|
      ≤ N * N * (1 + |ξ|) + N * N * (1 + |ξ|) + N * (1 + |ξ|) + N * (1 + |ξ|) + N * (1 + |ξ|) := by
        linarith only [ha, hb, hc, hd, he]
    _ = (2 * N * N + 3 * N) * (1 + |ξ|) := by ring
theorem rateB_bound_generic (P : EquationData) (E : ℝ) (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (φ Q : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (corr dcorr : ℝ → ℝ) {ξ t N : ℝ} (hN : 1 ≤ N)
    (hsl : |slope A f (φ (P.x0 t) t) (P.x0 t) t| ≤ N)
    (hau : |direction (box P.stateLo P.stateHi E D) (full A) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
        (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))| ≤ N)
    (hd1 : |ddir P E A D φ Q (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ξ t| ≤ N)
    (hd2 : |ddir P E A D φ Q (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) ξ t| ≤ N)
    (hd3 : |ddir P E A D φ Q (0, 1) ξ t| ≤ N)
    (hcorr : |corr t| ≤ N) (hdcorr : |dcorr t| ≤ N)
    (hrate : |rate P E A f D φ t| ≤ N) (hdxx : |deriv (deriv P.x0) t| ≤ N) :
    |rateB P E A f φ Q D corr dcorr ξ t| ≤ (2 * N * N + 3 * N) * (1 + |ξ|) := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hx1 : |ξ| ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have h1n : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  dsimp only [rateB]
  apply rateB_scalar
  · rw [abs_mul]
    have h2 : |ξ * slope A f (φ (P.x0 t) t) (P.x0 t) t + corr t| ≤ N * (1 + |ξ|) := by
      have h := abs_add_le (ξ * slope A f (φ (P.x0 t) t) (P.x0 t) t) (corr t)
      rw [abs_mul] at h
      have h3 : |ξ| * |slope A f (φ (P.x0 t) t) (P.x0 t) t| ≤ |ξ| * N :=
        mul_le_mul_of_nonneg_left hsl (abs_nonneg ξ)
      nlinarith only [h, h3, hcorr, hx1, hN0]
    calc |ddir P E A D φ Q (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ξ t|
          * |ξ * slope A f (φ (P.x0 t) t) (P.x0 t) t + corr t|
        ≤ N * (N * (1 + |ξ|)) := mul_le_mul hd1 h2 (abs_nonneg _) hN0
      _ = N * N * (1 + |ξ|) := by ring
  · rw [abs_mul]
    have h2 : |ξ * rate P E A f D φ t + dcorr t| ≤ N * (1 + |ξ|) := by
      have h := abs_add_le (ξ * rate P E A f D φ t) (dcorr t)
      rw [abs_mul] at h
      have h3 : |ξ| * |rate P E A f D φ t| ≤ |ξ| * N :=
        mul_le_mul_of_nonneg_left hrate (abs_nonneg ξ)
      nlinarith only [h, h3, hdcorr, hx1, hN0]
    calc |direction (box P.stateLo P.stateHi E D) (full A) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))|
          * |ξ * rate P E A f D φ t + dcorr t|
        ≤ N * (N * (1 + |ξ|)) := mul_le_mul hau h2 (abs_nonneg _) hN0
      _ = N * N * (1 + |ξ|) := by ring
  · rw [abs_mul]
    calc |ddir P E A D φ Q (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) ξ t| * |ξ|
        ≤ N * |ξ| := mul_le_mul_of_nonneg_right hd2 (abs_nonneg ξ)
      _ ≤ N * (1 + |ξ|) := mul_le_mul_of_nonneg_left hx1 hN0
  · exact hd3.trans (by nlinarith only [h1n, hN0])
  · exact hdxx.trans (by nlinarith only [h1n, hN0])
def BHasDerivTarget (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp),
    ∃ K ≥ 0, ∀ t,
      (∀ ξ, ξ ≤ 0 →
        (∃ D : ℝ, HasDerivAt (fun s => coefBL P E φm Qm ξ s) D t)
        ∧ |coefBL P E φm Qm ξ t| ≤ K * (1 + |ξ|)
        ∧ |deriv (fun s => coefBL P E φm Qm ξ s) t| ≤ K * (1 + |ξ|))
      ∧ (∀ ξ, 0 ≤ ξ →
        (∃ D : ℝ, HasDerivAt (fun s => coefBR P E φp Qp ξ s) D t)
        ∧ |coefBR P E φp Qp ξ t| ≤ K * (1 + |ξ|)
        ∧ |deriv (fun s => coefBR P E φp Qp ξ s) t| ≤ K * (1 + |ξ|))
end DiplomPhysical.Pullback.ProtoR6B
