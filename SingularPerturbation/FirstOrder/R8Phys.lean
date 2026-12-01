import SingularPerturbation.Archive.Matching

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.ProtoR8
variable {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def orbitPt (P : EquationData) (φ : ℝ → ℝ → ℝ) (t : ℝ) : BoxPoint :=
  (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
noncomputable def orbitVel (P : EquationData) (φ : ℝ → ℝ → ℝ) (t : ℝ) : BoxPoint :=
  (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
theorem orbit_hasDerivAt (i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (hpt : ∀ t, orbitPt P φ t ∈ box P.stateLo P.stateHi E D) (t : ℝ) :
    HasDerivAt (fun s => full A (orbitPt P φ s))
      (direction (box P.stateLo P.stateHi E D) (full A) (orbitVel P φ t) (orbitPt P φ t)) t := by
  let γ : ℝ → BoxPoint := orbitPt P φ
  have he' : HasDerivAt (fun s => φ (P.x0 s) s) (deriv (fun s => φ (P.x0 s) s) t) t :=
    (he.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hx' : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hγ : HasDerivAt γ (orbitVel P φ t) t :=
    ((he'.prodMk (hx'.prodMk (hasDerivAt_id t))).prodMk (hasDerivAt_const t 0))
  have hf : ContDiffOn ℝ 1 (full A) (box P.stateLo P.stateHi E D) := hA.of_le (by norm_num)
  let L := fderivWithin ℝ (full A) (box P.stateLo P.stateHi E D) (γ t)
  have H : HasFDerivWithinAt (full A) L (box P.stateLo P.stateHi E D) (γ t) :=
    (hf.differentiableOn one_ne_zero _ (hpt t)).hasFDerivWithinAt
  have c := H.comp_hasDerivAt t hγ (Filter.Eventually.of_forall hpt)
  simpa only [direction, L, Function.comp_def, orbitPt, orbitVel, γ] using c
noncomputable def rate (P : EquationData) (E : ℝ) (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ))
    (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -(((direction (box P.stateLo P.stateHi E D) (full f) (orbitVel P φ t) (orbitPt P φ t)) *
        (full A (orbitPt P φ t)) -
      (full f (orbitPt P φ t)) *
        (direction (box P.stateLo P.stateHi E D) (full A) (orbitVel P φ t) (orbitPt P φ t))) /
    (full A (orbitPt P φ t)) ^ 2)
theorem rate_hasDerivAt (i : Inputs P φm φp p₀ E) {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (hf : ContDiffOn ℝ 2 (full f) (box P.stateLo P.stateHi E D))
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (hpt : ∀ t, orbitPt P φ t ∈ box P.stateLo P.stateHi E D)
    (hne : ∀ t, full A (orbitPt P φ t) ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => -(full f (orbitPt P φ s)) / (full A (orbitPt P φ s)))
      (rate P E A f D φ t) t := by
  have hN := orbit_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := f) (φ := φ) (D := D) i hf he hpt t
  have hD := orbit_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := A) (φ := φ) (D := D) i hA he hpt t
  have h := (hN.div hD (hne t)).neg
  convert h using 1
  · funext s
    exact neg_div _ _
  · rfl
theorem rate_continuous (i : Inputs P φm φp p₀ E) {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (huD : UniqueDiffOn ℝ D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (hf : ContDiffOn ℝ 2 (full f) (box P.stateLo P.stateHi E D))
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (hpt : ∀ t, orbitPt P φ t ∈ box P.stateLo P.stateHi E D)
    (hne : ∀ t, full A (orbitPt P φ t) ≠ 0) :
    Continuous (fun t => rate P E A f D φ t) := by
  let K := box P.stateLo P.stateHi E D
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc (state_interval_nondegenerate i.h)).prod huD).prod (uniqueDiffOn_Icc i.hE)
  have hγc : Continuous (orbitPt P φ) :=
    ((he.continuous).prodMk (i.hx.continuous.prodMk continuous_id)).prodMk continuous_const
  have hvelc : Continuous (orbitVel P φ) :=
    ((he.continuous_deriv (by norm_num)).prodMk
        ((i.hx.continuous_deriv (by norm_num)).prodMk
          (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)))).prodMk
      (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  have hdir {B : ℝ → ℝ → ℝ → ℝ → ℝ} (hB : ContDiffOn ℝ 2 (full B) K) :
      Continuous (fun t => direction K (full B) (orbitVel P φ t) (orbitPt P φ t)) := by
    have hfd : ContDiffOn ℝ 1 (fun p : BoxPoint => fderivWithin ℝ (full B) K p) K :=
      hB.fderivWithin huK (by norm_num)
    have hcomp : Continuous (fun t => fderivWithin ℝ (full B) K (orbitPt P φ t)) :=
      hfd.continuousOn.comp_continuous hγc hpt
    simpa only [direction] using hcomp.clm_apply hvelc
  have hfA : Continuous (fun t => full A (orbitPt P φ t)) :=
    hA.continuousOn.comp_continuous hγc hpt
  have hff : Continuous (fun t => full f (orbitPt P φ t)) :=
    hf.continuousOn.comp_continuous hγc hpt
  exact ((((hdir hf).mul hfA).sub (hff.mul (hdir hA))).div (hfA.pow 2)
    (fun t => pow_ne_zero 2 (hne t))).neg
theorem left_traceS_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (fun s => traceS P.Am P.fm P.x0 φm s)
      (rate P E P.Am P.fm (leftClosed P.x0) φm t) t := by
  have he : ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have hpt : ∀ t, orbitPt P φm t ∈ box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro t
    have hy : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    exact ⟨⟨hy, (i.h.geometry.interface_inside t).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have hne : ∀ t, full P.Am (orbitPt P φm t) ≠ 0 := fun t =>
    (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne'
  have key : (fun s => traceS P.Am P.fm P.x0 φm s) =
      (fun s => -(full P.fm (orbitPt P φm s)) / (full P.Am (orbitPt P φm s))) := by
    funext s
    unfold orbitPt
    rfl
  rw [key]
  exact rate_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Am) (f := P.fm) (φ := φm) (D := leftClosed P.x0) i i.hAm i.hfm he hpt hne t
theorem left_traceS_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (deriv (fun s => traceS P.Am P.fm P.x0 φm s)) := by
  have he : ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have hpt : ∀ t, orbitPt P φm t ∈ box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro t
    have hy : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    exact ⟨⟨hy, (i.h.geometry.interface_inside t).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have hne : ∀ t, full P.Am (orbitPt P φm t) ≠ 0 := fun t =>
    (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne'
  have hcont := rate_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Am) (f := P.fm) (φ := φm) (D := leftClosed P.x0)
    i (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))) i.hAm i.hfm he hpt hne
  have e : deriv (fun s => traceS P.Am P.fm P.x0 φm s) =
      fun t => rate P E P.Am P.fm (leftClosed P.x0) φm t := by
    funext t
    exact (left_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv
  rw [e]
  exact hcont
theorem right_traceS_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (fun s => traceS P.Ap P.fp P.x0 φp s)
      (rate P E P.Ap P.fp (rightClosed P.x0) φp t) t := by
  have he : ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have hpt : ∀ t, orbitPt P φp t ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro t
    have hy : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    exact ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside t).2.le⟩, le_rfl, i.hE.le⟩
  have hne : ∀ t, full P.Ap (orbitPt P φp t) ≠ 0 := fun t =>
    (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne
  have key : (fun s => traceS P.Ap P.fp P.x0 φp s) =
      (fun s => -(full P.fp (orbitPt P φp s)) / (full P.Ap (orbitPt P φp s))) := by
    funext s
    unfold orbitPt
    rfl
  rw [key]
  exact rate_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Ap) (f := P.fp) (φ := φp) (D := rightClosed P.x0) i i.hAp i.hfp he hpt hne t
theorem right_traceS_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (deriv (fun s => traceS P.Ap P.fp P.x0 φp s)) := by
  have he : ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have hpt : ∀ t, orbitPt P φp t ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro t
    have hy : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    exact ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside t).2.le⟩, le_rfl, i.hE.le⟩
  have hne : ∀ t, full P.Ap (orbitPt P φp t) ≠ 0 := fun t =>
    (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne
  have hcont := rate_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Ap) (f := P.fp) (φ := φp) (D := rightClosed P.x0)
    i (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)))
    i.hAp i.hfp he hpt hne
  have e : deriv (fun s => traceS P.Ap P.fp P.x0 φp s) =
      fun t => rate P E P.Ap P.fp (rightClosed P.x0) φp t := by
    funext t
    exact (right_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv
  rw [e]
  exact hcont
theorem left_traceS_periodic (i : Inputs P φm φp p₀ E) :
    Function.Periodic (fun t => traceS P.Am P.fm P.x0 φm t) P.T := by
  intro t
  have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
  have hφ : φm (P.x0 t) (t + P.T) = φm (P.x0 t) t :=
    i.h.periodic_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hy : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hpt : orbitPt P φm t ∈ box P.stateLo P.stateHi E (leftClosed P.x0) :=
    ⟨⟨hy, (i.h.geometry.interface_inside t).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  show (-(P.fm (φm (P.x0 (t + P.T)) (t + P.T)) (P.x0 (t + P.T)) (t + P.T) 0) /
        (P.Am (φm (P.x0 (t + P.T)) (t + P.T)) (P.x0 (t + P.T)) (t + P.T) 0)) =
      (-(P.fm (φm (P.x0 t) t) (P.x0 t) t 0) / (P.Am (φm (P.x0 t) t) (P.x0 t) t 0))
  rw [hx, hφ, i.pfm ((((φm (P.x0 t) t), P.x0 t, t), (0 : ℝ))) hpt,
    i.pAm ((((φm (P.x0 t) t), P.x0 t, t), (0 : ℝ))) hpt]
  simp only [full]
theorem right_traceS_periodic (i : Inputs P φm φp p₀ E) :
    Function.Periodic (fun t => traceS P.Ap P.fp P.x0 φp t) P.T := by
  intro t
  have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
  have hφ : φp (P.x0 t) (t + P.T) = φp (P.x0 t) t :=
    i.h.periodic_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hy : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hpt : orbitPt P φp t ∈ box P.stateLo P.stateHi E (rightClosed P.x0) :=
    ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside t).2.le⟩, le_rfl, i.hE.le⟩
  show (-(P.fp (φp (P.x0 (t + P.T)) (t + P.T)) (P.x0 (t + P.T)) (t + P.T) 0) /
        (P.Ap (φp (P.x0 (t + P.T)) (t + P.T)) (P.x0 (t + P.T)) (t + P.T) 0)) =
      (-(P.fp (φp (P.x0 t) t) (P.x0 t) t 0) / (P.Ap (φp (P.x0 t) t) (P.x0 t) t 0))
  rw [hx, hφ, i.pfp ((((φp (P.x0 t) t), P.x0 t, t), (0 : ℝ))) hpt,
    i.pAp ((((φp (P.x0 t) t), P.x0 t, t), (0 : ℝ))) hpt]
  simp only [full]
theorem r8_bound (i : Inputs P φm φp p₀ E) :
    ∃ C > 0, ∀ t,
      |deriv (fun s => traceS P.Am P.fm P.x0 φm s) t| ≤ C ∧
      |deriv (fun s => traceS P.Ap P.fp P.x0 φp s) t| ≤ C := by
  obtain ⟨CM, hCM, bM⟩ := bounded_phase i.h.geometry.period_pos
    (left_traceS_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
    (period_deriv (left_traceS_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i))
  obtain ⟨CP, hCP, bP⟩ := bounded_phase i.h.geometry.period_pos
    (right_traceS_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
    (period_deriv (right_traceS_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i))
  refine ⟨max CM CP + 1, by positivity, fun t => ⟨?_, ?_⟩⟩
  · exact (bM t).trans (by linarith [le_max_left CM CP])
  · exact (bP t).trans (by linarith [le_max_right CM CP])
def R8Statement (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ (_i : Inputs P φm φp p₀ E),
    (∀ t, HasDerivAt (fun s => traceS P.Am P.fm P.x0 φm s)
      (rate P E P.Am P.fm (leftClosed P.x0) φm t) t) ∧
    (∀ t, HasDerivAt (fun s => traceS P.Ap P.fp P.x0 φp s)
      (rate P E P.Ap P.fp (rightClosed P.x0) φp t) t) ∧
    Continuous (fun t => rate P E P.Am P.fm (leftClosed P.x0) φm t) ∧
    Continuous (fun t => rate P E P.Ap P.fp (rightClosed P.x0) φp t) ∧
    ∃ C > 0, ∀ t,
      |rate P E P.Am P.fm (leftClosed P.x0) φm t| ≤ C ∧
      |rate P E P.Ap P.fp (rightClosed P.x0) φp t| ≤ C
theorem r8_statement (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (E : ℝ) :
    R8Statement P φm φp p₀ E := by
  intro i
  have hcontL : Continuous (fun t => rate P E P.Am P.fm (leftClosed P.x0) φm t) := by
    have e : (fun t => rate P E P.Am P.fm (leftClosed P.x0) φm t) =
        deriv (fun s => traceS P.Am P.fm P.x0 φm s) := by
      funext t
      exact (left_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    rw [e]
    exact left_traceS_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hcontR : Continuous (fun t => rate P E P.Ap P.fp (rightClosed P.x0) φp t) := by
    have e : (fun t => rate P E P.Ap P.fp (rightClosed P.x0) φp t) =
        deriv (fun s => traceS P.Ap P.fp P.x0 φp s) := by
      funext t
      exact (right_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    rw [e]
    exact right_traceS_deriv_continuous (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨C, hC, hb⟩ := r8_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨fun t => left_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t,
    fun t => right_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t,
    hcontL, hcontR, C, hC, fun t => ⟨?_, ?_⟩⟩
  · simpa only [← (left_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
      using (hb t).1
  · simpa only [← (right_traceS_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
      using (hb t).2
end DiplomPhysical.Pullback.ProtoR8
