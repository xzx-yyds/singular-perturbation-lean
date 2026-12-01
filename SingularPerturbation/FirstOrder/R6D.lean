import SingularPerturbation.FirstOrder.R4Freeze
import SingularPerturbation.FirstOrder.R6C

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
open DiplomPhysical.Pullback.FirstLayerSource
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR8
open DiplomPhysical.Pullback.ProtoR6
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6C
open DiplomPhysical.Pullback.ProtoR4
namespace DiplomPhysical.Pullback.ProtoR6D
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Hm_fun_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ : ℝ) (hξ : ξ ≤ 0) :
    (fun s => Hm P E φm Qm ξ s) = fun s =>
      coefBL P E φm Qm ξ s * deriv (fun z => Qm z s) ξ
      + (P.Am (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0 - P.Am (φm (P.x0 s) s) (P.x0 s) s 0)
          * slope P.Am P.fm (φm (P.x0 s) s) (P.x0 s) s
      + (P.fm (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0 - P.fm (φm (P.x0 s) s) (P.x0 s) s 0) := by
  funext s
  exact profileSource_left_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ s hξ
noncomputable def dDeltaA (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
      (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
    - direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
      (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
noncomputable def dDeltaF (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.fm)
      (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
    - direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.fm)
      (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
theorem Hm_hasDerivAt_of_r4 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (r4 : R4Statement P φm φp Qm Qp p₀ E) (ξ t : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (fun s => Hm P E φm Qm ξ s)
      (((rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t
            * deriv (fun z => Qm z t) ξ
          + coefBL P E φm Qm ξ t * mixedLevel P.Am P.x0 φm Qm ξ t)
        + (dDeltaA P E φm Qm ξ t * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
          + (P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
              - P.Am (φm (P.x0 t) t) (P.x0 t) t 0)
              * rate P E P.Am P.fm (leftClosed P.x0) φm t))
        + dDeltaF P E φm Qm ξ t) t := by
  obtain ⟨C4, hC4, κ4, hκ4, h4⟩ := r4 i q
  rw [Hm_fun_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ hξ]
  have hB := coefBL_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  have hΦ := ((h4 t).1 ξ hξ).1
  have hΔA := deltaA_left_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  have hs : HasDerivAt (fun s => traceS P.Am P.fm P.x0 φm s)
      (rate P E P.Am P.fm (leftClosed P.x0) φm t) t :=
    left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hΔf := deltaF_left_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  exact ((hB.mul hΦ).add (hΔA.mul hs)).add hΔf
noncomputable def dDeltaAR (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
      (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
    - direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
      (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
noncomputable def dDeltaFR (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.fp)
      (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
    - direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.fp)
      (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
      (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
theorem Hp_fun_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    (fun s => Hp P E φp Qp ξ s) = fun s =>
      coefBR P E φp Qp ξ s * deriv (fun z => Qp z s) ξ
      + (P.Ap (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0 - P.Ap (φp (P.x0 s) s) (P.x0 s) s 0)
          * slope P.Ap P.fp (φp (P.x0 s) s) (P.x0 s) s
      + (P.fp (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0 - P.fp (φp (P.x0 s) s) (P.x0 s) s 0) := by
  funext s
  exact profileSource_right_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ s hξ
theorem Hp_hasDerivAt_of_r4 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (r4 : R4Statement P φm φp Qm Qp p₀ E) (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => Hp P E φp Qp ξ s)
      (((rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t
            * deriv (fun z => Qp z t) ξ
          + coefBR P E φp Qp ξ t * mixedLevel P.Ap P.x0 φp Qp ξ t)
        + (dDeltaAR P E φp Qp ξ t * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
              - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0)
              * rate P E P.Ap P.fp (rightClosed P.x0) φp t))
        + dDeltaFR P E φp Qp ξ t) t := by
  obtain ⟨C4, hC4, κ4, hκ4, h4⟩ := r4 i q
  rw [Hp_fun_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ hξ]
  have hB := coefBR_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  have hΦ := ((h4 t).2 ξ hξ).1
  have hΔA := deltaA_right_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  have hs : HasDerivAt (fun s => traceS P.Ap P.fp P.x0 φp s)
      (rate P E P.Ap P.fp (rightClosed P.x0) φp t) t :=
    right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hΔf := deltaF_right_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ
  exact ((hB.mul hΦ).add (hΔA.mul hs)).add hΔf
theorem abs_add_five_sum (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 : |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
  have h2 : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := abs_add_four a b c d
  linarith only [h1, h2, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d, abs_nonneg e]
theorem absorb_pair {K₁ K₂ k₁ k₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk : k ≤ k₁ / 2) (hk' : k ≤ k₂ / 2) (ξ : ℝ) :
    K₁ * Real.exp (-k₁ * |ξ|) + K₂ * Real.exp (-k₂ * |ξ|)
      ≤ (K₁ + K₂) * Real.exp (-k * |ξ|) := by
  have hmono₁ : Real.exp (-k₁ * |ξ|) ≤ Real.exp (-k * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hk, hk₁]
  have hmono₂ : Real.exp (-k₂ * |ξ|) ≤ Real.exp (-k * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hk', hk₂]
  calc K₁ * Real.exp (-k₁ * |ξ|) + K₂ * Real.exp (-k₂ * |ξ|)
      ≤ K₁ * Real.exp (-k * |ξ|) + K₂ * Real.exp (-k * |ξ|) :=
        add_le_add (mul_le_mul_of_nonneg_left hmono₁ hK₁) (mul_le_mul_of_nonneg_left hmono₂ hK₂)
    _ = (K₁ + K₂) * Real.exp (-k * |ξ|) := by ring
theorem Phi_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ k > 0, ∀ t ξ,
      (ξ ≤ 0 → |deriv (fun z => Qm z t) ξ| ≤ C * Real.exp (-k * |ξ|))
      ∧ (0 ≤ ξ → |deriv (fun z => Qp z t) ξ| ≤ C * Real.exp (-k * |ξ|)) := by
  obtain ⟨C, hC, k, hk, hb⟩ := physical_mode_bounds i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  refine ⟨C, hC, k, hk, fun t ξ => ⟨?_, ?_⟩⟩
  · intro hξ
    obtain ⟨hpos, hle⟩ := (hb t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 ξ hξ
    rwa [abs_of_pos hpos]
  · intro hξ
    obtain ⟨hpos, hle⟩ := (hb t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 ξ hξ
    rwa [abs_of_pos hpos]
theorem absorb_step {ξ r k : ℝ} (hr : 0 < r) (hk : k ≤ r / 2) :
    (1 + |ξ|) * Real.exp (-r * |ξ|) ≤ (1 + 2 / r) * Real.exp (-k * |ξ|) := by
  refine (absorb_linear hr ξ).trans ?_
  have hmono : Real.exp (-(r / 2) * |ξ|) ≤ Real.exp (-k * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hk]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)
theorem exp_mono_le {f K r k : ℝ} {ξ : ℝ} (hK : 0 ≤ K) (hk : k ≤ r)
    (h : |f| ≤ K * Real.exp (-r * |ξ|)) : |f| ≤ K * Real.exp (-k * |ξ|) :=
  h.trans (mul_le_mul_of_nonneg_left (by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hk]) hK)
theorem five_terms_le {ξ k A B C D E a b c d e : ℝ} (_hE : 0 < Real.exp (-k * |ξ|))
    (h1 : |a| ≤ A * Real.exp (-k * |ξ|)) (h2 : |b| ≤ B * Real.exp (-k * |ξ|))
    (h3 : |c| ≤ C * Real.exp (-k * |ξ|)) (h4 : |d| ≤ D * Real.exp (-k * |ξ|))
    (h5 : |e| ≤ E * Real.exp (-k * |ξ|)) :
    |a| + |b| + |c| + |d| + |e| ≤ (A + B + C + D + E) * Real.exp (-k * |ξ|) := by
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
  have hassoc : |a| + |b| + |c| + |d| + |e| = (((|a| + |b|) + |c|) + |d|) + |e| := by ring
  rw [hassoc]
  refine hsum.trans (le_of_eq ?_)
  ring
theorem five_assemble {ξ k A B C D E a b c d e : ℝ}
    (h1 : |a| ≤ A * Real.exp (-k * |ξ|)) (h2 : |b| ≤ B * Real.exp (-k * |ξ|))
    (h3 : |c| ≤ C * Real.exp (-k * |ξ|)) (h4 : |d| ≤ D * Real.exp (-k * |ξ|))
    (h5 : |e| ≤ E * Real.exp (-k * |ξ|)) :
    |((a + b) + (c + d)) + e| ≤ (A + B + C + D + E) * Real.exp (-k * |ξ|) := by
  have h := five_terms_le (Real.exp_pos (-k * |ξ|)) h1 h2 h3 h4 h5
  have hassoc : |((a + b) + (c + d)) + e| ≤ |a| + |b| + |c| + |d| + |e| := by
    rw [show ((a + b) + (c + d)) + e = (((a + b) + c) + d) + e by ring]
    exact abs_add_five_sum a b c d e
  exact hassoc.trans h
set_option maxHeartbeats 2000000 in
theorem H_deriv_exp_of_r4 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (r4 : R4Statement P φm φp Qm Qp p₀ E) :
    ∃ C > 0, ∃ k > 0, ∀ t,
      (∀ ξ, ξ ≤ 0 →
        |deriv (fun s => Hm P E φm Qm ξ s) t| ≤ C * Real.exp (-k * |ξ|))
      ∧ (∀ ξ, 0 ≤ ξ →
        |deriv (fun s => Hp P E φp Qp ξ s) t| ≤ C * Real.exp (-k * |ξ|)) := by
  obtain ⟨CΦ, hCΦ, kΦ, hkΦ, hΦ⟩ := Phi_bound i q
  obtain ⟨C4, hC4, κ4, hκ4, h4⟩ := r4 i q
  obtain ⟨Kv, hKv, bv⟩ := coefB_bound i q
  obtain ⟨Kd, hKd, bd⟩ := rateB_bound i q
  obtain ⟨Cd, hCd, κd, hκd, hd⟩ := delta_deriv_exp i q
  obtain ⟨CA, hCA, κA, hκA, hA⟩ := deltaA_bound i q
  obtain ⟨Cs, hCs, bs⟩ := r8_bound (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i

  have hiM : ∀ t, (P.x0 t, t) ∈ leftClosed P.x0 := fun t =>
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hiP : ∀ t, (P.x0 t, t) ∈ rightClosed P.x0 := fun t =>
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have heM : Continuous (fun t => φm (P.x0 t) t) :=
    (left_trace_c3 i.h i.hx i.sAm i.sfm i.hum).continuous
  have heP : Continuous (fun t => φp (P.x0 t) t) :=
    (right_trace_c3 i.h i.hx i.sAp i.sfp i.hup).continuous
  have peM : Function.Periodic (fun t => φm (P.x0 t) t) P.T := fun t => by
    show φm (P.x0 (t + P.T)) (t + P.T) = φm (P.x0 t) t
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_m (P.x0 t, t) (hiM t)
  have peP : Function.Periodic (fun t => φp (P.x0 t) t) P.T := fun t => by
    show φp (P.x0 (t + P.T)) (t + P.T) = φp (P.x0 t) t
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_p (P.x0 t, t) (hiP t)

  obtain ⟨Bsm, hBsm, bsm⟩ := trace_slope_bound (A := P.Am) (f := P.fm)
    (e := fun t => φm (P.x0 t) t) (x₀ := P.x0) (D := leftClosed P.x0)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    i.hE.le i.h.geometry.period_pos heM i.hx.continuous peM i.h.geometry.interface_periodic
    (fun t => i.h.range_m _ (hiM t)) hiM (fun t => (i.h.sign_m _ (hiM t)).ne')
    i.hAm.continuousOn i.hfm.continuousOn i.pAm i.pfm
  obtain ⟨Bsp, hBsp, bsp⟩ := trace_slope_bound (A := P.Ap) (f := P.fp)
    (e := fun t => φp (P.x0 t) t) (x₀ := P.x0) (D := rightClosed P.x0)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    i.hE.le i.h.geometry.period_pos heP i.hx.continuous peP i.h.geometry.interface_periodic
    (fun t => i.h.range_p _ (hiP t)) hiP (fun t => (i.h.sign_p _ (hiP t)).ne)
    i.hAp.continuousOn i.hfp.continuousOn i.pAp i.pfp

  have hrtM : ∀ t, |rate P E P.Am P.fm (leftClosed P.x0) φm t| ≤ Cs := fun t =>
    (by simpa only [← (left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i t).deriv] using (bs t).1)
  have hrtP : ∀ t, |rate P E P.Ap P.fp (rightClosed P.x0) φp t| ≤ Cs := fun t =>
    (by simpa only [← (right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i t).deriv] using (bs t).2)

  let Bs : ℝ := max Bsm Bsp
  have hBs : 0 ≤ Bs := by dsimp only [Bs]; exact le_trans hBsm (le_max_left _ _)
  let k : ℝ := min (min (kΦ / 2) (κ4 / 2)) (min κd κA)
  have hk : 0 < k := by
    dsimp only [k]
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min hκd hκA)
  have hkkΦ : k ≤ kΦ / 2 := by dsimp only [k]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hkκ4 : k ≤ κ4 / 2 := by dsimp only [k]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hkκd : k ≤ κd := by dsimp only [k]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hkκA : k ≤ κA := by dsimp only [k]; exact (min_le_right _ _).trans (min_le_right _ _)
  let S : ℝ := Kd * CΦ * (1 + 2 / kΦ) + Kv * C4 * (1 + 2 / κ4) + Cd * Bs + CA * Cs + Cd
  have hS : 0 ≤ S := by
    dsimp only [S]
    have h1 : 0 ≤ Kd * CΦ * (1 + 2 / kΦ) :=
      mul_nonneg (mul_nonneg hKd hCΦ.le) (by positivity)
    have h2 : 0 ≤ Kv * C4 * (1 + 2 / κ4) :=
      mul_nonneg (mul_nonneg hKv hC4.le) (by positivity)
    have h3 : 0 ≤ Cd * Bs := mul_nonneg hCd.le hBs
    have h4 : 0 ≤ CA * Cs := mul_nonneg hCA.le hCs.le
    linarith only [h1, h2, h3, h4, hCd.le]
  refine ⟨S + 1, by linarith, k, hk, ?_⟩
  intro t
  constructor
  ·
    intro ξ hξ
    have hBv : |coefBL P E φm Qm ξ t| ≤ Kv * (1 + |ξ|) := (bv t).1 ξ hξ
    have hBd : |rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t|
        ≤ Kd * (1 + |ξ|) := (bd t).1 ξ hξ
    have hΦv : |deriv (fun z => Qm z t) ξ| ≤ CΦ * Real.exp (-kΦ * |ξ|) := (hΦ t ξ).1 hξ
    have hΦt : |mixedLevel P.Am P.x0 φm Qm ξ t| ≤ C4 * Real.exp (-κ4 * |ξ|) :=
      ((h4 t).1 ξ hξ).2
    have hdA : |dDeltaA P E φm Qm ξ t| ≤ Cd * Real.exp (-κd * |ξ|) := by
      have h := ((hd t).1 ξ hξ).1
      rwa [(deltaA_left_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        i q ξ t hξ).deriv] at h
    have hdf : |dDeltaF P E φm Qm ξ t| ≤ Cd * Real.exp (-κd * |ξ|) := by
      have h := ((hd t).1 ξ hξ).2
      rwa [(deltaF_left_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        i q ξ t hξ).deriv] at h
    have hAval : |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
        - P.Am (φm (P.x0 t) t) (P.x0 t) t 0| ≤ CA * Real.exp (-κA * |ξ|) :=
      (hA t ξ).1 hξ
    have hsl : |slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t| ≤ Bs :=
      (bsm t).trans (by dsimp only [Bs]; exact le_max_left _ _)
    have hb1 : |rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t
        * deriv (fun z => Qm z t) ξ| ≤ (Kd * CΦ * (1 + 2 / kΦ)) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      calc |rateB P E P.Am P.fm φm Qm (leftClosed P.x0) (Vm P E φm) (dVm P E φm) ξ t|
            * |deriv (fun z => Qm z t) ξ|
          ≤ (Kd * (1 + |ξ|)) * (CΦ * Real.exp (-kΦ * |ξ|)) :=
            mul_le_mul hBd hΦv (abs_nonneg _) (mul_nonneg hKd (by positivity))
        _ = Kd * CΦ * ((1 + |ξ|) * Real.exp (-kΦ * |ξ|)) := by ring
        _ ≤ Kd * CΦ * ((1 + 2 / kΦ) * Real.exp (-k * |ξ|)) :=
            mul_le_mul_of_nonneg_left (absorb_step hkΦ hkkΦ) (mul_nonneg hKd hCΦ.le)
        _ = (Kd * CΦ * (1 + 2 / kΦ)) * Real.exp (-k * |ξ|) := by ring
    have hb2 : |coefBL P E φm Qm ξ t * mixedLevel P.Am P.x0 φm Qm ξ t|
        ≤ (Kv * C4 * (1 + 2 / κ4)) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      calc |coefBL P E φm Qm ξ t| * |mixedLevel P.Am P.x0 φm Qm ξ t|
          ≤ (Kv * (1 + |ξ|)) * (C4 * Real.exp (-κ4 * |ξ|)) :=
            mul_le_mul hBv hΦt (abs_nonneg _) (mul_nonneg hKv (by positivity))
        _ = Kv * C4 * ((1 + |ξ|) * Real.exp (-κ4 * |ξ|)) := by ring
        _ ≤ Kv * C4 * ((1 + 2 / κ4) * Real.exp (-k * |ξ|)) :=
            mul_le_mul_of_nonneg_left (absorb_step hκ4 hkκ4) (mul_nonneg hKv hC4.le)
        _ = (Kv * C4 * (1 + 2 / κ4)) * Real.exp (-k * |ξ|) := by ring
    have hb3 : |dDeltaA P E φm Qm ξ t
        * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t|
        ≤ (Cd * Bs) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      have hdA' : |dDeltaA P E φm Qm ξ t| ≤ Cd * Real.exp (-k * |ξ|) :=
        exp_mono_le hCd.le hkκd hdA
      calc |dDeltaA P E φm Qm ξ t| * |slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t|
          ≤ (Cd * Real.exp (-k * |ξ|)) * Bs :=
            mul_le_mul hdA' hsl (abs_nonneg _) (mul_nonneg hCd.le (Real.exp_pos _).le)
        _ = (Cd * Bs) * Real.exp (-k * |ξ|) := by ring
    have hb4 : |(P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
        - P.Am (φm (P.x0 t) t) (P.x0 t) t 0)
        * rate P E P.Am P.fm (leftClosed P.x0) φm t|
        ≤ (CA * Cs) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      have hA' : |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
          - P.Am (φm (P.x0 t) t) (P.x0 t) t 0| ≤ CA * Real.exp (-k * |ξ|) :=
        exp_mono_le hCA.le hkκA hAval
      calc |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
              - P.Am (φm (P.x0 t) t) (P.x0 t) t 0|
            * |rate P E P.Am P.fm (leftClosed P.x0) φm t|
          ≤ (CA * Real.exp (-k * |ξ|)) * Cs :=
            mul_le_mul hA' (hrtM t) (abs_nonneg _) (mul_nonneg hCA.le (Real.exp_pos _).le)
        _ = (CA * Cs) * Real.exp (-k * |ξ|) := by ring
    have hb5 : |dDeltaF P E φm Qm ξ t| ≤ Cd * Real.exp (-k * |ξ|) :=
      exp_mono_le hCd.le hkκd hdf
    rw [(Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q r4 ξ t hξ).deriv]
    refine (five_assemble hb1 hb2 hb3 hb4 hb5).trans ?_
    dsimp only [S]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  ·
    intro ξ hξ
    have hBv : |coefBR P E φp Qp ξ t| ≤ Kv * (1 + |ξ|) := (bv t).2 ξ hξ
    have hBd : |rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t|
        ≤ Kd * (1 + |ξ|) := (bd t).2 ξ hξ
    have hΦv : |deriv (fun z => Qp z t) ξ| ≤ CΦ * Real.exp (-kΦ * |ξ|) := (hΦ t ξ).2 hξ
    have hΦt : |mixedLevel P.Ap P.x0 φp Qp ξ t| ≤ C4 * Real.exp (-κ4 * |ξ|) :=
      ((h4 t).2 ξ hξ).2
    have hdA : |dDeltaAR P E φp Qp ξ t| ≤ Cd * Real.exp (-κd * |ξ|) := by
      have h := ((hd t).2 ξ hξ).1
      rwa [(deltaA_right_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        i q ξ t hξ).deriv] at h
    have hdf : |dDeltaFR P E φp Qp ξ t| ≤ Cd * Real.exp (-κd * |ξ|) := by
      have h := ((hd t).2 ξ hξ).2
      rwa [(deltaF_right_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        i q ξ t hξ).deriv] at h
    have hAval : |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
        - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0| ≤ CA * Real.exp (-κA * |ξ|) :=
      (hA t ξ).2 hξ
    have hsl : |slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ Bs :=
      (bsp t).trans (by dsimp only [Bs]; exact le_max_right _ _)
    have hb1 : |rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t
        * deriv (fun z => Qp z t) ξ| ≤ (Kd * CΦ * (1 + 2 / kΦ)) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      calc |rateB P E P.Ap P.fp φp Qp (rightClosed P.x0) (Vp P E φp) (dVp P E φp) ξ t|
            * |deriv (fun z => Qp z t) ξ|
          ≤ (Kd * (1 + |ξ|)) * (CΦ * Real.exp (-kΦ * |ξ|)) :=
            mul_le_mul hBd hΦv (abs_nonneg _) (mul_nonneg hKd (by positivity))
        _ = Kd * CΦ * ((1 + |ξ|) * Real.exp (-kΦ * |ξ|)) := by ring
        _ ≤ Kd * CΦ * ((1 + 2 / kΦ) * Real.exp (-k * |ξ|)) :=
            mul_le_mul_of_nonneg_left (absorb_step hkΦ hkkΦ) (mul_nonneg hKd hCΦ.le)
        _ = (Kd * CΦ * (1 + 2 / kΦ)) * Real.exp (-k * |ξ|) := by ring
    have hb2 : |coefBR P E φp Qp ξ t * mixedLevel P.Ap P.x0 φp Qp ξ t|
        ≤ (Kv * C4 * (1 + 2 / κ4)) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      calc |coefBR P E φp Qp ξ t| * |mixedLevel P.Ap P.x0 φp Qp ξ t|
          ≤ (Kv * (1 + |ξ|)) * (C4 * Real.exp (-κ4 * |ξ|)) :=
            mul_le_mul hBv hΦt (abs_nonneg _) (mul_nonneg hKv (by positivity))
        _ = Kv * C4 * ((1 + |ξ|) * Real.exp (-κ4 * |ξ|)) := by ring
        _ ≤ Kv * C4 * ((1 + 2 / κ4) * Real.exp (-k * |ξ|)) :=
            mul_le_mul_of_nonneg_left (absorb_step hκ4 hkκ4) (mul_nonneg hKv hC4.le)
        _ = (Kv * C4 * (1 + 2 / κ4)) * Real.exp (-k * |ξ|) := by ring
    have hb3 : |dDeltaAR P E φp Qp ξ t
        * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t|
        ≤ (Cd * Bs) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      have hdA' : |dDeltaAR P E φp Qp ξ t| ≤ Cd * Real.exp (-k * |ξ|) :=
        exp_mono_le hCd.le hkκd hdA
      calc |dDeltaAR P E φp Qp ξ t| * |slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t|
          ≤ (Cd * Real.exp (-k * |ξ|)) * Bs :=
            mul_le_mul hdA' hsl (abs_nonneg _) (mul_nonneg hCd.le (Real.exp_pos _).le)
        _ = (Cd * Bs) * Real.exp (-k * |ξ|) := by ring
    have hb4 : |(P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
        - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0)
        * rate P E P.Ap P.fp (rightClosed P.x0) φp t|
        ≤ (CA * Cs) * Real.exp (-k * |ξ|) := by
      rw [abs_mul]
      have hA' : |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
          - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0| ≤ CA * Real.exp (-k * |ξ|) :=
        exp_mono_le hCA.le hkκA hAval
      calc |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
              - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0|
            * |rate P E P.Ap P.fp (rightClosed P.x0) φp t|
          ≤ (CA * Real.exp (-k * |ξ|)) * Cs :=
            mul_le_mul hA' (hrtP t) (abs_nonneg _) (mul_nonneg hCA.le (Real.exp_pos _).le)
        _ = (CA * Cs) * Real.exp (-k * |ξ|) := by ring
    have hb5 : |dDeltaFR P E φp Qp ξ t| ≤ Cd * Real.exp (-k * |ξ|) :=
      exp_mono_le hCd.le hkκd hdf
    rw [(Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q r4 ξ t hξ).deriv]
    refine (five_assemble hb1 hb2 hb3 hb4 hb5).trans ?_
    dsimp only [S]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
end DiplomPhysical.Pullback.ProtoR6D
