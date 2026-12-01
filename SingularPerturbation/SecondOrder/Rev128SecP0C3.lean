import SingularPerturbation.SecondOrder.Rev128SecBase
import SingularPerturbation.SecondOrder.Rev128SecCoeffC3
import SingularPerturbation.SecondOrder.Rev128SecInverseFamily

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def centreH (P : EquationData) (φm φp : Field) : ℝ × ℝ → ℝ :=
  fun z => (∫ v in (outer φm φp .plus (P.x0 z.2) z.2)..z.1, sideCoeff P .plus z.2 v)
    - ∫ v in (outer φm φp .minus (P.x0 z.2) z.2)..z.1, sideCoeff P .minus z.2 v
theorem sideCoeff_integral_eq (P : EquationData) (side : Side) (t : ℝ) {φ u : ℝ}
    (hφ : φ ∈ Icc P.stateLo P.stateHi) (hu : u ∈ Icc P.stateLo P.stateHi) :
    (∫ s in φ..u, sideCoeff P side t s) = ∫ s in φ..u, sideSlice P side t s :=
  FF_sideCoeff_eq P side t hφ hu
theorem centreH_eq_H0 (i : SecondBarrierInputsSimple P φm φp p₀ E) {p t : ℝ}
    (hp : p ∈ Icc P.stateLo P.stateHi) :
    centreH P φm φp (p, t) = Diplom.H0 P.Am P.Ap P.x0 φm φp t p := by
  simp only [centreH, Diplom.H0, outer]
  rw [sideCoeff_integral_eq P .plus t (rangeP i t) hp,
    sideCoeff_integral_eq P .minus t (rangeM i t) hp]
  simp only [sideSlice]
theorem p0_mem_state (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    p₀ t ∈ Ioo P.stateLo P.stateHi := by
  have h1 := rangeM i t
  have h2 := rangeP i t
  have h3 := i.tr.in_interval t
  exact ⟨lt_of_le_of_lt h1.1 h3.1, lt_of_lt_of_le h3.2 h2.2⟩
theorem centreH_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    ContDiffAt ℝ 3 (centreH P φm φp) (p₀ t₀, t₀) := by
  have hmem := p0_mem_state i t₀
  have hplus : ContDiffAt ℝ 3 (fun z : ℝ × ℝ =>
      ∫ v in (outer φm φp .plus (P.x0 z.2) z.2)..z.1, sideCoeff P .plus z.2 v)
      (p₀ t₀, t₀) := phi_contDiffAt (t₀ := t₀) i .plus hmem
  have hminus : ContDiffAt ℝ 3 (fun z : ℝ × ℝ =>
      ∫ v in (outer φm φp .minus (P.x0 z.2) z.2)..z.1, sideCoeff P .minus z.2 v)
      (p₀ t₀, t₀) := phi_contDiffAt (t₀ := t₀) i .minus hmem
  exact hplus.sub hminus
theorem centreH_hasFDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    HasFDerivAt (centreH P φm φp) (fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀))
      (p₀ t₀, t₀) :=
  ((centreH_contDiffAt i t₀).differentiableAt (by norm_num)).hasFDerivAt
theorem centreH_fderiv_slot (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (1, 0)
      = deriv (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t₀ p) (p₀ t₀) := by
  have hD := centreH_hasFDerivAt i t₀
  have hc : HasDerivAt (fun p : ℝ => centreH P φm φp (p, t₀))
      (fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (1, 0)) (p₀ t₀) := by
    have h0 := hD.comp_hasDerivAt (f := fun p : ℝ => (p, t₀)) (x := p₀ t₀)
      ((hasDerivAt_id (p₀ t₀)).prodMk (hasDerivAt_const (p₀ t₀) t₀))
    simpa only [Function.comp_def] using h0
  have hmem := p0_mem_state i t₀
  have heq : (fun p : ℝ => centreH P φm φp (p, t₀))
      =ᶠ[𝓝 (p₀ t₀)] (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t₀ p) := by
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with p hp
    exact centreH_eq_H0 i hp
  exact (hc.congr_of_eventuallyEq heq.symm).deriv.symm
theorem exists_centreBranch (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffAt ℝ 3 S (0, t₀) ∧ S (0, t₀) = p₀ t₀ ∧
      (∀ᶠ w in 𝓝 ((0 : ℝ), t₀), centreH P φm φp (S w, w.2) = w.1) := by
  have hH := centreH_contDiffAt i t₀
  have h0 : centreH P φm φp (p₀ t₀, t₀) = 0 := by
    rw [centreH_eq_H0 i (Ioo_subset_Icc_self (p0_mem_state i t₀))]
    exact i.tr.root t₀
  have hne : fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (1, 0) ≠ 0 := by
    rw [centreH_fderiv_slot i t₀]
    exact ne_of_lt (i.tr.deriv_neg t₀)
  have hDtri : HasFDerivAt (centreH P φm φp)
      (triLinearRow (fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (1, 0))
        (fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (0, 1))) (p₀ t₀, t₀) := by
    have h := centreH_hasFDerivAt i t₀
    rw [clm_eq_triLinearRow (fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀))] at h
    exact h
  obtain ⟨S, hS, hSval, hSinv⟩ :=
    contDiffAt_inverse_family (n := 2)
      (a := fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (1, 0))
      (b := fderiv ℝ (centreH P φm φp) (p₀ t₀, t₀) (0, 1)) hH hDtri hne
  refine ⟨S, ?_, ?_, ?_⟩
  · have h := hS
    rw [h0] at h
    rw [show (((2 : ℕ) : ℕ∞ω) + 1) = 3 from by norm_num] at h
    exact h
  · simpa only [h0] using hSval
  · simpa only [h0] using hSinv
theorem exists_branch_window (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < P.T ∧ ∃ S : ℝ × ℝ → ℝ,
      ContDiffAt ℝ 3 S (0, t₀) ∧ S (0, t₀) = p₀ t₀ ∧
      ∀ s : ℝ, |s - t₀| < δ →
        S (0, s) ∈ Ioo (φm (P.x0 s) s) (φp (P.x0 s) s) ∧
          centreH P φm φp (S (0, s), s) = 0 := by
  obtain ⟨S, hS, hSval, hSinv⟩ := exists_centreBranch i t₀
  have hS0 : ContinuousAt (fun s : ℝ => S (0, s)) t₀ := by
    have hpair : ContinuousAt (fun s : ℝ => ((0 : ℝ), s)) t₀ :=
      continuousAt_const.prodMk continuousAt_id
    simpa only [Function.comp_def] using hS.continuousAt.comp hpair
  have hgm : ContinuousAt (fun s : ℝ => φm (P.x0 s) s) t₀ :=
    (outer_trace_contDiff i .minus).continuous.continuousAt
  have hgp : ContinuousAt (fun s : ℝ => φp (P.x0 s) s) t₀ :=
    (outer_trace_contDiff i .plus).continuous.continuousAt
  have hlt : φm (P.x0 t₀) t₀ < S (0, t₀) := by
    rw [hSval]; exact (i.tr.in_interval t₀).1
  have hgt : S (0, t₀) < φp (P.x0 t₀) t₀ := by
    rw [hSval]; exact (i.tr.in_interval t₀).2
  have hev1 : ∀ᶠ s in 𝓝 t₀, φm (P.x0 s) s < S (0, s) := hgm.eventually_lt hS0 hlt
  have hev2 : ∀ᶠ s in 𝓝 t₀, S (0, s) < φp (P.x0 s) s := hS0.eventually_lt hgp hgt
  have hev3 : ∀ᶠ s in 𝓝 t₀, centreH P φm φp (S (0, s), s) = 0 := by
    have hpair2 : ContinuousAt (fun s : ℝ => ((0 : ℝ), s)) t₀ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hpair2.tendsto.eventually hSinv] with s hs
    simpa using hs
  have hevall : ∀ᶠ s in 𝓝 t₀,
      (φm (P.x0 s) s < S (0, s) ∧ S (0, s) < φp (P.x0 s) s ∧
        centreH P φm φp (S (0, s), s) = 0) := by
    filter_upwards [hev1, hev2, hev3] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Metric.eventually_nhds_iff] at hevall
  obtain ⟨ε, hε, hball⟩ := hevall
  have hT : 0 < P.T := i.h.geometry.period_pos
  refine ⟨min ε (P.T / 4), lt_min hε (by linarith), ?_, S, hS, hSval, ?_⟩
  · have hm := min_le_right ε (P.T / 4)
    linarith
  · intro s hs
    have hε' : |s - t₀| < ε := lt_of_lt_of_le hs (min_le_left _ _)
    have hds : dist s t₀ < ε := by rwa [Real.dist_eq]
    obtain ⟨h1, h2, h3⟩ := hball hds
    exact ⟨⟨h1, h2⟩, h3⟩
theorem outer_trace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) :
    outer φm φp side (P.x0 (t + P.T)) (t + P.T) = outer φm φp side (P.x0 t) t := by
  rw [i.h.geometry.interface_periodic t]
  cases side
  · exact i.h.periodic_m (P.x0 t, t) (interface_mem_left i t)
  · exact i.h.periodic_p (P.x0 t, t) (interface_mem_right i t)
theorem centreH_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (p t : ℝ) :
    centreH P φm φp (p, t + P.T) = centreH P φm φp (p, t) := by
  simp only [centreH, outer_trace_periodic i .plus t, outer_trace_periodic i .minus t,
    sideCoeff_periodic i .plus t, sideCoeff_periodic i .minus t]
theorem H0_periodic_of_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) {p : ℝ}
    (hp : p ∈ Icc P.stateLo P.stateHi) :
    Function.Periodic (fun s => Diplom.H0 P.Am P.Ap P.x0 φm φp s p) P.T := by
  intro t
  show Diplom.H0 P.Am P.Ap P.x0 φm φp (t + P.T) p = Diplom.H0 P.Am P.Ap P.x0 φm φp t p
  rw [← centreH_eq_H0 i hp, ← centreH_eq_H0 i hp]
  exact centreH_periodic i p t
theorem outer_trace_int_mul (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (k : ℤ) (t : ℝ) :
    outer φm φp side (P.x0 (t - (k : ℝ) * P.T)) (t - (k : ℝ) * P.T)
      = outer φm φp side (P.x0 t) t := by
  have hper : Function.Periodic (fun s => outer φm φp side (P.x0 s) s) P.T :=
    outer_trace_periodic i side
  have h1 := hper.int_mul k (t - (k : ℝ) * P.T)
  rw [show t - (k : ℝ) * P.T + (k : ℝ) * P.T = t by ring] at h1
  exact h1.symm
theorem phiM_int_mul (i : SecondBarrierInputsSimple P φm φp p₀ E) (k : ℤ) (t : ℝ) :
    φm (P.x0 (t - (k : ℝ) * P.T)) (t - (k : ℝ) * P.T) = φm (P.x0 t) t :=
  outer_trace_int_mul i .minus k t
theorem phiP_int_mul (i : SecondBarrierInputsSimple P φm φp p₀ E) (k : ℤ) (t : ℝ) :
    φp (P.x0 (t - (k : ℝ) * P.T)) (t - (k : ℝ) * P.T) = φp (P.x0 t) t :=
  outer_trace_int_mul i .plus k t
theorem witness_unique_int {T δ t t₀ : ℝ} (hT : 0 < T) (h2δ : 2 * δ < T) {k k' : ℤ}
    (h1 : |(t - (k : ℝ) * T) - t₀| < δ) (h2 : |(t - (k' : ℝ) * T) - t₀| < δ) : k = k' := by
  have hstep : |((k - k' : ℤ) : ℝ) * T|
      = |(t - (k' : ℝ) * T - t₀) - (t - (k : ℝ) * T - t₀)| := by
    congr 1
    push_cast
    ring
  have hsmall : |((k - k' : ℤ) : ℝ) * T| < 2 * δ := by
    rw [hstep]
    calc |(t - (k' : ℝ) * T - t₀) - (t - (k : ℝ) * T - t₀)|
        ≤ |t - (k' : ℝ) * T - t₀| + |t - (k : ℝ) * T - t₀| := abs_sub _ _
      _ < δ + δ := add_lt_add h2 h1
      _ = 2 * δ := by ring
  have hmul : |((k - k' : ℤ) : ℝ)| * T < 2 * δ := by
    rwa [abs_mul, abs_of_pos hT] at hsmall
  have hlt : |((k - k' : ℤ) : ℝ)| < 1 := by
    have h1' : |((k - k' : ℤ) : ℝ)| * T < 1 * T := by
      rw [one_mul]
      exact lt_trans hmul h2δ
    exact lt_of_mul_lt_mul_right h1' hT.le
  have hz : (|k - k'| : ℤ) < 1 := by
    have hc : ((|k - k'| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]
      exact hlt
    exact_mod_cast hc
  have hnn : (0 : ℤ) ≤ |k - k'| := abs_nonneg _
  have h0 : |k - k'| = 0 := by omega
  have : k - k' = 0 := abs_eq_zero.mp h0
  omega
noncomputable def centreExtend (S : ℝ × ℝ → ℝ) (base : ℝ → ℝ) (T t₀ δ : ℝ) : ℝ → ℝ := by
  classical
  exact fun t => if h : ∃ k : ℤ, |(t - (k : ℝ) * T) - t₀| < δ
    then S (0, t - (h.choose : ℝ) * T) else base t
theorem centreExtend_of_witness {S : ℝ × ℝ → ℝ} {base : ℝ → ℝ} {T t₀ δ t : ℝ}
    (hT : 0 < T) (h2δ : 2 * δ < T) {k : ℤ}
    (hk : |(t - (k : ℝ) * T) - t₀| < δ) :
    centreExtend S base T t₀ δ t = S (0, t - (k : ℝ) * T) := by
  have hex : ∃ k : ℤ, |(t - (k : ℝ) * T) - t₀| < δ := ⟨k, hk⟩
  have hch : ((hex.choose : ℝ)) = (k : ℝ) := by
    have huniq := witness_unique_int (T := T) (δ := δ) (t := t) (t₀ := t₀) hT h2δ
      (Exists.choose_spec hex) hk
    exact_mod_cast huniq
  simp only [centreExtend, dite_eq_left hex, hch]
theorem centreExtend_periodic {S : ℝ × ℝ → ℝ} {base : ℝ → ℝ} {T t₀ δ : ℝ}
    (hT : 0 < T) (h2δ : 2 * δ < T) (hbase : Function.Periodic base T) :
    Function.Periodic (centreExtend S base T t₀ δ) T := by
  intro t
  by_cases h : ∃ k : ℤ, |(t - (k : ℝ) * T) - t₀| < δ
  · obtain ⟨k, hk⟩ := h
    have hk' : |((t + T) - ((k + 1 : ℤ) : ℝ) * T) - t₀| < δ := by
      have harg : (t + T) - ((k + 1 : ℤ) : ℝ) * T = t - (k : ℝ) * T := by
        push_cast
        ring
      rw [harg]
      exact hk
    rw [centreExtend_of_witness (base := base) hT h2δ hk',
      centreExtend_of_witness (base := base) hT h2δ hk]
    congr 2
    push_cast
    ring
  · have h' : ¬ ∃ k : ℤ, |((t + T) - (k : ℝ) * T) - t₀| < δ := by
      rintro ⟨k, hk⟩
      apply h
      refine ⟨k - 1, ?_⟩
      have harg : t - ((k - 1 : ℤ) : ℝ) * T = (t + T) - (k : ℝ) * T := by
        push_cast
        ring
      rw [harg]
      exact hk
    simp only [centreExtend, dite_eq_right h', dite_eq_right h]
    exact hbase t
theorem centreExtend_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) {S : ℝ × ℝ → ℝ}
    {δ t₀ : ℝ} (hT : 0 < P.T) (h2δ : 2 * δ < P.T)
    (hwin : ∀ s : ℝ, |s - t₀| < δ →
      S (0, s) ∈ Ioo (φm (P.x0 s) s) (φp (P.x0 s) s) ∧
        centreH P φm φp (S (0, s), s) = 0)
    (t : ℝ) :
    centreExtend S p₀ P.T t₀ δ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := by
  by_cases h : ∃ k : ℤ, |(t - (k : ℝ) * P.T) - t₀| < δ
  · obtain ⟨k, hk⟩ := h
    rw [centreExtend_of_witness (base := p₀) hT h2δ hk]
    have hw := hwin (t - (k : ℝ) * P.T) hk
    rw [phiM_int_mul i k t, phiP_int_mul i k t] at hw
    exact hw.1
  · simp only [centreExtend, dite_eq_right h]
    exact i.tr.in_interval t
theorem centreExtend_root (i : SecondBarrierInputsSimple P φm φp p₀ E) {S : ℝ × ℝ → ℝ}
    {δ t₀ : ℝ} (hT : 0 < P.T) (h2δ : 2 * δ < P.T)
    (hwin : ∀ s : ℝ, |s - t₀| < δ →
      S (0, s) ∈ Ioo (φm (P.x0 s) s) (φp (P.x0 s) s) ∧
        centreH P φm φp (S (0, s), s) = 0)
    (t : ℝ) :
    Diplom.H0 P.Am P.Ap P.x0 φm φp t (centreExtend S p₀ P.T t₀ δ t) = 0 := by
  by_cases h : ∃ k : ℤ, |(t - (k : ℝ) * P.T) - t₀| < δ
  · obtain ⟨k, hk⟩ := h
    rw [centreExtend_of_witness (base := p₀) hT h2δ hk]
    have hw := hwin (t - (k : ℝ) * P.T) hk
    have h1 := rangeM i (t - (k : ℝ) * P.T)
    have h2 := rangeP i (t - (k : ℝ) * P.T)
    have hpk : S (0, t - (k : ℝ) * P.T) ∈ Ioo P.stateLo P.stateHi :=
      ⟨lt_of_le_of_lt h1.1 hw.1.1, lt_of_lt_of_le hw.1.2 h2.2⟩
    have hper := (H0_periodic_of_mem i (p := S (0, t - (k : ℝ) * P.T))
      (Ioo_subset_Icc_self hpk)).int_mul k (t - (k : ℝ) * P.T)
    rw [show t - (k : ℝ) * P.T + (k : ℝ) * P.T = t by ring] at hper
    rw [hper, ← centreH_eq_H0 i (Ioo_subset_Icc_self hpk)]
    exact hw.2
  · simp only [centreExtend, dite_eq_right h]
    exact i.tr.root t
theorem p0_eq_centreExtend (i : SecondBarrierInputsSimple P φm φp p₀ E) {S : ℝ × ℝ → ℝ}
    {δ t₀ : ℝ} (hT : 0 < P.T) (h2δ : 2 * δ < P.T)
    (hwin : ∀ s : ℝ, |s - t₀| < δ →
      S (0, s) ∈ Ioo (φm (P.x0 s) s) (φp (P.x0 s) s) ∧
        centreH P φm φp (S (0, s), s) = 0) :
    p₀ = centreExtend S p₀ P.T t₀ δ := by
  have hper : Function.Periodic (centreExtend S p₀ P.T t₀ δ) P.T :=
    centreExtend_periodic hT h2δ i.tr.periodic
  have hin : ∀ t, centreExtend S p₀ P.T t₀ δ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) :=
    fun t => centreExtend_mem i hT h2δ hwin t
  have hroot : ∀ t, Diplom.H0 P.Am P.Ap P.x0 φm φp t (centreExtend S p₀ P.T t₀ δ t) = 0 :=
    fun t => centreExtend_root i hT h2δ hwin t
  exact (i.tr.unique _ hper hin hroot).symm
theorem p0_eventually_eq_branch (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffAt ℝ 3 S (0, t₀) ∧
      (p₀ =ᶠ[𝓝 t₀] fun t => S (0, t)) := by
  obtain ⟨δ, hδ, h2δ, S, hS, hSval, hwin⟩ := exists_branch_window i t₀
  refine ⟨S, hS, ?_⟩
  have hT : 0 < P.T := i.h.geometry.period_pos
  have hEq : p₀ = centreExtend S p₀ P.T t₀ δ := p0_eq_centreExtend i hT h2δ hwin
  have hball : ∀ᶠ t in 𝓝 t₀, |t - t₀| < δ := by
    rw [Metric.eventually_nhds_iff]
    exact ⟨δ, hδ, fun y hy => by simpa only [Real.dist_eq] using hy⟩
  filter_upwards [hball] with t ht
  rw [hEq]
  have hk : |(t - ((0 : ℤ) : ℝ) * P.T) - t₀| < δ := by simpa using ht
  rw [centreExtend_of_witness (base := p₀) hT h2δ hk]
  norm_num
theorem contDiffAt_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (t₀ : ℝ) :
    ContDiffAt ℝ 3 p₀ t₀ := by
  obtain ⟨S, hS, heq⟩ := p0_eventually_eq_branch i t₀
  have hpair : ContDiffAt ℝ 3 (fun s : ℝ => ((0 : ℝ), s)) t₀ :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ 3 (fun s : ℝ => S (0, s)) t₀ := hS.comp t₀ hpair
  exact hcomp.congr_of_eventuallyEq heq
theorem contDiff_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) : ContDiff ℝ 3 p₀ :=
  contDiff_iff_contDiffAt.mpr fun t => contDiffAt_p0 i t
theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (h : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro t
  have he : (fun s : ℝ => f (s + T)) = f := funext h
  have key : deriv (fun s : ℝ => f (s + T)) t = deriv f (t + T) :=
    deriv_comp_add_const (f := f) (a := T) (x := t)
  rw [← key, he]
theorem p0_deriv_contDiff (h3 : ContDiff ℝ 3 p₀) : ContDiff ℝ 2 (deriv p₀) := by
  have h3' : ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) p₀ := by
    rw [show (((2 : ℕ) : ℕ∞ω) + 1) = 3 from by norm_num]
    exact h3
  exact ContDiff.deriv' h3'
theorem p0_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (h3 : ContDiff ℝ 3 p₀) :
    ∃ B, 0 ≤ B ∧ ∀ t, |deriv p₀ t| ≤ B :=
  abs_bound_of_contDiff_periodic (k := 2) i.h.geometry.period_pos (by norm_num)
    (p0_deriv_contDiff h3) (periodic_deriv i.tr.periodic)
theorem p0_deriv2_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (h3 : ContDiff ℝ 3 p₀) :
    ∃ B, 0 ≤ B ∧ ∀ t, |deriv (deriv p₀) t| ≤ B := by
  have h2 := p0_deriv_contDiff h3
  have h2' : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) (deriv p₀) := by
    rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
    exact h2
  exact abs_bound_of_contDiff_periodic (k := 1) i.h.geometry.period_pos (by norm_num)
    (ContDiff.deriv' h2') (periodic_deriv (periodic_deriv i.tr.periodic))
end Rev128SecondOrderBarrier
