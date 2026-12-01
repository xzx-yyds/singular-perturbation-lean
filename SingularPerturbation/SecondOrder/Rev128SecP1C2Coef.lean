import SingularPerturbation.SecondOrder.Rev128SecMassC2
import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1Prep
import SingularPerturbation.SecondOrder.Rev128SecQcandT5

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exp_neg_abs_nonneg (κ x : ℝ) : 0 ≤ Real.exp (-κ * |x|) := (Real.exp_pos _).le
theorem exp_neg_abs_le_one {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : Real.exp (-κ * |x|) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
theorem exp_neg_abs_sq_le {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    Real.exp (-κ * |x|) * Real.exp (-κ * |x|) ≤ Real.exp (-κ * |x|) := by
  have h1 := exp_neg_abs_le_one hκ x
  have h0 := exp_neg_abs_nonneg κ x
  nlinarith
theorem exp_bound_mul {κ : ℝ} (hκ : 0 < κ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : ℝ) :
    (A * Real.exp (-κ * |x|)) * (B * Real.exp (-κ * |x|))
      ≤ (A * B) * Real.exp (-κ * |x|) := by
  have hs := exp_neg_abs_sq_le hκ x
  have h0 := exp_neg_abs_nonneg κ x
  have : (A * Real.exp (-κ * |x|)) * (B * Real.exp (-κ * |x|))
      = (A * B) * (Real.exp (-κ * |x|) * Real.exp (-κ * |x|)) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hs (by positivity)
theorem x0_deriv_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) : ContDiff ℝ 2 (deriv P.x0) := by
  have h3' : ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) P.x0 := by
    rw [show (((2 : ℕ) : ℕ∞ω) + 1) = 3 from by norm_num]
    exact i.toInputs.hx
  exact ContDiff.deriv' h3'
theorem x0_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) : Function.Periodic P.x0 P.T :=
  i.toInputs.h.geometry.interface_periodic
theorem x0_value_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ B, 0 ≤ B ∧ ∀ t, |P.x0 t| ≤ B :=
  abs_bound_of_contDiff_periodic (k := 3) i.toInputs.h.geometry.period_pos (by norm_num)
    i.toInputs.hx (x0_periodic i)
theorem x0_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ B, 0 ≤ B ∧ ∀ t, |deriv P.x0 t| ≤ B :=
  abs_bound_of_contDiff_periodic (k := 2) i.toInputs.h.geometry.period_pos (by norm_num)
    (x0_deriv_contDiff i) (periodic_deriv (x0_periodic i))
theorem x0_deriv2_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ B, 0 ≤ B ∧ ∀ t, |deriv (deriv P.x0) t| ≤ B := by
  have h2 := x0_deriv_contDiff i
  have h2' : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) (deriv P.x0) := by
    rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
    exact h2
  exact abs_bound_of_contDiff_periodic (k := 1) i.toInputs.h.geometry.period_pos (by norm_num)
    (ContDiff.deriv' h2') (periodic_deriv (periodic_deriv (x0_periodic i)))
theorem outerT_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    outerT P φm φp side t ∈ Icc P.stateLo P.stateHi := by
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    have hins := i.toInputs.h.geometry.interface_inside t
    cases side with
    | minus => exact ⟨by linarith [hins.1], le_rfl⟩
    | plus => exact ⟨le_rfl, hins.2.le⟩
  exact range_of_side (p₀ := p₀) i side hmem
theorem outerT_abs_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ B, 0 ≤ B ∧ ∀ t, |outerT P φm φp side t| ≤ B := by
  set B : ℝ := max |P.stateLo| |P.stateHi| with hB
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨B, hB0, fun t => ?_⟩
  have h := outerT_mem (p₀ := p₀) i side t
  have h1 : -B ≤ outerT P φm φp side t := by
    have : -|P.stateLo| ≤ P.stateLo := neg_abs_le _
    have h2 : |P.stateLo| ≤ B := le_max_left _ _
    linarith [h.1]
  have h2 : outerT P φm φp side t ≤ B := by
    have : P.stateHi ≤ |P.stateHi| := le_abs_self _
    have h3 : |P.stateHi| ≤ B := le_max_right _ _
    linarith [h.2]
  exact abs_le.mpr ⟨h1, h2⟩
theorem coefAt_ptET_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {A : Coeff}
    (hper : ∀ z ∈ box P.stateLo P.stateHi E (sideDomain P side),
      A z.1.1 z.1.2.1 (z.1.2.2 + P.T) z.2 = full A z)
    (t : ℝ) :
    full A (ptET P φm φp side (t + P.T)) = full A (ptET P φm φp side t) := by
  have hx : P.x0 (t + P.T) = P.x0 t := x0_periodic i t
  have ho : outer φm φp side (P.x0 t) (t + P.T) = outer φm φp side (P.x0 t) t := by
    cases side with
    | minus => exact i.toInputs.h.periodic_m (P.x0 t, t) (interface_mem_left i t)
    | plus => exact i.toInputs.h.periodic_p (P.x0 t, t) (interface_mem_right i t)
  have hmem : ((outer φm φp side (P.x0 t) t, (P.x0 t, t)), (0:ℝ)) ∈ boxSet P E side :=
    ptET_mapsTo (p₀ := p₀) i side t
  have hbox : ((outer φm φp side (P.x0 t) t, (P.x0 t, t)), (0:ℝ))
      ∈ box P.stateLo P.stateHi E (sideDomain P side) := hmem
  have h := hper _ hbox
  simp only [full, ptET, outerT] at h ⊢
  rw [hx, ho]
  exact h
theorem coefA_ptET_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    full (sideA P side) (ptET P φm φp side (t + P.T))
      = full (sideA P side) (ptET P φm φp side t) := by
  refine coefAt_ptET_periodic i side (A := sideA P side) ?_ t
  cases side with
  | minus => exact i.toInputs.pAm
  | plus => exact i.toInputs.pAp
theorem coefF_ptET_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    full (sideF P side) (ptET P φm φp side (t + P.T))
      = full (sideF P side) (ptET P φm φp side t) := by
  refine coefAt_ptET_periodic i side (A := sideF P side) ?_ t
  cases side with
  | minus => exact i.toInputs.pfm
  | plus => exact i.toInputs.pfp
theorem slopeT_def (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) :
    slopeT P φm φp side t
      = -full (sideF P side) (ptET P φm φp side t) / full (sideA P side) (ptET P φm φp side t) :=
  rfl
theorem slopeT_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (slopeT P φm φp side) P.T := by
  intro t
  simp only [slopeT_def, coefF_ptET_periodic i side t, coefA_ptET_periodic i side t]
theorem exists_outerCoeff_lower (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ δ, 0 < δ ∧ ∀ t, δ ≤ |full (sideA P side) (ptET P φm φp side t)| := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : Continuous (fun t => |full (sideA P side) (ptET P φm φp side t)|) := by
    have h4 : ContDiffOn ℝ 4 (full (sideA P side)) (boxSet P E side) := by
      cases side with
      | minus => exact i.hAm4
      | plus => exact i.hAp4
    exact ((h4.continuousOn.comp_continuous
      (ptET_contDiff_two (p₀ := p₀) i side).continuous
      (fun t => ptET_mapsTo (p₀ := p₀) i side t)).abs)
  have hper : Function.Periodic (fun t => |full (sideA P side) (ptET P φm φp side t)|) P.T := by
    intro t
    simp only [coefA_ptET_periodic i side t]
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hT.le⟩⟩
    (hcont.continuousOn)
  have hpos : 0 < |full (sideA P side) (ptET P φm φp side t₀)| :=
    abs_pos.mpr (outerCoeff_ne_zero (p₀ := p₀) i side t₀)
  refine ⟨|full (sideA P side) (ptET P φm φp side t₀)|, hpos, fun t => ?_⟩
  have ht : t - ⌊t / P.T⌋ * P.T ∈ Icc (0 : ℝ) P.T := periodic_offset_mem hT t
  have h1 : |full (sideA P side) (ptET P φm φp side t₀)|
      ≤ |full (sideA P side) (ptET P φm φp side (t - ⌊t / P.T⌋ * P.T))| := hmin ht
  rw [periodic_reduce (f := fun s => |full (sideA P side) (ptET P φm φp side s)|) hper t]
  exact h1
theorem slopeT_value_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ B, 0 ≤ B ∧ ∀ t, |slopeT P φm φp side t| ≤ B :=
  abs_bound_of_contDiff_periodic (k := 2) i.toInputs.h.geometry.period_pos (by norm_num)
    (slopeT_contDiff_two i side) (slopeT_periodic i side)
theorem contDiff_deriv_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) f := by
    rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
    exact hf
  exact ContDiff.deriv' h
theorem continuous_deriv_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_one hf
  have h : ContDiff ℝ (((0 : ℕ) : ℕ∞ω) + 1) (deriv f) := by
    rw [show (((0 : ℕ) : ℕ∞ω) + 1) = 1 from by norm_num]
    exact h1
  exact (ContDiff.deriv' h).continuous
theorem iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
theorem periodic_iteratedDeriv_zero {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) :
    Function.Periodic (iteratedDeriv 0 f) T := by
  simpa only [iteratedDeriv_zero] using hp
theorem periodic_iteratedDeriv_one {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) :
    Function.Periodic (iteratedDeriv 1 f) T := by
  simpa only [iteratedDeriv_one] using periodic_deriv hp
theorem periodic_iteratedDeriv_two {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) :
    Function.Periodic (iteratedDeriv 2 f) T := by
  rw [iteratedDeriv_two_eq]
  exact periodic_deriv (periodic_deriv hp)
theorem exists_iteratedDeriv_bound_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hp : Function.Periodic f T) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv 0 f t| ≤ B := by
  simpa only [iteratedDeriv_zero] using
    abs_bound_of_contDiff_periodic (k := 2) hT (by norm_num) hf hp
theorem exists_iteratedDeriv_bound_one {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hp : Function.Periodic f T) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv 1 f t| ≤ B := by
  have h := abs_bound_of_contDiff_periodic (k := 1) (f := deriv f) hT (by norm_num)
    (contDiff_deriv_one hf) (periodic_deriv hp)
  simpa only [iteratedDeriv_one] using h
theorem exists_iteratedDeriv_bound_two {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hp : Function.Periodic f T) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv 2 f t| ≤ B := by
  have h := DiplomPhysical.Pullback.WeightedSource.bounded_phase (v := deriv (deriv f)) hT (continuous_deriv_deriv hf)
    (periodic_deriv (periodic_deriv hp))
  rw [iteratedDeriv_two_eq]
  exact h
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ}
    (hp : Function.Periodic f T) (n : ℕ) (hn : n ≤ 2) :
    Function.Periodic (iteratedDeriv n f) T := by
  rcases lt_or_ge n 2 with h | h
  · rcases lt_or_ge n 1 with h1 | h1
    · have hn0 : n = 0 := by omega
      subst hn0
      exact periodic_iteratedDeriv_zero hp
    · have hn1 : n = 1 := by omega
      subst hn1
      exact periodic_iteratedDeriv_one hp
  · have hn2 : n = 2 := by omega
    subst hn2
    exact periodic_iteratedDeriv_two hp
theorem exists_iteratedDeriv_bound {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f T) (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n f t| ≤ B := by
  rcases lt_or_ge n 2 with h | h
  · rcases lt_or_ge n 1 with h1 | h1
    · have hn0 : n = 0 := by omega
      subst hn0
      exact exists_iteratedDeriv_bound_zero hT hf hp
    · have hn1 : n = 1 := by omega
      subst hn1
      exact exists_iteratedDeriv_bound_one hT hf hp
  · have hn2 : n = 2 := by omega
    subst hn2
    exact exists_iteratedDeriv_bound_two hT hf hp
theorem slopeT_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n (slopeT P φm φp side) t| ≤ B :=
  exists_iteratedDeriv_bound i.toInputs.h.geometry.period_pos (slopeT_contDiff_two i side)
    (slopeT_periodic i side) n hn
theorem outerT_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n (outerT P φm φp side) t| ≤ B :=
  exists_iteratedDeriv_bound i.toInputs.h.geometry.period_pos
    ((outerT_contDiff (p₀ := p₀) i side).of_le (by norm_num))
    (by simpa only [outerT, Function.Periodic] using outer_trace_periodic i side) n hn
theorem speedT_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n (speedT P) t| ≤ B :=
  exists_iteratedDeriv_bound i.toInputs.h.geometry.period_pos (speedT_contDiff_two (p₀ := p₀) i)
    (by simpa only [speedT, Function.Periodic] using periodic_deriv (x0_periodic i)) n hn
theorem Vm_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) : Function.Periodic (Vm P E φm) P.T :=
  (left_facts (p₀ := p₀) i.toInputs q).pv
theorem Vp_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) : Function.Periodic (Vp P E φp) P.T :=
  (right_facts (p₀ := p₀) i.toInputs q).pv
theorem Vm_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n (Vm P E φm) t| ≤ B :=
  exists_iteratedDeriv_bound i.toInputs.h.geometry.period_pos (Vm_contDiff_two (p₀ := p₀) i)
    (Vm_periodic (p₀ := p₀) i q) n hn
theorem Vp_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) (n : ℕ) (hn : n ≤ 2) :
    ∃ B, 0 ≤ B ∧ ∀ t, |iteratedDeriv n (Vp P E φp) t| ≤ B :=
  exists_iteratedDeriv_bound i.toInputs.h.geometry.period_pos (Vp_contDiff_two (p₀ := p₀) i)
    (Vp_periodic (p₀ := p₀) i q) n hn
theorem exists_coef_pair_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {A : Coeff} (hA : ContDiffOn ℝ 2 (full A) (boxSet P E side))
    (hper : ∀ z ∈ box P.stateLo P.stateHi E (sideDomain P side),
      A z.1.1 z.1.2.1 (z.1.2.2 + P.T) z.2 = full A z) :
    ∃ M, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |A u (P.x0 t) t 0| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hxcont : Continuous P.x0 := i.toInputs.h.geometry.interface_continuous
  have hGc : ContinuousOn (fun z : ℝ × ℝ => A z.1 (P.x0 z.2) z.2 0)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) := by
    have hcurve : ContinuousOn (fun z : ℝ × ℝ => ((z.1, (P.x0 z.2, z.2)), (0:ℝ)))
        (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
      (continuousOn_fst.prodMk ((hxcont.comp continuous_snd).continuousOn.prodMk
        continuousOn_snd)).prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0:ℝ)) _)
    refine hA.continuousOn.comp hcurve (fun z hz => ?_)
    have hxmem : (P.x0 z.2, z.2) ∈ sideDomain P side := by
      have hins := i.toInputs.h.geometry.interface_inside z.2
      cases side with
      | minus => exact ⟨by linarith [hins.1], le_rfl⟩
      | plus => exact ⟨le_rfl, hins.2.le⟩
    exact ⟨⟨hz.1, hxmem⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGc
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  have hperu : Function.Periodic (fun s => A u (P.x0 s) s 0) P.T := by
    intro s
    show A u (P.x0 (s + P.T)) (s + P.T) 0 = A u (P.x0 s) s 0
    have hx : P.x0 (s + P.T) = P.x0 s := x0_periodic i s
    have hxmem : (P.x0 s, s) ∈ sideDomain P side := by
      have hins := i.toInputs.h.geometry.interface_inside s
      cases side with
      | minus => exact ⟨by linarith [hins.1], le_rfl⟩
      | plus => exact ⟨le_rfl, hins.2.le⟩
    have hbox : ((u, (P.x0 s, s)), (0:ℝ)) ∈ box P.stateLo P.stateHi E (sideDomain P side) :=
      ⟨⟨hu, hxmem⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
    have h := hper _ hbox
    simp only [full] at h
    rw [hx]
    exact h
  rw [periodic_reduce (f := fun s => A u (P.x0 s) s 0) hperu t]
  have hbound := hM (u, t - ⌊t / P.T⌋ * P.T) ⟨hu, periodic_offset_mem hT t⟩
  simp only [Real.norm_eq_abs] at hbound
  exact hbound.trans (le_max_left _ _)
theorem exists_coefA_pair_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |sideA P side u (P.x0 t) t 0| ≤ M := by
  refine exists_coef_pair_bound (p₀ := p₀) i side (A := sideA P side) ?_ ?_
  · cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  · cases side with
    | minus => exact i.toInputs.pAm
    | plus => exact i.toInputs.pAp
theorem exists_coefF_pair_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |sideF P side u (P.x0 t) t 0| ≤ M := by
  refine exists_coef_pair_bound (p₀ := p₀) i side (A := sideF P side) ?_ ?_
  · cases side with
    | minus => exact i.hfm3.of_le (by norm_num)
    | plus => exact i.hfp3.of_le (by norm_num)
  · cases side with
    | minus => exact i.toInputs.pfm
    | plus => exact i.toInputs.pfp
theorem exists_source_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B k, 0 < B ∧ 0 < k ∧
      (∀ t x, x ≤ 0 → |Hm P E φm Qm x t| ≤ B * Real.exp (-k * |x|)) ∧
      (∀ t x, 0 ≤ x → |Hp P E φp Qp x t| ≤ B * Real.exp (-k * |x|)) := by
  obtain ⟨B, hB, k, hk, hbd⟩ :=
    DiplomPhysical.Pullback.WeightedSource.physical_source_decay (p₀ := p₀) i.toInputs.h i.toInputs.hE i.toInputs.hx
      i.toInputs.hum i.toInputs.hup i.toInputs.hAm i.toInputs.sAm i.toInputs.pAm
      i.toInputs.hfm i.toInputs.sfm i.toInputs.pfm i.toInputs.hAp i.toInputs.sAp
      i.toInputs.pAp i.toInputs.hfp i.toInputs.sfp i.toInputs.pfp i.toInputs.tr i.toInputs.ph
  refine ⟨B, k, hB, hk, fun t x hx => ?_, fun t x hx => ?_⟩
  · exact (hbd t (fun z => Qm z t) (fun z => Qp z t) (q.L t) (q.R t)).1 x hx
  · exact (hbd t (fun z => Qm z t) (fun z => Qp z t) (q.L t) (q.R t)).2 x hx
theorem exp_bound_rate {f : ℝ} {κ κ' C : ℝ} (hκ' : κ' ≤ κ) (hC : 0 ≤ C) (x : ℝ)
    (h : |f| ≤ C * Real.exp (-κ * |x|)) : |f| ≤ C * Real.exp (-κ' * |x|) := by
  refine h.trans ?_
  have := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x] : -κ * |x| ≤ -κ' * |x|)
  exact mul_le_mul_of_nonneg_left this hC
theorem HmReg_hbd0_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C κ, 0 < C ∧ 0 < κ ∧ ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .minus (Vm P E φm) x t| ≤ C * Real.exp (-κ * |x|) := by
  obtain ⟨B, k, hB, hk, hbd, _⟩ := exists_source_tail (p₀ := p₀) i q
  refine ⟨B, k, hB, hk, fun x hx t => ?_⟩
  rw [← Hm_eq_HmReg (p₀ := p₀) i q hx]
  exact hbd t x hx.le
theorem HmReg_hbd0_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C κ, 0 < C ∧ 0 < κ ∧ ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .plus (Vp P E φp) x t| ≤ C * Real.exp (-κ * |x|) := by
  obtain ⟨B, k, hB, hk, _, hbp⟩ := exists_source_tail (p₀ := p₀) i q
  refine ⟨B, k, hB, hk, fun x hx t => ?_⟩
  rw [← Hp_eq_HpReg (p₀ := p₀) i q hx]
  exact hbp t x hx.le
end Rev128SecondOrderBarrier
