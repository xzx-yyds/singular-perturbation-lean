import SingularPerturbation.SecondOrder.Rev128SecPhiLower

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem traceM_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Function.Periodic (traceM P φm) P.T := by
  intro t
  simp only [traceM, i.h.geometry.interface_periodic t]
  exact i.h.periodic_m (P.x0 t, t) (interface_mem_left i t)
theorem traceP_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Function.Periodic (traceP P φp) P.T := by
  intro t
  simp only [traceP, i.h.geometry.interface_periodic t]
  exact i.h.periodic_p (P.x0 t, t) (interface_mem_right i t)
theorem exists_hmin (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ h : ℝ, 0 < h ∧ ∀ t ∈ Icc (0 : ℝ) P.T,
      h ≤ Diplom.FF (sideCoeff P .minus t) (traceM P φm t) (traceP P φp t) := by
  have hcont : Continuous (fun t : ℝ =>
      Diplom.FF (sideCoeff P .minus t) (traceM P φm t) (traceP P φp t)) := by
    have hphi := continuous_phi_joint i .minus
    have hmap : Continuous (fun t : ℝ => (traceP P φp t, t)) :=
      (continuous_trace i .plus).prodMk continuous_id
    have h := hphi.comp hmap
    simpa only [Function.comp_def, traceM, traceOut] using h
  have hpos : ∀ t, 0 < Diplom.FF (sideCoeff P .minus t) (traceM P φm t) (traceP P φp t) := by
    intro t
    have hφm := rangeM i t
    have hφp := rangeP i t
    simp only [traceM, traceP]
    rw [FF_sideCoeff_eq P .minus t hφm hφp]
    simp only [sideSlice]
    exact i.ph.1 t (φp (P.x0 t) t) ⟨i.h.interface_order t, le_rfl⟩
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) P.T).Nonempty from ⟨0, le_rfl, i.h.geometry.period_pos.le⟩) hcont.continuousOn
  exact ⟨Diplom.FF (sideCoeff P .minus t₀) (traceM P φm t₀) (traceP P φp t₀), hpos t₀,
    fun t ht => hmin ht⟩
theorem H0_upper (i : SecondBarrierInputsSimple P φm φp p₀ E) {SA SB : ℝ}
    (hSA : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .plus t u| ≤ SA)
    (hSB : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .minus t u| ≤ SB)
    {t p : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T)
    (hp : p ∈ Icc (traceM P φm t) (traceP P φp t)) :
    Diplom.H0 P.Am P.Ap P.x0 φm φp t p
      ≤ -(Diplom.FF (sideCoeff P .minus t) (traceM P φm t) (traceP P φp t))
        + (SA + SB) * (traceP P φp t - p) := by
  have hφm := rangeM i t
  have hφp := rangeP i t
  have hmem : p ∈ Icc P.stateLo P.stateHi := ⟨hφm.1.trans hp.1, hp.2.trans hφp.2⟩
  have h1 : traceM P φm t = φm (P.x0 t) t := rfl
  have h2 : traceP P φp t = φp (P.x0 t) t := rfl
  have hconP : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      (∫ u in a..b, P.Ap u (P.x0 t) t 0) = ∫ u in a..b, sideCoeff P .plus t u := by
    intro a b ha hb
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [mem_uIcc] at hu
    have huI : u ∈ Icc P.stateLo P.stateHi := by
      rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨ha.1.trans h1', h2'.trans hb.2⟩
      · exact ⟨hb.1.trans h1', h2'.trans ha.2⟩
    simp only [sideCoeff, sideSlice, clampState_eq P huI]
  have hconM : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      (∫ u in a..b, P.Am u (P.x0 t) t 0) = ∫ u in a..b, sideCoeff P .minus t u := by
    intro a b ha hb
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [mem_uIcc] at hu
    have huI : u ∈ Icc P.stateLo P.stateHi := by
      rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨ha.1.trans h1', h2'.trans hb.2⟩
      · exact ⟨hb.1.trans h1', h2'.trans ha.2⟩
    simp only [sideCoeff, sideSlice, clampState_eq P huI]
  have hcP : Continuous (fun u : ℝ => sideCoeff P .plus t u) :=
    (continuous_sideCoeff_joint i .plus).comp (continuous_id.prodMk continuous_const)
  have hcM : Continuous (fun u : ℝ => sideCoeff P .minus t u) :=
    (continuous_sideCoeff_joint i .minus).comp (continuous_id.prodMk continuous_const)

  have hsymP : (∫ u in (φp (P.x0 t) t)..p, sideCoeff P .plus t u)
      = -(∫ u in p..(φp (P.x0 t) t), sideCoeff P .plus t u) :=
    intervalIntegral.integral_symm _ _
  have hbounds : |∫ u in p..(φp (P.x0 t) t), sideCoeff P .plus t u| ≤ SA * (φp (P.x0 t) t - p) := by
    have hmain : ‖∫ u in p..(φp (P.x0 t) t), sideCoeff P .plus t u‖
        ≤ SA * |φp (P.x0 t) t - p| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := φp (P.x0 t) t)
        (C := SA) (f := fun u => sideCoeff P .plus t u) (fun u hu => by
          rw [Real.norm_eq_abs]
          have huI : u ∈ Icc P.stateLo P.stateHi := by
            rw [mem_uIoc] at hu
            rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨le_trans hmem.1 (le_of_lt h1'), le_trans h2' hφp.2⟩
            · exact ⟨le_trans hφp.1 (le_of_lt h1'), le_trans h2' hmem.2⟩
          exact hSA t ht u huI)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.2] : (0:ℝ) ≤ φp (P.x0 t) t - p)] at hmain
  have hboundM : |∫ u in p..(φp (P.x0 t) t), sideCoeff P .minus t u| ≤ SB * (φp (P.x0 t) t - p) := by
    have hmain : ‖∫ u in p..(φp (P.x0 t) t), sideCoeff P .minus t u‖
        ≤ SB * |φp (P.x0 t) t - p| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := φp (P.x0 t) t)
        (C := SB) (f := fun u => sideCoeff P .minus t u) (fun u hu => by
          rw [Real.norm_eq_abs]
          have huI : u ∈ Icc P.stateLo P.stateHi := by
            rw [mem_uIoc] at hu
            rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨le_trans hmem.1 (le_of_lt h1'), le_trans h2' hφp.2⟩
            · exact ⟨le_trans hφp.1 (le_of_lt h1'), le_trans h2' hmem.2⟩
          exact hSB t ht u huI)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.2] : (0:ℝ) ≤ φp (P.x0 t) t - p)] at hmain
  have hFFm : Diplom.FF (sideCoeff P .minus t) (traceM P φm t) (traceP P φp t)
      = ∫ u in (φm (P.x0 t) t)..(φp (P.x0 t) t), sideCoeff P .minus t u := by
    rw [Diplom.FF, h1, h2]
  simp only [Diplom.H0]
  have hsplit : ∫ u in (φm (P.x0 t) t)..(φp (P.x0 t) t), sideCoeff P .minus t u
      = (∫ u in (φm (P.x0 t) t)..p, sideCoeff P .minus t u)
        + ∫ u in p..(φp (P.x0 t) t), sideCoeff P .minus t u := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := φm (P.x0 t) t) (b := p) (c := φp (P.x0 t) t)
      (hcM.intervalIntegrable _ _) (hcM.intervalIntegrable _ _)
    exact h.symm
  rw [hconP _ _ hφp hmem, hconM _ _ hφm hmem, hsymP, hFFm, hsplit, h2]
  have hP' : -(SA * (φp (P.x0 t) t - p)) ≤ ∫ u in p..(φp (P.x0 t) t), sideCoeff P .plus t u := by
    linarith [neg_abs_le (∫ u in p..(φp (P.x0 t) t), sideCoeff P .plus t u), hbounds]
  have hM' : ∫ u in p..(φp (P.x0 t) t), sideCoeff P .minus t u ≤ SB * (φp (P.x0 t) t - p) := by
    linarith [le_abs_self (∫ u in p..(φp (P.x0 t) t), sideCoeff P .minus t u), hboundM]
  linarith [hP', hM', hbounds, hboundM]
theorem exists_gap_right (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ q : ℝ, 0 < q ∧ ∀ t ∈ Icc (0 : ℝ) P.T, p₀ t + q ≤ traceP P φp t := by
  obtain ⟨h, hh, hhle⟩ := exists_hmin i
  obtain ⟨SA, SB, hSA0, hSB0, hbA, hbB⟩ := exists_sup_both i
  have hS0 : (0:ℝ) ≤ SA + SB := by linarith
  refine ⟨h / (2 * (SA + SB + 1)), by positivity, ?_⟩
  intro t ht
  by_contra hcon
  have hcon' : traceP P φp t < p₀ t + h / (2 * (SA + SB + 1)) := not_le.mp hcon
  have hp₀ := i.tr.in_interval t
  have hmem : p₀ t ∈ Icc (traceM P φm t) (traceP P φp t) := ⟨hp₀.1.le, hp₀.2.le⟩
  have hup := H0_upper i hbA hbB ht hmem
  have hroot : Diplom.H0 P.Am P.Ap P.x0 φm φp t (p₀ t) = 0 := i.tr.root t
  have hd : traceP P φp t - p₀ t < h / (2 * (SA + SB + 1)) := by linarith
  have hprod : (SA + SB) * (traceP P φp t - p₀ t) ≤ (SA + SB) * (h / (2 * (SA + SB + 1))) :=
    mul_le_mul_of_nonneg_left hd.le hS0
  have hlt : (SA + SB) * (h / (2 * (SA + SB + 1))) ≤ h / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [hh, hS0]
  have hlow := hhle t ht
  rw [hroot] at hup
  linarith
theorem traceM_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) {t : ℝ} :
    traceM P φm (t - ⌊t / P.T⌋ * P.T) = traceM P φm t := by
  have hper : Function.Periodic (traceM P φm) P.T := traceM_periodic i
  have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  have h : t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t := by ring
  rw [h] at key
  exact key.symm
theorem traceP_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) {t : ℝ} :
    traceP P φp (t - ⌊t / P.T⌋ * P.T) = traceP P φp t := by
  have hper : Function.Periodic (traceP P φp) P.T := traceP_periodic i
  have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  have h : t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t := by ring
  rw [h] at key
  exact key.symm
theorem p0_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) {t : ℝ} :
    p₀ (t - ⌊t / P.T⌋ * P.T) = p₀ t := by
  have hper : Function.Periodic p₀ P.T := i.tr.periodic
  have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  have h : t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t := by ring
  rw [h] at key
  exact key.symm
theorem rep_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    t - ⌊t / P.T⌋ * P.T ∈ Icc (0 : ℝ) P.T := by
  have hT : 0 < P.T := i.h.geometry.period_pos
  have h1 : (⌊t / P.T⌋ : ℝ) ≤ t / P.T := Int.floor_le _
  have h2 : t / P.T < ⌊t / P.T⌋ + 1 := Int.lt_floor_add_one _
  constructor
  · have : (⌊t / P.T⌋ : ℝ) * P.T ≤ t := by
      rw [le_div_iff₀ hT] at h1
      linarith
    linarith
  · have : t < ((⌊t / P.T⌋ : ℝ) + 1) * P.T := by
      rw [div_lt_iff₀ hT] at h2
      linarith
    nlinarith
theorem exists_gap_all (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ q q' : ℝ, 0 < q ∧ 0 < q' ∧ (∀ t, traceM P φm t + q ≤ p₀ t) ∧
      (∀ t, p₀ t + q' ≤ traceP P φp t) := by
  obtain ⟨q, hq, hqt⟩ := exists_gap i
  obtain ⟨q', hq', hqt'⟩ := exists_gap_right i
  refine ⟨q, q', hq, hq', fun t => ?_, fun t => ?_⟩
  · have hmem := rep_mem i t
    have h1 := hqt _ hmem
    have e1 := traceM_eq_of_rep i (t := t)
    have e2 := p0_eq_of_rep i (t := t)
    linarith
  · have hmem := rep_mem i t
    have h1 := hqt' _ hmem
    have e1 := traceP_eq_of_rep i (t := t)
    have e2 := p0_eq_of_rep i (t := t)
    linarith
theorem tube_inside_cand (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t := by
  obtain ⟨q, q', hq, hq', hleft, hright⟩ := exists_gap_all i
  refine ⟨min q q', lt_min hq hq', fun t p hp => ?_⟩
  have h1 := hleft t
  have h2 := hright t
  have hp' := abs_lt.mp hp
  constructor
  · have : min q q' ≤ q := min_le_left _ _
    linarith
  · have : min q q' ≤ q' := min_le_right _ _
    linarith
end Rev128SecondOrderBarrier
