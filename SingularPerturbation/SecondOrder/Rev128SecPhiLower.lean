import SingularPerturbation.SecondOrder.Rev128SecFamTJoint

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
noncomputable def traceM (P : EquationData) (φm : Field) (t : ℝ) : ℝ := φm (P.x0 t) t
noncomputable def traceP (P : EquationData) (φp : Field) (t : ℝ) : ℝ := φp (P.x0 t) t
theorem traceM_eq (t : ℝ) : traceM P φm t = traceOut P φm φp .minus t := rfl
theorem traceP_eq (t : ℝ) : traceP P φp t = traceOut P φm φp .plus t := rfl
theorem continuous_primitive_ends (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side side' : Side) :
    Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..(traceOut P φm φp side' t), sideCoeff P side t u) := by
  have hf : Continuous (fun p : ℝ × ℝ => sideCoeff P side p.2 p.1) := continuous_sideCoeff_joint i side
  have hprim : Continuous (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..p.1, sideCoeff P side p.2 u) := by
    have h := continuous_primitive_param_gen (f := fun z t => sideCoeff P side t z) (by simpa only using hf)
    simpa only using h
  have hmap : Continuous (fun t : ℝ => (traceOut P φm φp side' t, t)) :=
    (continuous_trace i side').prodMk continuous_id
  have h := hprim.comp hmap
  simpa only [Function.comp_def] using h
theorem continuous_both_ends (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Continuous (fun t : ℝ => ∫ u in (traceOut P φm φp .minus t)..(traceOut P φm φp .plus t),
      sideCoeff P .plus t u) := by
  have hf : Continuous (fun p : ℝ × ℝ => sideCoeff P .plus p.2 p.1) :=
    continuous_sideCoeff_joint i .plus
  have hhi := continuous_primitive_ends i .plus .plus
  have hlo := continuous_primitive_ends i .plus .minus
  refine (hhi.sub hlo).congr (fun t => ?_)
  have hg : Continuous (fun u : ℝ => sideCoeff P .plus t u) :=
    hf.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_interval_sub_left (μ := volume)
    (hg.intervalIntegrable 0 (traceOut P φm φp .plus t))
    (hg.intervalIntegrable 0 (traceOut P φm φp .minus t))
theorem exists_gmin (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∈ Icc (0 : ℝ) P.T,
      g ≤ Diplom.FF (sideCoeff P .plus t) (traceOut P φm φp .plus t) (traceOut P φm φp .minus t) := by
  have hcont : Continuous (fun t : ℝ =>
      Diplom.FF (sideCoeff P .plus t) (traceOut P φm φp .plus t) (traceOut P φm φp .minus t)) := by
    have hphi := continuous_phi_joint i .plus
    have hmap : Continuous (fun t : ℝ => (traceOut P φm φp .minus t, t)) :=
      (continuous_trace i .minus).prodMk continuous_id
    have h := hphi.comp hmap
    simpa only [Function.comp_def] using h
  have hpos : ∀ t, 0 < Diplom.FF (sideCoeff P .plus t) (traceOut P φm φp .plus t)
      (traceOut P φm φp .minus t) := by
    intro t
    have hφm := rangeM i t
    have hφp := rangeP i t
    simp only [traceOut]
    rw [FF_sideCoeff_eq P .plus t hφp hφm]
    simp only [sideSlice]
    exact i.ph.2 t (φm (P.x0 t) t) ⟨le_rfl, i.h.interface_order t⟩
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) P.T).Nonempty from ⟨0, le_rfl, i.h.geometry.period_pos.le⟩) hcont.continuousOn
  exact ⟨Diplom.FF (sideCoeff P .plus t₀) (traceOut P φm φp .plus t₀) (traceOut P φm φp .minus t₀),
    hpos t₀, fun t ht => hmin ht⟩
theorem exists_sup_both (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ SA SB : ℝ, 0 ≤ SA ∧ 0 ≤ SB ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .plus t u| ≤ SA) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .minus t u| ≤ SB) := by
  have hA : Continuous (fun z : ℝ × ℝ => sideCoeff P .plus z.2 z.1) := continuous_sideCoeff_joint i .plus
  have hB : Continuous (fun z : ℝ × ℝ => sideCoeff P .minus z.2 z.1) := continuous_sideCoeff_joint i .minus
  have hbox : IsCompact (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨SA, hSA⟩ := hbox.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨SB, hSB⟩ := hbox.exists_bound_of_continuousOn hB.continuousOn
  refine ⟨max SA 0, max SB 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro t ht u hu
    have h1 := hSA (u, t) ⟨hu, ht⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · intro t ht u hu
    have h1 := hSB (u, t) ⟨hu, ht⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
theorem H0_lower (i : SecondBarrierInputsSimple P φm φp p₀ E) {SA SB : ℝ}
    (hSA : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .plus t u| ≤ SA)
    (hSB : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P .minus t u| ≤ SB)
    {t p : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T)
    (hp : p ∈ Icc (traceM P φm t) (traceP P φp t)) :
    Diplom.FF (sideCoeff P .plus t) (traceP P φp t) (traceM P φm t) - (SA + SB) * (p - traceM P φm t)
      ≤ Diplom.H0 P.Am P.Ap P.x0 φm φp t p := by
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
  have hsplit : (∫ u in (φp (P.x0 t) t)..p, sideCoeff P .plus t u)
      = (∫ u in (φp (P.x0 t) t)..(φm (P.x0 t) t), sideCoeff P .plus t u)
        + ∫ u in (φm (P.x0 t) t)..p, sideCoeff P .plus t u := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := φp (P.x0 t) t) (b := φm (P.x0 t) t) (c := p)
      (hcP.intervalIntegrable _ _) (hcP.intervalIntegrable _ _)
    exact h.symm
  have hbP : |∫ u in (φm (P.x0 t) t)..p, sideCoeff P .plus t u| ≤ SA * (p - φm (P.x0 t) t) := by
    have hmain : ‖∫ u in (φm (P.x0 t) t)..p, sideCoeff P .plus t u‖ ≤ SA * |p - φm (P.x0 t) t| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := φm (P.x0 t) t) (b := p)
        (C := SA) (f := fun u => sideCoeff P .plus t u) (fun u hu => by
          rw [Real.norm_eq_abs]
          have huI : u ∈ Icc P.stateLo P.stateHi := by
            rw [mem_uIoc] at hu
            rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨hφm.1.trans h1'.le, h2'.trans hmem.2⟩
            · exact ⟨hφm.1.trans (hp.1.trans h1'.le), h2'.trans hφm.2⟩
          exact hSA t ht u huI)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.1] : (0:ℝ) ≤ p - φm (P.x0 t) t)] at hmain
    exact hmain
  have hbM : |∫ u in (φm (P.x0 t) t)..p, sideCoeff P .minus t u| ≤ SB * (p - φm (P.x0 t) t) := by
    have hmain : ‖∫ u in (φm (P.x0 t) t)..p, sideCoeff P .minus t u‖ ≤ SB * |p - φm (P.x0 t) t| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := φm (P.x0 t) t) (b := p)
        (C := SB) (f := fun u => sideCoeff P .minus t u) (fun u hu => by
          rw [Real.norm_eq_abs]
          have huI : u ∈ Icc P.stateLo P.stateHi := by
            rw [mem_uIoc] at hu
            rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨hφm.1.trans h1'.le, h2'.trans hmem.2⟩
            · exact ⟨hφm.1.trans (hp.1.trans h1'.le), h2'.trans hφm.2⟩
          exact hSB t ht u huI)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.1] : (0:ℝ) ≤ p - φm (P.x0 t) t)] at hmain
    exact hmain
  have hbP' : -(SA * (p - φm (P.x0 t) t)) ≤ ∫ u in (φm (P.x0 t) t)..p, sideCoeff P .plus t u := by
    linarith [neg_abs_le (∫ u in (φm (P.x0 t) t)..p, sideCoeff P .plus t u), hbP]
  have hbM' : ∫ u in (φm (P.x0 t) t)..p, sideCoeff P .minus t u ≤ SB * (p - φm (P.x0 t) t) := by
    linarith [le_abs_self (∫ u in (φm (P.x0 t) t)..p, sideCoeff P .minus t u), hbM]
  simp only [Diplom.H0]
  rw [hconP _ _ hφp hmem, hconM _ _ hφm hmem, hsplit, h1, h2]
  rw [show Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) (φm (P.x0 t) t)
      = ∫ u in (φp (P.x0 t) t)..(φm (P.x0 t) t), sideCoeff P .plus t u from rfl]
  linarith [hbP', hbM', hbP, hbM]
theorem exists_gap (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ q : ℝ, 0 < q ∧ ∀ t ∈ Icc (0 : ℝ) P.T, traceM P φm t + q ≤ p₀ t := by
  obtain ⟨g, hg, hgle⟩ := exists_gmin i
  obtain ⟨SA, SB, hSA0, hSB0, hbA, hbB⟩ := exists_sup_both i
  have hS0 : (0:ℝ) ≤ SA + SB := by linarith
  refine ⟨g / (2 * (SA + SB + 1)), by positivity, ?_⟩
  intro t ht
  by_contra hcon
  have hcon' : p₀ t < traceM P φm t + g / (2 * (SA + SB + 1)) := not_le.mp hcon
  have hp₀ := i.tr.in_interval t
  have hmem : p₀ t ∈ Icc (traceM P φm t) (traceP P φp t) := ⟨hp₀.1.le, hp₀.2.le⟩
  have hlow := H0_lower i hbA hbB ht hmem
  have hroot : Diplom.H0 P.Am P.Ap P.x0 φm φp t (p₀ t) = 0 := i.tr.root t
  have hd : p₀ t - traceM P φm t < g / (2 * (SA + SB + 1)) := by linarith [hcon']
  have hprod : (SA + SB) * (p₀ t - traceM P φm t) ≤ (SA + SB) * (g / (2 * (SA + SB + 1))) :=
    mul_le_mul_of_nonneg_left hd.le hS0
  have hlt : (SA + SB) * (g / (2 * (SA + SB + 1))) ≤ g / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [hg, hS0]
  have hpos : g ≤ Diplom.FF (sideCoeff P .plus t) (traceP P φp t) (traceM P φm t) := by
    rw [traceP_eq, traceM_eq]
    exact hgle t ht
  rw [hroot] at hlow
  linarith
end Rev128SecondOrderBarrier
