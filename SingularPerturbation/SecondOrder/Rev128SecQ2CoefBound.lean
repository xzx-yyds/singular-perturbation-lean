import SingularPerturbation.SecondOrder.Rev128SecQ2JetCalc

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
theorem add_zsmul_boxShift (p : (ℝ × ℝ × ℝ) × ℝ) (m : ℤ) :
    p + m • boxShift P.T
      = ((p.1.1, (p.1.2.1, p.1.2.2 + ((m : ℝ) * P.T))), p.2) := by
  obtain ⟨⟨u, x, t⟩, e⟩ := p
  simp only [boxShift, Prod.mk_add_mk, Prod.smul_mk, zsmul_eq_mul, mul_zero, add_zero, mul_comm]
theorem coefBox_add_nsmul_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (n : ℕ)
    (p : (ℝ × ℝ × ℝ) × ℝ) :
    p + n • boxShift P.T ∈ coefBox P E side ↔ p ∈ coefBox P E side := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, ← add_assoc, coefBox_shift_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) (side := side) i]
      exact ih
theorem fullA_add_nsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) (n : ℕ) :
    ∀ p ∈ coefBox P E side,
      full (sideA P side) (p + n • boxShift P.T) = full (sideA P side) p := by
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
      intro p hp
      rw [succ_nsmul, ← add_assoc]
      have hmem := (coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) i n p).mpr hp
      rw [fullA_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i _ hmem]
      exact ih p hp
theorem fullF_add_nsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) (n : ℕ) :
    ∀ p ∈ coefBox P E side,
      full (sideF P side) (p + n • boxShift P.T) = full (sideF P side) p := by
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
      intro p hp
      rw [succ_nsmul, ← add_assoc]
      have hmem := (coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) i n p).mpr hp
      rw [fullF_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i _ hmem]
      exact ih p hp
theorem x0_add_zsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) (m : ℤ) (t : ℝ) :
    P.x0 (t + (m : ℝ) * P.T) = P.x0 t := by
  have hper : Function.Periodic P.x0 P.T := i.toInputs.h.geometry.interface_periodic
  exact hper.int_mul m t
theorem coefBox_add_zsmul_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (m : ℤ)
    (p : (ℝ × ℝ × ℝ) × ℝ) :
    p + m • boxShift P.T ∈ coefBox P E side ↔ p ∈ coefBox P E side := by
  rcases le_total 0 m with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) i k p
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    subst hk
    have hneg : (-(k : ℤ)) • (boxShift P.T) = -((k : ℕ) • boxShift P.T) := by
      rw [neg_zsmul, natCast_zsmul]
    rw [hneg]
    have hmem := coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) i k (p + -((k : ℕ) • boxShift P.T))
    rw [add_assoc, neg_add_cancel, add_zero] at hmem
    exact hmem.symm
theorem fullA_add_zsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) (m : ℤ) :
    ∀ p ∈ coefBox P E side, full (sideA P side) (p + m • boxShift P.T) = full (sideA P side) p := by
  rcases le_total 0 m with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using fullA_add_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    subst hk
    have hneg : (-(k : ℤ)) • (boxShift P.T) = -((k : ℕ) • boxShift P.T) := by
      rw [neg_zsmul, natCast_zsmul]
    rw [hneg]
    intro p hp
    have hmem : p + -((k : ℕ) • boxShift P.T) ∈ coefBox P E side := by
      have h := coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) i k (p + -((k : ℕ) • boxShift P.T))
      rw [add_assoc, neg_add_cancel, add_zero] at h
      exact h.mp hp
    have h2 := fullA_add_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i k
      (p + -((k : ℕ) • boxShift P.T)) hmem
    rw [add_assoc, neg_add_cancel, add_zero] at h2
    exact h2.symm
theorem fullF_add_zsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) (m : ℤ) :
    ∀ p ∈ coefBox P E side, full (sideF P side) (p + m • boxShift P.T) = full (sideF P side) p := by
  rcases le_total 0 m with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using fullF_add_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    subst hk
    have hneg : (-(k : ℤ)) • (boxShift P.T) = -((k : ℕ) • boxShift P.T) := by
      rw [neg_zsmul, natCast_zsmul]
    rw [hneg]
    intro p hp
    have hmem : p + -((k : ℕ) • boxShift P.T) ∈ coefBox P E side := by
      have h := coefBox_add_nsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) i k (p + -((k : ℕ) • boxShift P.T))
      rw [add_assoc, neg_add_cancel, add_zero] at h
      exact h.mp hp
    have h2 := fullF_add_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i k
      (p + -((k : ℕ) • boxShift P.T)) hmem
    rw [add_assoc, neg_add_cancel, add_zero] at h2
    exact h2.symm
theorem fderivWithin_shift {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {a : (ℝ × ℝ × ℝ) × ℝ}
    (ha : ∀ p : (ℝ × ℝ × ℝ) × ℝ, p + a ∈ coefBox P E side ↔ p ∈ coefBox P E side)
    (hf : ∀ p ∈ coefBox P E side, G (p + a) = G p) :
    ∀ p ∈ coefBox P E side,
      fderivWithin ℝ G (coefBox P E side) (p + a) = fderivWithin ℝ G (coefBox P E side) p := by
  intro p hp
  refine ContinuousLinearMap.ext (fun v => ?_)
  exact direction_shift ha hf v p hp
theorem direction_add_zsmul (i : SecondBarrierInputsSimple P φm φp p₀ E) {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hG : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (v : (ℝ × ℝ × ℝ) × ℝ) (m : ℤ) :
    ∀ p ∈ coefBox P E side,
      direction (coefBox P E side) G v (p + m • boxShift P.T)
        = direction (coefBox P E side) G v p :=
  direction_shift (coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i m) (hG m) v
theorem exists_shift_reduction (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ coefBox P E side) :
    ∃ m : ℤ, ∃ q : (ℝ × ℝ × ℝ) × ℝ, q ∈ boxStrip P E P.T side ∧ p = q + m • boxShift P.T := by
  obtain ⟨⟨u, x, t⟩, e⟩ := p
  have hT := i.toInputs.h.geometry.period_pos
  have hmem : t - toIcoDiv (p := P.T) hT 0 t • P.T ∈ Ico (0 : ℝ) P.T := by
    simpa using sub_toIcoDiv_zsmul_mem_Ico (p := P.T) hT 0 t
  set m : ℤ := toIcoDiv (p := P.T) hT 0 t with hm
  have hmemn : t - (m : ℝ) * P.T ∈ Ico (0 : ℝ) P.T := by
    rw [hm]; simpa only [zsmul_eq_mul] using hmem
  have hx0 : P.x0 (t - ((m : ℝ) * P.T)) = P.x0 t := by
    have harg : t - ((m : ℝ) * P.T) = t + (((-m : ℤ)) : ℝ) * P.T := by
      push_cast; ring
    rw [harg]
    exact x0_add_zsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i (-m) t
  refine ⟨m, ((u, (x, t - ((m : ℝ) * P.T))), e), ?_, ?_⟩
  · refine ⟨⟨hp.1.1, ⟨?_, ⟨hmemn.1, hmemn.2.le⟩⟩⟩, hp.2⟩
    cases side with
    | minus => exact ⟨hp.1.2.1, hx0 ▸ hp.1.2.2⟩
    | plus => exact ⟨hx0 ▸ hp.1.2.1, hp.1.2.2⟩
  · rw [add_zsmul_boxShift]
    simp
theorem exists_global_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (hcont : ContinuousOn G (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ coefBox P E side, |G p| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hK : IsCompact (boxStrip P E P.T side) := isCompact_boxStrip (P := P) (E := E) (side := side) i P.T
  have hsub : boxStrip P E P.T side ⊆ coefBox P E side := boxStrip_subset_coefBox P.T side
  have hne : (boxStrip P E P.T side).Nonempty := boxStrip_nonempty i hT.le side
  have hcont' : ContinuousOn (fun p => |G p|) (boxStrip P E P.T side) := (hcont.mono hsub).abs
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn hne hcont'
  refine ⟨|G p₁|, abs_nonneg _, fun p hp => ?_⟩
  obtain ⟨m, q, hqmem, rfl⟩ := exists_shift_reduction (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) (side := side) i hp
  have hqcoef : q ∈ coefBox P E side := hsub hqmem
  rw [hshift m q hqcoef]
  exact hmax hqmem
theorem exists_global_fderiv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (hG : ContDiffOn ℝ 1 G (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ coefBox P E side, ‖fderivWithin ℝ G (coefBox P E side) p‖ ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have huc := uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i
  have hK : IsCompact (boxStrip P E P.T side) := isCompact_boxStrip (P := P) (E := E) (side := side) i P.T
  have hsub : boxStrip P E P.T side ⊆ coefBox P E side := boxStrip_subset_coefBox P.T side
  have hne : (boxStrip P E P.T side).Nonempty := boxStrip_nonempty i hT.le side
  have hcont : ContinuousOn (fun p => ‖fderivWithin ℝ G (coefBox P E side) p‖)
      (boxStrip P E P.T side) :=
    ((hG.continuousOn_fderivWithin huc le_rfl).mono hsub).norm
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨‖fderivWithin ℝ G (coefBox P E side) p₁‖, norm_nonneg _, fun p hp => ?_⟩
  obtain ⟨m, q, hqmem, rfl⟩ := exists_shift_reduction (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) (side := side) i hp
  have hqcoef : q ∈ coefBox P E side := hsub hqmem
  have hCLM := fderivWithin_shift (P := P) (E := E) (side := side) (G := G) (a := m • boxShift P.T)
    (fun r => coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) i m r) (hshift m) q hqcoef
  rw [hCLM]
  exact hmax hqmem
end Rev128SecondOrderBarrier
