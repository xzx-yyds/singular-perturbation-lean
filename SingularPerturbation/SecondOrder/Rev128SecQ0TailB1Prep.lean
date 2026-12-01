import SingularPerturbation.SecondOrder.Rev128SecP0C3
import SingularPerturbation.SecondOrder.Rev128SecQ0Smooth
import SingularPerturbation.SecondOrder.Rev128SecQ0TailB0

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem fderivWithin_prod_apply_zero_one {F : ℝ × ℝ → ℝ} {s S : Set ℝ} {y t : ℝ}
    (_hy : y ∈ s) (_ht : t ∈ S) (hU : UniqueDiffWithinAt ℝ S t)
    (hd : DifferentiableWithinAt ℝ F (s ×ˢ S) (y, t)) :
    derivWithin (fun t' => F (y, t')) S t
      = fderivWithin ℝ F (s ×ˢ S) (y, t) (0, 1) := by
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ S) (y, t)) (s ×ˢ S) (y, t) :=
    hd.hasFDerivWithinAt
  have hi : HasDerivWithinAt (fun t' : ℝ => (y, t')) ((0 : ℝ), (1 : ℝ)) S t :=
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := t) (f := fun t' : ℝ => (y, t')) hi
    (fun t' _ht' => (⟨_hy, _ht'⟩ : (y, t') ∈ s ×ˢ S))
  simpa only [Function.comp_def] using hc.derivWithin hU
theorem coefPair_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPair P side (u, t + P.T) = coefPair P side (u, t) := by
  simp only [coefPair]
  exact sideA_periodic i side hu t
noncomputable def coefPairT (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPair P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (0, 1)
theorem coefPairT_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairT P side (u, t) = deriv (fun s => coefPair P side (u, s)) t := by
  have hd : DifferentiableWithinAt ℝ (coefPair P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPair_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  have h := fderivWithin_prod_apply_zero_one (s := Icc P.stateLo P.stateHi)
    (S := (univ : Set ℝ)) hu (mem_univ t) uniqueDiffWithinAt_univ hd
  rw [derivWithin_univ] at h
  exact h.symm
theorem coefPairT_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (coefPairT P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 2
      (fderivWithin ℝ (coefPair P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (coefPair_contDiffOn i side).fderivWithin hU (by norm_num)
  have hc : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairT_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairT P side (u, t + P.T) = coefPairT P side (u, t) := by
  rw [coefPairT_eq_deriv i side hu (t := t + P.T), coefPairT_eq_deriv i side hu (t := t)]
  exact periodic_deriv (f := fun s => coefPair P side (u, s))
    (fun s => coefPair_periodic i side hu s) t
theorem exists_coef_t_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairT P side (u, t)| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairT P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairT_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [periodic_reduce (f := fun s => coefPairT P side (u, s))
    (fun s => coefPairT_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem exists_outer_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv (fun s => outer φm φp side (P.x0 s) s) t| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have h3 := outer_trace_contDiff i side
  have hcont : Continuous (deriv (fun s => outer φm φp side (P.x0 s) s)) :=
    ContDiff.continuous_deriv h3 (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hper : Function.Periodic (fun s => outer φm φp side (P.x0 s) s) P.T :=
    outer_trace_periodic i side
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rw [periodic_reduce (f := deriv (fun s => outer φm φp side (P.x0 s) s))
    (periodic_deriv hper) t]
  exact (hM _ (periodic_offset_mem hT t)).trans (le_max_left _ _)
theorem muTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (fun t => muSide P φm φp E side (P.x0 t) t) P.T := by
  intro t
  show muSide P φm φp E side (P.x0 (t + P.T)) (t + P.T) = muSide P φm φp E side (P.x0 t) t
  have hx : P.x0 (t + P.T) = P.x0 t := i.toInputs.h.geometry.interface_periodic t
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side
    · exact interface_mem_left i t
    · exact interface_mem_right i t
  rw [hx]
  exact mu_periodic i side (P.x0 t) t hmem
theorem exists_muTrace_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have h1 := muTrace_contDiff i side
  have hcont : Continuous (deriv (fun s => muSide P φm φp E side (P.x0 s) s)) :=
    ContDiff.continuous_deriv h1 (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rw [periodic_reduce (f := deriv (fun s => muSide P φm φp E side (P.x0 s) s))
    (periodic_deriv (muTrace_periodic i side)) t]
  exact (hM _ (periodic_offset_mem hT t)).trans (le_max_left _ _)
theorem exists_phase_t_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u
          * deriv (fun s => outer φm φp side (P.x0 s) s) t
        + coefPairT P side (u, t)| ≤ M := by
  obtain ⟨M1, hM1, h1⟩ := exists_coef_deriv_bound i side
  obtain ⟨M2, hM2, h2⟩ := exists_outer_deriv_bound i side
  obtain ⟨M3, hM3, h3⟩ := exists_coef_t_bound i side
  refine ⟨M1 * M2 + M3, by positivity, fun t u hu => ?_⟩
  have hb1 := h1 t u hu
  have hb2 := h2 t
  have hb3 := h3 t u hu
  calc |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u
        * deriv (fun s => outer φm φp side (P.x0 s) s) t + coefPairT P side (u, t)|
      ≤ |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u
          * deriv (fun s => outer φm φp side (P.x0 s) s) t| + |coefPairT P side (u, t)| :=
        abs_add_le _ _
    _ = |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u|
          * |deriv (fun s => outer φm φp side (P.x0 s) s) t| + |coefPairT P side (u, t)| := by
        rw [abs_mul]
    _ ≤ M1 * M2 + M3 := by
        gcongr
theorem familyJet_q0_zero_t_one (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (a : ℕ) (ξ t p : ℝ)
    (hV : HasDerivAt
      (fun s => iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
        (layerDomain side) ξ)
      (familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) t) :
    familyJet (layerDomain side) (q0cand P φm φp E side) a 1 0 ξ t p
      = - deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p
        - muSide P φm φp E side (P.x0 t) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p := by
  have hmu : HasDerivAt (fun s => muSide P φm φp E side (P.x0 s) s)
      (deriv (fun s => muSide P φm φp E side (P.x0 s) s) t) t :=
    ((muTrace_contDiff i side).differentiable (by norm_num) t).hasDerivAt
  have hinner : (fun s => iteratedDerivWithin a
        (fun y => q0cand P φm φp E side y s p) (layerDomain side) ξ)
      = fun s => - (muSide P φm φp E side (P.x0 s) s
          * iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
              (layerDomain side) ξ) := by
    funext s
    have hfun : (fun y => q0cand P φm φp E side y s p)
        = fun y => - muSide P φm φp E side (P.x0 s) s
            * familyP (Q0cand P φm φp side) y s p := by
      funext y
      rfl
    rw [hfun, iteratedDerivWithin_const_mul_field, neg_mul]
  have hneg : HasDerivAt (fun s => - (muSide P φm φp E side (P.x0 s) s
        * iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
            (layerDomain side) ξ))
      (- (deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
            * iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y t p)
                (layerDomain side) ξ
          + muSide P φm φp E side (P.x0 t) t
            * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p)) t :=
    (hmu.mul hV).neg
  have hq0jet : familyJet (layerDomain side) (q0cand P φm φp E side) a 1 0 ξ t p
      = deriv (fun s => iteratedDerivWithin a
          (fun y => q0cand P φm φp E side y s p) (layerDomain side) ξ) t := by
    simp only [familyJet, iteratedDeriv_zero, iteratedDeriv_one]
  have hvjet : familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p
      = iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y t p)
          (layerDomain side) ξ := by
    simp only [familyJet, iteratedDeriv_zero]
  rw [hq0jet, hinner, hneg.deriv, hvjet]
  ring
theorem exists_q0cand_tail_b1 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {r C κ Nμ : ℝ} (hNn : 0 ≤ Nμ)
    (hmu : ∀ side (t : ℝ), |muSide P φm φp E side (P.x0 t) t| ≤ Nμ)
    (hmun : ∀ side (t : ℝ),
      |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t| ≤ Nμ)
    (hvb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
          ≤ C * Real.exp (-κ * |ξ|))
    (hvtb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
          ≤ C * Real.exp (-κ * |ξ|))
    (hvtd : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        HasDerivAt
          (fun s => iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
            (layerDomain side) ξ)
          (familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) t) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ,
      ξ ∈ layerDomain side → |p - p₀ t| < r →
        |familyJet (layerDomain side) (q0cand P φm φp E side) a 1 0 ξ t p|
          ≤ Cf * Real.exp (-κ * |ξ|) := by
  refine ⟨max (Nμ * C + Nμ * C) 1, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro side a ha ξ t p hξ hp
  have hsplit := familyJet_q0_zero_t_one i side a ξ t p (hvtd side a ha ξ t p hξ hp)
  have hb0 := hvb side a ha ξ t p hξ hp
  have hb1 := hvtb side a ha ξ t p hξ hp
  have hmu0 := hmu side t
  have hmu1 := hmun side t
  have hexp : 0 < Real.exp (-κ * |ξ|) := Real.exp_pos _
  have h1 : |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
      * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
      ≤ (Nμ * C) * Real.exp (-κ * |ξ|) := by
    rw [abs_mul]
    calc |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t|
          * |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
        ≤ Nμ * (C * Real.exp (-κ * |ξ|)) :=
          mul_le_mul hmu1 hb0 (abs_nonneg _) hNn
      _ = (Nμ * C) * Real.exp (-κ * |ξ|) := by ring
  have h2 : |muSide P φm φp E side (P.x0 t) t
      * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
      ≤ (Nμ * C) * Real.exp (-κ * |ξ|) := by
    rw [abs_mul]
    calc |muSide P φm φp E side (P.x0 t) t|
          * |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
        ≤ Nμ * (C * Real.exp (-κ * |ξ|)) :=
          mul_le_mul hmu0 hb1 (abs_nonneg _) hNn
      _ = (Nμ * C) * Real.exp (-κ * |ξ|) := by ring
  rw [hsplit]
  have hsum : (-deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p
        - muSide P φm φp E side (P.x0 t) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p)
      = -(deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p
        + muSide P φm φp E side (P.x0 t) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) := by
    ring
  rw [hsum, abs_neg]
  calc |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p
        + muSide P φm φp E side (P.x0 t) t
          * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
      ≤ |deriv (fun s => muSide P φm φp E side (P.x0 s) s) t
            * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
          + |muSide P φm φp E side (P.x0 t) t
            * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p| :=
        abs_add_le _ _
    _ ≤ (Nμ * C) * Real.exp (-κ * |ξ|) + (Nμ * C) * Real.exp (-κ * |ξ|) :=
        add_le_add h1 h2
    _ = (Nμ * C + Nμ * C) * Real.exp (-κ * |ξ|) := by ring
    _ ≤ max (Nμ * C + Nμ * C) 1 * Real.exp (-κ * |ξ|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hexp.le
theorem exists_q0cand_tail_b1_of_jets (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {r C κ : ℝ}
    (hvb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
          ≤ C * Real.exp (-κ * |ξ|))
    (hvtb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
          ≤ C * Real.exp (-κ * |ξ|))
    (hvtd : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
        HasDerivAt
          (fun s => iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
            (layerDomain side) ξ)
          (familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) t) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ,
      ξ ∈ layerDomain side → |p - p₀ t| < r →
        |familyJet (layerDomain side) (q0cand P φm φp E side) a 1 0 ξ t p|
          ≤ Cf * Real.exp (-κ * |ξ|) := by
  obtain ⟨Mm, hMm0, hMm⟩ := exists_mu_bound i .minus
  obtain ⟨Mp, hMp0, hMp⟩ := exists_mu_bound i .plus
  obtain ⟨Nm, hNm0, hNm⟩ := exists_muTrace_deriv_bound i .minus
  obtain ⟨Np, hNp0, hNp⟩ := exists_muTrace_deriv_bound i .plus
  refine exists_q0cand_tail_b1 i
    (Nμ := max (max Mm Mp) (max Nm Np)) (le_trans (le_trans hMm0 (le_max_left _ _))
      (le_max_left _ _)) ?_ ?_ hvb hvtb hvtd
  · intro side t
    cases side
    · exact (hMm _ _ (interface_mem_left i t)).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hMp _ _ (interface_mem_right i t)).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · intro side t
    cases side
    · exact (hNm t).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hNp t).trans (le_trans (le_max_right _ _) (le_max_right _ _))
end Rev128SecondOrderBarrier
