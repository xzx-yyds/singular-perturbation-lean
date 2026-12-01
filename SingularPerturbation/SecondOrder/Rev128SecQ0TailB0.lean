import SingularPerturbation.SecondOrder.Rev128SecCoeffC3
import SingularPerturbation.SecondOrder.Rev128SecMuPos
import SingularPerturbation.SecondOrder.Rev128SecQ0JetId

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem fderivWithin_prod_apply_one_zero {F : ℝ × ℝ → ℝ} {s S : Set ℝ} {y t : ℝ}
    (_hy : y ∈ s) (ht : t ∈ S) (hU : UniqueDiffWithinAt ℝ s y)
    (hd : DifferentiableWithinAt ℝ F (s ×ˢ S) (y, t)) :
    derivWithin (fun y' => F (y', t)) s y
      = fderivWithin ℝ F (s ×ˢ S) (y, t) (1, 0) := by
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ S) (y, t)) (s ×ˢ S) (y, t) :=
    hd.hasFDerivWithinAt
  have hi : HasDerivWithinAt (fun y' : ℝ => (y', t)) ((1 : ℝ), (0 : ℝ)) s y :=
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y t)).hasDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := y) (f := fun y' : ℝ => (y', t)) hi
    (fun y' hy' => (⟨hy', ht⟩ : (y', t) ∈ s ×ˢ S))
  simpa only [Function.comp_def] using hc.derivWithin hU
noncomputable def coefPair (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => sideA P side z.1 (P.x0 z.2) z.2 0
theorem coefPair_eq_sideCoeff (P : EquationData) (side : Side) {u t : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi) : coefPair P side (u, t) = sideCoeff P side t u := by
  cases side <;>
    simp only [coefPair, sideA, sideCoeff, sideSlice, clampState_eq P hu]
theorem coefPair_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (coefPair P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  refine (sideCoeff_contDiffOn_closed i side).congr ?_
  rintro ⟨u, t⟩ ⟨hu, -⟩
  exact coefPair_eq_sideCoeff P side hu
theorem uniqueDiffOn_coefStrip (i : SecondBarrierInputsSimple P φm φp p₀ E) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) : UniqueDiffOn ℝ (Icc P.stateLo P.stateHi ×ˢ S) :=
  (uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod hS
noncomputable def coefPairU (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPair P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (1, 0)
noncomputable def coefPairUU (P : EquationData) (side : Side) : ℝ × ℝ → ℝ :=
  fun z => fderivWithin ℝ (coefPairU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z (1, 0)
theorem coefPairU_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (coefPairU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 2
      (fderivWithin ℝ (coefPair P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (coefPair_contDiffOn i side).fderivWithin hU (by norm_num)
  have hc : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairUU_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (coefPairUU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hU := uniqueDiffOn_coefStrip i (univ : Set ℝ) uniqueDiffOn_univ
  have hd : ContDiffOn ℝ 1
      (fderivWithin ℝ (coefPairU P side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (coefPairU_contDiffOn i side).fderivWithin hU (by norm_num)
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := contDiffOn_const
  exact hd.clm_apply hc
theorem coefPairU_eq_derivWithin (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairU P side (u, t)
      = derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u := by
  have hU : UniqueDiffWithinAt ℝ (Icc P.stateLo P.stateHi) u :=
    (uniqueDiffOn_Icc (stateLo_lt_stateHi i)) u hu
  have hd : DifferentiableWithinAt ℝ (coefPair P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPair_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  have h := fderivWithin_prod_apply_one_zero (S := (univ : Set ℝ)) (s := Icc P.stateLo P.stateHi)
    hu (mem_univ t) hU hd
  simpa only [coefPairU, coefPair] using h.symm
theorem coefPairUU_eq_derivWithin (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairUU P side (u, t)
      = derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u := by
  have hU : UniqueDiffWithinAt ℝ (Icc P.stateLo P.stateHi) u :=
    (uniqueDiffOn_Icc (stateLo_lt_stateHi i)) u hu
  have hd : DifferentiableWithinAt ℝ (coefPairU P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPairU_contDiffOn i side).differentiableOn (by norm_num) _ ⟨hu, mem_univ t⟩
  have h := fderivWithin_prod_apply_one_zero (S := (univ : Set ℝ)) (s := Icc P.stateLo P.stateHi)
    hu (mem_univ t) hU hd
  have hEq : derivWithin (fun y => coefPairU P side (y, t)) (Icc P.stateLo P.stateHi) u
      = derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u :=
    derivWithin_congr (fun y hy => coefPairU_eq_derivWithin i side hy t)
      (coefPairU_eq_derivWithin i side hu t)
  have hval : coefPairUU P side (u, t)
      = (fderivWithin ℝ (coefPairU P side)
          (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t)) (1, 0) := rfl
  rw [hval, ← h, hEq]
theorem sideA_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    sideA P side u (P.x0 (t + P.T)) (t + P.T) 0 = sideA P side u (P.x0 t) t 0 := by
  cases side
  · exact sliceA_periodic i .minus (y := u) hu t
  · have hmem : (-u) ∈ sideIv P .plus := by
      simp only [sideIv]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := sliceA_periodic i .plus (y := -u) hmem t
    simp only [sliceA, neg_neg] at h
    exact neg_inj.mp h
theorem coefPairU_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairU P side (u, t + P.T) = coefPairU P side (u, t) := by
  rw [coefPairU_eq_derivWithin i side hu (t := t + P.T),
    coefPairU_eq_derivWithin i side hu (t := t)]
  exact derivWithin_congr (fun y hy => sideA_periodic i side hy t)
    (sideA_periodic i side hu t)
theorem coefPairUU_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    coefPairUU P side (u, t + P.T) = coefPairUU P side (u, t) := by
  rw [coefPairUU_eq_derivWithin i side hu (t := t + P.T),
    coefPairUU_eq_derivWithin i side hu (t := t)]
  exact derivWithin_congr
    (fun y hy => derivWithin_congr (fun z hz => sideA_periodic i side hz t)
      (sideA_periodic i side hy t))
    (derivWithin_congr (fun z hz => sideA_periodic i side hz t)
      (sideA_periodic i side hu t))
theorem periodic_reduce {f : ℝ → ℝ} (hf : Function.Periodic f P.T) (t : ℝ) :
    f t = f (t - ⌊t / P.T⌋ * P.T) := by
  have key := hf.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  rw [show t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t from by ring] at key
  exact key
theorem periodic_offset_mem (hT : 0 < P.T) (t : ℝ) :
    t - ⌊t / P.T⌋ * P.T ∈ Icc (0 : ℝ) P.T := by
  have h1 : (⌊t / P.T⌋ : ℝ) ≤ t / P.T := Int.floor_le _
  have h2 : t / P.T < ⌊t / P.T⌋ + 1 := Int.lt_floor_add_one _
  constructor
  · have h1' : (⌊t / P.T⌋ : ℝ) * P.T ≤ t := by
      rw [le_div_iff₀ hT] at h1; linarith
    linarith
  · have h2' : t < ((⌊t / P.T⌋ : ℝ) + 1) * P.T := by
      rw [div_lt_iff₀ hT] at h2; linarith
    nlinarith
theorem exists_coef_value_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |sideA P side u (P.x0 t) t 0| ≤ M := by
  obtain ⟨A, hA0, hA⟩ := exists_sliceA_bound i side
  refine ⟨A, hA0, fun t u hu => ?_⟩
  cases side
  · exact hA t u hu
  · have hmem : (-u) ∈ sideIv P .plus := by
      simp only [sideIv]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := hA t (-u) hmem
    simp only [sliceA, neg_neg, abs_neg] at h
    exact h
theorem exists_coef_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairU P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairU_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [← coefPairU_eq_derivWithin i side hu (t := t)]
  rw [periodic_reduce (f := fun s => coefPairU P side (u, s))
    (fun s => coefPairU_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem exists_coef_deriv2_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (coefPairUU P side)
      (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
    (coefPairUU_contDiffOn i side).continuousOn.mono (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hu, mem_univ t⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t u hu => ?_⟩
  rw [← coefPairUU_eq_derivWithin i side hu (t := t)]
  rw [periodic_reduce (f := fun s => coefPairUU P side (u, s))
    (fun s => coefPairUU_periodic i side hu s) t]
  exact (hM _ ⟨hu, periodic_offset_mem hT t⟩).trans (le_max_left _ _)
theorem Q0cand_minus_eq_Qloc (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hr : r ≤ min (q / 2) (q' / 2)) {ξ t p : ℝ} (hp : |p - p₀ t| < r) :
    Q0cand P φm φp .minus ξ t p = Qloc P φm φp q q' .minus ξ t p :=
  (Qcl_eq_Q0cand i hq hq' hgap hr .minus hp).symm
theorem Q0cand_plus_eq_neg_Qloc (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hr : r ≤ min (q / 2) (q' / 2)) {ξ t p : ℝ} (hp : |p - p₀ t| < r) :
    Q0cand P φm φp .plus ξ t p = - Qloc P φm φp q q' .plus (-ξ) t p := by
  rw [← Qcl_eq_Q0cand i hq hq' hgap hr .plus hp]
  rfl
theorem ratio_mono {c κ : ℝ} (hκc : κ ≤ c) {side : Side} {t u : ℝ}
    (h : c * (u - phiTrace P φm φp side t)
      ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u)
    (h1 : phiTrace P φm φp side t < u) :
    κ * (u - phiTrace P φm φp side t)
      ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u := by
  have hnn : 0 ≤ u - phiTrace P φm φp side t := by linarith
  nlinarith [h, hnn]
theorem exists_Q0cand_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min (q / 2) (q' / 2) →
          |Q0cand P φm φp side ξ t p| ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨cm, hcm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨cp, hcp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  set κ : ℝ := min cm cp with hκdef
  have hκ0 : 0 < κ := lt_min hcm hcp
  have hκm : κ ≤ cm := min_le_left _ _
  have hκp : κ ≤ cp := min_le_right _ _
  have hratioM : ∀ t (u : ℝ), phiTrace P φm φp .minus t < u →
      u ≤ pmTrace P φm φp .minus t →
      κ * (u - phiTrace P φm φp .minus t)
        ≤ Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t) u :=
    fun t u h1 h2 => ratio_mono hκm (hrm t u h1 h2) h1
  have hratioP : ∀ t (u : ℝ), phiTrace P φm φp .plus t < u →
      u ≤ pmTrace P φm φp .plus t →
      κ * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u :=
    fun t u h1 h2 => ratio_mono hκp (hrp t u h1 h2) h1
  have hL : 0 < P.stateHi - P.stateLo := sub_pos.mpr (stateLo_lt_stateHi i)
  refine ⟨P.stateHi - P.stateLo, κ, hL, hκ0, fun side t ξ p hξ hp => ?_⟩
  cases side
  · have hξ' : ξ ≤ 0 := hξ
    rw [Q0cand_minus_eq_Qloc i hq hq' hgap le_rfl hp]
    have habs : |ξ| = -ξ := abs_of_nonpos hξ'
    have hexp : -κ * |ξ| = κ * ξ := by rw [habs]; ring
    rw [hexp]
    exact Qloc_tail_of i .minus hκ0 hratioM hq hq' hgap t ξ p hξ'
  · have hξ0 : (0 : ℝ) ≤ ξ := hξ
    have hξ' : -ξ ≤ 0 := by linarith
    rw [Q0cand_plus_eq_neg_Qloc i hq hq' hgap le_rfl hp, abs_neg]
    have habs : |ξ| = ξ := abs_of_nonneg hξ
    have hexp : -κ * |ξ| = κ * (-ξ) := by rw [habs]; ring
    rw [hexp]
    exact Qloc_tail_of i .plus hκ0 hratioP hq hq' hgap t (-ξ) p hξ'
theorem exists_Q0cand_deriv_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min (q / 2) (q' / 2) →
          |deriv (fun y => Q0cand P φm φp side y t p) ξ| ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨cm, hcm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨cp, hcp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  obtain ⟨Cm, hCm, hboundM⟩ := Qloc_deriv_tail_of i .minus hcm hrm hq hq' hgap
  obtain ⟨Cp, hCp, hboundP⟩ := Qloc_deriv_tail_of i .plus hcp hrp hq hq' hgap
  refine ⟨max Cm Cp, min cm cp, lt_of_lt_of_le hCm (le_max_left _ _), lt_min hcm hcp,
    fun side t ξ p hξ hp => ?_⟩
  have hκm : min cm cp ≤ cm := min_le_left _ _
  have hκp : min cm cp ≤ cp := min_le_right _ _
  cases side
  · have hξ' : ξ ≤ 0 := hξ
    have hfun : (fun y => Q0cand P φm φp .minus y t p)
        = fun y => Qloc P φm φp q q' .minus y t p := by
      funext y
      exact Q0cand_minus_eq_Qloc i hq hq' hgap le_rfl hp
    rw [hfun]
    have habs : |ξ| = -ξ := abs_of_nonpos hξ'
    have hexp : cm * ξ ≤ -(min cm cp) * |ξ| := by
      rw [habs]; nlinarith [min_le_left cm cp]
    refine (hboundM t ξ p hξ').trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le ((le_of_lt hCm).trans (le_max_left _ _)))
  · have hξ0 : (0 : ℝ) ≤ ξ := hξ
    have hξ' : -ξ ≤ 0 := by linarith
    have hfun : (fun y => Q0cand P φm φp .plus y t p)
        = fun y => - Qloc P φm φp q q' .plus (-y) t p := by
      funext y
      exact Q0cand_plus_eq_neg_Qloc i hq hq' hgap le_rfl hp
    have hGd : HasDerivAt (fun y => Qloc P φm φp q q' .plus y t p)
        (deriv (fun y => Qloc P φm φp q q' .plus y t p) (-ξ)) (-ξ) :=
      ((Qloc_ode i hq hq' hgap .plus (ξ := -ξ) (t := t) (p := p) hξ').differentiableAt).hasDerivAt
    have hnc := hasDerivAt_neg_comp_neg hGd
    have hderivEq : deriv (fun y => - Qloc P φm φp q q' .plus (-y) t p) ξ
        = deriv (fun y => Qloc P φm φp q q' .plus y t p) (-ξ) := by
      simpa only [Function.comp_def] using hnc.deriv
    rw [hfun, hderivEq]
    have habs : |ξ| = ξ := abs_of_nonneg hξ
    have hexp : cp * (-ξ) ≤ -(min cm cp) * |ξ| := by
      rw [habs]; nlinarith [min_le_right cm cp]
    refine (hboundP t (-ξ) p hξ').trans (mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le ((le_of_lt hCp).trans (le_max_right _ _)))
theorem Phi_ge_of_Q0cand (i : SecondBarrierInputsSimple P φm φp p₀ E) {d r : ℝ}
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p)
    (side : Side) (t : ℝ) {p : ℝ} (hp : |p - p₀ t| < r)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    d ≤ Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p := by
  have h := hPhi side t p hp
  cases side
  · simp only [layerDomain, outer] at h ⊢
    rw [familyXi_Q0cand_minus i t ⟨hlo, hhi⟩ (ξ := 0) (le_refl (0 : ℝ))] at h
    have harg : φm (P.x0 t) t + Q0cand P φm φp .minus 0 t p = p := by
      rw [Q0cand_boundary i .minus t p hlo hhi]
      show φm (P.x0 t) t + (p - φm (P.x0 t) t) = p
      ring
    simpa only [harg] using h
  · simp only [layerDomain, outer] at h ⊢
    rw [familyXi_zero_plus i (t := t) (p := p) ⟨hlo, hhi⟩] at h
    exact h
theorem outer_mem_range (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
  cases side
  · exact rangeM i t
  · exact rangeP i t
theorem sideCoeff_abs_le_of_sideA {side : Side} {M : ℝ} {t u : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi)
    (hAb : |sideA P side u (P.x0 t) t 0| ≤ M) : |sideCoeff P side t u| ≤ M := by
  rw [← coefPair_eq_sideCoeff P side hu]
  exact hAb
theorem FF_abs_le_mul {A : ℝ → ℝ} {l r φ u M : ℝ}
    (hA : ∀ y ∈ Icc l r, |A y| ≤ M) (hφ : φ ∈ Icc l r) (hu : u ∈ Icc l r) :
    |Diplom.FF A φ u| ≤ M * |u - φ| := by
  have hb : ∀ x ∈ Ι φ u, ‖A x‖ ≤ M := by
    intro x hx
    rw [mem_uIoc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hA x ⟨le_trans hφ.1 h1.le, le_trans h2 hu.2⟩
    · exact hA x ⟨le_trans hu.1 h1.le, le_trans h2 hφ.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := φ) (b := u) hb
  simpa only [Diplom.FF, Real.norm_eq_abs] using h
theorem familyXi_Q0cand_eq_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      = Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) := by
  cases side
  · exact familyXi_Q0cand_minus i t ⟨hlo, hhi⟩ hξ
  · exact Q0cand_xi_plus i t hξ ⟨hlo, hhi⟩
theorem familyP_Q0cand_eq_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    familyP (Q0cand P φm φp side) ξ t p
      = Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        / Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p := by
  cases side
  · exact familyP_Q0cand_eq_minus i t ⟨hlo, hhi⟩ ξ hξ
  · exact familyP_Q0cand_eq_plus i t ⟨hlo, hhi⟩ ξ hξ
theorem familyP_Q0cand_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {M d t p : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (hAb : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M)
    (hΦp : d ≤ Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    |familyP (Q0cand P φm φp side) ξ t p|
      ≤ M * |Q0cand P φm φp side ξ t p| / d := by
  have hQmem := Q0cand_range i side hξ hlo hhi
  have hφmem := outer_mem_range i side t
  have hAb' : ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P side t u| ≤ M :=
    fun u hu => sideCoeff_abs_le_of_sideA hu (hAb u hu)
  have hFF := FF_abs_le_mul hAb' hφmem hQmem
  rw [show (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      - outer φm φp side (P.x0 t) t = Q0cand P φm φp side ξ t p from by ring] at hFF
  have hΦpos : 0 < Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
    lt_of_lt_of_le hd hΦp
  rw [familyP_Q0cand_eq_all i hlo hhi hξ, abs_div, abs_of_pos hΦpos, le_div_iff₀ hd,
    div_mul_eq_mul_div, div_le_iff₀ hΦpos]
  have hQ0nn : 0 ≤ |Q0cand P φm φp side ξ t p| := abs_nonneg _
  have hcnn : 0 ≤ M * |Q0cand P φm φp side ξ t p| := mul_nonneg hM hQ0nn
  calc |Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)| * d
      ≤ (M * |Q0cand P φm φp side ξ t p|) * d := mul_le_mul_of_nonneg_right hFF hd.le
    _ ≤ (M * |Q0cand P φm φp side ξ t p|)
          * Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
        mul_le_mul_of_nonneg_left hΦp hcnn
theorem familyXi_familyP_Q0cand_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {M t p : ℝ}
    (hAb : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    |familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p|
      ≤ M * |familyP (Q0cand P φm φp side) ξ t p| := by
  rw [familyXi_familyP_Q0cand i side t ⟨hlo, hhi⟩ hξ, abs_mul]
  exact mul_le_mul_of_nonneg_right (hAb _ (Q0cand_range i side hξ hlo hhi)) (abs_nonneg _)
theorem familyXiXi_familyP_Q0cand_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {M0 M1 t p : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hAb0 : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0)
    (hAb1 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M1)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    |familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p|
      ≤ (M1 * (M0 * |Q0cand P φm φp side ξ t p|) + M0 * M0)
        * |familyP (Q0cand P φm φp side) ξ t p| := by
  have hQmem := Q0cand_range i side hξ hlo hhi
  have hφmem := outer_mem_range i side t
  have hAb' : ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P side t u| ≤ M0 :=
    fun u hu => sideCoeff_abs_le_of_sideA hu (hAb0 u hu)
  have hxi : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ M0 * |Q0cand P φm φp side ξ t p| := by
    rw [familyXi_Q0cand_eq_all i hlo hhi hξ]
    have hFF := FF_abs_le_mul hAb' hφmem hQmem
    rwa [show (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        - outer φm φp side (P.x0 t) t = Q0cand P φm φp side ξ t p from by ring] at hFF
  have h1 := hAb1 _ hQmem
  have h2 := hAb0 _ hQmem
  rw [familyXiXi_familyP_Q0cand i side t ⟨hlo, hhi⟩ hξ, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hterm1 : |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ M1 * (M0 * |Q0cand P φm φp side ξ t p|) := by
    rw [abs_mul]
    exact mul_le_mul h1 hxi (abs_nonneg _) hM1
  have hterm2 : |sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        (P.x0 t) t 0
        * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0|
      ≤ M0 * M0 := by
    rw [abs_mul]
    exact mul_le_mul h2 h2 (abs_nonneg _) hM0
  calc |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        (P.x0 t) t 0
        * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0|
      ≤ M1 * (M0 * |Q0cand P φm φp side ξ t p|) + M0 * M0 :=
        (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = M1 * (M0 * |Q0cand P φm φp side ξ t p|) + M0 * M0 := rfl
theorem familyJet_zero_zero_zero {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 0 0 0 ξ t p = Q ξ t p := by
  simp only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero]
theorem familyJet_one_zero_zero {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 1 0 0 ξ t p = familyXi J Q ξ t p := by
  simp only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_one, familyXi]
theorem familyJet_two_zero_zero {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 2 0 0 ξ t p = familyXiXi J Q ξ t p := by
  simp only [familyJet, iteratedDeriv_zero, familyXiXi, familyXi,
    iteratedDerivWithin_succ, iteratedDerivWithin_zero]
theorem exists_familyP_Q0cand_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side → |p - p₀ t| < r →
        |p - p₀ t| < min (q / 2) (q' / 2) → ∀ a : ℕ, a ≤ 2 →
          |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
            ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨M0m, hM0m0, hM0m⟩ := exists_coef_value_bound i .minus
  obtain ⟨M0p, hM0p0, hM0p⟩ := exists_coef_value_bound i .plus
  obtain ⟨M1m, hM1m0, hM1m⟩ := exists_coef_deriv_bound i .minus
  obtain ⟨M1p, hM1p0, hM1p⟩ := exists_coef_deriv_bound i .plus
  obtain ⟨C0, κ0, hC0, hκ0, hQ0⟩ := exists_Q0cand_tail i hq hq' hgap
  set M0 : ℝ := max M0m M0p with hM0def
  set M1 : ℝ := max M1m M1p with hM1def
  have hM0 : 0 ≤ M0 := le_trans hM0m0 (le_max_left _ _)
  have hM1 : 0 ≤ M1 := le_trans hM1m0 (le_max_left _ _)
  set A0 : ℝ := M0 * C0 / d with hA0def
  set A1 : ℝ := M0 * A0 with hA1def
  set A2 : ℝ := (M1 * (M0 * C0) + M0 * M0) * A0 with hA2def
  have hA0 : 0 ≤ A0 := by rw [hA0def]; positivity
  have hA1 : 0 ≤ A1 := by rw [hA1def]; positivity
  have hA2 : 0 ≤ A2 := by rw [hA2def]; positivity
  set B : ℝ := max A0 (max A1 A2) with hBdef
  have hB0 : A0 ≤ B := by rw [hBdef]; exact le_max_left _ _
  have hB1 : A1 ≤ B := by
    rw [hBdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB2 : A2 ≤ B := by
    rw [hBdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hBnn : 0 ≤ B := le_trans hA0 hB0
  refine ⟨B + 1, κ0, by linarith, hκ0, ?_⟩
  intro side t ξ p hξ hpr hpq a ha
  have hAb0 : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0 := by
    intro u hu
    cases side
    · exact (hM0m t u hu).trans (le_max_left _ _)
    · exact (hM0p t u hu).trans (le_max_right _ _)
  have hAb1 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M1 := by
    intro u hu
    cases side
    · exact (hM1m t u hu).trans (le_max_left _ _)
    · exact (hM1p t u hu).trans (le_max_right _ _)
  have hlo : φm (P.x0 t) t < p := (htube t p hpr).1
  have hhi : p < φp (P.x0 t) t := (htube t p hpr).2
  have hΦp : d ≤ Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
    Phi_ge_of_Q0cand i hPhi side t hpr hlo hhi
  have hQ0t := hQ0 side t ξ p hξ hpq
  have hexp0 : 0 < Real.exp (-κ0 * |ξ|) := Real.exp_pos _
  have hexp1 : Real.exp (-κ0 * |ξ|) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hκ0, abs_nonneg ξ])

  have h0 := familyP_Q0cand_abs_le i hM0 hd hAb0 hΦp hlo hhi hξ
  have hQ0b : M0 * |Q0cand P φm φp side ξ t p| ≤ M0 * C0 := by
    calc M0 * |Q0cand P φm φp side ξ t p|
        ≤ M0 * (C0 * Real.exp (-κ0 * |ξ|)) := mul_le_mul_of_nonneg_left hQ0t hM0
      _ = M0 * C0 * Real.exp (-κ0 * |ξ|) := by ring
      _ ≤ M0 * C0 * 1 := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hM0 hC0.le)
      _ = M0 * C0 := by ring
  have hv : |familyP (Q0cand P φm φp side) ξ t p|
      ≤ A0 * Real.exp (-κ0 * |ξ|) := by
    refine h0.trans ?_
    have hstep : M0 * |Q0cand P φm φp side ξ t p| / d
        ≤ M0 * (C0 * Real.exp (-κ0 * |ξ|)) / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ0t hM0) hd.le
    refine hstep.trans ?_
    have heq : M0 * (C0 * Real.exp (-κ0 * |ξ|)) / d
        = (M0 * C0 / d) * Real.exp (-κ0 * |ξ|) := by
      field_simp
    rw [heq, hA0def]
  have hcap : A0 * Real.exp (-κ0 * |ξ|) ≤ (B + 1) * Real.exp (-κ0 * |ξ|) :=
    mul_le_mul_of_nonneg_right (by linarith) hexp0.le
  interval_cases a
  · rw [familyJet_zero_zero_zero]
    exact hv.trans hcap
  · rw [familyJet_one_zero_zero]
    have h1 := familyXi_familyP_Q0cand_abs_le i hAb0 hlo hhi hξ
    refine (h1.trans (mul_le_mul_of_nonneg_left hv hM0)).trans ?_
    have heq : M0 * (A0 * Real.exp (-κ0 * |ξ|)) = A1 * Real.exp (-κ0 * |ξ|) := by
      rw [hA1def]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hexp0.le
  · rw [familyJet_two_zero_zero]
    have h2 := familyXiXi_familyP_Q0cand_abs_le i hM0 hM1 hAb0 hAb1 hlo hhi hξ
    have hfac : M1 * (M0 * |Q0cand P φm φp side ξ t p|) + M0 * M0
        ≤ M1 * (M0 * C0) + M0 * M0 := by
      have := mul_le_mul_of_nonneg_left hQ0b hM1
      linarith
    have hstep : (M1 * (M0 * |Q0cand P φm φp side ξ t p|) + M0 * M0)
          * |familyP (Q0cand P φm φp side) ξ t p|
        ≤ (M1 * (M0 * C0) + M0 * M0) * (A0 * Real.exp (-κ0 * |ξ|)) := by
      have h1n : 0 ≤ M1 * (M0 * C0) := mul_nonneg hM1 (mul_nonneg hM0 hC0.le)
      have h2n : 0 ≤ M0 * M0 := mul_nonneg hM0 hM0
      refine mul_le_mul hfac hv (abs_nonneg _) ?_
      linarith
    refine (h2.trans hstep).trans ?_
    have heq : (M1 * (M0 * C0) + M0 * M0) * (A0 * Real.exp (-κ0 * |ξ|))
        = A2 * Real.exp (-κ0 * |ξ|) := by
      rw [hA2def]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hexp0.le
theorem exists_q0cand_tail_b0_c0 (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min r (min (q / 2) (q' / 2)) → ∀ a : ℕ, a ≤ 2 →
          |familyJet (layerDomain side) (q0cand P φm φp E side) a 0 0 ξ t p|
            ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨C1, κ1, hC1, hκ1, hjet⟩ := exists_familyP_Q0cand_tail i hq hq' hgap hd htube hPhi
  obtain ⟨Mm, hMm0, hMm⟩ := exists_mu_bound i .minus
  obtain ⟨Mp, hMp0, hMp⟩ := exists_mu_bound i .plus
  set M : ℝ := max Mm Mp + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hmu : ∀ (side : Side) (t : ℝ), |muSide P φm φp E side (P.x0 t) t| ≤ M := by
    intro side t
    cases side
    · refine (hMm _ t (interface_mem_left i t)).trans ?_
      rw [hMdef]; linarith [le_max_left Mm Mp]
    · refine (hMp _ t (interface_mem_right i t)).trans ?_
      rw [hMdef]; linarith [le_max_right Mm Mp]
  refine ⟨M * C1, κ1, mul_pos hMpos hC1, hκ1, ?_⟩
  intro side t ξ p hξ hpr a ha
  have hpr1 : |p - p₀ t| < r := lt_of_lt_of_le hpr (min_le_left _ _)
  have hpr2 : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hpr (min_le_right _ _)
  rw [familyJet_q0_zero_t, abs_mul, abs_neg]
  refine (mul_le_mul (hmu side t) (hjet side t ξ p hξ hpr1 hpr2 a ha) (abs_nonneg _) hM).trans_eq ?_
  ring
end Rev128SecondOrderBarrier
