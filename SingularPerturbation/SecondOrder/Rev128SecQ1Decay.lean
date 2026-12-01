import SingularPerturbation.SecondOrder.Rev128SecQ1Bridge

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem pDeriv_famQ0_decay {A : ℝ → ℝ} {φ pm : ℝ} (h : FamCore A φ pm) {p : ℝ}
    (hp : p ∈ Ioo φ pm) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ z ≤ 0,
      |deriv (fun q => famQ0 A φ pm z q) p| ≤ C * Real.exp (-κ * |z|) := by
  obtain ⟨M, hM, hMle⟩ := h.ratio_upper
  obtain ⟨c, hc, hcle⟩ := h.ratio_lower
  have hpmφ : 0 < pm - φ := by linarith [h.lt]
  have hΦpos : 0 < Diplom.FF A φ p := h.phi_pos ⟨hp.1, hp.2.le⟩
  refine ⟨M * (pm - φ) / Diplom.FF A φ p, c, div_pos (mul_pos hM hpmφ) hΦpos, hc, ?_⟩
  intro z hz
  have hd := (h.famQ0_parameter_hasDerivAt (p := p) hp (ξ := z) hz).deriv
  have hQmem : famQ0 A φ pm z p ∈ Ioc 0 (pm - φ) := h.famQ0_mem hp hz
  have hamp : φ + famQ0 A φ pm z p ∈ Ioc φ pm :=
    ⟨by linarith [hQmem.1], by linarith [hQmem.2]⟩
  have hnumpos : 0 < Diplom.FF A φ (φ + famQ0 A φ pm z p) := h.phi_pos hamp
  have hupper : Diplom.FF A φ (φ + famQ0 A φ pm z p) ≤ M * famQ0 A φ pm z p := by
    have := hMle _ hamp
    simpa only [show φ + famQ0 A φ pm z p - φ = famQ0 A φ pm z p from by ring] using this
  have htail : famQ0 A φ pm z p ≤ (pm - φ) * Real.exp (c * z) :=
    h.famQ0_tail_zero hc hcle hp hz
  have harg : φ + famQ0 A φ pm z p = famInv A φ pm (z + famPsi A φ pm p) := by
    simp only [famQ0]
    ring
  have hval : deriv (fun q => famQ0 A φ pm z q) p
      = Diplom.FF A φ (φ + famQ0 A φ pm z p) * (Diplom.FF A φ p)⁻¹ := by
    rw [hd, harg]
  have hnonneg : 0 ≤ Diplom.FF A φ (φ + famQ0 A φ pm z p) * (Diplom.FF A φ p)⁻¹ :=
    mul_nonneg hnumpos.le (inv_pos.mpr hΦpos).le
  rw [hval, abs_of_nonneg hnonneg]
  have hexp : Real.exp (-c * |z|) = Real.exp (c * z) := by
    rw [abs_of_nonpos hz]
    ring_nf
  rw [hexp]
  have hR : M * (pm - φ) / Diplom.FF A φ p * Real.exp (c * z) * Diplom.FF A φ p
      = M * (pm - φ) * Real.exp (c * z) := by
    field_simp
  rw [← div_eq_mul_inv, div_le_iff₀ hΦpos, hR]
  calc Diplom.FF A φ (φ + famQ0 A φ pm z p)
      ≤ M * famQ0 A φ pm z p := hupper
    _ ≤ M * ((pm - φ) * Real.exp (c * z)) := mul_le_mul_of_nonneg_left htail hM.le
    _ = M * (pm - φ) * Real.exp (c * z) := by ring
theorem tendsto_zero_of_abs_exp_bound_atTop {F : ℝ → ℝ} {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ z, 0 ≤ z → |F z| ≤ C * Real.exp (-κ * |z|)) : Tendsto F atTop (𝓝 0) := by
  have hdown : Tendsto (fun z : ℝ => -κ * z) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hκ)).mpr tendsto_id
  have hexp : Tendsto (fun z : ℝ => C * Real.exp (-κ * z)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hdown).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F)
    (g := fun z : ℝ => -(C * Real.exp (-κ * z))) (h := fun z : ℝ => C * Real.exp (-κ * z))
    (by simpa using hexp.neg) hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have h' := h z hz
    rw [abs_of_nonneg hz] at h'
    have := neg_abs_le (F z)
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have h' := h z hz
    rw [abs_of_nonneg hz] at h'
    linarith [le_abs_self (F z)]
theorem pDeriv_Q0_decay_p0_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ z, 0 ≤ z →
      |familyP (Q0cand P φm φp .plus) z t (p₀ t)| ≤ C * Real.exp (-κ * |z|) := by
  have hc := famCoreP i t
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have hp' : (-(p₀ t)) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
    simp only [phiTrace, pmTrace, traceP, traceM]
    exact ⟨by linarith [hp₀.2], by linarith [hp₀.1]⟩
  obtain ⟨C, κ, hC, hκ, hb⟩ := pDeriv_famQ0_decay hc hp'
  refine ⟨C, κ, hC, hκ, fun z hz => ?_⟩
  rw [familyP_plus_local i t hp₀ hz]
  have h := hb (-z) (by linarith)
  simpa only [famCoeff, phiTrace, pmTrace, traceP, traceM, abs_neg] using h
theorem familyP_zero_at_p0_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    familyP (Q0cand P φm φp .plus) 0 t (p₀ t) = 1 := by
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  show deriv (fun q => Q0cand P φm φp .plus 0 t q) (p₀ t) = 1
  have hev : (fun q => Q0cand P φm φp .plus 0 t q)
      =ᶠ[𝓝 (p₀ t)] (fun q => q - φp (P.x0 t) t) := by
    filter_upwards [Ioo_mem_nhds hp₀.1 hp₀.2] with q hq
    exact Q0cand_boundary i .plus t q hq.1 hq.2
  have h1 : HasDerivAt (fun q : ℝ => q - φp (P.x0 t) t) 1 (p₀ t) := by
    simpa using (hasDerivAt_id (p₀ t)).sub_const (φp (P.x0 t) t)
  rw [hev.deriv_eq, h1.deriv]
theorem mem_sideIv_plus_iff (u : ℝ) :
    u ∈ sideIv P .plus ↔ u ∈ Icc (-P.stateHi) (-P.stateLo) := by
  rw [sideIv_eq]
  simp only [edgeLo, edgeHi]
theorem Q1coefR_eq_neg_sliceA {p : ℝ} {ξ t : ℝ} :
    Q1coefR P φm φp q q' p ξ t
      = - sliceA P .plus
          (phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p) t := by
  have harg : φp (P.x0 t) t + Qcl P φm φp q q' .plus ξ t p
      = -(phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p) := by
    simp only [phiTrace, traceP, Qcl, Qloc]
    ring
  simp only [Q1coefR, DiplomPhysical.Pullback.FirstMatch.layerA, sliceA]
  rw [← harg]
  ring
theorem Q1coefR_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ t ξ, R ≤ ξ → Q1coefR P φm φp q q' p ξ t ≤ -μ := by
  obtain ⟨c, hc, hratio⟩ := exists_ratio i hq hq' hgap .plus
  have hQ := Qcl_plus_tail i hc hratio hq hq' hgap
  have h12 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hcont : Continuous (phiTrace P φm φp .plus) := (continuous_trace i .plus).neg
  have hper : Function.Periodic (phiTrace P φm φp .plus) P.T := by
    intro t
    simpa only [phiTrace] using congrArg Neg.neg (traceP_periodic i t)
  obtain ⟨δ, hδ, μ, hμ, H⟩ := DiplomPhysical.Pullback.LayerTailSign.positive_periodic_tube
    (A := fun y t => sliceA P .plus y t) (e := phiTrace P φm φp .plus)
    i.h.geometry.period_pos
    ((contDiffOn_sliceA i .plus).of_le h12) (fun y hy t => sliceA_periodic i .plus hy t)
    hcont hper (fun t => (mem_sideIv_plus_iff (P := P) _).mp (sliceA_mem i t .plus))
    (fun t => sliceA_phiTrace_pos i .plus t)
  obtain ⟨R, hR, small⟩ := DiplomPhysical.Pullback.LayerTailSign.tail_radius
    (C := P.stateHi - P.stateLo) hc hδ
  refine ⟨R, hR, μ, hμ, fun t ξ hξ => ?_⟩
  have hξ0 : 0 ≤ ξ := le_trans hR.le hξ
  have hdec := hQ t ξ p hξ0
  have hsmall : (P.stateHi - P.stateLo) * Real.exp (-c * |ξ|) ≤ δ := by
    rw [abs_of_nonneg hξ0]
    exact small ξ hξ
  have hmem : phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p
      ∈ Icc (-P.stateHi) (-P.stateLo) :=
    (mem_sideIv_plus_iff (P := P) _).mp
      (Qloc_mem i hq hq' hgap .plus (ξ := -ξ) (t := t) (p := p)
        (by simp only [mem_Iic]; linarith))
  have hampl : |phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p
      - phiTrace P φm φp .plus t| ≤ δ := by
    rw [show phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p
        - phiTrace P φm φp .plus t
        = Qloc P φm φp q q' .plus (-ξ) t p from by ring]
    have hQl : |Qloc P φm φp q q' .plus (-ξ) t p|
        = |Qcl P φm φp q q' .plus ξ t p| := by
      simp only [Qcl, Qloc]
      rw [abs_neg]
    rw [hQl]
    exact le_trans hdec hsmall
  have hH := H t _ hmem hampl
  rw [Q1coefR_eq_neg_sliceA (P := P) (φm := φm) (φp := φp) (q := q) (q' := q') (p := p)
    (ξ := ξ) (t := t)]
  linarith
theorem Q1R_decay (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, 0 ≤ ξ → |HfamP P φm φp q q' E p ξ t| ≤ C * Real.exp (-k * ξ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ l : ℝ, 0 < l ∧ ∀ t ξ, 0 ≤ ξ →
      |Q1R P φm φp q q' E p ξ t|
        + |DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' p)
            (HfamP P φm φp q q' E p) (dOneP P φm φp E) ξ t|
        ≤ C' * Real.exp (-l * |ξ|) := by
  obtain ⟨A, hA0, hA⟩ := exists_sliceA_bound i .plus
  obtain ⟨R, hR, μ, hμ, htail⟩ := Q1coefR_tail i hq hq' hgap p
  obtain ⟨D, hD0, hD⟩ := DiplomPhysical.Pullback.WeightedSource.bounded_phase
    i.h.geometry.period_pos (dOneP_continuous i hq hq' hgap p) (dOneP_periodic i hq hq' hgap p)
  have h := sideFacts_plus i hq hq' hgap p
  have cap : ∀ t x, 0 ≤ x → |Q1coefR P φm φp q q' p x t| ≤ A := by
    intro t x hx
    have hmem : phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-x) t p ∈ sideIv P .plus :=
      Qloc_mem i hq hq' hgap .plus (ξ := -x) (t := t) (p := p)
        (by simp only [mem_Iic]; linarith)
    have h1 := hA t _ hmem
    rw [Q1coefR_eq_neg_sliceA (P := P) (φm := φm) (φp := φp) (q := q) (q' := q') (p := p)
      (ξ := x) (t := t), abs_neg]
    exact h1
  have hmain := DiplomPhysical.Pullback.HalfLineResponse.outward_decay
    (b := Q1coefR P φm φp q q' p) (H := HfamP P φm φp q q' E p) (d := dOneP P φm φp E)
    h.coeff.cont hA0 hC hD0 hR.le hμ hk cap htail hbd hD
  dsimp only at hmain
  refine ⟨max 1 (1 + (1 + A) * (Real.exp ((A + μ) * R) * (D + C / k / (μ - min μ k / 2)))
      + C / k), lt_of_lt_of_le one_pos (le_max_left _ _), min μ k / 2,
    half_pos (lt_min hμ hk), ?_⟩
  intro t ξ hξ
  have h := hmain t ξ hξ
  simpa only [Q1R, abs_of_nonneg hξ] using
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
end Rev128SecondOrderBarrier
