import SingularPerturbation.SecondOrder.Rev128SecPhiLower2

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
theorem sideCoeff_periodic_fun (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (fun t : ℝ => sideCoeff P side t) P.T := by
  intro t
  exact sideCoeff_periodic i side t
theorem sideCoeff_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t : ℝ} :
    sideCoeff P side (t - ⌊t / P.T⌋ * P.T) = sideCoeff P side t := by
  have hper := sideCoeff_periodic_fun i side
  have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  have h : t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t := by ring
  rw [h] at key
  exact key.symm
theorem familyXi_zero_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {t p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) p := by
  have hc := famCoreM i t
  simp only [familyXi, Q0cand]
  rw [derivWithin_Iic_eq_of_hasDerivAt (le_refl (0:ℝ))
      (hc.famQ0_hasDerivAt (p := p) hp (le_refl (0:ℝ))),
    hc.famQ0_boundary (p := p) ⟨hp.1, hp.2.le⟩]
  congr 1
  ring
theorem familyXi_zero_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {t p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) p := by
  rw [Q0cand_xi_plus i t (le_refl (0:ℝ)) hp]
  have hc := famCoreP i t
  have hb := hc.famQ0_boundary (p := -p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have harg : φp (P.x0 t) t + Q0cand P φm φp .plus 0 t p = p := by
    simp only [Q0cand, neg_zero]
    rw [hb]
    ring
  rw [harg]
theorem exists_min_band {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hT : 0 ≤ P.T) {α : ℝ} (hα : 0 < α) {Φ : ℝ → ℝ → ℝ}
    (hΦ : Continuous (fun z : ℝ × ℝ => Φ z.1 z.2))
    (hφmem : ∀ t ∈ Icc (0:ℝ) P.T, φ t ∈ Icc P.stateLo P.stateHi)
    (hψmem : ∀ t ∈ Icc (0:ℝ) P.T, ψ t ∈ Icc P.stateLo P.stateHi)
    (hgap : ∀ t ∈ Icc (0:ℝ) P.T, φ t + α ≤ ψ t)
    (hpos : ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi, φ t + α ≤ u → u ≤ ψ t → 0 < Φ u t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi,
      φ t + α ≤ u → u ≤ ψ t → c ≤ Φ u t := by
  set K : Set (ℝ × ℝ) :=
    {z | z.1 ∈ Icc (0:ℝ) P.T ∧ z.2 ∈ Icc P.stateLo P.stateHi ∧ φ z.1 + α ≤ z.2 ∧ z.2 ≤ ψ z.1}
  have hclosed : IsClosed K := by
    have h1 : IsClosed {z : ℝ × ℝ | z.1 ∈ Icc (0:ℝ) P.T} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {z : ℝ × ℝ | z.2 ∈ Icc P.stateLo P.stateHi} :=
      isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {z : ℝ × ℝ | φ z.1 + α ≤ z.2} :=
      isClosed_le ((hφ.comp continuous_fst).add continuous_const) continuous_snd
    have h4 : IsClosed {z : ℝ × ℝ | z.2 ≤ ψ z.1} :=
      isClosed_le continuous_snd (hψ.comp continuous_fst)
    have heq : K = {z : ℝ × ℝ | z.1 ∈ Icc (0:ℝ) P.T}
        ∩ ({z : ℝ × ℝ | z.2 ∈ Icc P.stateLo P.stateHi}
          ∩ ({z : ℝ × ℝ | φ z.1 + α ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ ψ z.1})) := by
      ext z
      simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : K ⊆ Icc (0:ℝ) P.T ×ˢ Icc P.stateLo P.stateHi := fun z hz => ⟨hz.1, hz.2.1⟩
  have hcomp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := by
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) P.T := ⟨le_rfl, hT⟩
    have hmem1 : φ 0 + α ∈ Icc P.stateLo P.stateHi :=
      ⟨(hφmem 0 h0).1.trans (le_add_of_nonneg_right hα.le),
        le_trans (hgap 0 h0) (hψmem 0 h0).2⟩
    exact ⟨(0, φ 0 + α), h0, hmem1, le_refl _, hgap 0 h0⟩
  have hΦ' : Continuous (fun z : ℝ × ℝ => Φ z.2 z.1) :=
    hΦ.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hΦ'.continuousOn
  exact ⟨Φ z₀.2 z₀.1,
    hpos z₀.1 hz₀.1 z₀.2 hz₀.2.1 hz₀.2.2.1 hz₀.2.2.2,
    fun t ht u hu h1 h2 => isMinOn_iff.mp hmin (t, u) ⟨ht, hu, h1, h2⟩⟩
theorem uniform_phi_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {q : ℝ} (hq : 0 < q)
    (hleft : ∀ t, traceM P φm t + 2 * q ≤ p₀ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, ∀ p ∈ Ioo (traceM P φm t + q) (traceP P φp t),
      c ≤ familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p := by
  have hT : 0 ≤ P.T := i.h.geometry.period_pos.le
  have hφmem : ∀ t ∈ Icc (0:ℝ) P.T, traceM P φm t ∈ Icc P.stateLo P.stateHi :=
    fun t _ => rangeM i t
  have hψmem : ∀ t ∈ Icc (0:ℝ) P.T, traceP P φp t ∈ Icc P.stateLo P.stateHi :=
    fun t _ => rangeP i t
  have hgap : ∀ t ∈ Icc (0:ℝ) P.T, traceM P φm t + q ≤ traceP P φp t := by
    intro t ht
    have h1 := hleft t
    have h3 : p₀ t < traceP P φp t := (i.tr.in_interval t).2
    linarith
  have hpos : ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi,
      traceM P φm t + q ≤ u → u ≤ traceP P φp t →
        0 < Diplom.FF (sideCoeff P .minus t) (traceM P φm t) u := by
    intro t ht u hu h1 h2
    have hφm := rangeM i t
    have htr : traceM P φm t = φm (P.x0 t) t := rfl
    have htr2 : traceP P φp t = φp (P.x0 t) t := rfl
    rw [htr] at h1
    rw [htr2] at h2
    have hl := hleft t
    rw [htr] at hl
    rw [htr, FF_sideCoeff_eq P .minus t hφm hu]
    simp only [sideSlice]
    exact i.ph.1 t u ⟨by linarith, h2⟩
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_min_band (P := P) (φ := traceM P φm) (ψ := traceP P φp)
    (continuous_trace i .minus) (continuous_trace i .plus) hT hq
    (continuous_phi_joint i .minus) hφmem hψmem hgap hpos
  refine ⟨c₀, hc₀, fun t p hp => ?_⟩
  have hp1 : φm (P.x0 t) t + q < p := hp.1
  have hp2 : p < φp (P.x0 t) t := hp.2
  have hpmem : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨by linarith, hp2⟩
  have hpI : p ∈ Icc P.stateLo P.stateHi :=
    ⟨(rangeM i t).1.trans (by linarith : φm (P.x0 t) t ≤ p), hp2.le.trans (rangeP i t).2⟩
  have hband : traceM P φm t + q ≤ p ∧ p ≤ traceP P φp t := ⟨hp.1.le, hp.2.le⟩
  have hrep := rep_mem i t
  have e1 := traceM_eq_of_rep i (t := t)
  have e2 := traceP_eq_of_rep i (t := t)
  have hb1 : traceM P φm (t - ⌊t / P.T⌋ * P.T) + q ≤ p := by rw [e1]; exact hband.1
  have hb2 : p ≤ traceP P φp (t - ⌊t / P.T⌋ * P.T) := by rw [e2]; exact hband.2
  have h1 := hc₀le _ hrep p hpI hb1 hb2
  rw [sideCoeff_eq_of_rep i .minus (t := t), traceM_eq_of_rep i (t := t)] at h1
  rw [familyXi_zero_minus i hpmem]
  exact h1
theorem uniform_phi_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' : ℝ} (hq : 0 < q)
    (hq' : 0 < q') (hleft : ∀ t, traceM P φm t + 2 * q ≤ p₀ t)
    (hright : ∀ t, p₀ t + 2 * q' ≤ traceP P φp t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, ∀ p ∈ Ioo (traceM P φm t + q) (traceP P φp t - q'),
      c ≤ familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p := by
  have hT : 0 ≤ P.T := i.h.geometry.period_pos.le
  have hφmem : ∀ t ∈ Icc (0:ℝ) P.T, traceM P φm t ∈ Icc P.stateLo P.stateHi :=
    fun t _ => rangeM i t
  have hψmem : ∀ t ∈ Icc (0:ℝ) P.T, traceP P φp t - q' ∈ Icc P.stateLo P.stateHi := by
    intro t ht
    have hl : φm (P.x0 t) t + 2 * q ≤ p₀ t := hleft t
    exact ⟨(rangeM i t).1.trans (by linarith [hl, hright t]),
      le_trans (le_of_lt (by linarith [hright t, (i.tr.in_interval t).2] : traceP P φp t - q' < traceP P φp t))
        (rangeP i t).2⟩
  have hgap : ∀ t ∈ Icc (0:ℝ) P.T, traceM P φm t + q ≤ traceP P φp t - q' := by
    intro t ht
    have h1 := hleft t
    have h2 := hright t
    have h3 : p₀ t < traceP P φp t := (i.tr.in_interval t).2
    linarith
  have hpos : ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ Icc P.stateLo P.stateHi,
      traceM P φm t + q ≤ u → u ≤ traceP P φp t - q' →
        0 < Diplom.FF (sideCoeff P .plus t) (traceP P φp t) u := by
    intro t ht u hu h1 h2
    have hφp := rangeP i t
    have h4 : traceM P φm t = φm (P.x0 t) t := rfl
    have h5 : traceP P φp t = φp (P.x0 t) t := rfl
    rw [h4] at h1
    rw [h5] at h2
    rw [h5, FF_sideCoeff_eq P .plus t hφp hu]
    simp only [sideSlice]
    exact i.ph.2 t u ⟨by linarith, by linarith⟩
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_min_band (P := P) (φ := traceM P φm)
    (ψ := fun t => traceP P φp t - q')
    (continuous_trace i .minus) ((continuous_trace i .plus).sub continuous_const) hT
    hq (continuous_phi_joint i .plus) hφmem hψmem hgap hpos
  refine ⟨c₀, hc₀, fun t p hp => ?_⟩
  have hp1 : traceM P φm t + q < p := hp.1
  have hp2 : p < traceP P φp t - q' := hp.2
  have hp1' : φm (P.x0 t) t < p := by
    have h : traceM P φm t = φm (P.x0 t) t := rfl
    linarith [show φm (P.x0 t) t < p from by rw [← h]; linarith]
  have hp2' : p < φp (P.x0 t) t := by
    have h : traceP P φp t = φp (P.x0 t) t := rfl
    rw [h] at hp2
    linarith
  have hpmem : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨hp1', hp2'⟩
  have hpI : p ∈ Icc P.stateLo P.stateHi :=
    ⟨(rangeM i t).1.trans hp1'.le, hp2'.le.trans (rangeP i t).2⟩
  have hband : traceM P φm t + q ≤ p ∧ p ≤ traceP P φp t - q' := ⟨hp.1.le, hp.2.le⟩
  have hrep := rep_mem i t
  have e1 := traceM_eq_of_rep i (t := t)
  have e2 := traceP_eq_of_rep i (t := t)
  have hb1 : traceM P φm (t - ⌊t / P.T⌋ * P.T) + q ≤ p := by rw [e1]; exact hband.1
  have hb2 : p ≤ traceP P φp (t - ⌊t / P.T⌋ * P.T) - q' := by rw [e2]; exact hband.2
  have h1 := hc₀le _ hrep p hpI hb1 hb2
  rw [sideCoeff_eq_of_rep i .plus (t := t), traceP_eq_of_rep i (t := t)] at h1
  rw [familyXi_zero_plus i hpmem]
  exact h1
theorem Phi0_lower_cand (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧
      (∀ t p, |p - p₀ t| < r → d ≤ familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p) ∧
      (∀ t p, |p - p₀ t| < r → d ≤ familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p) := by
  obtain ⟨q₀, q₀', hq₀, hq₀', hleft, hright⟩ := exists_gap_all i
  obtain ⟨cm, hcm, hm⟩ := uniform_phi_minus i (q := q₀ / 2) (by linarith)
    (fun t => by have := hleft t; linarith)
  obtain ⟨cp, hcp, hp⟩ := uniform_phi_plus i (q := q₀ / 2) (q' := q₀' / 2) (by linarith) (by linarith)
    (fun t => by have := hleft t; linarith) (fun t => by have := hright t; linarith)
  refine ⟨min cm cp, min (q₀ / 2) (q₀' / 2), lt_min hcm hcp, lt_min (by linarith) (by linarith), ?_, ?_⟩
  · intro t p hpt
    have h1 : traceM P φm t + q₀ ≤ p₀ t := hleft t
    have h2 : p₀ t + q₀' ≤ traceP P φp t := hright t
    have h3 : p₀ t < traceP P φp t := (i.tr.in_interval t).2
    have h4 := abs_lt.mp hpt
    have hr : min (q₀ / 2) (q₀' / 2) ≤ q₀ / 2 := min_le_left _ _
    have hp1 : traceM P φm t + q₀ / 2 < p := by nlinarith [h1, hr, h4.1, hq₀.le]
    have hp2 : p < traceP P φp t := by linarith [h2, h4.2, min_le_right (q₀ / 2) (q₀' / 2)]
    exact le_trans (min_le_left _ _) (hm t p ⟨hp1, hp2⟩)
  · intro t p hpt
    have h1 : traceM P φm t + q₀ ≤ p₀ t := hleft t
    have h2 : p₀ t + q₀' ≤ traceP P φp t := hright t
    have h3 : p₀ t < traceP P φp t := (i.tr.in_interval t).2
    have h4 := abs_lt.mp hpt
    have hr1 : min (q₀ / 2) (q₀' / 2) ≤ q₀ / 2 := min_le_left _ _
    have hr2 : min (q₀ / 2) (q₀' / 2) ≤ q₀' / 2 := min_le_right _ _
    have hp1 : traceM P φm t + q₀ / 2 < p := by nlinarith [h1, hr1, h4.1, hq₀.le]
    have hp2 : p < traceP P φp t - q₀' / 2 := by nlinarith [h2, hr2, h4.2, hq₀'.le]
    exact le_trans (min_le_right _ _) (hp t p ⟨hp1, hp2⟩)
end Rev128SecondOrderBarrier
