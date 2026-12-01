import SingularPerturbation.SecondOrder.Rev128SecFamSource

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
noncomputable def edgeLo (P : EquationData) : Side → ℝ
  | .minus => P.stateLo
  | .plus => -P.stateHi
noncomputable def edgeHi (P : EquationData) : Side → ℝ
  | .minus => P.stateHi
  | .plus => -P.stateLo
theorem sideIv_eq (P : EquationData) (side : Side) : sideIv P side = Icc (edgeLo P side) (edgeHi P side) := by
  cases side <;> rfl
theorem edgeHi_sub_edgeLo (P : EquationData) (side : Side) :
    edgeHi P side - edgeLo P side = P.stateHi - P.stateLo := by
  cases side
  · rfl
  · simp only [edgeLo, edgeHi]; ring
theorem edgeLo_le_edgeHi (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    edgeLo P side ≤ edgeHi P side := by
  have h := stateLt i
  cases side
  · simpa only [edgeLo, edgeHi] using h.le
  · simp only [edgeLo, edgeHi]; linarith
theorem isCompact_sideIv (P : EquationData) (side : Side) : IsCompact (sideIv P side) := by
  rw [sideIv_eq]; exact isCompact_Icc
theorem isClosed_sideIv (P : EquationData) (side : Side) : IsClosed (sideIv P side) := by
  rw [sideIv_eq]; exact isClosed_Icc
theorem sideIv_convex (P : EquationData) (side : Side) {a b v : ℝ}
    (ha : a ∈ sideIv P side) (hb : b ∈ sideIv P side) (hv : v ∈ uIcc a b) :
    v ∈ sideIv P side := by
  rw [sideIv_eq] at ha hb ⊢
  rw [mem_uIcc] at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
  · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
theorem sideIv_bounds (P : EquationData) (side : Side) {u : ℝ} (hu : u ∈ sideIv P side) :
    edgeLo P side ≤ u ∧ u ≤ edgeHi P side := by
  rw [sideIv_eq] at hu; exact hu
theorem pmTrace_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    pmTrace P φm φp side t ∈ sideIv P side := by
  cases side
  · exact rangeP i t
  · rw [sideIv_eq]
    simp only [pmTrace, traceM, edgeLo, edgeHi]
    exact ⟨by linarith [(rangeM i t).2], by linarith [(rangeM i t).1]⟩
theorem exists_pos_on_compact {f : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (hc : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) : ∃ c, 0 < c ∧ ∀ x ∈ s, c ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hne hc
  exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩
theorem sliceA_phiTrace_pos (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    0 < sliceA P side (phiTrace P φm φp side t) t := by
  cases side
  · simpa only [sliceA, phiTrace, traceM] using signM i t
  · simp only [sliceA, phiTrace, traceP, neg_neg]
    exact neg_pos.mpr (signP i t)
theorem continuousOn_sliceA_phiTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContinuousOn (fun t => sliceA P side (phiTrace P φm φp side t) t) (Icc (0:ℝ) P.T) := by
  have h := (contDiffOn_sliceA i side).continuousOn
  have h1 : ContinuousOn (fun t : ℝ => (phiTrace P φm φp side t, t)) univ :=
    ContinuousOn.prodMk (continuous_phiTrace i side).continuousOn continuousOn_id
  have hmap : ContinuousOn (fun t : ℝ => (phiTrace P φm φp side t, t)) (Icc (0:ℝ) P.T) :=
    h1.mono (subset_univ _)
  exact h.comp hmap (fun t _ => ⟨sliceA_mem i t side, trivial⟩)
theorem exists_a0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ t ∈ Icc (0:ℝ) P.T, a₀ ≤ sliceA P side (phiTrace P φm φp side t) t :=
  exists_pos_on_compact isCompact_Icc ⟨0, le_rfl, i.h.geometry.period_pos.le⟩
    (continuousOn_sliceA_phiTrace i side) (fun t _ => sliceA_phiTrace_pos i side t)
theorem exists_Awindow (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {a₀ : ℝ}
    (ha₀ : 0 < a₀)
    (hA : ∀ t ∈ Icc (0:ℝ) P.T, a₀ ≤ sliceA P side (phiTrace P φm φp side t) t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ sideIv P side,
      |u - phiTrace P φm φp side t| < δ → a₀ / 2 ≤ sliceA P side u t := by
  have hK : IsCompact (sideIv P side ×ˢ Icc (0:ℝ) P.T) := (isCompact_sideIv P side).prod isCompact_Icc
  have hcK : ContinuousOn (fun z : ℝ × ℝ => sliceA P side z.1 z.2)
      (sideIv P side ×ˢ Icc (0:ℝ) P.T) :=
    (contDiffOn_sliceA i side).continuousOn.mono (fun z hz => ⟨hz.1, trivial⟩)
  have hUC := hK.uniformContinuousOn_of_continuous hcK
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδ'⟩ := hUC (a₀ / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht u hu hdu => ?_⟩
  have h1 : (u, t) ∈ sideIv P side ×ˢ Icc (0:ℝ) P.T := ⟨hu, ht⟩
  have h2 : (phiTrace P φm φp side t, t) ∈ sideIv P side ×ˢ Icc (0:ℝ) P.T :=
    ⟨sliceA_mem i t side, ht⟩
  have h3 : dist (u, t) (phiTrace P φm φp side t, t) < δ := by
    rw [dist_prod_same_right, Real.dist_eq]
    exact hdu
  have h4 := hδ' (u, t) h1 (phiTrace P φm φp side t, t) h2 h3
  rw [Real.dist_eq] at h4
  have := abs_lt.mp h4
  linarith [this.1, hA t ht]
theorem exists_min_band_side (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {δ : ℝ}
    (hδ : 0 < δ)
    (hfit : ∀ t ∈ Icc (0:ℝ) P.T, phiTrace P φm φp side t + δ ≤ pmTrace P φm φp side t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ sideIv P side,
      phiTrace P φm φp side t + δ ≤ u → u ≤ pmTrace P φm φp side t →
        c₀ ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u := by
  have hφ : Continuous (phiTrace P φm φp side) := continuous_phiTrace i side
  have hψ : Continuous (pmTrace P φm φp side) := continuous_pmTrace i side
  have hΦ : Continuous (fun z : ℝ × ℝ => Diplom.FF (famCoeff P side z.2) (phiTrace P φm φp side z.2) z.1) :=
    continuous_PhiTrace i side
  set K : Set (ℝ × ℝ) :=
    {z | z.1 ∈ Icc (0:ℝ) P.T ∧ z.2 ∈ sideIv P side ∧
      phiTrace P φm φp side z.1 + δ ≤ z.2 ∧ z.2 ≤ pmTrace P φm φp side z.1} with hK
  have hclosed : IsClosed K := by
    have h1 : IsClosed {z : ℝ × ℝ | z.1 ∈ Icc (0:ℝ) P.T} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {z : ℝ × ℝ | z.2 ∈ sideIv P side} :=
      (isClosed_sideIv P side).preimage continuous_snd
    have h3 : IsClosed {z : ℝ × ℝ | phiTrace P φm φp side z.1 + δ ≤ z.2} :=
      isClosed_le ((hφ.comp continuous_fst).add continuous_const) continuous_snd
    have h4 : IsClosed {z : ℝ × ℝ | z.2 ≤ pmTrace P φm φp side z.1} :=
      isClosed_le continuous_snd (hψ.comp continuous_fst)
    have heq : K = {z : ℝ × ℝ | z.1 ∈ Icc (0:ℝ) P.T}
        ∩ ({z : ℝ × ℝ | z.2 ∈ sideIv P side}
          ∩ ({z : ℝ × ℝ | phiTrace P φm φp side z.1 + δ ≤ z.2}
            ∩ {z : ℝ × ℝ | z.2 ≤ pmTrace P φm φp side z.1})) := by
      ext z
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : K ⊆ Icc (0:ℝ) P.T ×ˢ sideIv P side := fun z hz => ⟨hz.1, hz.2.1⟩
  have hcomp : IsCompact K := (isCompact_Icc.prod (isCompact_sideIv P side)).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := by
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) P.T := ⟨le_rfl, i.h.geometry.period_pos.le⟩
    have hfit0 := hfit 0 h0
    have hmem1 : phiTrace P φm φp side 0 + δ ∈ sideIv P side :=
      sideIv_convex P side (sliceA_mem i 0 side) (pmTrace_mem i side 0)
        (mem_uIcc.mpr (Or.inl ⟨le_add_of_nonneg_right hδ.le, hfit0⟩))
    exact ⟨(0, phiTrace P φm φp side 0 + δ), h0, hmem1, le_rfl, hfit0⟩
  have hΦ' : Continuous (fun z : ℝ × ℝ => Diplom.FF (famCoeff P side z.1) (phiTrace P φm φp side z.1) z.2) := by
    have hswap : Continuous (fun z : ℝ × ℝ => (z.2, z.1)) := by fun_prop
    simpa only [Function.comp_def] using hΦ.comp hswap
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hΦ'.continuousOn
  refine ⟨Diplom.FF (famCoeff P side z₀.1) (phiTrace P φm φp side z₀.1) z₀.2,
    (famCore_side i side z₀.1).pos z₀.2 ⟨by linarith [hz₀.2.2.1], hz₀.2.2.2⟩, ?_⟩
  intro t ht u hu h1 h2
  exact isMinOn_iff.mp hmin (t, u) ⟨ht, hu, h1, h2⟩
theorem exists_ratio_window (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (side : Side) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0:ℝ) P.T, ∀ u ∈ sideIv P side,
      phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
        c * (u - phiTrace P φm φp side t)
          ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u := by
  obtain ⟨a₀, ha₀, hA₀⟩ := exists_a0 i side
  obtain ⟨δ₀, hδ₀, hAw⟩ := exists_Awindow i side ha₀ hA₀
  set δ : ℝ := min δ₀ (q / 2) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hδ₀ (by linarith)
  have hδδ₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_left _ _
  have hfit : ∀ t ∈ Icc (0:ℝ) P.T, phiTrace P φm φp side t + δ ≤ pmTrace P φm φp side t := by
    intro t _
    have h1 := hgap t
    have hlen : q + q' + traceM P φm t ≤ traceP P φp t := by linarith [h1.1, h1.2]
    have h2 : δ ≤ q / 2 := by rw [hδdef]; exact min_le_right _ _
    have hqq : q / 2 ≤ q + q' := by linarith [hq']
    cases side
    · simp only [phiTrace, pmTrace]; linarith
    · simp only [phiTrace, pmTrace]; linarith
  obtain ⟨c₀, hc₀, hband⟩ := exists_min_band_side i side hδ hfit
  have hL : 0 < P.stateHi - P.stateLo := sub_pos.mpr (stateLt i)
  refine ⟨min (a₀ / 2) (c₀ / (P.stateHi - P.stateLo)), lt_min (by linarith) (by positivity), ?_⟩
  intro t ht u hu hlo hhi
  have hφI : phiTrace P φm φp side t ∈ sideIv P side := sliceA_mem i t side
  have hcongr : Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u
      = ∫ v in phiTrace P φm φp side t..u, sliceA P side v t := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    exact famCoeff_eq_sliceA i side t (sideIv_convex P side hφI hu hv)
  have hcon : ContinuousOn (fun v => sliceA P side v t) (sideIv P side) := by
    have hmap : Continuous (fun v : ℝ => (v, t)) := by fun_prop
    exact (contDiffOn_sliceA i side).continuousOn.comp hmap.continuousOn
      (fun v hv => ⟨hv, trivial⟩)
  have hsub : uIcc (phiTrace P φm φp side t) u ⊆ sideIv P side :=
    fun v hv => sideIv_convex P side hφI hu hv
  rcases lt_or_ge u (phiTrace P φm φp side t + δ) with hcase | hcase
  ·
    have hmono : ∫ v in phiTrace P φm φp side t..u, (a₀ / 2)
        ≤ ∫ v in phiTrace P φm φp side t..u, sliceA P side v t := by
      refine intervalIntegral.integral_mono_on (le_of_lt hlo) intervalIntegrable_const
        ((hcon.mono hsub).intervalIntegrable) ?_
      intro v hv
      have hvI : v ∈ sideIv P side :=
        sideIv_convex P side hφI hu (mem_uIcc.mpr (Or.inl ⟨hv.1, hv.2⟩))
      refine hAw t ht v hvI ?_
      have h2 : v - phiTrace P φm φp side t < δ := by linarith [hv.2, hcase]
      rw [abs_of_nonneg (by linarith [hv.1])]
      exact lt_of_lt_of_le h2 hδδ₀
    have hconst : ∫ v in phiTrace P φm φp side t..u, (a₀ / 2)
        = (a₀ / 2) * (u - phiTrace P φm φp side t) := by
      rw [intervalIntegral.integral_const]; ring
    have h1 : min (a₀ / 2) (c₀ / (P.stateHi - P.stateLo)) ≤ a₀ / 2 := min_le_left _ _
    have h2 : 0 ≤ u - phiTrace P φm φp side t := by linarith
    rw [hcongr]
    calc min (a₀ / 2) (c₀ / (P.stateHi - P.stateLo)) * (u - phiTrace P φm φp side t)
        ≤ (a₀ / 2) * (u - phiTrace P φm φp side t) := by nlinarith [h1, h2]
      _ = ∫ v in phiTrace P φm φp side t..u, (a₀ / 2) := hconst.symm
      _ ≤ _ := hmono
  ·
    have hband' := hband t ht u hu hcase hhi
    have hdiff : u - phiTrace P φm φp side t ≤ P.stateHi - P.stateLo := by
      have h1 := (sideIv_bounds P side hu).2
      have h2 := (sideIv_bounds P side hφI).1
      have h3 := edgeHi_sub_edgeLo P side
      linarith
    have hpos : 0 ≤ u - phiTrace P φm φp side t := by linarith
    have h1 : min (a₀ / 2) (c₀ / (P.stateHi - P.stateLo)) ≤ c₀ / (P.stateHi - P.stateLo) :=
      min_le_right _ _
    have h3 : c₀ / (P.stateHi - P.stateLo) * (u - phiTrace P φm φp side t) ≤ c₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      nlinarith [hdiff]
    have h2 : min (a₀ / 2) (c₀ / (P.stateHi - P.stateLo)) * (u - phiTrace P φm φp side t) ≤ c₀ :=
      le_trans (by nlinarith [h1, hpos]) h3
    rw [hcongr]
    linarith [h2, hband']
theorem famCoeff_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t : ℝ} :
    famCoeff P side (t - ⌊t / P.T⌋ * P.T) = famCoeff P side t := by
  cases side
  · simpa only [famCoeff] using sideCoeff_eq_of_rep i .minus (t := t)
  · simp only [famCoeff]
    rw [sideCoeff_eq_of_rep i .plus (t := t)]
theorem phiTrace_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t : ℝ} :
    phiTrace P φm φp side (t - ⌊t / P.T⌋ * P.T) = phiTrace P φm φp side t := by
  cases side
  · exact traceM_eq_of_rep i (t := t)
  · show -traceP P φp (t - ⌊t / P.T⌋ * P.T) = -traceP P φp t
    rw [traceP_eq_of_rep i (t := t)]
theorem pmTrace_eq_of_rep (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t : ℝ} :
    pmTrace P φm φp side (t - ⌊t / P.T⌋ * P.T) = pmTrace P φm φp side t := by
  cases side
  · exact traceP_eq_of_rep i (t := t)
  · show -traceM P φm (t - ⌊t / P.T⌋ * P.T) = -traceM P φm t
    rw [traceM_eq_of_rep i (t := t)]
theorem exists_ratio (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (side : Side) :
    ∃ c : ℝ, 0 < c ∧ ∀ t (u : ℝ), phiTrace P φm φp side t < u →
      u ≤ pmTrace P φm φp side t →
        c * (u - phiTrace P φm φp side t)
          ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u := by
  obtain ⟨c, hc, hc'⟩ := exists_ratio_window i hq hq' hgap side
  refine ⟨c, hc, fun t u h1 h2 => ?_⟩
  have hmem := rep_mem i t
  have hA := famCoeff_eq_of_rep i side (t := t)
  have hφ := phiTrace_eq_of_rep i side (t := t)
  have hψ := pmTrace_eq_of_rep i side (t := t)
  have h1' : phiTrace P φm φp side (t - ⌊t / P.T⌋ * P.T) < u := by rw [hφ]; exact h1
  have h2' : u ≤ pmTrace P φm φp side (t - ⌊t / P.T⌋ * P.T) := by rw [hψ]; exact h2
  have huI : u ∈ sideIv P side :=
    sideIv_convex P side (sliceA_mem i _ side) (pmTrace_mem i side _)
      (mem_uIcc.mpr (Or.inl ⟨h1'.le, h2'⟩))
  have hres := hc' _ hmem u huI h1' h2'
  simpa only [hφ, hψ, hA] using hres
theorem exists_sliceA_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t (y : ℝ), y ∈ sideIv P side → |sliceA P side y t| ≤ A := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ => sliceA P side z.1 z.2)
      (sideIv P side ×ˢ Icc (0:ℝ) P.T) :=
    (contDiffOn_sliceA i side).continuousOn.mono (fun z hz => ⟨hz.1, trivial⟩)
  obtain ⟨M, hM⟩ := ((isCompact_sideIv P side).prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t y hy => ?_⟩
  have hmem := rep_mem i t
  have hper := (sliceA_periodic i side hy).int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
  have hpt : t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t := by ring
  rw [hpt] at hper
  have h1 := hM (y, t - ⌊t / P.T⌋ * P.T) ⟨hy, hmem⟩
  rw [hper]
  exact h1.trans (le_max_left _ _)
theorem Qloc_eq_famQ0 (P : EquationData) (φm φp : Field) (q q' : ℝ) (side : Side) (ξ t p : ℝ) :
    Qloc P φm φp q q' side ξ t p
      = famQ0 (famCoeff P side t) (phiTrace P φm φp side t) (pmTrace P φm φp side t) ξ
          (pclamp P φm φp q q' side t p) := by
  cases side <;> rfl
theorem Qloc_tail_of (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {c : ℝ}
    (hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
      c * (u - phiTrace P φm φp side t)
        ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∀ t (ξ : ℝ) (p : ℝ), ξ ≤ 0 →
      |Qloc P φm φp q q' side ξ t p|
        ≤ (P.stateHi - P.stateLo) * Real.exp (c * ξ) := by
  intro t ξ p hξ
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  have hcore := famCore_side i side t
  have hQ := hcore.famQ0_tail_zero hc (fun u hu => hratio t u hu.1 hu.2)
    (p := pclamp P φm φp q q' side t p) ⟨hlt.1, hlt.2⟩ hξ
  have hpos := hcore.famQ0_nonneg (p := pclamp P φm φp q q' side t p) ⟨hlt.1, hlt.2⟩ hξ
  have hle : pmTrace P φm φp side t - phiTrace P φm φp side t ≤ P.stateHi - P.stateLo := by
    have h1 := (sideIv_bounds P side (pmTrace_mem i side t)).2
    have h2 := (sideIv_bounds P side (sliceA_mem i t side)).1
    have h3 := edgeHi_sub_edgeLo P side
    linarith
  rw [Qloc_eq_famQ0, abs_of_pos hpos]
  calc famQ0 (famCoeff P side t) (phiTrace P φm φp side t) (pmTrace P φm φp side t) ξ
        (pclamp P φm φp q q' side t p)
      ≤ (pmTrace P φm φp side t - phiTrace P φm φp side t) * Real.exp (c * ξ) := hQ
    _ ≤ (P.stateHi - P.stateLo) * Real.exp (c * ξ) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
theorem Qloc_deriv_tail_of (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {c : ℝ}
    (hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
      c * (u - phiTrace P φm φp side t)
        ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t (ξ : ℝ) (p : ℝ), ξ ≤ 0 →
      |deriv (fun y => Qloc P φm φp q q' side y t p) ξ| ≤ C * Real.exp (c * ξ) := by
  obtain ⟨A, hA0, hA⟩ := exists_sliceA_bound i side
  have hL : 0 < P.stateHi - P.stateLo := sub_pos.mpr (stateLt i)
  have hC : 0 < (A + 1) * (P.stateHi - P.stateLo) := by nlinarith
  refine ⟨(A + 1) * (P.stateHi - P.stateLo), hC, fun t ξ p hξ => ?_⟩
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  have hmem := Qloc_mem i hq hq' hgap side (ξ := ξ) (t := t) (p := p) hξ
  have hφI := sliceA_mem i t side
  have hd := Qloc_ode i hq hq' hgap side (ξ := ξ) (t := t) (p := p) hξ
  have hqmem := (famCore_side i side t).famQ0_mem (p := pclamp P φm φp q q' side t p) ⟨hlt.1, hlt.2⟩ hξ
  have hqmem' : Qloc P φm φp q q' side ξ t p
      ∈ Ioc 0 (pmTrace P φm φp side t - phiTrace P φm φp side t) := by
    rw [Qloc_eq_famQ0]; exact hqmem
  have hamp_le : phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p
      ≤ pmTrace P φm φp side t := by linarith [hqmem'.2]
  have hFFnn : 0 ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t)
      (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p) :=
    ((famCore_side i side t).pos (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p)
      ⟨by linarith [hqmem'.1], hamp_le⟩).le
  have hcongr : Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t)
        (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p)
      = ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p),
          sliceA P side v t := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    exact famCoeff_eq_sliceA i side t (sideIv_convex P side hφI hmem hv)
  have hcon : ContinuousOn (fun v => sliceA P side v t) (sideIv P side) := by
    have hmap : Continuous (fun v : ℝ => (v, t)) := by fun_prop
    exact (contDiffOn_sliceA i side).continuousOn.comp hmap.continuousOn
      (fun v hv => ⟨hv, trivial⟩)
  have hsub : uIcc (phiTrace P φm φp side t)
      (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p) ⊆ sideIv P side :=
    fun v hv => sideIv_convex P side hφI hmem hv
  have hmono : ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p),
        sliceA P side v t ≤ A * Qloc P φm φp q q' side ξ t p := by
    have h1 : ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p),
          sliceA P side v t
        ≤ ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p), A := by
      refine intervalIntegral.integral_mono_on (by linarith [hqmem'.1]) ((hcon.mono hsub).intervalIntegrable)
        intervalIntegrable_const ?_
      intro v hv
      exact (le_abs_self _).trans
        (hA t v (sideIv_convex P side hφI hmem (mem_uIcc.mpr (Or.inl ⟨hv.1, hv.2⟩))))
    have h2 : ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p), A
        = A * Qloc P φm φp q q' side ξ t p := by
      rw [intervalIntegral.integral_const]; ring
    rw [h2] at h1
    exact h1
  have htail := Qloc_tail_of i side hc hratio hq hq' hgap t ξ p hξ
  rw [hd.deriv, abs_of_nonneg hFFnn, hcongr]
  calc ∫ v in phiTrace P φm φp side t..(phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p),
        sliceA P side v t
      ≤ A * Qloc P φm φp q q' side ξ t p := hmono
    _ ≤ A * ((P.stateHi - P.stateLo) * Real.exp (c * ξ)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) htail) hA0
    _ ≤ ((A + 1) * (P.stateHi - P.stateLo)) * Real.exp (c * ξ) := by
        have h1 : 0 < Real.exp (c * ξ) := Real.exp_pos _
        nlinarith [hA0, hL, h1.le]
theorem Hfam_decay_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧ ∀ t (p : ℝ) (ξ : ℝ), ξ ≤ 0 →
      |Hfam (E := E) P φm φp q q' p ξ t| ≤ B * Real.exp (-k * |ξ|) := by
  obtain ⟨c, hc, hratio⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨C, hC, hD⟩ := Qloc_deriv_tail_of i .minus hc hratio hq hq' hgap
  have hQ := Qloc_tail_of i .minus hc hratio hq hq' hgap
  have hL : 0 < P.stateHi - P.stateLo := sub_pos.mpr (stateLt i)
  have h12 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  set Cm : ℝ := max C (P.stateHi - P.stateLo) with hCm
  have hCm0 : 0 < Cm := lt_max_of_lt_right hL
  obtain ⟨B, hB, henv⟩ := DiplomPhysical.Pullback.WeightedSource.left_source_envelope i.h i.hE
    (i.hx.of_le h12) (i.hum.of_le h12) i.hAm i.hfm i.pAm i.pfm (C := Cm) hCm0.le hc
  refine ⟨B, hB, c / 2, by linarith, ?_⟩
  intro t p ξ hξ
  have hexp : Real.exp (c * ξ) = Real.exp (-c * |ξ|) := by
    rw [abs_of_nonpos hξ]; ring_nf
  have hq1 : |Qloc P φm φp q q' .minus ξ t p| ≤ Cm * Real.exp (-c * |ξ|) := by
    refine le_trans (hQ t ξ p hξ) ?_
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hq2 : |deriv (fun y => Qloc P φm φp q q' .minus y t p) ξ| ≤ Cm * Real.exp (-c * |ξ|) := by
    refine le_trans (hD t ξ p hξ) ?_
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hmem := Qloc_mem i hq hq' hgap .minus (ξ := ξ) (t := t) (p := p) hξ
  have hmemY : φm (P.x0 t) t + Qloc P φm φp q q' .minus ξ t p ∈ Icc P.stateLo P.stateHi := hmem
  exact henv t ξ (Qloc P φm φp q q' .minus ξ t p)
    (deriv (fun y => Qloc P φm φp q q' .minus y t p) ξ) hmemY hq1 hq2
end Rev128SecondOrderBarrier
