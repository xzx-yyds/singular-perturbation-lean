import SingularPerturbation.SecondOrder.Rev128SecQ1Data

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
theorem continuous_sideCoeff_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (fun z : ℝ × ℝ => sideCoeff P side z.2 z.1) := by
  have hx0 : Continuous (fun z : ℝ × ℝ => P.x0 z.2) := i.hx.continuous.comp continuous_snd
  have hcont : Continuous (fun z : ℝ × ℝ => (⟨(clampState P z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint)) := by
    refine Continuous.prodMk ?_ continuous_const
    refine Continuous.prodMk ?_ ?_
    · exact (clampState_continuous P).comp continuous_fst
    · exact hx0.prodMk continuous_snd
  have hmem : ∀ z : ℝ × ℝ, (⟨(clampState P z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint) ∈ Kminus P E := by
    intro z
    exact ⟨⟨clampState_mem P i.h.geometry.state_order z.1, interface_mem_left i z.2⟩,
      ⟨le_rfl, i.hE.le⟩⟩
  have hmemP : ∀ z : ℝ × ℝ, (⟨(clampState P z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint) ∈ Kplus P E := by
    intro z
    exact ⟨⟨clampState_mem P i.h.geometry.state_order z.1, interface_mem_right i z.2⟩,
      ⟨le_rfl, i.hE.le⟩⟩
  cases side
  · have h3 : ContDiffOn ℝ 3 (full P.Am) (Kminus P E) := i.hAm4.of_le (by norm_num)
    have := h3.continuousOn.comp_continuous hcont hmem
    simpa only [sideCoeff, sideSlice, full, Function.comp_def] using this
  · have h3 : ContDiffOn ℝ 3 (full P.Ap) (Kplus P E) := i.hAp4.of_le (by norm_num)
    have := h3.continuousOn.comp_continuous hcont hmemP
    simpa only [sideCoeff, sideSlice, full, Function.comp_def] using this
theorem continuous_primitive_param_gen {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, f z p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set lo : ℝ := min 0 (p₀.1 - 1) with hlo
  set hi : ℝ := max 0 (p₀.1 + 1) with hhi
  have hlo0 : lo ≤ 0 := by rw [hlo]; exact min_le_left _ _
  have hhi0 : 0 ≤ hi := by rw [hhi]; exact le_max_left _ _
  have hlole : lo ≤ p₀.1 - 1 := by rw [hlo]; exact min_le_right _ _
  have hhile : p₀.1 + 1 ≤ hi := by rw [hhi]; exact le_max_right _ _
  have hp₀lo : lo ≤ p₀.1 := by linarith
  have hp₀hi : p₀.1 ≤ hi := by linarith
  have hboxsub : (Icc lo hi ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) ⊆ univ := subset_univ _
  have hfbox : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Icc lo hi ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) := hf.continuousOn.mono hboxsub
  have hK : IsCompact (Icc lo hi ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous hfbox
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfbox
  have hM1 : (0 : ℝ) < max M 0 + 1 := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hA1 : (0 : ℝ) < 1 + |p₀.1| := by positivity
  obtain ⟨η, hηpos, hη⟩ := hUC (ε / 4 / (1 + |p₀.1|)) (by positivity)
  refine ⟨min (min η (ε / 4 / (max M 0 + 1))) 1,
    lt_min (lt_min hηpos (by positivity)) zero_lt_one, ?_⟩
  rintro ⟨s, t⟩ hdist
  have hdist1 : |s - p₀.1| ≤ dist (s, t) p₀ := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inl le_rfl
  have hdist2 : |t - p₀.2| ≤ dist (s, t) p₀ := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inr le_rfl
  have hsδ : |s - p₀.1| < min (min η (ε / 4 / (max M 0 + 1))) 1 := lt_of_le_of_lt hdist1 hdist
  have htδ : |t - p₀.2| < min (min η (ε / 4 / (max M 0 + 1))) 1 := lt_of_le_of_lt hdist2 hdist
  have hδη : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ η :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδM : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ ε / 4 / (max M 0 + 1) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ 1 := min_le_right _ _
  have hd1 : |s - p₀.1| < 1 := lt_of_lt_of_le hsδ hδ1
  have hsI : s ∈ Icc lo hi := by
    rw [abs_lt] at hd1
    exact ⟨by linarith [hd1.1, hlole], by linarith [hd1.2, hhile]⟩
  have htcd : t ∈ Icc (p₀.2 - 1) (p₀.2 + 1) := by
    have h2 : |t - p₀.2| < 1 := lt_of_lt_of_le htδ hδ1
    rw [abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have ht0cd : p₀.2 ∈ Icc (p₀.2 - 1) (p₀.2 + 1) := ⟨by linarith, by linarith⟩
  have h0I : (0 : ℝ) ∈ Icc lo hi := ⟨hlo0, hhi0⟩
  have hp₀I : p₀.1 ∈ Icc lo hi := ⟨hp₀lo, hp₀hi⟩
  have hcont1 : ContinuousOn (fun z => f z t) (Icc lo hi) := by
    have := hfbox.comp (f := fun z : ℝ => (z, t))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, htcd⟩)
    simpa only [Function.comp_def] using this
  have hcont0 : ContinuousOn (fun z => f z p₀.2) (Icc lo hi) := by
    have := hfbox.comp (f := fun z : ℝ => (z, p₀.2))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, ht0cd⟩)
    simpa only [Function.comp_def] using this
  have hsub01 : uIcc (0 : ℝ) p₀.1 ⊆ Icc lo hi := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h0I.1.trans h1, h2.trans hp₀I.2⟩
    · exact ⟨hp₀I.1.trans h1, h2.trans h0I.2⟩
  have hsub1s : uIcc p₀.1 s ⊆ Icc lo hi := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hp₀I.1.trans h1, h2.trans hsI.2⟩
    · exact ⟨hsI.1.trans h1, h2.trans hp₀I.2⟩
  have hsub10 : uIcc p₀.1 (0 : ℝ) ⊆ Icc lo hi := by
    rw [uIcc_comm]
    exact hsub01
  have hint1 : IntervalIntegrable (fun z => f z t) volume (0 : ℝ) p₀.1 :=
    (hcont1.mono hsub01).intervalIntegrable
  have hint2 : IntervalIntegrable (fun z => f z t) volume p₀.1 s :=
    (hcont1.mono hsub1s).intervalIntegrable
  have hint0 : IntervalIntegrable (fun z => f z p₀.2) volume (0 : ℝ) p₀.1 :=
    (hcont0.mono hsub01).intervalIntegrable
  have hmemS : ∀ z ∈ uIoc p₀.1 s, z ∈ Icc lo hi := by
    intro z hz
    rw [mem_uIoc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hp₀I.1.trans h1.le, h2.trans hsI.2⟩
    · exact ⟨hsI.1.trans h1.le, h2.trans hp₀I.2⟩
  have hmemV : ∀ z ∈ uIoc (0 : ℝ) p₀.1, z ∈ Icc lo hi := by
    intro z hz
    rw [mem_uIoc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h0I.1.trans h1.le, h2.trans hp₀I.2⟩
    · exact ⟨hp₀I.1.trans h1.le, h2.trans h0I.2⟩
  have hslant : ‖∫ z in p₀.1..s, f z t‖ ≤ max M 0 * |s - p₀.1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := p₀.1) (b := s)
      (f := fun z => f z t) (fun z hz => ?_)
    exact (hM (z, t) ⟨hmemS z hz, htcd⟩).trans (le_max_left _ _)
  have hvert : ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖
      ≤ ε / 4 / (1 + |p₀.1|) * |p₀.1| := by
    have hCmaj : ∀ z ∈ uIoc (0 : ℝ) p₀.1, ‖f z t - f z p₀.2‖ ≤ ε / 4 / (1 + |p₀.1|) := by
      intro z hz
      have hzI : z ∈ Icc lo hi := hmemV z hz
      have hd' : dist (z, t) (z, p₀.2) < η := by
        rw [dist_prod_same_left, Real.dist_eq]
        exact lt_of_lt_of_le htδ hδη
      exact le_of_lt (by
        simpa only [Real.dist_eq, Real.norm_eq_abs] using
          hη (z, t) ⟨hzI, htcd⟩ (z, p₀.2) ⟨hzI, ht0cd⟩ hd')
    simpa only [sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p₀.1)
        (f := fun z => f z t - f z p₀.2) hCmaj
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := p₀.1) (c := s) hint1 hint2
  have hsub_int := intervalIntegral.integral_sub hint1 hint0
  have hsplit1 : (∫ z in (0 : ℝ)..s, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z t)
      = ∫ z in p₀.1..s, f z t := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact hadj.symm
  have hsplit2 : (∫ z in (0 : ℝ)..p₀.1, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z p₀.2)
      = ∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2) := hsub_int.symm
  have hkey : (∫ z in (0 : ℝ)..s, f z t) - (∫ z in (0 : ℝ)..p₀.1, f z p₀.2)
      = (∫ z in p₀.1..s, f z t) + (∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)) := by
    rw [← hsplit1, ← hsplit2]; ring
  have hdelta : (max M 0 + 1) * min (min η (ε / 4 / (max M 0 + 1))) 1 ≤ ε / 4 := by
    have h3 := mul_le_mul_of_nonneg_left hδM hM1.le
    refine h3.trans_eq ?_
    field_simp
  have hb1 : ‖∫ z in p₀.1..s, f z t‖ ≤ ε / 4 := by
    have h4 : max M 0 * |s - p₀.1|
        ≤ (max M 0 + 1) * min (min η (ε / 4 / (max M 0 + 1))) 1 := by
      have h5 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
      nlinarith [hsδ.le, abs_nonneg (s - p₀.1)]
    exact hslant.trans (h4.trans hdelta)
  have hb2 : ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖ ≤ ε / 4 := by
    have h3 : ε / 4 / (1 + |p₀.1|) * |p₀.1|
        ≤ ε / 4 / (1 + |p₀.1|) * (1 + |p₀.1|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg p₀.1]) (by positivity)
    have h4 : ε / 4 / (1 + |p₀.1|) * (1 + |p₀.1|) = ε / 4 := by field_simp
    exact hvert.trans (h3.trans_eq h4)
  rw [Real.dist_eq, hkey]
  calc |(∫ z in p₀.1..s, f z t) + ∫ z in (0 : ℝ)..p₀.1, f z t - f z p₀.2|
      ≤ ‖∫ z in p₀.1..s, f z t‖ + ‖∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (∫ z in p₀.1..s, f z t) (∫ z in (0 : ℝ)..p₀.1, (f z t - f z p₀.2))
    _ ≤ ε / 4 + ε / 4 := add_le_add hb1 hb2
    _ = ε / 2 := by ring
    _ < ε := by linarith
noncomputable def traceOut (P : EquationData) (φm φp : Field) : Side → ℝ → ℝ
  | .minus => fun t => φm (P.x0 t) t
  | .plus => fun t => φp (P.x0 t) t
theorem continuous_trace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (traceOut P φm φp side) := by
  cases side
  · exact (DiplomPhysical.Pullback.JointCThree.left_trace_c3 i.h i.hx i.sAm i.sfm i.hum).continuous
  · exact (DiplomPhysical.Pullback.JointCThree.right_trace_c3 i.h i.hx i.sAp i.sfp i.hup).continuous
theorem continuous_phi_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (fun z : ℝ × ℝ => Diplom.FF (sideCoeff P side z.2) (traceOut P φm φp side z.2) z.1) := by
  have hf : Continuous (fun p : ℝ × ℝ => sideCoeff P side p.2 p.1) := continuous_sideCoeff_joint i side
  have hprim : Continuous (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..p.1, sideCoeff P side p.2 z) := by
    have h := continuous_primitive_param_gen (f := fun z t => sideCoeff P side t z) (by simpa only using hf)
    simpa only using h
  have hbase : Continuous (fun p : ℝ × ℝ =>
      ∫ z in (0 : ℝ)..(traceOut P φm φp side p.2), sideCoeff P side p.2 z) := by
    have hmap : Continuous (fun p : ℝ × ℝ => (traceOut P φm φp side p.2, p.2)) :=
      ((continuous_trace i side).comp continuous_snd).prodMk continuous_snd
    have h := hprim.comp hmap
    simpa only [Function.comp_def] using h
  refine (hprim.sub hbase).congr (fun p => ?_)
  have hg : Continuous (fun z : ℝ => sideCoeff P side p.2 z) :=
    hf.comp (continuous_id.prodMk continuous_const)
  simp only [Diplom.FF]
  exact intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 p.1)
    (hg.intervalIntegrable 0 (traceOut P φm φp side p.2))
theorem continuousOn_invPhi_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContinuousOn (fun z : ℝ × ℝ =>
      (Diplom.FF (sideCoeff P side z.2) (traceOut P φm φp side z.2) z.1)⁻¹)
      {z : ℝ × ℝ | Diplom.FF (sideCoeff P side z.2) (traceOut P φm φp side z.2) z.1 ≠ 0} :=
  (continuous_phi_joint i side).continuousOn.inv₀ (fun _ hz => hz)
end Rev128SecondOrderBarrier
