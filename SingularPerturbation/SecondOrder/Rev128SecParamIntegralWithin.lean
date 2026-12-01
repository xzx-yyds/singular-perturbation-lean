import SingularPerturbation.SecondOrder.Rev128SecParamIntegralC3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace Rev128SecondOrderBarrier
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
def unitStrip (X : Type u) [NormedAddCommGroup X] : Set (ℝ × X) :=
  Icc (0:ℝ) 1 ×ˢ (univ : Set X)
omit [NormedSpace ℝ X] [ProperSpace X] in
theorem mem_unitStrip {X : Type u} [NormedAddCommGroup X] {p : ℝ × X} :
    p ∈ unitStrip X ↔ p.1 ∈ Icc (0:ℝ) 1 := by
  simp [unitStrip]
omit [ProperSpace X] in
theorem uniqueDiffOn_unitStrip : UniqueDiffOn ℝ (unitStrip X) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
omit [ProperSpace X] in
omit [NormedSpace ℝ X] in
theorem fibre_left {F : Type u} [TopologicalSpace F] {G : ℝ × X → F} {τ : ℝ} {x : X}
    (hτ : τ ∈ Icc (0:ℝ) 1) (h : ContinuousWithinAt G (unitStrip X) (τ, x)) :
    ContinuousAt (fun y => G (τ, y)) x := by
  have hmaps : MapsTo (fun y : X => (τ, y)) (univ : Set X) (unitStrip X) :=
    fun y _ => mem_unitStrip.mpr hτ
  have hc : ContinuousWithinAt (fun y : X => (τ, y)) univ x :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  have hcomp : ContinuousWithinAt (fun y : X => G (τ, y)) univ x :=
    ContinuousWithinAt.comp (f := fun y : X => (τ, y)) h hc hmaps
  rwa [continuousWithinAt_univ] at hcomp
omit [ProperSpace X] in
omit [NormedSpace ℝ X] in
theorem fibre_right {F : Type u} [TopologicalSpace F] {G : ℝ × X → F} {τ : ℝ} {x : X}
    (h : ContinuousWithinAt G (unitStrip X) (τ, x)) :
    ContinuousWithinAt (fun r => G (r, x)) (Icc (0:ℝ) 1) τ := by
  have hc : ContinuousWithinAt (fun r : ℝ => (r, x)) (Icc (0:ℝ) 1) τ :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have hmaps : MapsTo (fun r : ℝ => (r, x)) (Icc (0:ℝ) 1) (unitStrip X) :=
    fun r hr => mem_unitStrip.mpr hr
  exact ContinuousWithinAt.comp (f := fun r : ℝ => (r, x)) h hc hmaps
omit [ProperSpace X] in
theorem exists_tube_contDiffWithinAt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → X → F} {n : ℕ} {x₀ : X}
    (hg : ∀ τ ∈ Icc (0:ℝ) 1,
      ContDiffWithinAt ℝ n (fun p : ℝ × X => g p.1 p.2) (unitStrip X) (τ, x₀)) :
    ∃ e : ℝ, 0 < e ∧ ∀ p : ℝ × X, p.1 ∈ Icc (0:ℝ) 1 → dist p.2 x₀ < e →
      ContDiffWithinAt ℝ n (fun p : ℝ × X => g p.1 p.2) (unitStrip X) p := by
  have key : ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ (t ∈ Icc (0:ℝ) 1 → ∀ p : ℝ × X,
      p.1 ∈ Icc (0:ℝ) 1 → |p.1 - t| < ε → dist p.2 x₀ < ε →
        ContDiffWithinAt ℝ n (fun q : ℝ × X => g q.1 q.2) (unitStrip X) p) := by
    intro t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨u, huo, hxu, huc⟩ :=
        (hg t ht).contDiffOn' (m := (n : ℕ∞ω)) le_rfl (fun hh => absurd hh (by simp))
      rw [show (insert (t, x₀) (unitStrip X)) = unitStrip X from
        insert_eq_of_mem (mem_unitStrip.mpr ht)] at huc
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp huo (t, x₀) hxu
      refine ⟨ε, hε, fun _ p hp hpe hpd => ?_⟩
      have hdist : dist p (t, x₀) < ε := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
        exact ⟨hpe, hpd⟩
      have hpV : p ∈ unitStrip X ∩ u :=
        ⟨mem_unitStrip.mpr hp, hball (by rw [Metric.mem_ball]; exact hdist)⟩
      refine (huc.contDiffWithinAt hpV).mono_of_mem_nhdsWithin ?_
      obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.mp huo p hpV.2
      exact Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun y hy => ⟨hy.2, hδu hy.1⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose ε hε hkey using key
  have hcov : Icc (0:ℝ) 1 ⊆ ⋃ t : Icc (0:ℝ) 1, Ioo (t.1 - ε t.1) (t.1 + ε t.1) := by
    intro s hs
    refine mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [mem_Ioo, Subtype.coe_mk]
    have h := hε s
    constructor <;> linarith
  obtain ⟨t₀, ht₀⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0:ℝ) 1 => Ioo (t.1 - ε t.1) (t.1 + ε t.1)) (fun _ => isOpen_Ioo) hcov
  have hne : t₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem := ht₀ h0
    rw [hempty] at hmem
    simp at hmem
  have hinf : (0:ℝ) < t₀.inf' hne (fun i => ε i.1) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hε i.1
  refine ⟨t₀.inf' hne (fun i => ε i.1), hinf, fun p hp hd => ?_⟩
  have hmem : p.1 ∈ ⋃ i ∈ t₀, Ioo (i.1 - ε i.1) (i.1 + ε i.1) := ht₀ hp
  simp only [mem_iUnion] at hmem
  obtain ⟨b, hb, htb⟩ := hmem
  have hb' : b ∈ t₀ := by simpa using hb
  rw [mem_Ioo] at htb
  have hei : t₀.inf' hne (fun i => ε i.1) ≤ ε b.1 := Finset.inf'_le _ hb'
  have hlt : dist p.2 x₀ < ε b.1 := lt_of_lt_of_le hd hei
  have h1 : |p.1 - b.1| < ε b.1 := by
    rw [abs_lt]
    constructor <;> linarith [htb.1, htb.2]
  exact hkey (b : ℝ) b.2 p hp h1 hlt
noncomputable def paramDerivWithin {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → X → F) (τ : ℝ) (x : X) : X →L[ℝ] F :=
  (fderivWithin ℝ (fun q : ℝ × X => g q.1 q.2) (unitStrip X) (τ, x)).comp
    (ContinuousLinearMap.inr ℝ ℝ X)
omit [ProperSpace X] in
theorem paramDerivWithin_eq {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → X → F) (τ : ℝ) (x : X) :
    paramDerivWithin g τ x =
      (fderivWithin ℝ (fun q : ℝ × X => g q.1 q.2) (unitStrip X) (τ, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ X) := rfl
theorem contDiffAt_unitIntegral_within :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : ℝ → X → F} {x₀ : X},
      (∀ τ ∈ Icc (0:ℝ) 1,
        ContDiffWithinAt ℝ n (fun p : ℝ × X => g p.1 p.2) (unitStrip X) (τ, x₀)) →
      ContDiffAt ℝ n (fun x => ∫ τ in (0:ℝ)..1, g τ x) x₀ := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ g x₀ hg
    obtain ⟨e, he, htube⟩ := exists_tube_contDiffWithinAt (n := 0) hg
    have huIoc : ∀ {t : ℝ}, t ∈ uIoc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hGcont : ContinuousOn (fun p : ℝ × X => g p.1 p.2)
        (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x₀ (e/2)) := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hx' : dist x x₀ < e := by
        have := Metric.mem_closedBall.mp hx
        linarith
      exact ContinuousWithinAt.mono (htube (τ, x) hτ hx').continuousWithinAt
        (fun z hz => mem_unitStrip.mpr hz.1)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc.prod (isCompact_closedBall x₀ (e/2))) hGcont
    have hpoint : ∀ x : X, dist x x₀ < e/2 →
        ContinuousAt (fun y => ∫ τ in (0:ℝ)..1, g τ y) x := by
      intro x hx
      have hgap : (0:ℝ) < e/2 - dist x x₀ := by linarith
      have hxe : dist x x₀ < e := by linarith
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun y τ => g τ y) (x₀ := x) (bound := fun _ => C) (a := (0:ℝ)) (b := 1) ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        have hye : dist y x₀ < e := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        have hcont : ContinuousOn (fun τ : ℝ => g τ y) (Icc (0:ℝ) 1) :=
          fun τ hτ => fibre_right ((htube (τ, y) hτ hye).continuousWithinAt)
        exact ContinuousOn.aestronglyMeasurable (μ := volume)
          (hcont.mono (fun τ hτ => huIoc hτ)) measurableSet_uIoc
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        filter_upwards with τ hτ
        have hye : dist y x₀ ≤ e/2 := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        exact hC (τ, y) ⟨huIoc hτ, Metric.mem_closedBall.mpr hye⟩
      · exact intervalIntegrable_const
      · filter_upwards with τ hτ
        exact fibre_left (huIoc hτ) (htube (τ, x) (huIoc hτ) hxe).continuousWithinAt
    exact contDiffAt_zero.mpr ⟨Metric.ball x₀ (e/2),
      Metric.ball_mem_nhds x₀ (by linarith), fun x hx => (hpoint x hx).continuousWithinAt⟩
  | succ k ih =>
    intro F _ _ _ g x₀ hg
    obtain ⟨e, he, htube⟩ := exists_tube_contDiffWithinAt (n := k + 1) hg
    have huIoc : ∀ {t : ℝ}, t ∈ uIoc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hmono : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by simp
    have hpar_all : ∀ τ ∈ Icc (0:ℝ) 1, ∀ x : X, dist x x₀ < e →
        ContDiffWithinAt ℝ k (fun p : ℝ × X => paramDerivWithin g p.1 p.2)
          (unitStrip X) (τ, x) := by
      intro τ hτ x hx
      have hmem : (τ, x) ∈ unitStrip X := mem_unitStrip.mpr hτ
      have hfd := (htube (τ, x) hτ hx).fderivWithin_right
        (uniqueDiffOn_unitStrip (X := X)) hmono hmem
      have hconst : ContDiffWithinAt ℝ k
          (fun _ : ℝ × X => (ContinuousLinearMap.inr ℝ ℝ X : X →L[ℝ] ℝ × X))
          (unitStrip X) (τ, x) := contDiffWithinAt_const
      exact hfd.clm_comp hconst
    have hpar : ∀ τ ∈ Icc (0:ℝ) 1,
        ContDiffWithinAt ℝ k (fun p : ℝ × X => paramDerivWithin g p.1 p.2)
          (unitStrip X) (τ, x₀) :=
      fun τ hτ => hpar_all τ hτ x₀ (by rw [dist_self]; linarith)
    have hD : ContDiffAt ℝ k (fun x => ∫ τ in (0:ℝ)..1, paramDerivWithin g τ x) x₀ :=
      ih (F := X →L[ℝ] F) hpar
    have hpardcont : ContinuousOn (fun p : ℝ × X => paramDerivWithin g p.1 p.2)
        (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x₀ (e/2)) := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      have hy' : dist y x₀ < e := by
        have := Metric.mem_closedBall.mp hy
        linarith
      exact ContinuousWithinAt.mono (hpar_all τ hτ y hy').continuousWithinAt
        (fun z hz => mem_unitStrip.mpr hz.1)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc.prod (isCompact_closedBall x₀ (e/2))) hpardcont
    have hderiv : ∀ x : X, dist x x₀ < e/2 →
        HasFDerivAt (fun y => ∫ τ in (0:ℝ)..1, g τ y)
          (∫ τ in (0:ℝ)..1, paramDerivWithin g τ x) x := by
      intro x hx
      have hgap : (0:ℝ) < e/2 - dist x x₀ := by linarith
      have hxe : dist x x₀ < e := by linarith
      have hs : Metric.ball x₀ (e/2) ∈ 𝓝 x := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x hgap) ?_
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        linarith [dist_triangle y x x₀]
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := x)
        (s := Metric.ball x₀ (e/2)) (bound := fun _ => C)
        (F := fun y τ => g τ y) (F' := fun y τ => paramDerivWithin g τ y) hs ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        have hye : dist y x₀ < e := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        have hcont : ContinuousOn (fun τ : ℝ => g τ y) (Icc (0:ℝ) 1) :=
          fun τ hτ => fibre_right ((htube (τ, y) hτ hye).continuousWithinAt)
        exact ContinuousOn.aestronglyMeasurable (μ := volume)
          (hcont.mono (fun τ hτ => huIoc hτ)) measurableSet_uIoc
      · refine ContinuousOn.intervalIntegrable ?_
        intro τ hτ
        rw [uIcc_of_le zero_le_one] at hτ
        exact ContinuousWithinAt.mono (fibre_right ((htube (τ, x) hτ hxe).continuousWithinAt))
          (by rw [uIcc_of_le zero_le_one])
      · have hcont : ContinuousOn (fun τ : ℝ => paramDerivWithin g τ x) (Icc (0:ℝ) 1) :=
          fun τ hτ => fibre_right (hpar_all τ hτ x hxe).continuousWithinAt
        exact ContinuousOn.aestronglyMeasurable (μ := volume)
          (hcont.mono (fun τ hτ => huIoc hτ)) measurableSet_uIoc
      · filter_upwards with τ hτ
        intro y hy
        have hy' : dist y x₀ ≤ e/2 := le_of_lt (Metric.mem_ball.mp hy)
        exact hC (τ, y) ⟨huIoc hτ, Metric.mem_closedBall.mpr hy'⟩
      · exact intervalIntegrable_const
      · have hae : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIoc (0:ℝ) 1 → τ ∈ Ioo (0:ℝ) 1 := by
          have h1 : Ioo (0:ℝ) 1 =ᵐ[volume] uIoc (0:ℝ) 1 := by
            rw [uIoc_of_le zero_le_one]
            exact Ioo_ae_eq_Ioc
          filter_upwards [h1] with τ hτ hmem
          exact hτ.mpr hmem
        filter_upwards [hae] with τ hτim hτ
        have hτint : τ ∈ Ioo (0:ℝ) 1 := hτim hτ
        intro y hy
        have hye : dist y x₀ < e := by
          have hy' : dist y x₀ ≤ e/2 := le_of_lt (Metric.mem_ball.mp hy)
          linarith
        have hnb : unitStrip X ∈ 𝓝 (τ, y) := by
          have hopen : IsOpen (Ioo (0:ℝ) 1 ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
          exact Filter.mem_of_superset (hopen.mem_nhds ⟨hτint, mem_univ y⟩)
            (fun z hz => mem_unitStrip.mpr ⟨hz.1.1.le, hz.1.2.le⟩)
        have hAt : ContDiffAt ℝ (k + 1) (fun q : ℝ × X => g q.1 q.2) (τ, y) :=
          (htube (τ, y) (huIoc hτ) hye).contDiffAt hnb
        have hd := (hAt.differentiableAt (by simp)).hasFDerivAt
        have heq : fderivWithin ℝ (fun q : ℝ × X => g q.1 q.2) (unitStrip X) (τ, y)
            = fderiv ℝ (fun q : ℝ × X => g q.1 q.2) (τ, y) :=
          fderivWithin_of_mem_nhds hnb
        rw [paramDerivWithin_eq, heq]
        exact hasFDerivAt_section hd
    have hstep : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by simp
    rw [hstep]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun x => ∫ τ in (0:ℝ)..1, paramDerivWithin g τ x,
        ⟨Metric.ball x₀ (e/2), Metric.ball_mem_nhds x₀ (by linarith),
          fun x hx => hderiv x hx⟩, hD⟩
end Rev128SecondOrderBarrier
