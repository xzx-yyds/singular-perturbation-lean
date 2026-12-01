import SingularPerturbation.SecondOrder.Rev128SecDecay

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace Rev128SecondOrderBarrier
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
omit [ProperSpace X] in
theorem hasFDerivAt_prodMk_right {t : ℝ} (x : X) :
    HasFDerivAt (fun y : X => (t, y)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
  (hasFDerivAt_const (x := x) (c := t)).prodMk (hasFDerivAt_id x)
omit [ProperSpace X] in
theorem hasFDerivAt_section {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × X → F} {t : ℝ} {x : X} {L : ℝ × X →L[ℝ] F} (hG : HasFDerivAt G L (t, x)) :
    HasFDerivAt (fun y => G (t, y)) (L.comp (ContinuousLinearMap.inr ℝ ℝ X)) x :=
  hG.comp x (hasFDerivAt_prodMk_right x)
omit [ProperSpace X] in
noncomputable def paramDeriv {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ × X → F) (t : ℝ) (x : X) : X →L[ℝ] F :=
  (fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)
omit [ProperSpace X] in
theorem paramDeriv_eq {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ × X → F) (t : ℝ) (x : X) :
    paramDeriv G t x = (fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X) := rfl
omit [ProperSpace X] in
omit [NormedSpace ℝ X] in
theorem continuousAt_section {F : Type u} [NormedAddCommGroup F]
    {g : ℝ → X → F} {t : ℝ} {x : X}
    (hG : ContinuousAt (fun p : ℝ × X => g p.1 p.2) (t, x)) :
    ContinuousAt (fun y => g t y) x := by
  have h2 : ContinuousAt (fun y : X => (t, y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact hG.comp (x := x) h2
omit [ProperSpace X] in
omit [NormedSpace ℝ X] in
theorem continuousAt_swap {F : Type u} [NormedAddCommGroup F]
    {g : ℝ → X → F} {t : ℝ} {x : X}
    (hG : ContinuousAt (fun p : ℝ × X => g p.1 p.2) (t, x)) :
    ContinuousAt (fun s => g s x) t := by
  have h2 : ContinuousAt (fun s : ℝ => (s, x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact hG.comp (x := t) h2
omit [ProperSpace X] in
theorem exists_tube_contDiffAt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × X → F} {n : ℕ} {x₀ : X}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n G (t, x₀)) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : X, dist x x₀ < e → ContDiffAt ℝ n G (t, x) := by
  have key : ∀ t : Icc (0:ℝ) 1, ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧
      ∀ p : ℝ × X, |p.1 - t.1| < δ → dist p.2 x₀ < e → ContDiffAt ℝ n G p := by
    rintro ⟨t, ht⟩
    obtain ⟨V, hV, hVc⟩ :=
      (h t ht).contDiffOn (m := (n : ℕ∞ω)) le_rfl (fun hh => absurd hh (by simp))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨ε, hε, ε, hε, fun p hp1 hp2 => ?_⟩
    have hdist : dist p (t, x₀) < ε := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
      exact ⟨hp1, hp2⟩
    exact (hVc p (hball hdist)).contDiffAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hdist) hball)
  choose δ hδ e he hkey using key
  have hcov : Icc (0:ℝ) 1 ⊆ ⋃ t : Icc (0:ℝ) 1, Ioo (t.1 - δ t) (t.1 + δ t) := by
    intro s hs
    refine mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [mem_Ioo, Subtype.coe_mk]
    have h := hδ ⟨s, hs⟩
    constructor <;> linarith
  obtain ⟨t₀, ht₀⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0:ℝ) 1 => Ioo (t.1 - δ t) (t.1 + δ t)) (fun _ => isOpen_Ioo) hcov
  have hne : t₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem := ht₀ h0
    rw [hempty] at hmem
    simp at hmem
  have hinf : (0:ℝ) < t₀.inf' hne e := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact he i
  refine ⟨t₀.inf' hne e, hinf, ?_⟩
  intro t ht x hx
  have hmem : t ∈ ⋃ i ∈ t₀, Ioo (i.1 - δ i) (i.1 + δ i) := ht₀ ht
  simp only [mem_iUnion] at hmem
  obtain ⟨b, hb, htb⟩ := hmem
  have hb' : b ∈ t₀ := by simpa using hb
  rw [mem_Ioo] at htb
  have hei : t₀.inf' hne e ≤ e b := Finset.inf'_le e hb'
  have hlt : dist x x₀ < e b := lt_of_lt_of_le hx hei
  have h1 : |t - b.1| < δ b := by
    rw [abs_lt]
    constructor <;> linarith [htb.1, htb.2]
  exact hkey b (t, x) h1 hlt
theorem contDiffAt_unitIntegral :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : ℝ → X → F} {x₀ : X},
      (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n (fun p : ℝ × X => g p.1 p.2) (t, x₀)) →
      ContDiffAt ℝ n (fun x => ∫ t in (0:ℝ)..1, g t x) x₀ := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ g x₀ hg
    obtain ⟨e, he, htube⟩ := exists_tube_contDiffAt (n := 0) hg
    have huIoc : ∀ {t : ℝ}, t ∈ uIoc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hGcont : ContinuousOn (fun p : ℝ × X => g p.1 p.2)
        (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x₀ (e/2)) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hx' : dist x x₀ < e := by
        have := Metric.mem_closedBall.mp hx
        linarith
      exact (htube t ht x hx').continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc.prod (isCompact_closedBall x₀ (e/2))) hGcont
    have hepos : (0:ℝ) < e := he
    have hpoint : ∀ x : X, dist x x₀ < e/2 →
        ContinuousAt (fun y => ∫ t in (0:ℝ)..1, g t y) x := by
      intro x hx
      have hgap : (0:ℝ) < e/2 - dist x x₀ := by linarith
      have hxe : dist x x₀ < e := by linarith
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun y t => g t y) (x₀ := x) (bound := fun _ => C) (a := (0:ℝ)) (b := 1) ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        intro t ht
        have hye : dist y x₀ < e := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        exact (continuousAt_swap (htube t (huIoc ht) y hye).continuousAt).continuousWithinAt
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        filter_upwards with t ht
        have hye : dist y x₀ ≤ e/2 := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        exact hC (t, y) ⟨huIoc ht, Metric.mem_closedBall.mpr hye⟩
      · exact intervalIntegrable_const
      · filter_upwards with t ht
        exact ((htube t (huIoc ht) x hxe).continuousAt).comp
          (continuous_const.prodMk continuous_id).continuousAt
    exact contDiffAt_zero.mpr ⟨Metric.ball x₀ (e/2),
      Metric.ball_mem_nhds x₀ (by linarith), fun x hx => (hpoint x hx).continuousWithinAt⟩
  | succ k ih =>
    intro F _ _ _ g x₀ hg
    obtain ⟨e, he, htube⟩ := exists_tube_contDiffAt (n := k + 1) hg
    have huIoc : ∀ {t : ℝ}, t ∈ uIoc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩

    have hfd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : X, dist x x₀ < e →
        ContDiffAt ℝ k (fderiv ℝ (fun p : ℝ × X => g p.1 p.2)) (t, x) := by
      intro t ht x hx
      obtain ⟨V, hV, hVc⟩ := (htube t ht x hx).contDiffOn
        (m := ((k + 1 : ℕ) : ℕ∞ω)) le_rfl (fun hh => absurd hh (by simp))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
      have hmono : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by simp
      have hfd' : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ (fun p : ℝ × X => g p.1 p.2))
          (Metric.ball (t, x) ε) :=
        (hVc.mono hball).fderiv_of_isOpen Metric.isOpen_ball hmono
      exact (hfd' _ (Metric.mem_ball_self hε)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    have hpar : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : X, dist x x₀ < e →
        ContDiffAt ℝ k (fun p : ℝ × X => paramDeriv (fun q : ℝ × X => g q.1 q.2) p.1 p.2)
          (t, x) := by
      intro t ht x hx
      have hconst : ContDiffAt ℝ k
          (fun _ : ℝ × X => (ContinuousLinearMap.inr ℝ ℝ X : X →L[ℝ] ℝ × X)) (t, x) :=
        contDiffAt_const
      exact (hfd t ht x hx).clm_comp hconst
    have hg' : ∀ t ∈ Icc (0:ℝ) 1,
        ContDiffAt ℝ k (fun p : ℝ × X => paramDeriv (fun q : ℝ × X => g q.1 q.2) p.1 p.2)
          (t, x₀) := fun t ht => hpar t ht x₀ (by rw [dist_self]; linarith)

    have hD : ContDiffAt ℝ k
        (fun x => ∫ t in (0:ℝ)..1, paramDeriv (fun q : ℝ × X => g q.1 q.2) t x) x₀ :=
      ih (F := X →L[ℝ] F) hg'

    have hGcont : ContinuousOn (fun p : ℝ × X => fderiv ℝ (fun q : ℝ × X => g q.1 q.2) p)
        (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x₀ (e/2)) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hx' : dist x x₀ < e := by
        have := Metric.mem_closedBall.mp hx
        linarith
      exact (hfd t ht x hx').continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc.prod (isCompact_closedBall x₀ (e/2))) hGcont

    have hderiv : ∀ x : X, dist x x₀ < e/2 →
        HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, g t y)
          (∫ t in (0:ℝ)..1, paramDeriv (fun q : ℝ × X => g q.1 q.2) t x) x := by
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
        (F := fun y t => g t y)
        (F' := fun y t => paramDeriv (fun q : ℝ × X => g q.1 q.2) t y) hs ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds x hgap] with y hy
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        intro t ht
        have hye : dist y x₀ < e := by
          rw [Metric.mem_ball] at hy
          linarith [dist_triangle y x x₀]
        exact (continuousAt_swap (htube t (huIoc ht) y hye).continuousAt).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        exact (continuousAt_swap (htube t ht x hxe).continuousAt).continuousWithinAt
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        intro t ht
        exact (continuousAt_swap (hpar t (huIoc ht) x hxe).continuousAt).continuousWithinAt
      · filter_upwards with t ht
        intro y hy
        have hy' : dist y x₀ ≤ e/2 := le_of_lt (Metric.mem_ball.mp hy)
        have hye : dist y x₀ < e := by linarith
        have h1 : ‖paramDeriv (fun q : ℝ × X => g q.1 q.2) t y‖
            ≤ ‖fderiv ℝ (fun q : ℝ × X => g q.1 q.2) (t, y)‖ := by
          rw [paramDeriv_eq]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have hinr : ‖(ContinuousLinearMap.inr ℝ ℝ X : X →L[ℝ] ℝ × X)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
            intro z
            simp
          nlinarith [norm_nonneg (fderiv ℝ (fun q : ℝ × X => g q.1 q.2) (t, y))]
        have h2 := hC (t, y) ⟨huIoc ht, Metric.mem_closedBall.mpr hy'⟩
        linarith
      · exact intervalIntegrable_const
      · filter_upwards with t ht
        intro y hy
        have hy' : dist y x₀ ≤ e/2 := le_of_lt (Metric.mem_ball.mp hy)
        have hye : dist y x₀ < e := by linarith
        exact hasFDerivAt_section
          ((htube t (huIoc ht) y hye).differentiableAt (by simp)).hasFDerivAt

    have hstep : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by simp
    rw [hstep]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun x => ∫ t in (0:ℝ)..1, paramDeriv (fun q : ℝ × X => g q.1 q.2) t x,
        ⟨Metric.ball x₀ (e/2), Metric.ball_mem_nhds x₀ (by linarith),
          fun x hx => hderiv x hx⟩, hD⟩
theorem contDiffAt_intervalIntegral :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : ℝ → X → F} {a b : X → ℝ} {x₀ : X},
      ContDiffAt ℝ n a x₀ → ContDiffAt ℝ n b x₀ →
      (∀ s ∈ uIcc (a x₀) (b x₀), ContDiffAt ℝ n (fun p : ℝ × X => g p.1 p.2) (s, x₀)) →
      ContDiffAt ℝ n (fun x => ∫ s in (a x)..(b x), g s x) x₀ := by
  intro n F _ _ _ g a b x₀ ha hb hg
  have key : (fun x => ∫ s in (a x)..(b x), g s x)
      = fun x => (b x - a x) • ∫ τ in (0:ℝ)..1, g (a x + (b x - a x) * τ) x := by
    funext x
    have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
      (f := fun s => g s x) (c := b x - a x) (d := a x)
    have h0 : a x + (b x - a x) * 0 = a x := by ring
    have h1 : a x + (b x - a x) * 1 = b x := by ring
    rw [h0, h1] at h
    exact h.symm
  rw [key]
  have hinner : ∀ τ ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ n (fun p : ℝ × X => g (a p.2 + (b p.2 - a p.2) * p.1) p.2) (τ, x₀) := by
    intro τ hτ
    have hsa : ContDiffAt ℝ n (fun p : ℝ × X => a p.2) (τ, x₀) :=
      ha.comp (τ, x₀) contDiffAt_snd
    have hsb : ContDiffAt ℝ n (fun p : ℝ × X => b p.2) (τ, x₀) :=
      hb.comp (τ, x₀) contDiffAt_snd
    have harg : ContDiffAt ℝ n
        (fun p : ℝ × X => (a p.2 + (b p.2 - a p.2) * p.1, p.2)) (τ, x₀) :=
      (hsa.add ((hsb.sub hsa).mul contDiffAt_fst)).prodMk contDiffAt_snd
    have hmem : a x₀ + (b x₀ - a x₀) * τ ∈ uIcc (a x₀) (b x₀) := by
      rw [mem_uIcc]
      have hτ0 : (0:ℝ) ≤ τ := hτ.1
      have hτ1 : τ ≤ 1 := hτ.2
      rcases le_total (a x₀) (b x₀) with hle | hle
      · left
        have hd : (0:ℝ) ≤ b x₀ - a x₀ := by linarith
        have hA : (0:ℝ) ≤ (b x₀ - a x₀) * τ := mul_nonneg hd hτ0
        have hB : (b x₀ - a x₀) * τ ≤ b x₀ - a x₀ := mul_le_of_le_one_right hd hτ1
        constructor <;> linarith
      · right
        have hd : b x₀ - a x₀ ≤ 0 := by linarith
        have hA : (b x₀ - a x₀) * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd hτ0
        have hB : b x₀ - a x₀ ≤ (b x₀ - a x₀) * τ := by
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hd (show (0:ℝ) ≤ 1 - τ by linarith)]
        constructor <;> linarith
    exact (hg _ hmem).comp (τ, x₀) harg
  have hInt : ContDiffAt ℝ n
      (fun x => ∫ τ in (0:ℝ)..1, g (a x + (b x - a x) * τ) x) x₀ :=
    contDiffAt_unitIntegral n hinner
  exact (hb.sub ha).smul hInt
end Rev128SecondOrderBarrier
