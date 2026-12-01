import SingularPerturbation.Rev129D2InteriorLift

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {a b x₀ f'' : ℝ}
    (hx₀ : x₀ ∈ Ioo a b)
    (hmax : IsLocalMax f x₀)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' f'' x₀) :
    f'' ≤ 0 := by
  by_contra hpos
  have hf'' : 0 < f'' := lt_of_not_ge hpos
  have hf'_zero : f' x₀ = 0 := hmax.hasDerivAt_eq_zero (hf x₀ hx₀)
  have htend : Tendsto (fun x => (f' x - f' x₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 f'') := by
    have h1 : Tendsto (fun x => slope f' x₀ x) (𝓝[>] x₀) (𝓝 f'') :=
      (hasDerivAt_iff_tendsto_slope.mp hf').mono_left
        (nhdsWithin_mono x₀ fun (y : ℝ) (hy : y ∈ Ioi x₀) =>
          Set.mem_compl_singleton_iff.mpr (ne_of_gt hy))
    simp only [slope_def_field] at h1
    exact h1
  have hev_pos : ∀ᶠ x in 𝓝[>] x₀, 0 < f' x := by
    have h_gt : ∀ᶠ x in 𝓝[>] x₀, 0 < (f' x - f' x₀) / (x - x₀) :=
      htend (Ioi_mem_nhds hf'')
    filter_upwards [h_gt, self_mem_nhdsWithin] with x hslope hx_gt
    have hxsub : 0 < x - x₀ := sub_pos.mpr hx_gt
    have hmul := mul_pos hslope hxsub
    rw [div_mul_cancel₀ _ hxsub.ne', hf'_zero, sub_zero] at hmul
    exact hmul
  have h_Ioo_ev : ∀ᶠ x in 𝓝[>] x₀, x ∈ Ioo a b :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₀)
  have h_ev_all : ∀ᶠ x in 𝓝[>] x₀, x ∈ Ioo a b ∧ f x ≤ f x₀ ∧ 0 < f' x :=
    h_Ioo_ev.and ((hmax.filter_mono nhdsWithin_le_nhds).and hev_pos)
  obtain ⟨ε, hε_pos, h_ball⟩ := Metric.mem_nhdsWithin_iff.mp h_ev_all
  let m : ℝ := x₀ + ε / 2
  have hm_lt : m < x₀ + ε := by dsimp [m]; linarith
  have hx₀_lt_m : x₀ < m := by dsimp [m]; linarith
  have h_ball_sub : ∀ x ∈ Ioc x₀ m, x ∈ Ioo a b ∧ f x ≤ f x₀ ∧ 0 < f' x := fun x hx => by
    refine h_ball ⟨?_, hx.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    have : x ≤ m := hx.2
    dsimp [m] at this
    linarith
  have hIcc_sub : Icc x₀ m ⊆ Ioo a b := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact hx₀
    · exact (h_ball_sub x ⟨hgt, hx.2⟩).1
  have hcont_m : ContinuousOn f (Icc x₀ m) := fun x hx =>
    (hf x (hIcc_sub hx)).continuousAt.continuousWithinAt
  have hderiv_m : ∀ x ∈ Ioo x₀ m, HasDerivAt f (f' x) x := fun x hx =>
    hf x (hIcc_sub ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx₀_lt_m hcont_m hderiv_m
  have hc_pos : 0 < f' c := (h_ball_sub c ⟨hc_mem.1, hc_mem.2.le⟩).2.2
  have hfm_le : f m ≤ f x₀ := (h_ball_sub m ⟨hx₀_lt_m, le_rfl⟩).2.1
  have hslope_nonpos : (f m - f x₀) / (m - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfm_le) (sub_nonneg.mpr hx₀_lt_m.le)
  linarith

lemma cusp_not_isLocalMax {f : ℝ → ℝ} {x₀ d δ : ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f d x₀)
    (hmax : IsLocalMax (fun x => f x + δ * |x - x₀|) x₀) : False := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have ht_r : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 d) := by
    have h1 : Tendsto (fun x => slope f x₀ x) (𝓝[>] x₀) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono x₀ fun (y : ℝ) (hy : y ∈ Ioi x₀) =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt hy))
    simp only [slope_def_field] at h1
    exact h1
  have ht_l : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 d) := by
    have h1 : Tendsto (fun x => slope f x₀ x) (𝓝[<] x₀) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono x₀ fun (y : ℝ) (hy : y ∈ Iio x₀) =>
        Set.mem_compl_singleton_iff.mpr (ne_of_lt hy))
    simp only [slope_def_field] at h1
    exact h1
  have hle_r : ∀ᶠ x in 𝓝[>] x₀, (f x - f x₀) / (x - x₀) ≤ -δ := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx_gt
    have hsub : 0 < x - x₀ := sub_pos.mpr hx_gt
    have hx' : f x + δ * |x - x₀| ≤ f x₀ := by simpa using hx
    rw [abs_of_pos hsub] at hx'
    rw [div_le_iff₀ hsub]
    linarith
  have hge_l : ∀ᶠ x in 𝓝[<] x₀, δ ≤ (f x - f x₀) / (x - x₀) := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx_lt
    have hsub : x - x₀ < 0 := sub_neg.mpr hx_lt
    have hx' : f x + δ * |x - x₀| ≤ f x₀ := by simpa using hx
    rw [abs_of_neg hsub] at hx'
    rw [le_div_iff_of_neg hsub]
    linarith
  have hd_le : d ≤ -δ := le_of_tendsto ht_r hle_r
  have hd_ge : δ ≤ d := ge_of_tendsto ht_l hge_l
  linarith

private lemma openStrip_subset : openStrip ⊆ closedStrip := fun _ hp =>
  ⟨⟨hp.1.1.le, hp.1.2.le⟩, mem_univ _⟩

private lemma periodic_shift_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc 0 T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨k, ?_⟩
  have hk_le : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
  have hlt_k1 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
  have h1 : (k : ℝ) * T ≤ t := by
    have := mul_le_mul_of_nonneg_right hk_le hT.le
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have h2 : t < ((k : ℝ) + 1) * T := by
    have := mul_lt_mul_of_pos_right hlt_k1 hT
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  exact ⟨by linarith, by linarith⟩

private lemma side_max_contradiction
    {P : EquationData} {Bdr lam M M_x0' δ : ℝ}
    (hdata_geom : PhysicalGeometry P) (hx0_c1 : ContDiff ℝ 1 P.x0)
    (hx0'_bd : ∀ t, |deriv P.x0 t| ≤ M_x0') (_hMx0' : 0 ≤ M_x0') (_hBdr : 0 ≤ Bdr)
    (hlam : 0 < lam) (hδ : 0 < δ) (hδ_small : δ * (2 * lam + M_x0' + Bdr) < lam * M)
    {v : Field}
    (hv_sp : SpatialC1On v openStrip)
    {S : Set (ℝ × ℝ)} (hS_open : IsOpen S) (hS_sub : S ⊆ openStrip)
    (hv_par : ParabolicC21On v S)
    {b_fn : Field} (hb_bd : ∀ p ∈ S, |b_fn p.1 p.2| ≤ Bdr)
    (hv_pde : ∀ p ∈ S, dt v p.1 p.2 - dxx v p.1 p.2 + b_fn p.1 p.2 * dx v p.1 p.2 + lam * v p.1 p.2 = 0)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hS_sign : ∀ p ∈ S, 0 < sgn * (p.1 - P.x0 p.2))
    {Φ : Field} (hΦ_def : ∀ x t, Φ x t = v x t + δ * |x - P.x0 t|)
    {p_max : ℝ × ℝ} (hp_mem : p_max ∈ S) (hΦ_max : IsMaxOn (Function.uncurry Φ) closedStrip p_max)
    (hΦ_ge : M ≤ Φ p_max.1 p_max.2) : False := by
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open p_max hp_mem
  have hU_strip : Metric.ball p_max ρ ⊆ closedStrip := fun q hq =>
    openStrip_subset (hS_sub (hball hq))
  have hΦ_eq_on : ∀ q ∈ Metric.ball p_max ρ,
      Φ q.1 q.2 = v q.1 q.2 + sgn * δ * (q.1 - P.x0 q.2) := fun q hq => by
    have hs : 0 < sgn * (q.1 - P.x0 q.2) := hS_sign q (hball hq)
    have habs : |q.1 - P.x0 q.2| = sgn * (q.1 - P.x0 q.2) := by
      rcases hsgn with rfl | rfl
      · rw [one_mul] at hs ⊢; exact abs_of_pos hs
      · rw [neg_one_mul] at hs ⊢; exact (abs_of_neg (by linarith)).trans (by ring)
    rw [hΦ_def, habs]; ring
  let x₀ := p_max.1
  let t₀ := p_max.2
  have hball_x : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), (x, t₀) ∈ Metric.ball p_max ρ := fun x hx => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |x - x₀| < ρ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    simpa [x₀, t₀] using max_lt h1 hρ_pos
  have hball_t : ∀ t ∈ Ioo (t₀ - ρ) (t₀ + ρ), (x₀, t) ∈ Metric.ball p_max ρ := fun t ht => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h2 : |t - t₀| < ρ := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    simpa [x₀, t₀] using max_lt hρ_pos h2
  have hmax_x : IsLocalMax (fun x => Φ x t₀) x₀ := by
    rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
    refine ⟨Ioo (x₀ - ρ) (x₀ + ρ),
      isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - ρ) (x₀ + ρ)), fun x hx => ?_⟩
    exact hΦ_max (hU_strip (hball_x x hx))
  have hmax_t : IsLocalMax (fun t => Φ x₀ t) t₀ := by
    rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
    refine ⟨Ioo (t₀ - ρ) (t₀ + ρ),
      isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - ρ) (t₀ + ρ)), fun t ht => ?_⟩
    exact hΦ_max (hU_strip (hball_t t ht))
  have hΦ_dx : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ),
      HasDerivAt (fun y => Φ y t₀) (dx v x t₀ + sgn * δ) x := fun x hx => by
    have h_v := hv_sp.has_dx (x, t₀) (hS_sub (hball (hball_x x hx)))
    have h_lin : HasDerivAt (fun y => sgn * δ * (y - P.x0 t₀)) (sgn * δ) x := by
      simpa using ((hasDerivAt_id x).sub_const (P.x0 t₀)).const_mul (sgn * δ)
    have h_sum := h_v.add h_lin
    refine h_sum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hΦ_eq_on (y, t₀) (hball_x y hy)
  have hdx_zero : dx v x₀ t₀ + sgn * δ = 0 :=
    hmax_x.hasDerivAt_eq_zero (hΦ_dx x₀ ⟨by linarith, by linarith⟩)
  have hdx_abs : |dx v x₀ t₀| = δ := by
    have heq : dx v x₀ t₀ = -(sgn * δ) := by linarith
    rw [heq, abs_neg, abs_mul, abs_of_pos hδ]
    rcases hsgn with rfl | rfl <;> norm_num
  have hdxx_le : dxx v x₀ t₀ ≤ 0 := by
    have h_f' : HasDerivAt (fun x => dx v x t₀ + sgn * δ) (dxx v x₀ t₀) x₀ := by
      simpa using (hv_par.has_dxx p_max hp_mem).add_const (sgn * δ)
    exact second_deriv_nonpos_of_isLocalMax (a := x₀ - ρ) (b := x₀ + ρ)
      ⟨by linarith, by linarith⟩ hmax_x hΦ_dx h_f'
  have hΦ_dt : HasDerivAt (fun t => Φ x₀ t)
      (dt v x₀ t₀ - sgn * δ * deriv P.x0 t₀) t₀ := by
    have h_v := hv_par.has_dt p_max hp_mem
    have h_x0 : HasDerivAt P.x0 (deriv P.x0 t₀) t₀ := (hx0_c1.differentiable (by decide) t₀).hasDerivAt
    have h_lin : HasDerivAt (fun t => sgn * δ * (x₀ - P.x0 t)) (-(sgn * δ * deriv P.x0 t₀)) t₀ := by
      convert (((hasDerivAt_const t₀ x₀).sub h_x0).const_mul (sgn * δ)) using 1; ring
    have h_sum := h_v.add h_lin
    refine (h_sum.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - ρ) (t₀ + ρ))] with t ht
    exact hΦ_eq_on (x₀, t) (hball_t t ht)
  have hdt_zero : dt v x₀ t₀ - sgn * δ * deriv P.x0 t₀ = 0 := hmax_t.hasDerivAt_eq_zero hΦ_dt
  have hdt_abs : |dt v x₀ t₀| ≤ δ * M_x0' := by
    have heq : dt v x₀ t₀ = sgn * δ * deriv P.x0 t₀ := by linarith
    rw [heq, abs_mul, abs_mul]
    have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hx0'_bd t₀) hδ.le
  have h_dist_le2 : |x₀ - P.x0 t₀| ≤ 2 := by
    have hx1 : -1 < x₀ ∧ x₀ < 1 := (hS_sub hp_mem).1
    have hx0_in := hdata_geom.interface_inside t₀
    rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx0_in.1, hx0_in.2]
  have hv_ge : M - 2 * δ ≤ v x₀ t₀ := by
    have h1 := hΦ_def x₀ t₀
    have h2 : δ * |x₀ - P.x0 t₀| ≤ 2 * δ := by linarith [mul_le_mul_of_nonneg_left h_dist_le2 hδ.le]
    linarith
  have hpde := hv_pde p_max hp_mem
  have h_lam_v : lam * v x₀ t₀ = dxx v x₀ t₀ - dt v x₀ t₀ - b_fn x₀ t₀ * dx v x₀ t₀ := by
    dsimp [x₀, t₀] at *; linarith
  have hb_dx : |b_fn x₀ t₀ * dx v x₀ t₀| ≤ Bdr * δ := by
    rw [abs_mul, hdx_abs]
    exact mul_le_mul_of_nonneg_right (hb_bd p_max hp_mem) hδ.le
  have h_neg_dt : -dt v x₀ t₀ ≤ δ * M_x0' := (neg_le_abs _).trans hdt_abs
  have h_neg_bdx : -(b_fn x₀ t₀ * dx v x₀ t₀) ≤ Bdr * δ := (neg_le_abs _).trans hb_dx
  have h_upper : lam * v x₀ t₀ ≤ δ * (M_x0' + Bdr) := by linarith
  have h_lower : lam * (M - 2 * δ) ≤ lam * v x₀ t₀ := mul_le_mul_of_nonneg_left hv_ge hlam.le
  linarith

lemma linPeriodic_sub_nonpos {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (hlam : 0 < lam)
    {w₁ w₂ : Field} (hw₁ : LinPeriodic P bm bp hm hp lam w₁)
    (hw₂ : LinPeriodic P bm bp hm hp lam w₂) :
    ∀ p ∈ closedStrip, w₁ p.1 p.2 ≤ w₂ p.1 p.2 := by
  let v : Field := fun x t => w₁ x t - w₂ x t
  have hv_cont : ContinuousOn (Function.uncurry v) closedStrip :=
    hw₁.continuous.sub hw₂.continuous
  have hv_per : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, v x (t + P.T) = v x t := fun x hx t => by
    dsimp [v]; rw [hw₁.periodic x hx t, hw₂.periodic x hx t]
  have hv_bm : ∀ t, v (-1) t = 0 := fun t => by dsimp [v]; rw [hw₁.boundary_m t, hw₂.boundary_m t, sub_self]
  have hv_bp : ∀ t, v 1 t = 0 := fun t => by dsimp [v]; rw [hw₁.boundary_p t, hw₂.boundary_p t, sub_self]
  have hv_dx_eq : ∀ p ∈ openStrip, dx v p.1 p.2 = dx w₁ p.1 p.2 - dx w₂ p.1 p.2 := fun p hp =>
    ((hw₁.spatial.has_dx p hp).sub (hw₂.spatial.has_dx p hp)).deriv
  have hv_sp : SpatialC1On v openStrip :=
    { continuous := hv_cont.mono openStrip_subset
      has_dx := fun p hp => ((hw₁.spatial.has_dx p hp).sub (hw₂.spatial.has_dx p hp)).congr_deriv
        (hv_dx_eq p hp).symm
      continuous_dx := (hw₁.spatial.continuous_dx.sub hw₂.spatial.continuous_dx).congr fun p hp => by
        simp only [Pi.sub_apply]; exact hv_dx_eq p hp }
  have mk_par : ∀ {S : Set (ℝ × ℝ)}, IsOpen S → S ⊆ openStrip →
      ParabolicC21On w₁ S → ParabolicC21On w₂ S →
      ParabolicC21On v S ∧
      (∀ p ∈ S, dxx v p.1 p.2 = dxx w₁ p.1 p.2 - dxx w₂ p.1 p.2) ∧
      (∀ p ∈ S, dt v p.1 p.2 = dt w₁ p.1 p.2 - dt w₂ p.1 p.2) := by
    intro S hS_open hS_sub hp₁ hp₂
    have hdxx_at : ∀ p ∈ S, HasDerivAt (fun x => dx v x p.2) (dxx w₁ p.1 p.2 - dxx w₂ p.1 p.2) p.1 := by
      intro p hp
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open p hp
      refine ((hp₁.has_dxx p hp).sub (hp₂.has_dxx p hp)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
      have hq : (x, p.2) ∈ Metric.ball p ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |x - p.1| < ρ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
        simpa using max_lt h1 hρ_pos
      exact hv_dx_eq (x, p.2) (hS_sub (hball hq))
    have hdxx_eq : ∀ p ∈ S, dxx v p.1 p.2 = dxx w₁ p.1 p.2 - dxx w₂ p.1 p.2 :=
      fun p hp => (hdxx_at p hp).deriv
    have hdt_at : ∀ p ∈ S, HasDerivAt (fun t => v p.1 t) (dt w₁ p.1 p.2 - dt w₂ p.1 p.2) p.2 :=
      fun p hp => (hp₁.has_dt p hp).sub (hp₂.has_dt p hp)
    have hdt_eq : ∀ p ∈ S, dt v p.1 p.2 = dt w₁ p.1 p.2 - dt w₂ p.1 p.2 :=
      fun p hp => (hdt_at p hp).deriv
    refine ⟨⟨⟨hv_sp.continuous.mono hS_sub, fun p hp => hv_sp.has_dx p (hS_sub hp),
        hv_sp.continuous_dx.mono hS_sub⟩,
        fun p hp => (hdxx_at p hp).congr_deriv (hdxx_eq p hp).symm,
        fun p hp => (hdt_at p hp).congr_deriv (hdt_eq p hp).symm,
        (hp₁.continuous_dxx.sub hp₂.continuous_dxx).congr (fun p hp => by
          simp only [Pi.sub_apply]; exact hdxx_eq p hp),
        (hp₁.continuous_dt.sub hp₂.continuous_dt).congr (fun p hp => by
          simp only [Pi.sub_apply]; exact hdt_eq p hp)⟩,
      hdxx_eq, hdt_eq⟩
  obtain ⟨hv_pm, hdxx_m, hdt_m⟩ := mk_par (leftOpen_isOpen hdata.geometry)
    (leftOpen_subset_openStrip hdata.geometry) hw₁.parabolic_m hw₂.parabolic_m
  obtain ⟨hv_pp, hdxx_p, hdt_p⟩ := mk_par (rightOpen_isOpen hdata.geometry)
    (rightOpen_subset_openStrip hdata.geometry) hw₁.parabolic_p hw₂.parabolic_p
  have hv_eqm : ∀ p ∈ leftOpen P.x0,
      dt v p.1 p.2 - dxx v p.1 p.2 + bm p.1 p.2 * dx v p.1 p.2 + lam * v p.1 p.2 = 0 := by
    intro p hp
    rw [hdt_m p hp, hdxx_m p hp, hv_dx_eq p (leftOpen_subset_openStrip hdata.geometry hp)]
    have h1 := hw₁.equation_m p hp
    have h2 := hw₂.equation_m p hp
    dsimp [v]; linarith
  have hv_eqp : ∀ p ∈ rightOpen P.x0,
      dt v p.1 p.2 - dxx v p.1 p.2 + bp p.1 p.2 * dx v p.1 p.2 + lam * v p.1 p.2 = 0 := by
    intro p hp
    rw [hdt_p p hp, hdxx_p p hp, hv_dx_eq p (rightOpen_subset_openStrip hdata.geometry hp)]
    have h1 := hw₁.equation_p p hp
    have h2 := hw₂.equation_p p hp
    dsimp [v]; linarith
  by_contra h_not
  push Not at h_not
  obtain ⟨q₀, hq₀_mem, hq₀_lt⟩ := h_not
  have hq₀_pos : 0 < v q₀.1 q₀.2 := sub_pos.mpr hq₀_lt
  let hT := hdata.geometry.period_pos
  obtain ⟨k₀, hk₀⟩ := periodic_shift_Icc hT q₀.2
  let t₀' : ℝ := q₀.2 - (k₀ : ℝ) * P.T
  have hv_q₀' : v q₀.1 t₀' = v q₀.1 q₀.2 := by
    have heq : q₀.2 = t₀' + (k₀ : ℝ) * P.T := by dsimp [t₀']; ring
    conv_rhs => rw [heq]
    exact (periodic_zmul (hv_per q₀.1 hq₀_mem.1) k₀ t₀').symm
  let K_box : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K_box ⊆ closedStrip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hK_ne : K_box.Nonempty := ⟨(q₀.1, t₀'), ⟨hq₀_mem.1, hk₀⟩⟩
  obtain ⟨q₁, hq₁_K, hq₁_max⟩ := hK_cpt.exists_isMaxOn hK_ne (hv_cont.mono hK_sub)
  let M : ℝ := v q₁.1 q₁.2
  have hM_pos : 0 < M := by
    have h_le : Function.uncurry v (q₀.1, t₀') ≤ Function.uncurry v q₁ :=
      hq₁_max (a := (q₀.1, t₀')) ⟨hq₀_mem.1, hk₀⟩
    change v q₀.1 t₀' ≤ M at h_le
    linarith
  obtain ⟨M_x0', hMx0', hx0'_bd⟩ := continuous_periodic_bounded hT
    (hdata.x0_c1.continuous_deriv (by decide))
    (periodic_deriv hdata.x0_c1 hdata.geometry.interface_periodic)
  let denom : ℝ := 2 * (2 * lam + M_x0' + Bdr + 1)
  have h_denom_pos : 0 < denom := by dsimp [denom]; linarith [hdata.Bdr_nonneg]
  let δ : ℝ := (lam * M) / denom
  have hδ_pos : 0 < δ := div_pos (mul_pos hlam hM_pos) h_denom_pos
  have hδ_small : δ * (2 * lam + M_x0' + Bdr) < lam * M := by
    have hlt1 : (2 * lam + M_x0' + Bdr) / denom < 1 := by
      rw [div_lt_one h_denom_pos]
      dsimp [denom]; linarith [hdata.Bdr_nonneg]
    calc δ * (2 * lam + M_x0' + Bdr)
        = (lam * M) * ((2 * lam + M_x0' + Bdr) / denom) := by dsimp [δ]; ring
      _ < (lam * M) * 1 := mul_lt_mul_of_pos_left hlt1 (mul_pos hlam hM_pos)
      _ = lam * M := mul_one _
  have h2δ_lt_M : 2 * δ < M := by
    have h1 : 2 * lam * δ ≤ δ * (2 * lam + M_x0' + Bdr) := by
      have h0 : 0 ≤ δ * (M_x0' + Bdr) := mul_nonneg hδ_pos.le (add_nonneg hMx0' hdata.Bdr_nonneg)
      linarith
    exact lt_of_mul_lt_mul_left (by linarith : lam * (2 * δ) < lam * M) hlam.le
  let Φ : Field := fun x t => v x t + δ * |x - P.x0 t|
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) closedStrip :=
    hv_cont.add (continuousOn_const.mul
      ((continuous_fst.sub (hdata.geometry.interface_continuous.comp continuous_snd)).abs.continuousOn))
  have hΦ_per : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, Φ x (t + P.T) = Φ x t := fun x hx t => by
    dsimp [Φ]; rw [hv_per x hx t, hdata.geometry.interface_periodic t]
  obtain ⟨p_max, hp_K, hp_max_K⟩ := hK_cpt.exists_isMaxOn hK_ne (hΦ_cont.mono hK_sub)
  have hp_max_strip : IsMaxOn (Function.uncurry Φ) closedStrip p_max := by
    intro q hq
    obtain ⟨kq, hkq⟩ := periodic_shift_Icc hT q.2
    let r : ℝ := q.2 - (kq : ℝ) * P.T
    have hΦ_shift : Φ q.1 r = Φ q.1 q.2 := by
      have heq : q.2 = r + (kq : ℝ) * P.T := by dsimp [r]; ring
      conv_rhs => rw [heq]
      exact (periodic_zmul (hΦ_per q.1 hq.1) kq r).symm
    change Φ q.1 q.2 ≤ Φ p_max.1 p_max.2
    rw [← hΦ_shift]
    exact hp_max_K (a := (q.1, r)) ⟨hq.1, hkq⟩
  have hΦ_ge_M : M ≤ Φ p_max.1 p_max.2 := by
    have h1 : v q₁.1 q₁.2 ≤ Φ q₁.1 q₁.2 := by
      dsimp [Φ]; linarith [mul_nonneg hδ_pos.le (abs_nonneg (q₁.1 - P.x0 q₁.2))]
    exact h1.trans (hp_max_strip (hK_sub hq₁_K))
  have hne_m1 : p_max.1 ≠ -1 := by
    intro h_eq
    have hv0 : v p_max.1 p_max.2 = 0 := by rw [h_eq]; exact hv_bm p_max.2
    have h_dist : |p_max.1 - P.x0 p_max.2| ≤ 2 := by
      have hx0_in := hdata.geometry.interface_inside p_max.2
      rw [h_eq, abs_le]; constructor <;> linarith [hx0_in.1, hx0_in.2]
    have h_ub : Φ p_max.1 p_max.2 ≤ 2 * δ := by
      dsimp [Φ]; rw [hv0, zero_add]
      linarith [mul_le_mul_of_nonneg_left h_dist hδ_pos.le]
    linarith
  have hne_p1 : p_max.1 ≠ 1 := by
    intro h_eq
    have hv0 : v p_max.1 p_max.2 = 0 := by rw [h_eq]; exact hv_bp p_max.2
    have h_dist : |p_max.1 - P.x0 p_max.2| ≤ 2 := by
      have hx0_in := hdata.geometry.interface_inside p_max.2
      rw [h_eq, abs_le]; constructor <;> linarith [hx0_in.1, hx0_in.2]
    have h_ub : Φ p_max.1 p_max.2 ≤ 2 * δ := by
      dsimp [Φ]; rw [hv0, zero_add]
      linarith [mul_le_mul_of_nonneg_left h_dist hδ_pos.le]
    linarith
  have hp_open : p_max ∈ openStrip :=
    ⟨⟨lt_of_le_of_ne hp_K.1.1 hne_m1.symm, lt_of_le_of_ne hp_K.1.2 hne_p1⟩, mem_univ _⟩
  rcases lt_trichotomy p_max.1 (P.x0 p_max.2) with hlt | heq | hgt
  · exact side_max_contradiction hdata.geometry hdata.x0_c1 hx0'_bd hMx0' hdata.Bdr_nonneg hlam
      hδ_pos hδ_small hv_sp (leftOpen_isOpen hdata.geometry) (leftOpen_subset_openStrip hdata.geometry)
      hv_pm hdata.bm_bound hv_eqm (Or.inr rfl) (fun q hq => by linarith [hq.2])
      (fun x t => rfl) ⟨hp_open.1.1, hlt⟩ hp_max_strip hΦ_ge_M
  · refine cusp_not_isLocalMax hδ_pos ((hv_sp.has_dx p_max hp_open).congr_deriv rfl) ?_
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod isOpen_univ : IsOpen openStrip)
      p_max hp_open
    rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
    refine ⟨Ioo (p_max.1 - ρ) (p_max.1 + ρ),
      isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : p_max.1 ∈ Ioo (p_max.1 - ρ) (p_max.1 + ρ)),
      fun x hx => ?_⟩
    have hq_open : (x, p_max.2) ∈ closedStrip := by
      refine openStrip_subset (hball ?_)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |x - p_max.1| < ρ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      simpa using max_lt h1 hρ_pos
    have hmax_val := hp_max_strip hq_open
    change Φ x p_max.2 ≤ Φ p_max.1 p_max.2 at hmax_val
    simpa [Φ, heq] using hmax_val
  · exact side_max_contradiction hdata.geometry hdata.x0_c1 hx0'_bd hMx0' hdata.Bdr_nonneg hlam
      hδ_pos hδ_small hv_sp (rightOpen_isOpen hdata.geometry) (rightOpen_subset_openStrip hdata.geometry)
      hv_pp hdata.bp_bound hv_eqp (Or.inl rfl) (fun q hq => by linarith [hq.1])
      (fun x t => rfl) ⟨hgt, hp_open.1.2⟩ hp_max_strip hΦ_ge_M

theorem linPeriodic_unique {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (hlam : 0 < lam)
    {w₁ w₂ : Field} (hw₁ : LinPeriodic P bm bp hm hp lam w₁)
    (hw₂ : LinPeriodic P bm bp hm hp lam w₂) :
    Set.EqOn (Function.uncurry w₁) (Function.uncurry w₂) closedStrip := fun p hp =>
  le_antisymm
    (linPeriodic_sub_nonpos hdata hlam hw₁ hw₂ p hp)
    (linPeriodic_sub_nonpos hdata hlam hw₂ hw₁ p hp)

theorem d2_complete : D2Target where
  solve_unique P bm bp hm hp Bdr lam hdata hlam hle := by
    let fp := solve_fixedPoint hdata.toLinMeasData hlam hle
    exact ⟨fp.u, linPeriodic_of_fixedPoint hdata hlam hle, fp.grad_est,
      fun w hw => linPeriodic_unique hdata hlam hw (linPeriodic_of_fixedPoint hdata hlam hle)⟩

end Rev129PeriodicTransmission
