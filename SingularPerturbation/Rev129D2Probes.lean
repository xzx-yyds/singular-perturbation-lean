import SingularPerturbation.Rev129D2Unique

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

private lemma hasDerivAt_posPartSq (c x : ℝ) :
    HasDerivAt (fun y : ℝ => (max (y - c) 0) ^ 2) (2 * max (x - c) 0) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hev : (fun y : ℝ => (max (y - c) 0) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy' : y < c := mem_Iio.mp hy
      rw [max_eq_right (by linarith : y - c ≤ 0), sq, mul_zero]
    rw [max_eq_right (by linarith : x - c ≤ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] x) (𝓝 0) := tendsto_const_nhds
    have hnorm : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝 0) := by
      have hc : Tendsto (fun y : ℝ => |y - x|) (𝓝 x) (𝓝 |x - x|) :=
        ((continuous_id.sub continuous_const).abs).continuousAt
      rw [sub_self, abs_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hzero hnorm (fun _ => norm_nonneg _) fun y => ?_)
    simp only [sub_zero, Real.norm_eq_abs, slope_def_field, sub_self, max_self, sq, mul_zero,
      abs_div]
    rcases le_or_gt y x with hle | hgt'
    · rw [max_eq_right (by linarith : y - x ≤ 0), mul_zero, abs_zero, zero_div]
      exact abs_nonneg _
    · have hpos : 0 < y - x := sub_pos.mpr hgt'
      rw [max_eq_left hpos.le, abs_mul, abs_of_pos hpos, mul_div_cancel_right₀ _ hpos.ne']
  · have hev : (fun y : ℝ => (max (y - c) 0) ^ 2) =ᶠ[𝓝 x] fun y => (y - c) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy' : c < y := mem_Ioi.mp hy
      rw [max_eq_left (by linarith : 0 ≤ y - c)]
    have hd : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c)) x := by
      convert (((hasDerivAt_id x).sub_const c).pow 2) using 1
      · funext y; simp
      · simp
    rw [max_eq_left (by linarith : 0 ≤ x - c)]
    exact hd.congr_of_eventuallyEq hev

private noncomputable def probeX0 (t : ℝ) : ℝ := (1 / 4 : ℝ) * Real.cos t

private noncomputable def probeU (x t : ℝ) : ℝ :=
  3 + x + (1 / 4 : ℝ) * Real.sin t + (1 / 8 : ℝ) * (max (x - probeX0 t) 0) ^ 2

private noncomputable def probeP : EquationData where
  Am := fun _ _ _ _ => 0
  Ap := fun _ _ _ _ => 0
  fm := fun _ _ _ _ => 0
  fp := fun _ _ _ _ => 0
  x0 := probeX0
  um := fun t => probeU (-1) t
  up := fun t => probeU 1 t
  T := 2 * Real.pi
  stateLo := 0
  stateHi := 10

private noncomputable def probeHm (x t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.cos t + probeU x t

private noncomputable def probeHp (x t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.cos t + (1 / 16 : ℝ) * (x - probeX0 t) * Real.sin t - (1 / 4 : ℝ) + probeU x t

private lemma probe_geom : PhysicalGeometry probeP where
  period_pos := Real.two_pi_pos
  interface_continuous := continuous_const.mul Real.continuous_cos
  interface_periodic t := by dsimp [probeP, probeX0]; rw [Real.cos_add_two_pi]
  interface_inside t := by
    dsimp [probeP, probeX0]
    have hcos := Real.neg_one_le_cos t
    have hcos1 := Real.cos_le_one t
    constructor <;> linarith
  state_order := by norm_num [probeP]

theorem probe_moving_interface_linPeriodic :
    PhysicalGeometry probeP ∧
    LinPeriodic probeP (fun _ _ => 0) (fun _ _ => 0) probeHm probeHp 1 probeU ∧
    (∀ t, dxx probeU (-1 / 2) t = 0 ∧ dxx probeU (1 / 2) t = 1 / 4) := by
  have hU_cont : Continuous (Function.uncurry probeU) := by
    unfold Function.uncurry probeU probeX0
    fun_prop
  have hU_dx_all : ∀ x t,
      HasDerivAt (fun y => probeU y t) (1 + (1 / 4 : ℝ) * max (x - probeX0 t) 0) x := by
    intro x t
    have h1 : HasDerivAt (fun y : ℝ => 3 + y + (1 / 4 : ℝ) * Real.sin t) 1 x := by
      simpa using (((hasDerivAt_const x (3 : ℝ)).add (hasDerivAt_id x)).add_const
        ((1 / 4 : ℝ) * Real.sin t))
    have h2 := (hasDerivAt_posPartSq (probeX0 t) x).const_mul (1 / 8 : ℝ)
    convert h1.add h2 using 1
    funext y; dsimp [probeU]; ring
  have hU_dx_val : ∀ x t, dx probeU x t = 1 + (1 / 4 : ℝ) * max (x - probeX0 t) 0 :=
    fun x t => (hU_dx_all x t).deriv
  have hU_sp : SpatialC1On probeU openStrip :=
    { continuous := hU_cont.continuousOn
      has_dx := fun p _ => (hU_dx_all p.1 p.2).congr_deriv (hU_dx_val p.1 p.2).symm
      continuous_dx := by
        have hc : Continuous (fun p : ℝ × ℝ => 1 + (1 / 4 : ℝ) * max (p.1 - probeX0 p.2) 0) := by
          unfold probeX0; fun_prop
        exact hc.continuousOn.congr fun p _ => hU_dx_val p.1 p.2 }
  have h_left_open : IsOpen (leftOpen probeP.x0) := leftOpen_isOpen probe_geom
  have h_right_open : IsOpen (rightOpen probeP.x0) := rightOpen_isOpen probe_geom
  have hU_left_eq : ∀ p ∈ leftOpen probeP.x0,
      probeU p.1 p.2 = 3 + p.1 + (1 / 4 : ℝ) * Real.sin p.2 := fun p hp => by
    dsimp [probeU, probeP] at hp ⊢
    rw [max_eq_right (by linarith [hp.2]), sq, mul_zero, mul_zero, add_zero]
  have hU_par_m : ParabolicC21On probeU (leftOpen probeP.x0) := by
    have h_dxx : ∀ p ∈ leftOpen probeP.x0, HasDerivAt (fun x => dx probeU x p.2) 0 p.1 := by
      intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_left_open p hp
      refine (hasDerivAt_const p.1 (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
      have hx' := mem_Ioo.mp hx
      have hq : (x, p.2) ∈ leftOpen probeP.x0 := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ
      change -1 < x ∧ x < probeX0 p.2 at hq
      rw [hU_dx_val x p.2, max_eq_right (by linarith [hq.2]), mul_zero, add_zero]
    have h_dxx_val : ∀ p ∈ leftOpen probeP.x0, dxx probeU p.1 p.2 = 0 :=
      fun p hp => (h_dxx p hp).deriv
    have h_dt : ∀ p ∈ leftOpen probeP.x0,
        HasDerivAt (fun t => probeU p.1 t) ((1 / 4 : ℝ) * Real.cos p.2) p.2 := by
      intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_left_open p hp
      have hd : HasDerivAt (fun t => 3 + p.1 + (1 / 4 : ℝ) * Real.sin t)
          ((1 / 4 : ℝ) * Real.cos p.2) p.2 := by
        convert (((Real.hasDerivAt_sin p.2).const_mul (1 / 4 : ℝ)).const_add (3 + p.1)) using 1
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        p.2 ∈ Ioo (p.2 - ρ) (p.2 + ρ))] with t ht
      have ht' := mem_Ioo.mp ht
      have hq : (p.1, t) ∈ leftOpen probeP.x0 := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hρ (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
      exact hU_left_eq (p.1, t) hq
    have h_dt_val : ∀ p ∈ leftOpen probeP.x0, dt probeU p.1 p.2 = (1 / 4 : ℝ) * Real.cos p.2 :=
      fun p hp => (h_dt p hp).deriv
    exact ⟨⟨hU_cont.continuousOn, fun p hp => hU_sp.has_dx p (leftOpen_subset_openStrip probe_geom hp),
        hU_sp.continuous_dx.mono (leftOpen_subset_openStrip probe_geom)⟩,
      fun p hp => (h_dxx p hp).congr_deriv (h_dxx_val p hp).symm,
      fun p hp => (h_dt p hp).congr_deriv (h_dt_val p hp).symm,
      (continuousOn_const (c := (0 : ℝ))).congr (fun p hp => h_dxx_val p hp),
      ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).continuousOn).congr
        (fun p hp => h_dt_val p hp)⟩
  have hU_right_eq : ∀ p ∈ rightOpen probeP.x0,
      probeU p.1 p.2 = 3 + p.1 + (1 / 4 : ℝ) * Real.sin p.2 + (1 / 8 : ℝ) * (p.1 - probeX0 p.2) ^ 2 :=
    fun p hp => by dsimp [probeU, probeP] at hp ⊢; rw [max_eq_left (by linarith [hp.1])]
  have hU_par_p : ParabolicC21On probeU (rightOpen probeP.x0) := by
    have h_dxx : ∀ p ∈ rightOpen probeP.x0,
        HasDerivAt (fun x => dx probeU x p.2) (1 / 4 : ℝ) p.1 := by
      intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_right_open p hp
      have hd : HasDerivAt (fun x => 1 + (1 / 4 : ℝ) * (x - probeX0 p.2)) (1 / 4 : ℝ) p.1 := by
        simpa using (((hasDerivAt_id p.1).sub_const (probeX0 p.2)).const_mul (1 / 4 : ℝ)).const_add 1
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
      have hx' := mem_Ioo.mp hx
      have hq : (x, p.2) ∈ rightOpen probeP.x0 := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ
      change probeX0 p.2 < x ∧ x < 1 at hq
      rw [hU_dx_val x p.2, max_eq_left (by linarith [hq.1])]
    have h_dxx_val : ∀ p ∈ rightOpen probeP.x0, dxx probeU p.1 p.2 = 1 / 4 :=
      fun p hp => (h_dxx p hp).deriv
    have h_dt : ∀ p ∈ rightOpen probeP.x0,
        HasDerivAt (fun t => probeU p.1 t)
          ((1 / 4 : ℝ) * Real.cos p.2 + (1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2) p.2 := by
      intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_right_open p hp
      have h_x0 : HasDerivAt probeX0 (-(1 / 4 : ℝ) * Real.sin p.2) p.2 := by
        change HasDerivAt (fun t => (1 / 4 : ℝ) * Real.cos t) _ p.2
        exact ((Real.hasDerivAt_cos p.2).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun t => 3 + p.1 + (1 / 4 : ℝ) * Real.sin t)
          ((1 / 4 : ℝ) * Real.cos p.2) p.2 := by
        convert (((Real.hasDerivAt_sin p.2).const_mul (1 / 4 : ℝ)).const_add (3 + p.1)) using 1
      have h2 : HasDerivAt (fun t => (1 / 8 : ℝ) * (p.1 - probeX0 t) ^ 2)
          ((1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2) p.2 := by
        have hbase := (((hasDerivAt_const p.2 p.1).sub h_x0).pow 2).const_mul (1 / 8 : ℝ)
        exact hbase.congr_deriv (by simp only [Pi.sub_apply]; ring)
      refine (h1.add h2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        p.2 ∈ Ioo (p.2 - ρ) (p.2 + ρ))] with t ht
      have ht' := mem_Ioo.mp ht
      have hq : (p.1, t) ∈ rightOpen probeP.x0 := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hρ (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
      exact hU_right_eq (p.1, t) hq
    have h_dt_val : ∀ p ∈ rightOpen probeP.x0,
        dt probeU p.1 p.2 = (1 / 4 : ℝ) * Real.cos p.2 + (1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2 :=
      fun p hp => (h_dt p hp).deriv
    exact ⟨⟨hU_cont.continuousOn, fun p hp => hU_sp.has_dx p (rightOpen_subset_openStrip probe_geom hp),
        hU_sp.continuous_dx.mono (rightOpen_subset_openStrip probe_geom)⟩,
      fun p hp => (h_dxx p hp).congr_deriv (h_dxx_val p hp).symm,
      fun p hp => (h_dt p hp).congr_deriv (h_dt_val p hp).symm,
      (continuousOn_const (c := (1 / 4 : ℝ))).congr (fun p hp => h_dxx_val p hp),
      (by
        have hc : Continuous (fun p : ℝ × ℝ =>
            (1 / 4 : ℝ) * Real.cos p.2 + (1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2) := by
          unfold probeX0; fun_prop
        exact hc.continuousOn.congr fun p hp => h_dt_val p hp)⟩
  have hlin : LinPeriodic probeP (fun _ _ => 0) (fun _ _ => 0) probeHm probeHp 1 probeU := by
    refine ⟨hU_cont.continuousOn, fun x _ t => ?_, hU_sp, hU_par_m, hU_par_p, ?_, ?_,
      fun _ => rfl, fun _ => rfl⟩
    · dsimp [probeU, probeP, probeX0]
      rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
    · intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_left_open p hp
      have hdt0 : dt probeU p.1 p.2 = (1 / 4 : ℝ) * Real.cos p.2 := by
        have hd : HasDerivAt (fun t => 3 + p.1 + (1 / 4 : ℝ) * Real.sin t)
            ((1 / 4 : ℝ) * Real.cos p.2) p.2 := by
          convert (((Real.hasDerivAt_sin p.2).const_mul (1 / 4 : ℝ)).const_add (3 + p.1)) using 1
        refine (hd.congr_of_eventuallyEq ?_).deriv
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
          p.2 ∈ Ioo (p.2 - ρ) (p.2 + ρ))] with t ht
        have ht' := mem_Ioo.mp ht
        refine hU_left_eq (p.1, t) (hball ?_)
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hρ (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
      have hdxx0 : dxx probeU p.1 p.2 = 0 := by
        refine ((hasDerivAt_const p.1 (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
          p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
        have hx' := mem_Ioo.mp hx
        have hq : (x, p.2) ∈ leftOpen probeP.x0 := hball (by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ)
        change -1 < x ∧ x < probeX0 p.2 at hq
        rw [hU_dx_val x p.2, max_eq_right (by linarith [hq.2]), mul_zero, add_zero]
      rw [hdt0, hdxx0]
      dsimp [probeHm]; ring
    · intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_right_open p hp
      have hdt0 : dt probeU p.1 p.2 =
          (1 / 4 : ℝ) * Real.cos p.2 + (1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2 := by
        have h_x0 : HasDerivAt probeX0 (-(1 / 4 : ℝ) * Real.sin p.2) p.2 := by
          change HasDerivAt (fun t => (1 / 4 : ℝ) * Real.cos t) _ p.2
          exact ((Real.hasDerivAt_cos p.2).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
        have h1 : HasDerivAt (fun t => 3 + p.1 + (1 / 4 : ℝ) * Real.sin t)
            ((1 / 4 : ℝ) * Real.cos p.2) p.2 := by
          convert (((Real.hasDerivAt_sin p.2).const_mul (1 / 4 : ℝ)).const_add (3 + p.1)) using 1
        have h2 : HasDerivAt (fun t => (1 / 8 : ℝ) * (p.1 - probeX0 t) ^ 2)
            ((1 / 16 : ℝ) * (p.1 - probeX0 p.2) * Real.sin p.2) p.2 :=
          ((((hasDerivAt_const p.2 p.1).sub h_x0).pow 2).const_mul (1 / 8 : ℝ)).congr_deriv
            (by simp only [Pi.sub_apply]; ring)
        refine ((h1.add h2).congr_of_eventuallyEq ?_).deriv
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
          p.2 ∈ Ioo (p.2 - ρ) (p.2 + ρ))] with t ht
        have ht' := mem_Ioo.mp ht
        refine hU_right_eq (p.1, t) (hball ?_)
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hρ (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
      have hdxx0 : dxx probeU p.1 p.2 = 1 / 4 := by
        have hd : HasDerivAt (fun x => 1 + (1 / 4 : ℝ) * (x - probeX0 p.2)) (1 / 4 : ℝ) p.1 := by
          simpa using (((hasDerivAt_id p.1).sub_const (probeX0 p.2)).const_mul (1 / 4 : ℝ)).const_add 1
        refine (hd.congr_of_eventuallyEq ?_).deriv
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
          p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
        have hx' := mem_Ioo.mp hx
        have hq : (x, p.2) ∈ rightOpen probeP.x0 := hball (by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ)
        change probeX0 p.2 < x ∧ x < 1 at hq
        rw [hU_dx_val x p.2, max_eq_left (by linarith [hq.1])]
      rw [hdt0, hdxx0]
      dsimp [probeHp]; ring
  refine ⟨probe_geom, hlin, fun t => ⟨?_, ?_⟩⟩
  · have hm : (-1 / 2, t) ∈ leftOpen probeP.x0 := by
      dsimp [probeP, probeX0, leftOpen]
      have hcos := Real.neg_one_le_cos t
      constructor <;> linarith
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_left_open (-1 / 2, t) hm
    refine ((hasDerivAt_const (-1 / 2 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - ρ) (-1 / 2 + ρ))] with x hx
    have hx' := mem_Ioo.mp hx
    have hq : (x, t) ∈ leftOpen probeP.x0 := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ)
    change -1 < x ∧ x < probeX0 t at hq
    rw [hU_dx_val x t, max_eq_right (by linarith [hq.2]), mul_zero, add_zero]
  · have hp : (1 / 2, t) ∈ rightOpen probeP.x0 := by
      dsimp [probeP, probeX0, rightOpen]
      have hcos := Real.cos_le_one t
      constructor <;> linarith
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h_right_open (1 / 2, t) hp
    have hd : HasDerivAt (fun x => 1 + (1 / 4 : ℝ) * (x - probeX0 t)) (1 / 4 : ℝ) (1 / 2) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (probeX0 t)).const_mul (1 / 4 : ℝ)).const_add 1
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      (1 / 2 : ℝ) ∈ Ioo (1 / 2 - ρ) (1 / 2 + ρ))] with x hx
    have hx' := mem_Ioo.mp hx
    have hq : (x, t) ∈ rightOpen probeP.x0 := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) hρ)
    change probeX0 t < x ∧ x < 1 at hq
    rw [hU_dx_val x t, max_eq_left (by linarith [hq.1])]

theorem probe_kink_not_spatialC1On :
    ¬ SpatialC1On (fun x t => |x - probeX0 t|) openStrip := by
  intro hsp
  have hmem : (probeX0 0, (0 : ℝ)) ∈ openStrip :=
    ⟨probe_geom.interface_inside 0, mem_univ _⟩
  have hd := hsp.has_dx (probeX0 0, 0) hmem
  have hmax : IsLocalMax (fun x => (-|x - probeX0 0|) + (1 / 2 : ℝ) * |x - probeX0 0|) (probeX0 0) := by
    refine Eventually.of_forall fun x => ?_
    simp only [sub_self, abs_zero, neg_zero, mul_zero, add_zero]
    linarith [abs_nonneg (x - probeX0 0)]
  exact cusp_not_isLocalMax (by norm_num : (0 : ℝ) < 1 / 2) hd.neg hmax

theorem probe_naive_pullback_leaves_strip :
    ∃ x ∈ Icc (-1 : ℝ) 1, ∃ t : ℝ, x - probeX0 t ∉ Icc (-1 : ℝ) 1 := by
  refine ⟨-1, ⟨by norm_num, by norm_num⟩, 0, ?_⟩
  simp [probeX0, mem_Icc]

theorem probe_resonance_nonunique :
    ∃ (P : EquationData) (lam : ℝ) (w : Field),
      lam = -(Real.pi ^ 2 / 4) ∧
      LinPeriodic P (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) lam w ∧
      LinPeriodic P (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) lam (fun _ _ => 0) ∧
      ¬ Set.EqOn (Function.uncurry w) (Function.uncurry (fun _ _ : ℝ => (0 : ℝ))) closedStrip := by
  let P0 : EquationData :=
    { Am := fun _ _ _ _ => 0
      Ap := fun _ _ _ _ => 0
      fm := fun _ _ _ _ => 0
      fp := fun _ _ _ _ => 0
      x0 := fun _ => 0
      um := fun _ => 0
      up := fun _ => 0
      T := 1
      stateLo := -1
      stateHi := 1 }
  let w : Field := fun x _ => Real.cos (Real.pi * x / 2)
  have hw_cont : Continuous (Function.uncurry w) := by unfold Function.uncurry w; fun_prop
  have hw_dx : ∀ x t, HasDerivAt (fun y => w y t) (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) x := by
    intro x t
    have harg : HasDerivAt (fun y => Real.pi * y / 2) (Real.pi / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
    have hcos := (Real.hasDerivAt_cos (Real.pi * x / 2)).comp x harg
    exact hcos.congr_deriv (by ring)
  have hw_dx_val : ∀ x t, dx w x t = -(Real.pi / 2) * Real.sin (Real.pi * x / 2) :=
    fun x t => (hw_dx x t).deriv
  have hw_dxx : ∀ x t, HasDerivAt (fun y => dx w y t) (-(Real.pi ^ 2 / 4) * w x t) x := by
    intro x t
    have heq : (fun y => dx w y t) = fun y => -(Real.pi / 2) * Real.sin (Real.pi * y / 2) := by
      funext y; exact hw_dx_val y t
    rw [heq]
    have harg : HasDerivAt (fun y => Real.pi * y / 2) (Real.pi / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
    exact (((Real.hasDerivAt_sin (Real.pi * x / 2)).comp x harg).const_mul (-(Real.pi / 2))).congr_deriv (by
      dsimp [w]; ring)
  have hw_dxx_val : ∀ x t, dxx w x t = -(Real.pi ^ 2 / 4) * w x t :=
    fun x t => (hw_dxx x t).deriv
  have hw_dt : ∀ x t, HasDerivAt (fun s => w x s) 0 t := fun x t => hasDerivAt_const t _
  have hw_dt_val : ∀ x t, dt w x t = 0 := fun x t => (hw_dt x t).deriv
  have hw_sp : SpatialC1On w openStrip :=
    { continuous := hw_cont.continuousOn
      has_dx := fun p _ => (hw_dx p.1 p.2).congr_deriv (hw_dx_val p.1 p.2).symm
      continuous_dx := (by
        have hc : Continuous (fun p : ℝ × ℝ => -(Real.pi / 2) * Real.sin (Real.pi * p.1 / 2)) := by
          fun_prop
        exact hc.continuousOn.congr fun p _ => hw_dx_val p.1 p.2) }
  have hw_par : ∀ S : Set (ℝ × ℝ), S ⊆ openStrip → ParabolicC21On w S := fun S hS =>
    ⟨⟨hw_sp.continuous.mono hS, fun p hp => hw_sp.has_dx p (hS hp), hw_sp.continuous_dx.mono hS⟩,
      fun p _ => (hw_dxx p.1 p.2).congr_deriv (hw_dxx_val p.1 p.2).symm,
      fun p _ => (hw_dt p.1 p.2).congr_deriv (hw_dt_val p.1 p.2).symm,
      ((continuous_const.mul hw_cont).continuousOn).congr (fun p _ => hw_dxx_val p.1 p.2),
      (continuousOn_const (c := (0 : ℝ))).congr (fun p _ => hw_dt_val p.1 p.2)⟩
  refine ⟨P0, -(Real.pi ^ 2 / 4), w, rfl, ?_, ?_, ?_⟩
  · refine ⟨hw_cont.continuousOn, fun _ _ _ => rfl, hw_sp,
      hw_par (leftOpen P0.x0) (fun p hp => ⟨⟨hp.1, hp.2.trans (by norm_num : (0 : ℝ) < 1)⟩, mem_univ _⟩),
      hw_par (rightOpen P0.x0) (fun p hp => ⟨⟨(by norm_num : (-1 : ℝ) < 0).trans hp.1, hp.2⟩, mem_univ _⟩),
      fun p _ => by rw [hw_dt_val, hw_dxx_val]; ring,
      fun p _ => by rw [hw_dt_val, hw_dxx_val]; ring,
      fun t => by dsimp [w, P0]; rw [show Real.pi * (-1 : ℝ) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two],
      fun t => by dsimp [w, P0]; rw [mul_one, Real.cos_pi_div_two]⟩
  · have h0_dx : ∀ x t : ℝ, dx (fun _ _ => (0 : ℝ)) x t = 0 := fun x t => by
      simp [dx]
    have h0_sp : SpatialC1On (fun _ _ : ℝ => (0 : ℝ)) openStrip :=
      { continuous := continuousOn_const
        has_dx := fun p _ => by
          simpa [dx, deriv_const] using hasDerivAt_const p.1 (0 : ℝ)
        continuous_dx := (continuousOn_const (c := (0 : ℝ))).congr fun p _ => h0_dx p.1 p.2 }
    have h0_par : ∀ S : Set (ℝ × ℝ), ParabolicC21On (fun _ _ : ℝ => (0 : ℝ)) S := fun S =>
      ⟨⟨continuousOn_const, fun p _ => by simpa [dx] using hasDerivAt_const p.1 (0 : ℝ),
        (continuousOn_const (c := (0 : ℝ))).congr fun p _ => h0_dx p.1 p.2⟩,
        fun p _ => by
          have : (fun x => dx (fun _ _ => (0 : ℝ)) x p.2) = fun _ => (0 : ℝ) := by
            funext x; exact h0_dx x p.2
          simp only [dxx, this, deriv_const]
          exact hasDerivAt_const p.1 (0 : ℝ),
        fun p _ => by simpa [dt] using hasDerivAt_const p.2 (0 : ℝ),
        (continuousOn_const (c := (0 : ℝ))).congr (fun p _ => by
          have : (fun x => dx (fun _ _ => (0 : ℝ)) x p.2) = fun _ => (0 : ℝ) := by
            funext x; exact h0_dx x p.2
          simp [dxx, this]),
        (continuousOn_const (c := (0 : ℝ))).congr (fun p _ => by simp [dt])⟩
    refine ⟨continuousOn_const, fun _ _ _ => rfl, h0_sp, h0_par _, h0_par _,
      fun p _ => by
        have h1 : dt (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := by simp [dt]
        have h2 : dxx (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := by
          have : (fun x => dx (fun _ _ => (0 : ℝ)) x p.2) = fun _ => (0 : ℝ) := by
            funext x; exact h0_dx x p.2
          simp [dxx, this]
        have h3 : dx (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := h0_dx p.1 p.2
        rw [h1, h2, h3]; ring,
      fun p _ => by
        have h1 : dt (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := by simp [dt]
        have h2 : dxx (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := by
          have : (fun x => dx (fun _ _ => (0 : ℝ)) x p.2) = fun _ => (0 : ℝ) := by
            funext x; exact h0_dx x p.2
          simp [dxx, this]
        have h3 : dx (fun _ _ => (0 : ℝ)) p.1 p.2 = 0 := h0_dx p.1 p.2
        rw [h1, h2, h3]; ring,
      fun _ => rfl, fun _ => rfl⟩
  · intro heq
    have h0 := heq (⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩ : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip)
    simp [w] at h0

end Rev129PeriodicTransmission
