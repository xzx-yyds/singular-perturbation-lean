import SingularPerturbation.SecondOrder.Rev128SecOuterTime2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
noncomputable def chartVel (b : ℝ) (x₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(x - b) * deriv x₀ t / (x₀ t - b) ^ 2
theorem chart_hasDerivAt (b : ℝ) (x₀ : ℝ → ℝ) {x t : ℝ}
    (hx0 : ContDiff ℝ 1 x₀) (hne : x₀ t - b ≠ 0) :
    HasDerivAt (fun r => (x - b) / (x₀ r - b)) (chartVel b x₀ x t) t := by
  have hd : HasDerivAt x₀ (deriv x₀ t) t :=
    (hx0.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h := (hasDerivAt_const (c := x - b) t).div (hd.sub_const b) hne
  have hval : chartVel b x₀ x t
      = ((0 : ℝ) * (x₀ t - b) - (x - b) * deriv x₀ t) / (x₀ t - b) ^ 2 := by
    simp only [chartVel]; ring
  rw [hval]
  exact h
theorem chart_slice_hasDerivAt_time {F Ft : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {σ' fz t : ℝ}
    (hFc : ContinuousOn (Function.uncurry F) strip)
    (hFtc : ContinuousOn (Function.uncurry Ft) strip)
    (hFt : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ r, HasDerivAt (fun u => F z u) (Ft z r) r)
    (hσ : HasDerivAt σ σ' t) (hσm : σ t ∈ Ioo (0 : ℝ) 1)
    (hFz : HasDerivAt (fun u => F u t) fz (σ t)) :
    HasDerivAt (fun r => F (σ r) r) (Ft (σ t) t + fz * σ') t := by

  have hσev : ∀ᶠ r in 𝓝 t, σ r ∈ Ioo (0 : ℝ) 1 :=
    hσ.continuousAt.eventually (Ioo_mem_nhds hσm.1 hσm.2)

  have hex : ∀ r, r ≠ t → σ r ∈ Ioo (0 : ℝ) 1 →
      ∃ c : ℝ, (min t r < c ∧ c < max t r)
        ∧ Ft (σ r) c = slope (fun r => F (σ r) r - F (σ r) t) t r := by
    intro r hrt hσr
    rcases lt_or_gt_of_ne hrt with hlt | hgt
    ·
      have hcont : ContinuousOn (fun u : ℝ => F (σ r) u) (Icc r t) := by
        have h1 : ContinuousOn (fun u : ℝ => (σ r, u)) (Icc r t) :=
          continuousOn_const.prodMk continuousOn_id
        have h2 := hFc.comp h1 (fun u _ => ⟨Ioo_subset_Icc_self hσr, trivial⟩)
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using h2
      have hderiv : ∀ u ∈ Ioo r t, HasDerivAt (fun u : ℝ => F (σ r) u) (Ft (σ r) u) u :=
        fun u _ => hFt (σ r) hσr u
      obtain ⟨c, hc, hcv⟩ :=
        exists_hasDerivAt_eq_slope (f := fun u : ℝ => F (σ r) u)
          (f' := fun u => Ft (σ r) u) (a := r) (b := t) hlt hcont hderiv
      refine ⟨c, ⟨?_, ?_⟩, ?_⟩
      · rw [min_eq_right hlt.le]; exact hc.1
      · rw [max_eq_left hlt.le]; exact hc.2
      · rw [hcv, slope_def_field]
        field_simp
        ring
    ·
      have hcont : ContinuousOn (fun u : ℝ => F (σ r) u) (Icc t r) := by
        have h1 : ContinuousOn (fun u : ℝ => (σ r, u)) (Icc t r) :=
          continuousOn_const.prodMk continuousOn_id
        have h2 := hFc.comp h1 (fun u _ => ⟨Ioo_subset_Icc_self hσr, trivial⟩)
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using h2
      have hderiv : ∀ u ∈ Ioo t r, HasDerivAt (fun u : ℝ => F (σ r) u) (Ft (σ r) u) u :=
        fun u _ => hFt (σ r) hσr u
      obtain ⟨c, hc, hcv⟩ :=
        exists_hasDerivAt_eq_slope (f := fun u : ℝ => F (σ r) u)
          (f' := fun u => Ft (σ r) u) (a := t) (b := r) hgt hcont hderiv
      refine ⟨c, ⟨?_, ?_⟩, ?_⟩
      · rw [min_eq_left hgt.le]; exact hc.1
      · rw [max_eq_right hgt.le]; exact hc.2
      · rw [hcv, slope_def_field]
        simp only [sub_self, sub_zero]
  classical
  set ξ : ℝ → ℝ := fun r =>
    if h : r ≠ t ∧ σ r ∈ Ioo (0 : ℝ) 1 then Classical.choose (hex r h.1 h.2) else t with hξ
  have hξspec : ∀ r (h1 : r ≠ t) (h2 : σ r ∈ Ioo (0 : ℝ) 1),
      min t r < ξ r ∧ ξ r < max t r := by
    intro r h1 h2
    rw [hξ]
    simp only [dite_eq_left (show r ≠ t ∧ σ r ∈ Ioo (0 : ℝ) 1 from ⟨h1, h2⟩)]
    exact (Classical.choose_spec (hex r h1 h2)).1
  have hξval : ∀ r (h1 : r ≠ t) (h2 : σ r ∈ Ioo (0 : ℝ) 1),
      Ft (σ r) (ξ r) = slope (fun r => F (σ r) r - F (σ r) t) t r := by
    intro r h1 h2
    rw [hξ]
    simp only [dite_eq_left (show r ≠ t ∧ σ r ∈ Ioo (0 : ℝ) 1 from ⟨h1, h2⟩)]
    exact (Classical.choose_spec (hex r h1 h2)).2
  have hev : ∀ᶠ r in 𝓝[≠] t, σ r ∈ Ioo (0 : ℝ) 1 :=
    hσev.filter_mono nhdsWithin_le_nhds

  have hξlim : Tendsto ξ (𝓝[≠] t) (𝓝 t) := by
    have hbound : ∀ᶠ r in 𝓝[≠] t, |ξ r - t| ≤ |r - t| := by
      filter_upwards [self_mem_nhdsWithin, hev] with r hrt hσr
      obtain ⟨hmin, hmax⟩ := hξspec r hrt hσr
      have h1 : t - |r - t| ≤ ξ r := by
        refine le_trans ?_ hmin.le
        refine le_min (by linarith [abs_nonneg (r - t)]) ?_
        have h3 : t - r ≤ |r - t| := by simpa only [neg_sub] using neg_le_abs (r - t)
        linarith
      have h2 : ξ r ≤ t + |r - t| := by
        refine le_trans hmax.le ?_
        refine max_le (by linarith [abs_nonneg (r - t)]) ?_
        have h3 : r - t ≤ |r - t| := le_abs_self _
        linarith
      rw [abs_le]
      constructor <;> linarith
    have hzero : Tendsto (fun r : ℝ => |r - t|) (𝓝[≠] t) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => |r - t|) (𝓝 t) (𝓝 |t - t|) :=
        ((continuous_id.sub continuous_const).abs).continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => |ξ r - t|) (𝓝[≠] t) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun r => abs_nonneg _)) hbound hzero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2

  have hpair : Tendsto (fun r => (σ r, ξ r)) (𝓝[≠] t) (𝓝 (σ t, t)) := by
    rw [nhds_prod_eq, tendsto_prod_iff']
    exact ⟨hσ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hξlim⟩
  have hca : ContinuousAt (Function.uncurry Ft) (σ t, t) :=
    hFtc.continuousAt (strip_mem_nhds (σ t) t hσm)
  have hlim : Tendsto (fun r => Ft (σ r) (ξ r)) (𝓝[≠] t) (𝓝 (Ft (σ t) t)) := by
    have := hca.tendsto.comp hpair
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hA : HasDerivAt (fun r => F (σ r) r - F (σ r) t) (Ft (σ t) t) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin, hev] with r hrt hσr
    exact hξval r hrt hσr
  have hB : HasDerivAt (fun r => F (σ r) t) (fz * σ') t := hFz.comp t hσ
  have hsum := hA.add hB
  convert hsum using 1
  · funext r
    simp only [Pi.add_apply]
    ring
noncomputable def physicalTimeValue (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  solSlope a W h b x₀ ((x - b) / (x₀ t - b)) t * chartVel b x₀ x t
    + varDrift (solA a W b x₀) (solB a h b x₀) 0 ((x - b) / (x₀ t - b)) t
theorem physical_hasDerivAt_time {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) {x t : ℝ}
    (hS : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => physical a W h b x₀ x r) (physicalTimeValue a W h b x₀ x t) t := by
  have hne : x₀ t - b ≠ 0 := by
    rintro h
    rw [h, div_zero] at hS
    exact absurd hS.1 (lt_irrefl 0)
  have hA1 := solA_contDiffOn_one (b := b) ha hW hn hx0
  have hB1 := solB_contDiffOn_one (b := b) ha hh hn hx0
  have hFc : ContinuousOn (Function.uncurry (sol a W h b x₀)) strip :=
    sol_continuousOn_strip ha.continuousOn hW.continuousOn hh.continuousOn hn hx0.continuous
  have hFtc : ContinuousOn
      (fun p : ℝ × ℝ => varDrift (solA a W b x₀) (solB a h b x₀) 0 p.1 p.2) strip :=
    varDrift_continuousOn_strip (solA a W b x₀) (solB a h b x₀) hA1.continuousOn
      hB1.continuousOn (tDeriv_continuousOn hA1) (tDeriv_continuousOn hB1) 0
  have hFt : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ r,
      HasDerivAt (fun u => sol a W h b x₀ z u)
        (varDrift (solA a W b x₀) (solB a h b x₀) 0 z r) r :=
    fun z hz r => sol_hasDerivAt_time ha hW hh hn hx0 hz
  have hσD : HasDerivAt (fun r => (x - b) / (x₀ r - b)) (chartVel b x₀ x t) t :=
    chart_hasDerivAt b x₀ hx0 hne
  have hFz : HasDerivAt (fun u => sol a W h b x₀ u t)
      (solSlope a W h b x₀ ((x - b) / (x₀ t - b)) t) ((x - b) / (x₀ t - b)) := by
    have h := (sol_sDeriv_within (a := a) (W := W) (h := h) (b := b) (x₀ := x₀)
      ha hW hh hn ((x - b) / (x₀ t - b)) (Ioo_subset_Icc_self hS) t).hasDerivAt
      (Icc_mem_nhds hS.1 hS.2)
    simpa only [solSlope] using h
  have hmain := chart_slice_hasDerivAt_time (F := fun z r => sol a W h b x₀ z r)
    (Ft := fun z r => varDrift (solA a W b x₀) (solB a h b x₀) 0 z r)
    hFc hFtc hFt hσD hS hFz
  have hval : physicalTimeValue a W h b x₀ x t
      = varDrift (solA a W b x₀) (solB a h b x₀) 0 ((x - b) / (x₀ t - b)) t
        + solSlope a W h b x₀ ((x - b) / (x₀ t - b)) t * chartVel b x₀ x t := by
    simp only [physicalTimeValue]
    ring
  rw [hval]
  simpa only [physical] using hmain
theorem physical_differentiableAt_time {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) {x t : ℝ}
    (hS : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun r => physical a W h b x₀ x r) t :=
  (physical_hasDerivAt_time ha hW hh hn hx0 hS).differentiableAt
theorem chart_map_continuousOn {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx0 : Continuous x₀) (hnb : ∀ p ∈ D, x₀ p.2 - b ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) D :=
  (((continuous_fst.sub continuous_const).continuousOn).div
    ((hx0.comp continuous_snd).sub continuous_const).continuousOn hnb).prodMk continuousOn_snd
theorem chartVel_continuousOn {b : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx0 : ContDiff ℝ 1 x₀) (hnb : ∀ p ∈ D, x₀ p.2 - b ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => chartVel b x₀ p.1 p.2) D := by
  have hxd : Continuous (fun p : ℝ × ℝ => deriv x₀ p.2) :=
    (hx0.continuous_deriv (by norm_num)).comp continuous_snd
  have hden : Continuous (fun p : ℝ × ℝ => (x₀ p.2 - b) ^ 2) :=
    ((hx0.continuous.comp continuous_snd).sub continuous_const).pow 2
  have hnd : ∀ p ∈ D, (x₀ p.2 - b) ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hnb p hp)
  exact (((continuous_fst.sub continuous_const).neg.mul hxd).continuousOn).div
    hden.continuousOn hnd
theorem solSlope_chart_continuousOn {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : Continuous x₀) (hnb : ∀ p ∈ D, x₀ p.2 - b ≠ 0)
    (hchartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval) :
    ContinuousOn (fun p : ℝ × ℝ => solSlope a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2) D := by
  have hf : ContinuousOn (fun q : ℝ × ℝ => solSlope a W h b x₀ q.1 q.2) strip :=
    solSlope_continuousOn_strip ha.continuousOn hW.continuousOn hh.continuousOn hn hx0
      (sol_continuousOn_strip ha.continuousOn hW.continuousOn hh.continuousOn hn hx0)
  have hg : ContinuousOn (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) D :=
    chart_map_continuousOn (x₀ := x₀) hx0 hnb
  have hcomp : ContinuousOn ((fun q : ℝ × ℝ => solSlope a W h b x₀ q.1 q.2) ∘
      fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) D :=
    hf.comp hg (fun p hp => ⟨hchartD p hp, trivial⟩)
  have hfun : (fun p : ℝ × ℝ => solSlope a W h b x₀ ((p.1 - b) / (x₀ p.2 - b)) p.2)
      = ((fun q : ℝ × ℝ => solSlope a W h b x₀ q.1 q.2) ∘
        fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) := rfl
  rw [hfun]
  exact hcomp
theorem varDrift_chart_continuousOn {A B : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (d : ℝ)
    (hA : ContinuousOn (Function.uncurry A) strip)
    (hB : ContinuousOn (Function.uncurry B) strip)
    (htA : ContinuousOn (Function.uncurry (tDeriv A)) strip)
    (htB : ContinuousOn (Function.uncurry (tDeriv B)) strip)
    (hx0 : Continuous x₀) (hnb : ∀ p ∈ D, x₀ p.2 - b ≠ 0)
    (hchartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval) :
    ContinuousOn
      (fun p : ℝ × ℝ => varDrift A B d ((p.1 - b) / (x₀ p.2 - b)) p.2) D := by
  have hf : ContinuousOn (fun q : ℝ × ℝ => varDrift A B d q.1 q.2) strip :=
    varDrift_continuousOn_strip A B hA hB htA htB d
  have hg : ContinuousOn (fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) D :=
    chart_map_continuousOn (x₀ := x₀) hx0 hnb
  have hcomp : ContinuousOn ((fun q : ℝ × ℝ => varDrift A B d q.1 q.2) ∘
      fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) D :=
    hf.comp hg (fun p hp => ⟨hchartD p hp, trivial⟩)
  have hfun : (fun p : ℝ × ℝ => varDrift A B d ((p.1 - b) / (x₀ p.2 - b)) p.2)
      = ((fun q : ℝ × ℝ => varDrift A B d q.1 q.2) ∘
        fun p : ℝ × ℝ => ((p.1 - b) / (x₀ p.2 - b), p.2)) := rfl
  rw [hfun]
  exact hcomp
theorem physicalTimeValue_continuousOn {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀)
    (hnb : ∀ p ∈ D, x₀ p.2 - b ≠ 0)
    (hchartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval) :
    ContinuousOn (fun p : ℝ × ℝ => physicalTimeValue a W h b x₀ p.1 p.2) D := by
  have hA1 := solA_contDiffOn_one (b := b) ha hW hn hx0
  have hB1 := solB_contDiffOn_one (b := b) ha hh hn hx0
  have hslope := solSlope_chart_continuousOn (b := b) ha hW hh hn hx0.continuous hnb hchartD
  have hvel := chartVel_continuousOn (b := b) hx0 hnb
  have hdrift := varDrift_chart_continuousOn (b := b) (A := solA a W b x₀) (B := solB a h b x₀) 0
    hA1.continuousOn hB1.continuousOn (tDeriv_continuousOn hA1) (tDeriv_continuousOn hB1)
    hx0.continuous hnb hchartD
  have hmain := hslope.mul hvel |>.add hdrift
  exact hmain.congr (fun p _ => rfl)
theorem outer_chart_parabolicC21_time {a W h aX WX hX : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (R : ℝ → ℝ → ℝ)
    (hT : 0 < T) (hx : Continuous x₀) (xp : ∀ t, x₀ (t + T) = x₀ t)
    (hn : ∀ t, x₀ t - b ≠ 0)
    (bridge : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t, t) ∈ D)
    (chartD : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ spatialInterval)
    (chartOpen : ∀ p ∈ D, (p.1 - b) / (x₀ p.2 - b) ∈ Ioo (0 : ℝ) 1)
    (d : OuterChartData a W h aX WX hX T)
    (hR : ∀ s ∈ spatialInterval, ∀ t,
      HasDerivWithinAt (fun z => rhsOf a W h b x₀ z t) (R s t) spatialInterval s)
    (hcR : ContinuousOn (fun p : ℝ × ℝ => R ((p.1 - b) / (x₀ p.2 - b)) p.2) D)
    (ha1 : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW1 : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh1 : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hx0 : ContDiff ℝ 1 x₀)
    (hnz : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0) :
    ParabolicC21On (physical a W h b x₀) D := by
  refine outer_chart_parabolicC21 (a := a) (W := W) (h := h) (aX := aX) (WX := WX) (hX := hX)
    (b := b) (T := T) (x₀ := x₀) (D := D) R hT hx xp hn bridge chartD chartOpen d hR hcR ?_ ?_
  · intro p hp
    have h1 := physical_hasDerivAt_time (a := a) (W := W) (h := h) (b := b) (x₀ := x₀)
      ha1 hW1 hh1 hnz hx0 (chartOpen p hp)
    have hdv : dt (physical a W h b x₀) p.1 p.2 = physicalTimeValue a W h b x₀ p.1 p.2 := by
      simp only [dt]
      exact h1.deriv
    rw [hdv]
    exact h1
  · have hcont := physicalTimeValue_continuousOn (a := a) (W := W) (h := h) (b := b)
      (x₀ := x₀) (D := D) ha1 hW1 hh1 hnz hx0 (fun p _ => hn p.2) chartD
    refine hcont.congr ?_
    intro p hp
    simp only [dt]
    exact (physical_hasDerivAt_time (a := a) (W := W) (h := h) (b := b) (x₀ := x₀)
      ha1 hW1 hh1 hnz hx0 (chartOpen p hp)).deriv
theorem outer2_u1_dt_partials {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    HasDerivAt (fun r => regular1 P φm φp E side x r) (dt (regular1 P φm φp E side) x t) t := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  cases side with
  | minus =>
    obtain ⟨hAl, hWl, hhl, hne⟩ := corr_left_contDiffOn_one i
    have hS : (x - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0 : ℝ) 1 :=
      chart_minus_open hgeo.interface_inside (x, t) hx
    have h1 : HasDerivAt
        (fun r => physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 x r)
        (physicalTimeValue (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 x t) t :=
      physical_hasDerivAt_time hAl hWl hhl hne hx1 hS
    have hfun : (fun r => regular1 P φm φp E Side.minus x r)
        = (fun r => physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 x r) := by
      funext r
      show Pullback.ProtoR23.regM P φm E x r
        = physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 x r
      rw [regM_eq_physical]
    have hdt : dt (regular1 P φm φp E Side.minus) x t
        = physicalTimeValue (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 x t := by
      simp only [dt]
      rw [hfun, h1.deriv]
    rw [hdt, hfun]
    exact h1
  | plus =>
    obtain ⟨hAp, hWp, hhp, hne⟩ := corr_right_contDiffOn_one i
    have hS : (x - 1) / (P.x0 t - 1) ∈ Ioo (0 : ℝ) 1 :=
      chart_plus_open hgeo.interface_inside (x, t) hx
    have h1 : HasDerivAt
        (fun r => physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 x r)
        (physicalTimeValue (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 x t) t :=
      physical_hasDerivAt_time hAp hWp hhp hne hx1 hS
    have hfun : (fun r => regular1 P φm φp E Side.plus x r)
        = (fun r => physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 x r) := by
      funext r
      show Pullback.ProtoR23.regP P φp E x r
        = physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 x r
      rw [regP_eq_physical]
    have hdt : dt (regular1 P φm φp E Side.plus) x t
        = physicalTimeValue (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 x t := by
      simp only [dt]
      rw [hfun, h1.deriv]
    rw [hdt, hfun]
    exact h1
theorem outer2_u1_dt_continuousOn {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContinuousOn (fun p : ℝ × ℝ => dt (regular1 P φm φp E side) p.1 p.2) (sideOpen P side) := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  cases side with
  | minus =>
    obtain ⟨hAl, hWl, hhl, hne⟩ := corr_left_contDiffOn_one i
    have hcont := physicalTimeValue_continuousOn (a := corrA P φm E) (W := corrW P φm E)
      (h := corrH P φm E) (b := -1) (x₀ := P.x0) (D := sideOpen P Side.minus)
      hAl hWl hhl hne hx1
      (fun p hp => x0_sub_neg_one_ne hgeo.interface_inside p.2)
      (fun p hp => Ioo_subset_Icc_self (chart_minus_open hgeo.interface_inside p hp))
    refine hcont.congr ?_
    intro p hp
    have h1 := physical_hasDerivAt_time (a := corrA P φm E) (W := corrW P φm E)
      (h := corrH P φm E) (b := -1) (x₀ := P.x0) hAl hWl hhl hne hx1
      (chart_minus_open hgeo.interface_inside p hp)
    have hfun : (fun r => regular1 P φm φp E Side.minus p.1 r)
        = (fun r => physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 p.1 r) := by
      funext r
      show Pullback.ProtoR23.regM P φm E p.1 r
        = physical (corrA P φm E) (corrW P φm E) (corrH P φm E) (-1) P.x0 p.1 r
      rw [regM_eq_physical]
    simp only [dt]
    rw [hfun, h1.deriv]
  | plus =>
    obtain ⟨hAp, hWp, hhp, hne⟩ := corr_right_contDiffOn_one i
    have hcont := physicalTimeValue_continuousOn (a := corrAp P φp E) (W := corrWp P φp E)
      (h := corrHp P φp E) (b := 1) (x₀ := P.x0) (D := sideOpen P Side.plus)
      hAp hWp hhp hne hx1
      (fun p hp => x0_sub_one_ne hgeo.interface_inside p.2)
      (fun p hp => Ioo_subset_Icc_self (chart_plus_open hgeo.interface_inside p hp))
    refine hcont.congr ?_
    intro p hp
    have h1 := physical_hasDerivAt_time (a := corrAp P φp E) (W := corrWp P φp E)
      (h := corrHp P φp E) (b := 1) (x₀ := P.x0) hAp hWp hhp hne hx1
      (chart_plus_open hgeo.interface_inside p hp)
    have hfun : (fun r => regular1 P φm φp E Side.plus p.1 r)
        = (fun r => physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 p.1 r) := by
      funext r
      show Pullback.ProtoR23.regP P φp E p.1 r
        = physical (corrAp P φp E) (corrWp P φp E) (corrHp P φp E) 1 P.x0 p.1 r
      rw [regP_eq_physical]
    simp only [dt]
    rw [hfun, h1.deriv]
end Rev128SecondOrderBarrier
