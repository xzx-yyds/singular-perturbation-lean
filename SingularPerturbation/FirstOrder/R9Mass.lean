import SingularPerturbation.FirstOrder.R4Freeze

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.LayerForcing
namespace DiplomPhysical.Pullback.ProtoR9
variable {H : ℝ → ℝ → ℝ}
theorem diffQuot_aestronglyMeasurable (J : Set ℝ) (hJ : MeasurableSet J)
    (hcont : ContinuousOn (Function.uncurry H) (J ×ˢ univ)) (t : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun x => (H x (t + 1 / ((n : ℝ) + 1)) - H x t) * ((n : ℝ) + 1))
      (volume.restrict J) := by
  have hc : ContinuousOn (fun x => (H x (t + 1 / ((n : ℝ) + 1)) - H x t) * ((n : ℝ) + 1)) J := by
    apply ContinuousOn.mul (s := J) _ continuousOn_const
    apply ContinuousOn.sub
    · exact hcont.comp
        ((continuousOn_id (s := J)).prodMk (continuousOn_const (s := J)
          (c := t + 1 / ((n : ℝ) + 1)))) (fun x hx => ⟨hx, trivial⟩)
    · exact hcont.comp
        ((continuousOn_id (s := J)).prodMk (continuousOn_const (s := J) (c := t)))
        (fun x hx => ⟨hx, trivial⟩)
  exact hc.aestronglyMeasurable hJ
theorem mass_deriv_aestronglyMeasurable (J : Set ℝ) (hJ : MeasurableSet J)
    (hcont : ContinuousOn (Function.uncurry H) (J ×ˢ univ))
    (hder : ∀ x t, x ∈ J → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (t : ℝ) :
    AEStronglyMeasurable (fun x => deriv (fun s => H x s) t) (volume.restrict J) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => diffQuot_aestronglyMeasurable J hJ hcont t n) ?_
  filter_upwards [ae_restrict_mem hJ] with x hx
  have hslope := (hder x t hx).tendsto_slope_zero
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards with n
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (div_pos one_pos this).ne'
  refine (hslope.comp hseq).congr' ?_
  filter_upwards with n
  simp only [Function.comp_def, one_div, inv_inv, smul_eq_mul]
  ring
theorem massP_hasDerivAt {B B' k k' : ℝ}
    (hcont : ContinuousOn (Function.uncurry H) (Ici 0 ×ˢ univ))
    (hder : ∀ x t, 0 ≤ x → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B * Real.exp (-k * x))
    (bd' : ∀ t x, 0 ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x))
    (hk : 0 < k) (hk' : 0 < k') (t : ℝ) :
    HasDerivAt (massP H) (∫ x in Ioi (0 : ℝ), deriv (fun s => H x s) t) t := by
  have hmeas_oi : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    mass_deriv_aestronglyMeasurable (Ioi 0) measurableSet_Ioi
      (hcont.mono (fun p hp => ⟨le_of_lt (show (0:ℝ) < p.1 from hp.1), hp.2⟩)) (fun x t hx => hder x t (le_of_lt (show (0:ℝ) < x from hx))) t
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun x => H x s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with s
    have hcJ : ContinuousOn (fun x => H x s) (Ioi 0) :=
      hcont.comp ((continuousOn_id (s := Ioi (0:ℝ))).prodMk
        (continuousOn_const (s := Ioi (0:ℝ)) (c := s))) (fun x hx => ⟨le_of_lt (show (0:ℝ) < x from hx), trivial⟩)
    exact hcJ.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (fun x => H x t) (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : ContinuousOn (fun x => H x t) (Ici 0) :=
      hcont.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
        (continuousOn_const (s := Ici (0:ℝ)) (c := t))) (fun x hx => ⟨hx, trivial⟩)
    exact tail_integrable hc hk (fun y hy => bd t y hy) le_rfl
  have hbound_int : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') 0).const_mul B'
  have hbd : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ univ,
      ‖deriv (fun u => H a u) s‖ ≤ B' * Real.exp (-k' * a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    intro s _
    simpa only [Real.norm_eq_abs] using bd' s a (le_of_lt (show (0:ℝ) < a from ha))
  have hdiff : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ univ,
      HasDerivAt (fun s' => H a s') (deriv (fun u => H a u) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    intro s _
    exact hder a s (le_of_lt (show (0:ℝ) < a from ha))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun s x => H x s) (F' := fun s x => deriv (fun u => H x u) s)
    (bound := fun x => B' * Real.exp (-k' * x)) (x₀ := t) (s := univ)
    univ_mem hF_meas hF_int hmeas_oi hbd hbound_int hdiff
  rw [show massP H = fun n => ∫ x in Ioi (0:ℝ), H x n from rfl]
  exact hmain.2
theorem massM_hasDerivAt {B B' k k' : ℝ}
    (hcont : ContinuousOn (Function.uncurry H) (Iic 0 ×ˢ univ))
    (hder : ∀ x t, x ≤ 0 → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd : ∀ t x, x ≤ 0 → |H x t| ≤ B * Real.exp (-k * |x|))
    (bd' : ∀ t x, x ≤ 0 → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * |x|))
    (hk : 0 < k) (hk' : 0 < k') (t : ℝ) :
    HasDerivAt (massM H) (∫ x in Iic (0 : ℝ), deriv (fun s => H x s) t) t := by
  have hmeas_ii : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Iic (0 : ℝ))) :=
    mass_deriv_aestronglyMeasurable (Iic 0) measurableSet_Iic hcont
      (fun x t hx => hder x t (show x ≤ 0 from hx)) t
  have hcj (s : ℝ) : ContinuousOn (fun x => H x s) (Iic 0) :=
    hcont.comp ((continuousOn_id (s := Iic (0:ℝ))).prodMk
      (continuousOn_const (s := Iic (0:ℝ)) (c := s))) (fun x hx => ⟨hx, trivial⟩)
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun x => H x s) (volume.restrict (Iic (0 : ℝ))) := by
    filter_upwards with s
    exact (hcj s).aestronglyMeasurable measurableSet_Iic
  have hF_int : Integrable (fun x => H x t) (volume.restrict (Iic (0 : ℝ))) := by
    have hexp : Integrable (fun x => B * Real.exp (k * x)) (volume.restrict (Iic (0 : ℝ))) :=
      (integrableOn_exp_mul_Iic hk 0).const_mul B
    refine hexp.mono' ((hcj t).aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have h := bd t x (show x ≤ 0 from hx)
    have hexp2 : Real.exp (-k * |x|) = Real.exp (k * x) := by
      rw [abs_of_nonpos hx]
      ring_nf
    rw [hexp2] at h
    rw [Real.norm_eq_abs]
    exact h
  have hbound_int : Integrable (fun x => B' * Real.exp (k' * x)) (volume.restrict (Iic (0 : ℝ))) :=
    (integrableOn_exp_mul_Iic hk' 0).const_mul B'
  have hbd : ∀ᵐ a ∂(volume.restrict (Iic (0 : ℝ))), ∀ s ∈ univ,
      ‖deriv (fun u => H a u) s‖ ≤ B' * Real.exp (k' * a) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
    intro s _
    have h := bd' s a (show a ≤ 0 from ha)
    have hexp2 : Real.exp (-k' * |a|) = Real.exp (k' * a) := by
      rw [abs_of_nonpos ha]; ring_nf
    rw [Real.norm_eq_abs, ← hexp2]
    exact h
  have hdiff : ∀ᵐ a ∂(volume.restrict (Iic (0 : ℝ))), ∀ s ∈ univ,
      HasDerivAt (fun s' => H a s') (deriv (fun u => H a u) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
    intro s _
    exact hder a s (show a ≤ 0 from ha)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic (0 : ℝ)))
    (F := fun s x => H x s) (F' := fun s x => deriv (fun u => H x u) s)
    (bound := fun x => B' * Real.exp (k' * x)) (x₀ := t) (s := univ)
    univ_mem hF_meas hF_int hmeas_ii hbd hbound_int hdiff
  rw [show massM H = fun n => ∫ x in Iic (0:ℝ), H x n from rfl]
  exact hmain.2
theorem massP_deriv_bound {B' k' : ℝ} (hk' : 0 < k')
    (hcont : ContinuousOn (Function.uncurry H) (Ici 0 ×ˢ univ))
    (hder : ∀ x t, 0 ≤ x → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd' : ∀ t x, 0 ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x))
    (t : ℝ) :
    |∫ x in Ioi (0 : ℝ), deriv (fun s => H x s) t| ≤ B' / k' := by
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    mass_deriv_aestronglyMeasurable (Ioi 0) measurableSet_Ioi
      (hcont.mono (fun p hp => ⟨le_of_lt (show (0:ℝ) < p.1 from hp.1), hp.2⟩)) (fun x t hx => hder x t (le_of_lt (show (0:ℝ) < x from hx))) t
  have hb : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖deriv (fun s => H x s) t‖ ≤ B' * Real.exp (-k' * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using bd' t x (le_of_lt (show (0:ℝ) < x from hx))
  have hg : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') 0).const_mul B'
  calc |∫ x in Ioi (0 : ℝ), deriv (fun s => H x s) t|
      ≤ ∫ x in Ioi (0 : ℝ), B' * Real.exp (-k' * x) :=
        norm_integral_le_of_norm_le hg hb
    _ = B' * ∫ x in Ioi (0 : ℝ), Real.exp (-k' * x) := by
        rw [integral_const_mul]
    _ = B' * (1 / k') := by
        rw [integral_exp_mul_Ioi (a := -k') (by linarith) 0]
        norm_num
    _ = B' / k' := by ring
theorem massM_deriv_bound {B' k' : ℝ} (hk' : 0 < k')
    (hcont : ContinuousOn (Function.uncurry H) (Iic 0 ×ˢ univ))
    (hder : ∀ x t, x ≤ 0 → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd' : ∀ t x, x ≤ 0 → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * |x|))
    (t : ℝ) :
    |∫ x in Iic (0 : ℝ), deriv (fun s => H x s) t| ≤ B' / k' := by
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Iic (0 : ℝ))) :=
    mass_deriv_aestronglyMeasurable (Iic 0) measurableSet_Iic hcont
      (fun x t hx => hder x t (show x ≤ 0 from hx)) t
  have hb : ∀ᵐ x ∂(volume.restrict (Iic (0 : ℝ))),
      ‖deriv (fun s => H x s) t‖ ≤ B' * Real.exp (k' * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have h := bd' t x (show x ≤ 0 from hx)
    have hexp2 : Real.exp (-k' * |x|) = Real.exp (k' * x) := by
      rw [abs_of_nonpos hx]; ring_nf
    rw [Real.norm_eq_abs, ← hexp2]
    exact h
  have hg : Integrable (fun x => B' * Real.exp (k' * x)) (volume.restrict (Iic (0 : ℝ))) :=
    (integrableOn_exp_mul_Iic hk' 0).const_mul B'
  calc |∫ x in Iic (0 : ℝ), deriv (fun s => H x s) t|
      ≤ ∫ x in Iic (0 : ℝ), B' * Real.exp (k' * x) :=
        norm_integral_le_of_norm_le hg hb
    _ = B' * ∫ x in Iic (0 : ℝ), Real.exp (k' * x) := by
        rw [integral_const_mul]
    _ = B' * (Real.exp (k' * 0) / k') := by
        rw [integral_exp_mul_Iic hk' 0]
    _ = B' / k' := by
        rw [mul_zero, Real.exp_zero]
        ring
theorem massP_deriv_periodic (T : ℝ) (hper : ∀ x ∈ Ici (0:ℝ), Function.Periodic (H x) T) :
    Function.Periodic (fun t => ∫ x in Ioi (0 : ℝ), deriv (fun s => H x s) t) T := by
  intro t
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  exact period_deriv (hper x (le_of_lt (show (0:ℝ) < x from hx))) t
theorem massM_deriv_periodic (T : ℝ) (hper : ∀ x ∈ Iic (0:ℝ), Function.Periodic (H x) T) :
    Function.Periodic (fun t => ∫ x in Iic (0 : ℝ), deriv (fun s => H x s) t) T := by
  intro t
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic ?_
  intro x hx
  exact period_deriv (hper x (show x ≤ 0 from hx)) t
theorem massP_deriv_continuous {B' k' : ℝ} (hk' : 0 < k')
    (hD : ContinuousOn (Function.uncurry (fun x t => deriv (fun s => H x s) t))
      (Ioi 0 ×ˢ univ))
    (bd' : ∀ t x, 0 ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x)) :
    Continuous (fun t => ∫ x in Ioi (0 : ℝ), deriv (fun s => H x s) t) := by
  have hbound_int : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') 0).const_mul B'
  refine continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t x => deriv (fun s => H x s) t)
    (bound := fun x => B' * Real.exp (-k' * x)) ?_ ?_ hbound_int ?_
  · intro t
    have hc : ContinuousOn (fun x => deriv (fun s => H x s) t) (Ioi 0) :=
      hD.comp ((continuousOn_id (s := Ioi (0:ℝ))).prodMk
        (continuousOn_const (s := Ioi (0:ℝ)) (c := t))) (fun x hx => ⟨hx, trivial⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using bd' t x (le_of_lt (show (0:ℝ) < x from hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hc : Continuous (fun t => deriv (fun s => H x s) t) :=
      hD.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, trivial⟩)
    exact hc
theorem massM_deriv_continuous {B' k' : ℝ} (hk' : 0 < k')
    (hD : ContinuousOn (Function.uncurry (fun x t => deriv (fun s => H x s) t))
      (Iic 0 ×ˢ univ))
    (bd' : ∀ t x, x ≤ 0 → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * |x|)) :
    Continuous (fun t => ∫ x in Iic (0 : ℝ), deriv (fun s => H x s) t) := by
  have hbound_int : Integrable (fun x => B' * Real.exp (k' * x)) (volume.restrict (Iic (0 : ℝ))) :=
    (integrableOn_exp_mul_Iic hk' 0).const_mul B'
  refine continuous_of_dominated (μ := volume.restrict (Iic (0 : ℝ)))
    (F := fun t x => deriv (fun s => H x s) t)
    (bound := fun x => B' * Real.exp (k' * x)) ?_ ?_ hbound_int ?_
  · intro t
    have hc : ContinuousOn (fun x => deriv (fun s => H x s) t) (Iic 0) :=
      hD.comp ((continuousOn_id (s := Iic (0:ℝ))).prodMk
        (continuousOn_const (s := Iic (0:ℝ)) (c := t))) (fun x hx => ⟨hx, trivial⟩)
    exact hc.aestronglyMeasurable measurableSet_Iic
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have h := bd' t x (show x ≤ 0 from hx)
    have hexp2 : Real.exp (-k' * |x|) = Real.exp (k' * x) := by
      rw [abs_of_nonpos (show x ≤ 0 from hx)]; ring_nf
    rw [Real.norm_eq_abs, ← hexp2]
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hc : Continuous (fun t => deriv (fun s => H x s) t) :=
      hD.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, trivial⟩)
    exact hc
end DiplomPhysical.Pullback.ProtoR9
