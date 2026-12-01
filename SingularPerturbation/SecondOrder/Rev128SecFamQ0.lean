import SingularPerturbation.SecondOrder.Rev128SecDecay

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure FamCore (A : ℝ → ℝ) (φ pm : ℝ) : Prop where
  cont : Continuous A
  lt : φ < pm
  hAφ : 0 < A φ
  pos : ∀ u ∈ Ioc φ pm, 0 < Diplom.FF A φ u
noncomputable def famPsi (A : ℝ → ℝ) (φ pm u : ℝ) : ℝ :=
  ∫ s in pm..u, (Diplom.FF A φ s)⁻¹
noncomputable def famInv (A : ℝ → ℝ) (φ pm y : ℝ) : ℝ :=
  Function.invFunOn (famPsi A φ pm) (Ioc φ pm) y
noncomputable def famQ0 (A : ℝ → ℝ) (φ pm ξ p : ℝ) : ℝ :=
  famInv A φ pm (ξ + famPsi A φ pm p) - φ
namespace FamCore
variable {A : ℝ → ℝ} {φ pm : ℝ}
theorem phi_cont (h : FamCore A φ pm) : Continuous (fun u => Diplom.FF A φ u) :=
  Diplom.FF_continuous A φ h.cont
theorem phi_pos (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioc φ pm) :
    0 < Diplom.FF A φ u :=
  h.pos u hu
theorem phi_hasDerivAt (h : FamCore A φ pm) (u : ℝ) :
    HasDerivAt (fun v => Diplom.FF A φ v) (A u) u :=
  Diplom.FF_hasDerivAt A φ u h.cont
theorem inv_phi_continuousAt (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioc φ pm) :
    ContinuousAt (fun s => (Diplom.FF A φ s)⁻¹) u :=
  (h.phi_cont.continuousAt).inv₀ (ne_of_gt (h.phi_pos hu))
theorem inv_phi_stronglyMeasurableAtFilter (h : FamCore A φ pm) {u : ℝ}
    (hu : u ∈ Ioc φ pm) :
    StronglyMeasurableAtFilter (fun s => (Diplom.FF A φ s)⁻¹) (𝓝 u) volume := by
  have hopen : IsOpen ((fun s => Diplom.FF A φ s) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    isOpen_compl_singleton.preimage h.phi_cont
  refine ContinuousAt.stronglyMeasurableAtFilter (s := (fun s => Diplom.FF A φ s) ⁻¹' ({0}ᶜ))
    hopen (fun x hx => (h.phi_cont.continuousAt).inv₀ hx) u ?_
  simpa using ne_of_gt (h.phi_pos hu)
theorem inv_phi_continuousOn (h : FamCore A φ pm) :
    ContinuousOn (fun u => (Diplom.FF A φ u)⁻¹) (Ioc φ pm) :=
  fun _ hu => (h.inv_phi_continuousAt hu).continuousWithinAt
theorem famPsi_self (A : ℝ → ℝ) (φ pm : ℝ) : famPsi A φ pm pm = 0 := by
  simp [famPsi]
theorem famPsi_hasDerivAt (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioc φ pm) :
    HasDerivAt (famPsi A φ pm) ((Diplom.FF A φ u)⁻¹) u := by
  have hsub : uIcc pm u ⊆ Ioc φ pm := by
    intro s hs
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le h.lt h1, h2.trans hu.2⟩
    · exact ⟨lt_of_lt_of_le hu.1 h1, h2⟩
  have hint : IntervalIntegrable (fun s => (Diplom.FF A φ s)⁻¹) volume pm u :=
    (h.inv_phi_continuousOn.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (h.inv_phi_stronglyMeasurableAtFilter hu) (h.inv_phi_continuousAt hu)
theorem famPsi_continuousOn (h : FamCore A φ pm) :
    ContinuousOn (famPsi A φ pm) (Ioc φ pm) :=
  continuousOn_of_forall_continuousAt fun _ hu => (h.famPsi_hasDerivAt hu).continuousAt
theorem famPsi_strictMonoOn (h : FamCore A φ pm) :
    StrictMonoOn (famPsi A φ pm) (Ioc φ pm) := by
  have hcont := h.famPsi_continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ioc φ pm) hcont (fun x hx => ?_)
  rw [interior_Ioc] at hx
  rw [(h.famPsi_hasDerivAt ⟨hx.1, hx.2.le⟩).deriv]
  exact inv_pos.mpr (h.phi_pos ⟨hx.1, hx.2.le⟩)
theorem famPsi_injOn (h : FamCore A φ pm) : InjOn (famPsi A φ pm) (Ioc φ pm) :=
  h.famPsi_strictMonoOn.injOn
theorem famPsi_neg (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioo φ pm) :
    famPsi A φ pm u < 0 := by
  have hlt := h.famPsi_strictMonoOn ⟨hu.1, hu.2.le⟩ ⟨h.lt, le_rfl⟩ hu.2
  rwa [famPsi_self] at hlt
theorem famPsi_nonpos (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioc φ pm) :
    famPsi A φ pm u ≤ 0 := by
  rcases eq_or_lt_of_le hu.2 with hpm | hlt
  · rw [← hpm, famPsi_self]
  · exact (h.famPsi_neg ⟨hu.1, hlt⟩).le
end FamCore
namespace FamCore
variable {A : ℝ → ℝ} {φ pm : ℝ}
theorem ratio_lower (h : FamCore A φ pm) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Ioc φ pm, c * (u - φ) ≤ Diplom.FF A φ u := by
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp h.cont.continuousAt (A φ / 2) (by linarith [h.hAφ])
  have hpmφ : 0 < pm - φ := by linarith [h.lt]
  obtain ⟨δ, hδpos, hδle₀, hδlt, hδnear⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ < pm - φ ∧ ∀ u ∈ Ioc φ (φ + δ), u - φ ≤ δ :=
    ⟨min (δ₀ / 2) ((pm - φ) / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (δ₀ / 2) ((pm - φ) / 2)],
      by linarith [min_le_right (δ₀ / 2) ((pm - φ) / 2)],
      fun u hu => by linarith [hu.2]⟩
  have hnear : ∀ u ∈ Ioc φ (φ + δ), (A φ / 2) * (u - φ) ≤ Diplom.FF A φ u := by
    intro u hu
    have hmono : (∫ s in φ..u, A φ / 2) ≤ ∫ s in φ..u, A s := by
      refine intervalIntegral.integral_mono_on hu.1.le intervalIntegrable_const
        (h.cont.intervalIntegrable φ u) ?_
      intro x hx
      have hxlt : |x - φ| < δ₀ := by
        rw [abs_lt]
        constructor
        · linarith [hx.1, hδ₀pos]
        · linarith [hx.2, hδnear u hu, hδle₀]
      have hx' := hδ₀ (x := x) (by rwa [Real.dist_eq])
      rw [Real.dist_eq, abs_lt] at hx'
      linarith [hx'.1]
    have hconst : (∫ s in φ..u, A φ / 2) = (A φ / 2) * (u - φ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rwa [hconst] at hmono
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (φ + δ) pm).Nonempty from ⟨φ + δ, le_rfl, by linarith⟩)
    h.phi_cont.continuousOn
  have hx₀pos : 0 < Diplom.FF A φ x₀ := h.phi_pos ⟨by linarith [hx₀mem.1], hx₀mem.2⟩
  have hcpos : 0 < min (A φ / 2) (Diplom.FF A φ x₀ / (pm - φ)) :=
    lt_min (by linarith [h.hAφ]) (div_pos hx₀pos hpmφ)
  refine ⟨min (A φ / 2) (Diplom.FF A φ x₀ / (pm - φ)), hcpos, ?_⟩
  intro u hu
  have hupos : 0 < u - φ := by linarith [hu.1]
  rcases lt_or_ge (u - φ) δ with hcase | hcase
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hupos.le)
      (hnear u ⟨hu.1, by linarith⟩)
  · have hu' : u ∈ Icc (φ + δ) pm := ⟨by linarith, hu.2⟩
    have hstep : (Diplom.FF A φ x₀ / (pm - φ)) * (u - φ) ≤ Diplom.FF A φ u := by
      have h1 : (Diplom.FF A φ x₀ / (pm - φ)) * (u - φ) ≤ Diplom.FF A φ x₀ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpmφ]
        nlinarith [hu.2, hx₀pos]
      exact le_trans h1 (hx₀min hu')
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hupos.le) hstep
theorem ratio_upper (h : FamCore A φ pm) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Ioc φ pm, Diplom.FF A φ u ≤ M * (u - φ) := by
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp h.cont.continuousAt 1 (by norm_num)
  have hpmφ : 0 < pm - φ := by linarith [h.lt]
  obtain ⟨δ, hδpos, hδle₀, hδlt, hδnear⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ < pm - φ ∧ ∀ u ∈ Ioc φ (φ + δ), u - φ ≤ δ :=
    ⟨min (δ₀ / 2) ((pm - φ) / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (δ₀ / 2) ((pm - φ) / 2)],
      by linarith [min_le_right (δ₀ / 2) ((pm - φ) / 2)],
      fun u hu => by linarith [hu.2]⟩
  have hnear : ∀ u ∈ Ioc φ (φ + δ), Diplom.FF A φ u ≤ (A φ + 1) * (u - φ) := by
    intro u hu
    have hmono : (∫ s in φ..u, A s) ≤ ∫ s in φ..u, (A φ + 1) := by
      refine intervalIntegral.integral_mono_on hu.1.le (h.cont.intervalIntegrable φ u)
        intervalIntegrable_const ?_
      intro x hx
      have hxlt : |x - φ| < δ₀ := by
        rw [abs_lt]
        constructor
        · linarith [hx.1, hδ₀pos]
        · linarith [hx.2, hδnear u hu, hδle₀]
      have hx' := hδ₀ (x := x) (by rwa [Real.dist_eq])
      rw [Real.dist_eq, abs_lt] at hx'
      linarith [hx'.2]
    have hconst : (∫ s in φ..u, (A φ + 1)) = (A φ + 1) * (u - φ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rwa [hconst] at hmono
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (φ + δ) pm).Nonempty from ⟨φ + δ, le_rfl, by linarith⟩)
    h.phi_cont.continuousOn
  have hx₀pos : 0 < Diplom.FF A φ x₀ := h.phi_pos ⟨by linarith [hx₀mem.1], hx₀mem.2⟩
  have hMpos : 0 < max (A φ + 1) (Diplom.FF A φ x₀ / δ) :=
    lt_of_lt_of_le (by linarith [h.hAφ]) (le_max_left _ _)
  refine ⟨max (A φ + 1) (Diplom.FF A φ x₀ / δ), hMpos, ?_⟩
  intro u hu
  have hupos : 0 < u - φ := by linarith [hu.1]
  rcases lt_or_ge (u - φ) δ with hcase | hcase
  · exact le_trans (hnear u ⟨hu.1, by linarith⟩)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hupos.le)
  · have hu' : u ∈ Icc (φ + δ) pm := ⟨by linarith, hu.2⟩
    have hquot : 1 ≤ (u - φ) / δ := by
      rw [le_div_iff₀ hδpos, one_mul]
      linarith
    have hstep : Diplom.FF A φ u ≤ (Diplom.FF A φ x₀ / δ) * (u - φ) := by
      calc Diplom.FF A φ u ≤ Diplom.FF A φ x₀ := hx₀max hu'
        _ = Diplom.FF A φ x₀ * 1 := by ring
        _ ≤ Diplom.FF A φ x₀ * ((u - φ) / δ) :=
            mul_le_mul_of_nonneg_left hquot hx₀pos.le
        _ = (Diplom.FF A φ x₀ / δ) * (u - φ) := by field_simp
    exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_right _ _) hupos.le)
end FamCore
namespace FamCore
variable {A : ℝ → ℝ} {φ pm : ℝ}
theorem integrable_inv_phi_interval (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioo φ pm) :
    IntervalIntegrable (fun s => (Diplom.FF A φ s)⁻¹) volume u pm := by
  have hsub : uIcc u pm ⊆ Ioc φ pm := by
    intro s hs
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hu.1 h1, h2⟩
    · exact ⟨lt_of_lt_of_le h.lt h1, h2.trans hu.2.le⟩
  exact (h.inv_phi_continuousOn.mono hsub).intervalIntegrable
theorem integral_inv_sub (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioo φ pm) :
    ∫ s in u..pm, (s - φ)⁻¹ = Real.log (pm - φ) - Real.log (u - φ) := by
  have hderiv : ∀ s ∈ uIcc u pm, HasDerivAt (fun t : ℝ => Real.log (t - φ)) ((s - φ)⁻¹) s := by
    intro s hs
    rw [mem_uIcc] at hs
    have hspos : 0 < s - φ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [hu.1, h1]
      · linarith [h.lt, h1]
    have h := (Real.hasDerivAt_log (ne_of_gt hspos)).comp s ((hasDerivAt_id s).sub_const φ)
    simpa [Function.comp_def, id] using h
  have hint : IntervalIntegrable (fun s => (s - φ)⁻¹) volume u pm := by
    refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn
    intro s hs
    rw [mem_uIcc] at hs
    have hspos : 0 < s - φ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [hu.1, h1]
      · linarith [h.lt, h1]
    exact ne_of_gt hspos
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
theorem integral_inv_ratio (h : FamCore A φ pm) {K : ℝ} (hK : 0 < K) {u : ℝ}
    (hu : u ∈ Ioo φ pm) :
    ∫ s in u..pm, (K * (s - φ))⁻¹
      = (1 / K) * (Real.log (pm - φ) - Real.log (u - φ)) := by
  have hintM : IntervalIntegrable (fun s => (K * (s - φ))⁻¹) volume u pm := by
    refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.inv₀ (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    intro s hs
    rw [mem_uIcc] at hs
    have hspos : 0 < s - φ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [hu.1, h1]
      · linarith [h.lt, h1]
    exact ne_of_gt (mul_pos hK hspos)
  have hsplit : ∫ s in u..pm, (K * (s - φ))⁻¹ = K⁻¹ * ∫ s in u..pm, (s - φ)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [mul_inv]
  rw [hsplit, h.integral_inv_sub hu, one_div]
theorem neg_famPsi_le_log (h : FamCore A φ pm) {K : ℝ} (hK : 0 < K)
    (hKle : ∀ u ∈ Ioc φ pm, K * (u - φ) ≤ Diplom.FF A φ u)
    {u : ℝ} (hu : u ∈ Ioo φ pm) :
    - famPsi A φ pm u ≤ (1 / K) * (Real.log (pm - φ) - Real.log (u - φ)) := by
  have hsym : - famPsi A φ pm u = ∫ s in u..pm, (Diplom.FF A φ s)⁻¹ := by
    rw [famPsi, intervalIntegral.integral_symm]
    ring
  have hintM : IntervalIntegrable (fun s => (K * (s - φ))⁻¹) volume u pm := by
    refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.inv₀ (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    intro s hs
    rw [mem_uIcc] at hs
    have hspos : 0 < s - φ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [hu.1, h1]
      · linarith [h.lt, h1]
    exact ne_of_gt (mul_pos hK hspos)
  have hcomp : ∫ s in u..pm, (Diplom.FF A φ s)⁻¹ ≤ ∫ s in u..pm, (K * (s - φ))⁻¹ := by
    refine intervalIntegral.integral_mono_on hu.2.le (h.integrable_inv_phi_interval hu) hintM ?_
    intro s hs
    rw [mem_Icc] at hs
    have hspos : 0 < s - φ := by linarith [hu.1, hs.1]
    have hΦpos : 0 < Diplom.FF A φ s := h.phi_pos ⟨by linarith [hs.1], hs.2⟩
    have hle : K * (s - φ) ≤ Diplom.FF A φ s := hKle s ⟨by linarith [hs.1], hs.2⟩
    exact (inv_le_inv₀ hΦpos (mul_pos hK hspos)).2 hle
  rw [hsym]
  exact le_trans hcomp (le_of_eq (h.integral_inv_ratio hK hu))
theorem neg_famPsi_ge_log (h : FamCore A φ pm) {K : ℝ} (hK : 0 < K)
    (hKle : ∀ u ∈ Ioc φ pm, Diplom.FF A φ u ≤ K * (u - φ))
    {u : ℝ} (hu : u ∈ Ioo φ pm) :
    (1 / K) * (Real.log (pm - φ) - Real.log (u - φ)) ≤ - famPsi A φ pm u := by
  have hsym : - famPsi A φ pm u = ∫ s in u..pm, (Diplom.FF A φ s)⁻¹ := by
    rw [famPsi, intervalIntegral.integral_symm]
    ring
  have hintM : IntervalIntegrable (fun s => (K * (s - φ))⁻¹) volume u pm := by
    refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.inv₀ (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    intro s hs
    rw [mem_uIcc] at hs
    have hspos : 0 < s - φ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [hu.1, h1]
      · linarith [h.lt, h1]
    exact ne_of_gt (mul_pos hK hspos)
  have hcomp : ∫ s in u..pm, (K * (s - φ))⁻¹ ≤ ∫ s in u..pm, (Diplom.FF A φ s)⁻¹ := by
    refine intervalIntegral.integral_mono_on hu.2.le hintM (h.integrable_inv_phi_interval hu) ?_
    intro s hs
    rw [mem_Icc] at hs
    have hspos : 0 < s - φ := by linarith [hu.1, hs.1]
    have hΦpos : 0 < Diplom.FF A φ s := h.phi_pos ⟨by linarith [hs.1], hs.2⟩
    have hle : Diplom.FF A φ s ≤ K * (s - φ) := hKle s ⟨by linarith [hs.1], hs.2⟩
    exact (inv_le_inv₀ (mul_pos hK hspos) hΦpos).2 hle
  rw [hsym, ← h.integral_inv_ratio hK hu]
  exact hcomp
theorem famPsi_tendsto_atBot (h : FamCore A φ pm) :
    Tendsto (famPsi A φ pm) (𝓝[>] φ) atBot := by
  obtain ⟨M, hM, hMle⟩ := h.ratio_upper
  have hlog : Tendsto (fun u : ℝ => Real.log (u - φ)) (𝓝[>] φ) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    have h1 : Tendsto (fun u : ℝ => u) (𝓝[>] φ) (𝓝 φ) :=
      (tendsto_nhdsWithin_iff.mp tendsto_id).1
    have h2 : Tendsto (fun u : ℝ => u - φ) (𝓝[>] φ) (𝓝 (φ - φ)) := h1.sub_const φ
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using h2,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu => by simpa using hu)⟩
  have hleftlim : Tendsto (fun u : ℝ => (1 / M) * (Real.log (pm - φ) - Real.log (u - φ)))
      (𝓝[>] φ) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [(tendsto_atBot.1 hlog) (Real.log (pm - φ) - M * b)] with u hu
    have hx : M * b ≤ Real.log (pm - φ) - Real.log (u - φ) := by linarith
    have hx' : b * M ≤ Real.log (pm - φ) - Real.log (u - φ) := by linarith
    have hstep := (le_div_iff₀ hM).2 hx'
    rw [one_div]
    calc b ≤ (Real.log (pm - φ) - Real.log (u - φ)) / M := hstep
      _ = M⁻¹ * (Real.log (pm - φ) - Real.log (u - φ)) := by rw [div_eq_inv_mul]
  have hev : ∀ᶠ u in 𝓝[>] φ, u ∈ Ioo φ pm := by
    have hopen : ∀ᶠ u in 𝓝 φ, u < pm := Iio_mem_nhds h.lt
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hopen] with u hu hmem
    exact ⟨hmem, hu⟩
  have hup : Tendsto (fun u => - famPsi A φ pm u) (𝓝[>] φ) atTop :=
    tendsto_atTop_mono' _ (hev.mono fun u hu => h.neg_famPsi_ge_log hM hMle hu) hleftlim
  have hneg : Tendsto (fun u => -(- famPsi A φ pm u)) (𝓝[>] φ) atBot :=
    tendsto_neg_atTop_atBot.comp hup
  simpa only [neg_neg] using hneg
theorem famPsi_surjOn (h : FamCore A φ pm) :
    SurjOn (famPsi A φ pm) (Ioc φ pm) (Iic 0) := by
  intro y hy
  rcases eq_or_lt_of_le (mem_Iic.mp hy) with hy0 | hylt
  · exact ⟨pm, ⟨h.lt, le_rfl⟩, by rw [famPsi_self, hy0]⟩
  · have hev : ∀ᶠ u in 𝓝[>] φ, famPsi A φ pm u ≤ y :=
      (tendsto_atBot.1 h.famPsi_tendsto_atBot) y
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨δ, hδpos, hδltε, hδpm⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < pm - φ :=
      ⟨min (ε / 2) ((pm - φ) / 2), lt_min (by linarith) (by linarith [h.lt]),
        by have h1 := min_le_left (ε / 2) ((pm - φ) / 2); linarith,
        by
          have h1 := min_le_right (ε / 2) ((pm - φ) / 2)
          have h2 : (pm - φ) / 2 < pm - φ := by linarith [h.lt]
          linarith⟩
    have hdist : dist (φ + δ) φ < ε := by
      rw [Real.dist_eq]
      have hφδ : φ + δ - φ = δ := by ring
      rw [hφδ, abs_of_pos hδpos]
      exact hδltε
    have hmem₁ : φ + δ ∈ Ioi φ := by
      show φ < φ + δ
      linarith
    have hlt₁ : famPsi A φ pm (φ + δ) ≤ y := hε hdist hmem₁
    have hle₂ : y ≤ famPsi A φ pm pm := by rw [famPsi_self]; exact hy
    have hcont : ContinuousOn (famPsi A φ pm) (Icc (φ + δ) pm) :=
      h.famPsi_continuousOn.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨u, humem, hueq⟩ :=
      intermediate_value_Icc (by linarith) hcont ⟨hlt₁, hle₂⟩
    exact ⟨u, ⟨by linarith [humem.1], humem.2⟩, hueq⟩
theorem famInv_mem (h : FamCore A φ pm) {y : ℝ} (hy : y ∈ Iic (0 : ℝ)) :
    famInv A φ pm y ∈ Ioc φ pm :=
  h.famPsi_surjOn.mapsTo_invFunOn hy
theorem famPsi_famInv (h : FamCore A φ pm) {y : ℝ} (hy : y ∈ Iic (0 : ℝ)) :
    famPsi A φ pm (famInv A φ pm y) = y :=
  h.famPsi_surjOn.rightInvOn_invFunOn hy
theorem famInv_famPsi (h : FamCore A φ pm) {u : ℝ} (hu : u ∈ Ioc φ pm) :
    famInv A φ pm (famPsi A φ pm u) = u :=
  h.famPsi_injOn.leftInvOn_invFunOn hu
theorem famInv_continuousAt (h : FamCore A φ pm) {y : ℝ} (hy : y < 0) :
    ContinuousAt (famInv A φ pm) y := by
  have hy' : y ∈ Iic (0 : ℝ) := hy.le
  have hu : famInv A φ pm y ∈ Ioc φ pm := h.famInv_mem hy'
  have hΨu : famPsi A φ pm (famInv A φ pm y) = y := h.famPsi_famInv hy'
  have hupm : famInv A φ pm y < pm := by
    rcases eq_or_lt_of_le hu.2 with hpm | hlt
    · rw [hpm, famPsi_self] at hΨu
      linarith
    · exact hlt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨e, hepos, hele, hue, hpe⟩ :
      ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ (famInv A φ pm y - φ) / 2 ∧
        e ≤ (pm - famInv A φ pm y) / 2 :=
    ⟨min (min ε ((famInv A φ pm y - φ) / 2)) ((pm - famInv A φ pm y) / 2),
      lt_min (lt_min hε (by linarith [hu.1])) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hlo : φ < famInv A φ pm y - e := by linarith
  have hhi : famInv A φ pm y + e < pm := by linarith
  have hlo₂ : famInv A φ pm y - e ∈ Ioc φ pm := ⟨hlo, by linarith [hu.2]⟩
  have hhi₂ : famInv A φ pm y + e ∈ Ioc φ pm := ⟨by linarith [hu.1], hhi.le⟩
  have hb₁ : famPsi A φ pm (famInv A φ pm y - e) < y := by
    have := h.famPsi_strictMonoOn hlo₂ ⟨hu.1, hu.2⟩ (by linarith)
    rwa [hΨu] at this
  have hb₂ : y < famPsi A φ pm (famInv A φ pm y + e) := by
    have := h.famPsi_strictMonoOn ⟨hu.1, hu.2⟩ hhi₂ (by linarith)
    rwa [hΨu] at this
  refine ⟨min (min (y - famPsi A φ pm (famInv A φ pm y - e))
    (famPsi A φ pm (famInv A φ pm y + e) - y)) (-y), ?_, ?_⟩
  · exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  · intro z hz
    rw [Real.dist_eq] at hz ⊢
    have hzmem : |z - y| < min (min (y - famPsi A φ pm (famInv A φ pm y - e))
        (famPsi A φ pm (famInv A φ pm y + e) - y)) (-y) := hz
    obtain ⟨hz₁, hz₂⟩ := abs_lt.mp hzmem
    have hle₁ : min (min (y - famPsi A φ pm (famInv A φ pm y - e))
          (famPsi A φ pm (famInv A φ pm y + e) - y)) (-y)
        ≤ y - famPsi A φ pm (famInv A φ pm y - e) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hle₂ : min (min (y - famPsi A φ pm (famInv A φ pm y - e))
          (famPsi A φ pm (famInv A φ pm y + e) - y)) (-y)
        ≤ famPsi A φ pm (famInv A φ pm y + e) - y :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hle₃ : min (min (y - famPsi A φ pm (famInv A φ pm y - e))
          (famPsi A φ pm (famInv A φ pm y + e) - y)) (-y) ≤ -y := min_le_right _ _
    have hzneg : z < 0 := by linarith
    have hzlo : famPsi A φ pm (famInv A φ pm y - e) < z := by linarith
    have hzhi : z < famPsi A φ pm (famInv A φ pm y + e) := by linarith
    have hzIic : z ∈ Iic (0 : ℝ) := hzneg.le
    have hzu : famInv A φ pm z ∈ Ioc φ pm := h.famInv_mem hzIic
    have hΨz : famPsi A φ pm (famInv A φ pm z) = z := h.famPsi_famInv hzIic
    have hupper : famInv A φ pm z < famInv A φ pm y + e := by
      by_contra hcon
      have hle : famInv A φ pm y + e ≤ famInv A φ pm z := le_of_not_gt hcon
      have hmono := h.famPsi_strictMonoOn.monotoneOn hhi₂ hzu hle
      rw [hΨz] at hmono
      linarith
    have hlower : famInv A φ pm y - e < famInv A φ pm z := by
      by_contra hcon
      have hle : famInv A φ pm z ≤ famInv A φ pm y - e := le_of_not_gt hcon
      have hmono := h.famPsi_strictMonoOn.monotoneOn hzu hlo₂ hle
      rw [hΨz] at hmono
      linarith
    have h3 : |famInv A φ pm z - famInv A φ pm y| < e := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    linarith [abs_nonneg (famInv A φ pm z - famInv A φ pm y)]
theorem famInv_hasDerivAt (h : FamCore A φ pm) {y : ℝ} (hy : y < 0) :
    HasDerivAt (famInv A φ pm) (Diplom.FF A φ (famInv A φ pm y)) y := by
  have hy' : y ∈ Iic (0 : ℝ) := hy.le
  have hu : famInv A φ pm y ∈ Ioc φ pm := h.famInv_mem hy'
  have hΨu : famPsi A φ pm (famInv A φ pm y) = y := h.famPsi_famInv hy'
  have hd := h.famPsi_hasDerivAt hu
  have hΦpos : 0 < Diplom.FF A φ (famInv A φ pm y) := h.phi_pos hu
  have hne : (Diplom.FF A φ (famInv A φ pm y))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hΦpos)
  have hleft : ∀ᶠ z in 𝓝 y, famPsi A φ pm (famInv A φ pm z) = z := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
    exact h.famPsi_famInv (mem_Iic.mpr hz.le)
  have hmain := HasDerivAt.of_local_left_inverse (h.famInv_continuousAt hy) hd hne hleft
  rwa [inv_inv] at hmain
end FamCore
namespace FamCore
variable {A : ℝ → ℝ} {φ pm : ℝ}
theorem famInv_monoOn (h : FamCore A φ pm) : MonotoneOn (famInv A φ pm) (Iic 0) := by
  intro y hy z hz hyz
  by_contra hcon
  have hcon' : famInv A φ pm z < famInv A φ pm y := not_le.mp hcon
  have hmono := h.famPsi_strictMonoOn (h.famInv_mem hz) (h.famInv_mem hy) hcon'
  rw [h.famPsi_famInv hz, h.famPsi_famInv hy] at hmono
  linarith
theorem famQ0_mem (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ} (hξ : ξ ≤ 0) :
    famQ0 A φ pm ξ p ∈ Ioc 0 (pm - φ) := by
  have hy : ξ + famPsi A φ pm p ∈ Iic (0 : ℝ) := by
    have := h.famPsi_neg hp
    exact mem_Iic.mpr (by linarith)
  have hu := h.famInv_mem hy
  simp only [famQ0]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
theorem famQ0_nonneg (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ}
    (hξ : ξ ≤ 0) : 0 < famQ0 A φ pm ξ p := (h.famQ0_mem hp hξ).1
theorem famQ0_le (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ} (hξ : ξ ≤ 0) :
    famQ0 A φ pm ξ p ≤ p - φ := by
  have hψ := h.famPsi_neg hp
  have harg : ξ + famPsi A φ pm p ≤ famPsi A φ pm p := by linarith
  have hy : ξ + famPsi A φ pm p ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith)
  have hz : famPsi A φ pm p ∈ Iic (0 : ℝ) := mem_Iic.mpr hψ.le
  have hmono := h.famInv_monoOn hy hz harg
  have : famInv A φ pm (famPsi A φ pm p) = p :=
    h.famInv_famPsi ⟨hp.1, hp.2.le⟩
  simp only [famQ0]
  linarith
theorem famQ0_boundary (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioc φ pm) :
    famQ0 A φ pm 0 p = p - φ := by
  have hinv : famInv A φ pm (famPsi A φ pm p) = p := h.famInv_famPsi hp
  simp only [famQ0, zero_add]
  rw [hinv]
theorem famQ0_hasDerivAt (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ}
    (hξ : ξ ≤ 0) :
    HasDerivAt (fun y => famQ0 A φ pm y p)
      (Diplom.FF A φ (φ + famQ0 A φ pm ξ p)) ξ := by
  have hy : ξ + famPsi A φ pm p < 0 := by
    have := h.famPsi_neg hp
    linarith
  have hd := h.famInv_hasDerivAt hy
  have hinner : HasDerivAt (fun z : ℝ => z + famPsi A φ pm p) 1 ξ :=
    (hasDerivAt_id ξ).add_const _
  have hcomp := hd.comp ξ hinner
  have harg : φ + (famInv A φ pm (ξ + famPsi A φ pm p) - φ)
      = famInv A φ pm (ξ + famPsi A φ pm p) := by ring
  have hsub := hcomp.sub_const φ
  have hfun : (fun y => famQ0 A φ pm y p)
      = (fun y => famInv A φ pm (y + famPsi A φ pm p) - φ) := rfl
  have hval : Diplom.FF A φ (φ + famQ0 A φ pm ξ p)
      = Diplom.FF A φ (famInv A φ pm (ξ + famPsi A φ pm p)) * 1 := by
    simp only [famQ0, mul_one]
    exact congrArg (Diplom.FF A φ) harg
  rw [hfun, hval]
  simpa only [Function.comp_def] using hsub
theorem famQ0_deriv_zero (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) :
    deriv (fun y => famQ0 A φ pm y p) 0 = Diplom.FF A φ p := by
  rw [(h.famQ0_hasDerivAt hp (le_refl (0:ℝ))).deriv]
  have harg : φ + famQ0 A φ pm 0 p = p := by
    rw [h.famQ0_boundary ⟨hp.1, hp.2.le⟩]
    ring
  rw [harg]
theorem famQ0_slope_lower (_h : FamCore A φ pm) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hcle : ∀ u ∈ Ioc φ pm, c * (u - φ) ≤ Diplom.FF A φ u) :
    ∀ p ∈ Icc (φ + q) pm, c * q ≤ Diplom.FF A φ p := by
  intro p hp
  have hpq : p ∈ Ioc φ pm := ⟨by linarith [hp.1], hp.2⟩
  have := hcle p hpq
  have : q ≤ p - φ := by linarith [hp.1]
  nlinarith [hc]
theorem famQ0_parameter_hasDerivAt (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ}
    (hξ : ξ ≤ 0) :
    HasDerivAt (fun q => famQ0 A φ pm ξ q)
      (Diplom.FF A φ (famInv A φ pm (ξ + famPsi A φ pm p))
        * (Diplom.FF A φ p)⁻¹) p := by
  have hy : ξ + famPsi A φ pm p < 0 := by
    have := h.famPsi_neg hp
    linarith
  have hd := h.famInv_hasDerivAt hy
  have hinner : HasDerivAt (fun q : ℝ => ξ + famPsi A φ pm q)
      ((Diplom.FF A φ p)⁻¹) p :=
    (h.famPsi_hasDerivAt ⟨hp.1, hp.2.le⟩).const_add ξ
  have hcomp := hd.comp p hinner
  have harg : φ + (famInv A φ pm (ξ + famPsi A φ pm p) - φ)
      = famInv A φ pm (ξ + famPsi A φ pm p) := by ring
  have hsub := hcomp.sub_const φ
  have hfun : (fun q => famQ0 A φ pm ξ q)
      = (fun q => famInv A φ pm (ξ + famPsi A φ pm q) - φ) := rfl
  rw [hfun]
  simpa only [Function.comp_def] using hsub
theorem famQ0_parameter_bridge (h : FamCore A φ pm) {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ}
    (hξ : ξ ≤ 0) :
    deriv (fun q => famQ0 A φ pm ξ q) p =
      deriv (fun y => famQ0 A φ pm y p) ξ / deriv (fun y => famQ0 A φ pm y p) 0 := by
  rw [(h.famQ0_parameter_hasDerivAt hp hξ).deriv,
    (h.famQ0_hasDerivAt hp hξ).deriv, h.famQ0_deriv_zero hp]
  have harg : φ + famQ0 A φ pm ξ p = famInv A φ pm (ξ + famPsi A φ pm p) := by
    simp only [famQ0]
    ring
  rw [harg, div_eq_mul_inv]
theorem famQ0_identify (h : FamCore A φ pm) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo φ pm) {Q : ℝ → ℝ}
    (h0 : Q 0 = p₀ - φ)
    (hd : ∀ ξ ≤ 0, HasDerivAt Q (Diplom.FF A φ (φ + Q ξ)) ξ)
    (hpos : ∀ ξ ≤ 0, 0 < Q ξ)
    (hle : ∀ ξ ≤ 0, Q ξ ≤ p₀ - φ) :
    ∀ ξ ≤ 0, Q ξ = famQ0 A φ pm ξ p₀ := by
  set w : ℝ → ℝ := fun ξ => famPsi A φ pm (φ + Q ξ) - (ξ + famPsi A φ pm p₀) with hwdef
  have hwmem : ∀ ξ ≤ 0, φ + Q ξ ∈ Ioc φ pm := by
    intro ξ hξ
    exact ⟨by linarith [hpos ξ hξ], by linarith [hle ξ hξ, hp₀.2.le]⟩
  have hw : ∀ x ≤ 0, HasDerivAt w 0 x := by
    intro x hx
    have h0c := (h.famPsi_hasDerivAt (hwmem x hx)).comp x ((hd x hx).const_add φ)
    have h1 : HasDerivAt (fun z => famPsi A φ pm (φ + Q z))
        ((Diplom.FF A φ (φ + Q x))⁻¹ * Diplom.FF A φ (φ + Q x)) x := by
      simpa only [Function.comp_def] using h0c
    have h2 : HasDerivAt (fun z : ℝ => z + famPsi A φ pm p₀) 1 x :=
      (hasDerivAt_id x).add_const _
    have h3 := h1.sub h2
    have hval : (Diplom.FF A φ (φ + Q x))⁻¹ * Diplom.FF A φ (φ + Q x) - 1 = 0 := by
      rw [inv_mul_cancel₀ (ne_of_gt (h.phi_pos (hwmem x hx)))]
      ring
    rw [hval] at h3
    exact h3
  have hw0 : w 0 = 0 := by
    simp only [hwdef]
    rw [h0]
    have harg : φ + (p₀ - φ) = p₀ := by ring
    rw [harg]
    ring
  intro ξ hξ
  rcases eq_or_lt_of_le hξ with hξ0 | hξlt
  · subst hξ0
    rw [h0, h.famQ0_boundary ⟨hp₀.1, hp₀.2.le⟩]
  · have hc : ContinuousOn w (Icc ξ 0) := fun x hx =>
      ((hw x hx.2).continuousAt).continuousWithinAt
    have hdf : DifferentiableOn ℝ w (Ioo ξ 0) := fun x hx =>
      ((hw x hx.2.le).differentiableAt).differentiableWithinAt
    obtain ⟨c, hcIoo, hcslope⟩ := exists_deriv_eq_slope w hξlt hc hdf
    have hczero : deriv w c = 0 := (hw c hcIoo.2.le).deriv
    rw [hczero] at hcslope
    have hweq : w ξ = w 0 := by
      have hden : (0 : ℝ) - ξ ≠ 0 := by linarith
      rw [eq_div_iff hden, zero_mul] at hcslope
      linarith
    have hwξ : famPsi A φ pm (φ + Q ξ) = ξ + famPsi A φ pm p₀ := by
      have h0' : w ξ = 0 := by rw [hweq, hw0]
      rw [hwdef] at h0'
      linarith
    have hargmem : φ + Q ξ ∈ Ioc φ pm := hwmem ξ hξ
    calc Q ξ = famInv A φ pm (famPsi A φ pm (φ + Q ξ)) - φ := by
          rw [h.famInv_famPsi hargmem]
          ring
      _ = famInv A φ pm (ξ + famPsi A φ pm p₀) - φ := by rw [hwξ]
      _ = famQ0 A φ pm ξ p₀ := rfl
theorem famQ0_tail_zero (h : FamCore A φ pm) {c : ℝ} (hc : 0 < c)
    (hcle : ∀ u ∈ Ioc φ pm, c * (u - φ) ≤ Diplom.FF A φ u)
    {p : ℝ} (hp : p ∈ Ioo φ pm) {ξ : ℝ} (hξ : ξ ≤ 0) :
    famQ0 A φ pm ξ p ≤ (pm - φ) * Real.exp (c * ξ) := by
  set Q := famQ0 A φ pm ξ p with hQdef
  have hQmem : Q ∈ Ioc 0 (pm - φ) := h.famQ0_mem hp hξ
  have hQpos : 0 < Q := hQmem.1
  have hξmem : ξ + famPsi A φ pm p ∈ Iic (0 : ℝ) := by
    have := h.famPsi_neg hp
    exact mem_Iic.mpr (by linarith)
  have hQinv : Q = famInv A φ pm (ξ + famPsi A φ pm p) - φ := by
    simp only [hQdef, famQ0]
  have hΨeq : famPsi A φ pm (φ + Q) = ξ + famPsi A φ pm p := by
    have harg : φ + Q = famInv A φ pm (ξ + famPsi A φ pm p) := by
      rw [hQinv]
      ring
    rw [harg, h.famPsi_famInv hξmem]
  have hΨneg : famPsi A φ pm (φ + Q) < 0 := by
    have := h.famPsi_neg hp
    rw [hΨeq]
    linarith
  have hupm : φ + Q < pm := by
    rcases lt_or_ge (φ + Q) pm with hlt | hge
    · exact hlt
    · exfalso
      have hpm : φ + Q = pm := le_antisymm (by linarith [hQmem.2]) hge
      rw [hpm] at hΨneg
      rw [famPsi_self] at hΨneg
      exact absurd hΨneg (lt_irrefl 0)
  have hmem : φ + Q ∈ Ioo φ pm := ⟨by linarith, hupm⟩
  have hΨp : famPsi A φ pm p ≤ 0 := h.famPsi_nonpos ⟨hp.1, hp.2.le⟩
  have hlog' : -(ξ + famPsi A φ pm p) ≤ (1 / c) * (Real.log (pm - φ) - Real.log Q) := by
    have hh := h.neg_famPsi_le_log hc hcle hmem
    rw [hΨeq] at hh
    rw [show φ + Q - φ = Q by ring] at hh
    exact hh
  have hbound : -ξ ≤ (1 / c) * (Real.log (pm - φ) - Real.log Q) := by linarith
  have hmul : c * (-ξ) ≤ Real.log (pm - φ) - Real.log Q := by
    have := mul_le_mul_of_nonneg_left hbound hc.le
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hc), one_mul] at this
  have hlogQ : Real.log Q ≤ Real.log (pm - φ) + c * ξ := by linarith
  have hpmpos : 0 < pm - φ := by linarith [h.lt]
  calc Q = Real.exp (Real.log Q) := (Real.exp_log hQpos).symm
    _ ≤ Real.exp (Real.log (pm - φ) + c * ξ) := Real.exp_le_exp.mpr hlogQ
    _ = (pm - φ) * Real.exp (c * ξ) := by
        rw [Real.exp_add, Real.exp_log hpmpos]
theorem continuousOn_famQ0 (h : FamCore A φ pm) :
    ContinuousOn (fun z : ℝ × ℝ => famQ0 A φ pm z.1 z.2) (Iic 0 ×ˢ Ioo φ pm) := by
  rintro ⟨ξ, p⟩ ⟨hξ, hp⟩
  have hξ' : ξ ≤ 0 := hξ
  have hp' : p ∈ Ioo φ pm := hp
  have hpIoc : p ∈ Ioc φ pm := ⟨hp'.1, hp'.2.le⟩
  have hy : ξ + famPsi A φ pm p < 0 := by
    have := h.famPsi_neg hp'
    linarith
  have hψ : ContinuousAt (fun z : ℝ × ℝ => famPsi A φ pm z.2) (ξ, p) := by
    have hcomp := (h.famPsi_hasDerivAt hpIoc).continuousAt.tendsto.comp
      (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (ξ, p)).tendsto
    simpa only [ContinuousAt, Function.comp_def] using hcomp
  have hmap : ContinuousAt (fun z : ℝ × ℝ => z.1 + famPsi A φ pm z.2) (ξ, p) := by
    refine ContinuousAt.add continuousAt_fst ?_
    exact hψ
  have h1 : ContinuousAt (fun z : ℝ × ℝ => famInv A φ pm (z.1 + famPsi A φ pm z.2)) (ξ, p) := by
    have hcomp := (h.famInv_continuousAt hy).tendsto.comp hmap.tendsto
    simpa only [ContinuousAt, Function.comp_def] using hcomp
  exact (h1.sub continuousAt_const).continuousWithinAt.congr (fun z _ => rfl) rfl
end FamCore
