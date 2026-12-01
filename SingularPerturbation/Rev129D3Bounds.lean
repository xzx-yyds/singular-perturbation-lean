import SingularPerturbation.Rev129D2Probes

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstJet
  DiplomPhysical.Pullback.RegularData Rev126ReviewPlanD4
open scoped Topology Interval ContDiff Classical

lemma contDiffOn_segment_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {K s : Set E} (hK_cpt : IsCompact K) (hKs : K ⊆ s)
    (hF : ContDiffOn ℝ 1 F s) :
    ∃ L ≥ 0, ∀ (γ : ℝ → E) (v : E) (a b : ℝ), a ≤ b →
      (∀ τ ∈ Icc a b, γ τ ∈ K) → (∀ τ, HasDerivAt γ v τ) →
      |F (γ b) - F (γ a)| ≤ L * ‖v‖ * (b - a) := by
  have hex_nbhd : ∀ z ∈ K, ∃ r > 0, ∃ f' : E → E →L[ℝ] ℝ,
      (∀ w ∈ s ∩ Metric.ball z r, HasFDerivWithinAt F (f' w) (s ∩ Metric.ball z r) w) ∧
      (∀ w ∈ s ∩ Metric.ball z r, ‖f' w‖ ≤ ‖f' z‖ + 1) := by
    intro z hz
    have hz_s : z ∈ s := hKs hz
    have hcd : ContDiffWithinAt ℝ ((0 : ℕ) + 1 : ℕ∞) F s z := by simpa using hF z hz_s
    obtain ⟨u, hu, _, f', hf'_deriv, hf'_cd⟩ :=
      (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp : ((0 : ℕ∞) : ℕ∞ω) ≠ ∞)).mp hcd
    rw [insert_eq_of_mem hz_s] at hu
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hu
    have hf'_cont : ContinuousWithinAt f' u z := hf'_cd.continuousWithinAt
    obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousWithinAt_iff.mp hf'_cont 1 zero_lt_one
    let r : ℝ := min r₁ r₂
    refine ⟨r, lt_min hr₁ hr₂, f', fun w hw => ?_, fun w hw => ?_⟩
    · have hw_u : w ∈ u := hr₁_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.2, hw.1⟩
      exact (hf'_deriv w hw_u).mono fun x hx =>
        hr₁_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hx.2, hx.1⟩
    · have hw_u : w ∈ u := hr₁_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.2, hw.1⟩
      have hdist := hr₂_bd hw_u (Metric.ball_subset_ball (min_le_right _ _) hw.2)
      rw [dist_eq_norm] at hdist
      calc ‖f' w‖ ≤ ‖f' w - f' z‖ + ‖f' z‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖f' z‖ := by linarith
        _ = ‖f' z‖ + 1 := by ring
  choose r hr_pos f' hf'_deriv hf'_bd using hex_nbhd
  let r' : E → ℝ := fun z => if hz : z ∈ K then r z hz else 1
  have hcover : K ⊆ ⋃ z ∈ K, Metric.ball z (r' z) := fun z hz =>
    mem_biUnion hz (by simp only [r', hz, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos z hz))
  obtain ⟨t, ht_K, ht_fin, ht_sub⟩ := hK_cpt.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcover
  let tf : Finset E := ht_fin.toFinset
  let L : ℝ := 1 + ∑ z ∈ tf, if hz : z ∈ K then ‖f' z hz z‖ + 1 else 0
  have hL0 : 0 ≤ L := add_nonneg zero_le_one (Finset.sum_nonneg fun z _ => by split_ifs <;> positivity)
  refine ⟨L, hL0, fun γ v a b hab hγK hγd => ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun τ => (hγd τ).continuousAt
  have hFγ_cont : ContinuousOn (F ∘ γ) (Icc a b) :=
    hF.continuousOn.comp hγ_cont.continuousOn (fun τ hτ => hKs (hγK τ hτ))
  have h_deriv_bd : ∀ τ ∈ Ioo a b, HasDerivAt (F ∘ γ) (deriv (F ∘ γ) τ) τ ∧
      |deriv (F ∘ γ) τ| ≤ L * ‖v‖ := by
    intro τ hτ
    have hτK : γ τ ∈ K := hγK τ ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨z, hz_t, hz_ball⟩ := mem_iUnion₂.mp (ht_sub hτK)
    have hzK : z ∈ K := ht_K hz_t
    have hz_tf : z ∈ tf := ht_fin.mem_toFinset.mpr hz_t
    simp only [r', hzK, ↓reduceDIte] at hz_ball
    have h_pre : γ ⁻¹' Metric.ball z (r z hzK) ∈ 𝓝 τ :=
      Metric.isOpen_ball.mem_nhds hz_ball |> fun hm => hγ_cont.continuousAt hm
    have hU_mem : Ioo a b ∩ γ ⁻¹' Metric.ball z (r z hzK) ∈ 𝓝 τ :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hτ) h_pre
    have h_maps : MapsTo γ (Ioo a b ∩ γ ⁻¹' Metric.ball z (r z hzK)) (s ∩ Metric.ball z (r z hzK)) :=
      fun σ hσ => ⟨hKs (hγK σ ⟨hσ.1.1.le, hσ.1.2.le⟩), hσ.2⟩
    have h_w : γ τ ∈ s ∩ Metric.ball z (r z hzK) := ⟨hKs hτK, hz_ball⟩
    have h_comp : HasDerivWithinAt (F ∘ γ) ((f' z hzK (γ τ)) v)
        (Ioo a b ∩ γ ⁻¹' Metric.ball z (r z hzK)) τ :=
      (hf'_deriv z hzK (γ τ) h_w).comp_hasDerivWithinAt τ (hγd τ).hasDerivWithinAt h_maps
    have hd_at : HasDerivAt (F ∘ γ) ((f' z hzK (γ τ)) v) τ := h_comp.hasDerivAt hU_mem
    have hd_val : deriv (F ∘ γ) τ = (f' z hzK (γ τ)) v := hd_at.deriv
    have h_norm : |deriv (F ∘ γ) τ| ≤ (‖f' z hzK z‖ + 1) * ‖v‖ := by
      rw [hd_val]
      calc |(f' z hzK (γ τ)) v| ≤ ‖f' z hzK (γ τ)‖ * ‖v‖ := (f' z hzK (γ τ)).le_opNorm v
        _ ≤ (‖f' z hzK z‖ + 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hf'_bd z hzK (γ τ) h_w) (norm_nonneg v)
    have h_term_le : (‖f' z hzK z‖ + 1) ≤ L := by
      have h_single : (if hz : z ∈ K then ‖f' z hz z‖ + 1 else 0) ≤
          ∑ w ∈ tf, if hw : w ∈ K then ‖f' w hw w‖ + 1 else 0 :=
        Finset.single_le_sum (f := fun w : E => if hw : w ∈ K then ‖f' w hw w‖ + 1 else 0)
          (fun w _ => by split_ifs <;> positivity) hz_tf
      simp only [hzK, ↓reduceDIte] at h_single
      dsimp [L]; linarith
    refine ⟨hd_val ▸ hd_at, h_norm.trans (mul_le_mul_of_nonneg_right h_term_le (norm_nonneg v))⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (F ∘ γ) (fun τ => deriv (F ∘ γ) τ)
    hlt hFγ_cont (fun τ hτ => (h_deriv_bd τ hτ).1)
  have hbd_c := (h_deriv_bd c hc_mem).2
  have hsub_pos : 0 < b - a := sub_pos.mpr hlt
  have hdiff : F (γ b) - F (γ a) = deriv (F ∘ γ) c * (b - a) := by
    have he := hc_eq.symm
    rw [div_eq_iff hsub_pos.ne'] at he
    exact he
  rw [hdiff, abs_mul, abs_of_pos hsub_pos]
  exact mul_le_mul_of_nonneg_right hbd_c hsub_pos.le

noncomputable def d3Bm (P : EquationData) (ε : ℝ) (v : Field) : Field := fun x t => P.Am (v x t) x t ε / ε
noncomputable def d3Bp (P : EquationData) (ε : ℝ) (v : Field) : Field := fun x t => P.Ap (v x t) x t ε / ε
noncomputable def d3Km (P : EquationData) (ε : ℝ) (v : Field) : Field := fun x t => P.fm (v x t) x t ε / ε
noncomputable def d3Kp (P : EquationData) (ε : ℝ) (v : Field) : Field := fun x t => P.fp (v x t) x t ε / ε
noncomputable def d3Hm (P : EquationData) (ε lam : ℝ) (v : Field) : Field := fun x t => lam * v x t - d3Km P ε v x t
noncomputable def d3Hp (P : EquationData) (ε lam : ℝ) (v : Field) : Field := fun x t => lam * v x t - d3Kp P ε v x t

structure D3CoeffBounds (P : EquationData) (ε : ℝ) where
  (M N Lb Lk : ℝ)
  (M_nn : 0 ≤ M)
  (N_nn : 0 ≤ N)
  (Lb_nn : 0 ≤ Lb)
  (Lk_nn : 0 ≤ Lk)
  Am_bd : ∀ (u : ℝ) (p : ℝ × ℝ), p ∈ leftClosed P.x0 → u ∈ Icc P.stateLo P.stateHi → |P.Am u p.1 p.2 ε / ε| ≤ M
  Ap_bd : ∀ (u : ℝ) (p : ℝ × ℝ), p ∈ rightClosed P.x0 → u ∈ Icc P.stateLo P.stateHi → |P.Ap u p.1 p.2 ε / ε| ≤ M
  fm_bd : ∀ (u : ℝ) (p : ℝ × ℝ), p ∈ leftClosed P.x0 → u ∈ Icc P.stateLo P.stateHi → |P.fm u p.1 p.2 ε / ε| ≤ N
  fp_bd : ∀ (u : ℝ) (p : ℝ × ℝ), p ∈ rightClosed P.x0 → u ∈ Icc P.stateLo P.stateHi → |P.fp u p.1 p.2 ε / ε| ≤ N
  Am_lip : ∀ (u₁ u₂ : ℝ) (p : ℝ × ℝ), p ∈ leftClosed P.x0 → u₁ ∈ Icc P.stateLo P.stateHi →
    u₂ ∈ Icc P.stateLo P.stateHi → |P.Am u₁ p.1 p.2 ε / ε - P.Am u₂ p.1 p.2 ε / ε| ≤ Lb * |u₁ - u₂|
  Ap_lip : ∀ (u₁ u₂ : ℝ) (p : ℝ × ℝ), p ∈ rightClosed P.x0 → u₁ ∈ Icc P.stateLo P.stateHi →
    u₂ ∈ Icc P.stateLo P.stateHi → |P.Ap u₁ p.1 p.2 ε / ε - P.Ap u₂ p.1 p.2 ε / ε| ≤ Lb * |u₁ - u₂|
  fm_lip : ∀ (u₁ u₂ : ℝ) (p : ℝ × ℝ), p ∈ leftClosed P.x0 → u₁ ∈ Icc P.stateLo P.stateHi →
    u₂ ∈ Icc P.stateLo P.stateHi → |P.fm u₁ p.1 p.2 ε / ε - P.fm u₂ p.1 p.2 ε / ε| ≤ Lk * |u₁ - u₂|
  fp_lip : ∀ (u₁ u₂ : ℝ) (p : ℝ × ℝ), p ∈ rightClosed P.x0 → u₁ ∈ Icc P.stateLo P.stateHi →
    u₂ ∈ Icc P.stateLo P.stateHi → |P.fp u₁ p.1 p.2 ε / ε - P.fp u₂ p.1 p.2 ε / ε| ≤ Lk * |u₁ - u₂|

private lemma periodic_shift_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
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

private lemma side_periodic_zmul (P : EquationData) (_hgeom : PhysicalGeometry P)
    {D : Set (ℝ × ℝ)} (hD_per : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    {E : ℝ} (_hE : 0 ≤ E)
    {A : DiplomPhysical.Pullback.FirstJet.Coeff} (hA_per : PeriodicData A P.stateLo P.stateHi E P.T D)
    {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) {ε : ℝ} (hε0 : 0 ≤ ε) (hεE : ε ≤ E)
    {p : ℝ × ℝ} (hp : p ∈ D) (k : ℤ) :
    ((p.1, p.2 + (k : ℝ) * P.T) ∈ D) ∧
      A u p.1 (p.2 + (k : ℝ) * P.T) ε = A u p.1 p.2 ε := by
  induction k using Int.induction_on with
  | zero => simp [hp]
  | succ n ih =>
    rcases ih with ⟨ihD, ihA⟩
    have heq : p.2 + ((↑(n : ℤ) + 1 : ℤ) : ℝ) * P.T = (p.2 + ((n : ℤ) : ℝ) * P.T) + P.T := by
      push_cast; ring
    have hD' : (p.1, p.2 + ((↑(n : ℤ) + 1 : ℤ) : ℝ) * P.T) ∈ D := by rw [heq]; exact (hD_per _).mpr ihD
    have hA' : A u p.1 (p.2 + ((↑(n : ℤ) + 1 : ℤ) : ℝ) * P.T) ε = A u p.1 p.2 ε := by
      rw [heq]
      have hz := hA_per ((u, (p.1, p.2 + ((n : ℤ) : ℝ) * P.T)), ε) ⟨⟨hu, ihD⟩, hε0, hεE⟩
      exact hz.trans ihA
    exact ⟨hD', hA'⟩
  | pred n ih =>
    rcases ih with ⟨ihD, ihA⟩
    have hD_prev : (p.1, p.2 + (((-↑n - 1 : ℤ) : ℝ) * P.T)) ∈ D := by
      have heq : p.2 + ((-↑n : ℤ) : ℝ) * P.T = (p.2 + (((-↑n - 1 : ℤ) : ℝ) * P.T)) + P.T := by
        push_cast; ring
      exact (hD_per _).mp (by rw [← heq]; exact ihD)
    have hA_prev : A u p.1 (p.2 + (((-↑n - 1 : ℤ) : ℝ) * P.T)) ε = A u p.1 p.2 ε := by
      have heq : p.2 + ((-↑n : ℤ) : ℝ) * P.T = (p.2 + (((-↑n - 1 : ℤ) : ℝ) * P.T)) + P.T := by
        push_cast; ring
      have hz := hA_per ((u, (p.1, p.2 + (((-↑n - 1 : ℤ) : ℝ) * P.T))), ε) ⟨⟨hu, hD_prev⟩, hε0, hεE⟩
      rw [← heq] at hz
      exact hz.symm.trans ihA
    exact ⟨hD_prev, hA_prev⟩

private lemma one_side_coeff_bound {P : EquationData} {E ε : ℝ}
    (hgeom : PhysicalGeometry P) (hε : 0 < ε) (hεE : ε ≤ E)
    {D : Set (ℝ × ℝ)} (hD_closed : IsClosed D) (hD_sub : D ⊆ closedStrip)
    (hD_per : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (hD_ne : (D ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)).Nonempty)
    {A : DiplomPhysical.Pullback.FirstJet.Coeff}
    (hA_c1 : ContDiffOn ℝ 1 (full A) (box P.stateLo P.stateHi E D))
    (hA_per : PeriodicData A P.stateLo P.stateHi E P.T D) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ (u : ℝ) (p : ℝ × ℝ), p ∈ D → u ∈ Icc P.stateLo P.stateHi → |A u p.1 p.2 ε / ε| ≤ M) ∧
      (∀ (u₁ u₂ : ℝ) (p : ℝ × ℝ), p ∈ D → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
        |A u₁ p.1 p.2 ε / ε - A u₂ p.1 p.2 ε / ε| ≤ L * |u₁ - u₂|) := by
  have hE : 0 ≤ E := hε.le.trans hεE
  let Q : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T
  let DQ : Set (ℝ × ℝ) := D ∩ Q
  let K : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ DQ) ×ˢ {ε}
  have hQ_cpt : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hDQ_cpt : IsCompact DQ := hQ_cpt.inter_left hD_closed
  have hK_cpt : IsCompact K := (isCompact_Icc.prod hDQ_cpt).prod isCompact_singleton
  have hK_sub : K ⊆ box P.stateLo P.stateHi E D := fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.1⟩, by rw [mem_singleton_iff.mp hz.2]; exact ⟨hε.le, hεE⟩⟩
  have hI_ne : (Icc P.stateLo P.stateHi).Nonempty := ⟨P.stateLo, left_mem_Icc.mpr hgeom.state_order⟩
  have hK_ne : K.Nonempty := by
    rcases hI_ne with ⟨u0, hu0⟩; rcases hD_ne with ⟨p0, hp0⟩
    exact ⟨((u0, p0), ε), ⟨⟨hu0, hp0⟩, mem_singleton _⟩⟩
  obtain ⟨z0, _, hz0_max⟩ := hK_cpt.exists_isMaxOn hK_ne
    ((hA_c1.continuousOn.mono hK_sub).abs.div_const ε)
  let M : ℝ := |full A z0| / ε
  have hM0 : 0 ≤ M := div_nonneg (abs_nonneg _) hε.le
  obtain ⟨L_raw, hL_raw0, hL_seg⟩ := contDiffOn_segment_lipschitz hK_cpt hK_sub hA_c1
  let v_unit : BoxPoint := ((1, (0, 0)), 0)
  let L : ℝ := L_raw * ‖v_unit‖ / ε
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg hL_raw0 (norm_nonneg _)) hε.le
  refine ⟨M, hM0, L, hL0, ?_, ?_⟩
  · intro u p hp hu
    obtain ⟨k, hk⟩ := periodic_shift_mem hgeom.period_pos p.2
    let r : ℝ := p.2 + ((-k : ℤ) : ℝ) * P.T
    have hr_eq : r = p.2 - (k : ℝ) * P.T := by dsimp [r]; push_cast; ring
    have hshift := side_periodic_zmul P hgeom hD_per hE hA_per hu hε.le hεE hp (-k)
    have hr_Q : (p.1, r) ∈ Q := ⟨(hD_sub hp).1, hr_eq ▸ hk⟩
    have hz_K : ((u, (p.1, r)), ε) ∈ K := ⟨⟨hu, ⟨hshift.1, hr_Q⟩⟩, mem_singleton _⟩
    have hmax := hz0_max hz_K
    change |A u p.1 r ε| / ε ≤ M at hmax
    rw [hshift.2] at hmax
    simpa [abs_div, abs_of_pos hε] using hmax
  · intro u₁ u₂ p hp hu₁ hu₂
    obtain ⟨k, hk⟩ := periodic_shift_mem hgeom.period_pos p.2
    let r : ℝ := p.2 + ((-k : ℤ) : ℝ) * P.T
    have hr_eq : r = p.2 - (k : ℝ) * P.T := by dsimp [r]; push_cast; ring
    have hr_Q : (p.1, r) ∈ Q := ⟨(hD_sub hp).1, hr_eq ▸ hk⟩
    have h_ordered : ∀ a b : ℝ, a ≤ b → a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
        |A b p.1 p.2 ε / ε - A a p.1 p.2 ε / ε| ≤ L * (b - a) := by
      intro a b hab ha hb
      let γ : ℝ → BoxPoint := fun τ => ((τ, (p.1, r)), ε)
      have hγK : ∀ τ ∈ Icc a b, γ τ ∈ K := fun τ hτ => by
        have hτ_Icc : τ ∈ Icc P.stateLo P.stateHi := ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
        have hshτ := side_periodic_zmul P hgeom hD_per hE hA_per hτ_Icc hε.le hεE hp (-k)
        exact ⟨⟨hτ_Icc, ⟨hshτ.1, hr_Q⟩⟩, mem_singleton _⟩
      have hγd : ∀ τ, HasDerivAt γ v_unit τ := fun τ =>
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (p.1, r))).prodMk (hasDerivAt_const τ ε)
      have hseg := hL_seg γ v_unit a b hab hγK hγd
      change |A b p.1 r ε - A a p.1 r ε| ≤ L_raw * ‖v_unit‖ * (b - a) at hseg
      have hdiv : |A b p.1 r ε / ε - A a p.1 r ε / ε| ≤ L * (b - a) := by
        rw [← sub_div, abs_div, abs_of_pos hε]
        calc |A b p.1 r ε - A a p.1 r ε| / ε
            ≤ (L_raw * ‖v_unit‖ * (b - a)) / ε := div_le_div_of_nonneg_right hseg hε.le
          _ = L * (b - a) := by dsimp [L]; ring
      have ha_sh := side_periodic_zmul P hgeom hD_per hE hA_per ha hε.le hεE hp (-k)
      have hb_sh := side_periodic_zmul P hgeom hD_per hE hA_per hb hε.le hεE hp (-k)
      rwa [ha_sh.2, hb_sh.2] at hdiv
    rcases le_total u₁ u₂ with hle | hle
    · rw [abs_sub_comm (A u₁ p.1 p.2 ε / ε), abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h_ordered u₁ u₂ hle hu₁ hu₂
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h_ordered u₂ u₁ hle hu₂ hu₁

private lemma leftClosed_isClosed {P : EquationData} (hgeom : PhysicalGeometry P) :
    IsClosed (leftClosed P.x0) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst (hgeom.interface_continuous.comp continuous_snd))

private lemma rightClosed_isClosed {P : EquationData} (hgeom : PhysicalGeometry P) :
    IsClosed (rightClosed P.x0) :=
  (isClosed_le (hgeom.interface_continuous.comp continuous_snd) continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)

private lemma leftClosed_subset_closedStrip {P : EquationData} (hgeom : PhysicalGeometry P) :
    leftClosed P.x0 ⊆ closedStrip := fun p hp =>
  ⟨⟨hp.1, hp.2.trans (hgeom.interface_inside p.2).2.le⟩, mem_univ _⟩

private lemma rightClosed_subset_closedStrip {P : EquationData} (hgeom : PhysicalGeometry P) :
    rightClosed P.x0 ⊆ closedStrip := fun p hp =>
  ⟨⟨(hgeom.interface_inside p.2).1.le.trans hp.1, hp.2⟩, mem_univ _⟩

private lemma leftClosed_periodic {P : EquationData} (hgeom : PhysicalGeometry P) (p : ℝ × ℝ) :
    (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by simp [leftClosed, hgeom.interface_periodic]
private lemma rightClosed_periodic {P : EquationData} (hgeom : PhysicalGeometry P) (p : ℝ × ℝ) :
    (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by simp [rightClosed, hgeom.interface_periodic]
private lemma leftClosed_Q_nonempty {P : EquationData} (hgeom : PhysicalGeometry P) :
    (leftClosed P.x0 ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)).Nonempty :=
  ⟨(-1, 0), ⟨⟨le_rfl, (hgeom.interface_inside 0).1.le⟩, ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, hgeom.period_pos.le⟩⟩⟩⟩
private lemma rightClosed_Q_nonempty {P : EquationData} (hgeom : PhysicalGeometry P) :
    (rightClosed P.x0 ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)).Nonempty :=
  ⟨(1, 0), ⟨⟨(hgeom.interface_inside 0).2.le, le_rfl⟩, ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, hgeom.period_pos.le⟩⟩⟩⟩

noncomputable def d3_coeff_bounds {P : EquationData} {E ε : ℝ} (hs : SideSmoothInputs P E ε) :
    D3CoeffBounds P ε := by
  have hAm := one_side_coeff_bound hs.geometry hs.eps_pos hs.eps_le (leftClosed_isClosed hs.geometry)
    (leftClosed_subset_closedStrip hs.geometry) (leftClosed_periodic hs.geometry)
    (leftClosed_Q_nonempty hs.geometry) hs.Am_c1 hs.Am_per
  have hAp := one_side_coeff_bound hs.geometry hs.eps_pos hs.eps_le (rightClosed_isClosed hs.geometry)
    (rightClosed_subset_closedStrip hs.geometry) (rightClosed_periodic hs.geometry)
    (rightClosed_Q_nonempty hs.geometry) hs.Ap_c1 hs.Ap_per
  have hfm := one_side_coeff_bound hs.geometry hs.eps_pos hs.eps_le (leftClosed_isClosed hs.geometry)
    (leftClosed_subset_closedStrip hs.geometry) (leftClosed_periodic hs.geometry)
    (leftClosed_Q_nonempty hs.geometry) hs.fm_c1 hs.fm_per
  have hfp := one_side_coeff_bound hs.geometry hs.eps_pos hs.eps_le (rightClosed_isClosed hs.geometry)
    (rightClosed_subset_closedStrip hs.geometry) (rightClosed_periodic hs.geometry)
    (rightClosed_Q_nonempty hs.geometry) hs.fp_c1 hs.fp_per
  let MAm := hAm.choose; let LAm := hAm.choose_spec.2.choose
  let MAp := hAp.choose; let LAp := hAp.choose_spec.2.choose
  let Mfm := hfm.choose; let Lfm := hfm.choose_spec.2.choose
  let Mfp := hfp.choose; let Lfp := hfp.choose_spec.2.choose
  exact
    { M := max MAm MAp, N := max Mfm Mfp, Lb := max LAm LAp, Lk := max Lfm Lfp
      M_nn := le_max_of_le_left hAm.choose_spec.1, N_nn := le_max_of_le_left hfm.choose_spec.1
      Lb_nn := le_max_of_le_left hAm.choose_spec.2.choose_spec.1
      Lk_nn := le_max_of_le_left hfm.choose_spec.2.choose_spec.1
      Am_bd := fun u p hp hu => (hAm.choose_spec.2.choose_spec.2.1 u p hp hu).trans (le_max_left _ _)
      Ap_bd := fun u p hp hu => (hAp.choose_spec.2.choose_spec.2.1 u p hp hu).trans (le_max_right _ _)
      fm_bd := fun u p hp hu => (hfm.choose_spec.2.choose_spec.2.1 u p hp hu).trans (le_max_left _ _)
      fp_bd := fun u p hp hu => (hfp.choose_spec.2.choose_spec.2.1 u p hp hu).trans (le_max_right _ _)
      Am_lip := fun u₁ u₂ p hp h₁ h₂ => (hAm.choose_spec.2.choose_spec.2.2 u₁ u₂ p hp h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      Ap_lip := fun u₁ u₂ p hp h₁ h₂ => (hAp.choose_spec.2.choose_spec.2.2 u₁ u₂ p hp h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      fm_lip := fun u₁ u₂ p hp h₁ h₂ => (hfm.choose_spec.2.choose_spec.2.2 u₁ u₂ p hp h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      fp_lip := fun u₁ u₂ p hp h₁ h₂ => (hfp.choose_spec.2.choose_spec.2.2 u₁ u₂ p hp h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) }

structure D3Constants (P : EquationData) (E ε : ℝ) (α β : Field) where
  bounds : D3CoeffBounds P ε
  G_B : ℝ
  G_B_nn : 0 ≤ G_B
  barrier_dx_bd : ∀ p ∈ leftOpen P.x0 ∪ rightOpen P.x0, |dx α p.1 p.2| ≤ G_B ∧ |dx β p.1 p.2| ≤ G_B
  (Md Mdx Mdt : ℝ)
  (Md_nn : 0 ≤ Md)
  (Mdx_nn : 0 ≤ Mdx)
  (Mdt_nn : 0 ≤ Mdt)
  Md_bd : ∀ p ∈ closedStrip, |affineLift P p.1 p.2| ≤ Md
  Mdx_bd : ∀ p ∈ closedStrip, |affineLiftDx P p.1 p.2| ≤ Mdx
  Mdt_bd : ∀ p ∈ closedStrip, |affineLiftDt P p.1 p.2| ≤ Mdt
  (Umax : ℝ)
  (Umax_nn : 0 ≤ Umax)
  Umax_bd : ∀ u ∈ Icc P.stateLo P.stateHi, |u| ≤ Umax
  (lam : ℝ)
  (lam_ge_one : 1 ≤ lam)
  (lam_pos : 0 < lam)
  lam_sqrt_bd : 2 * bounds.M ≤ Real.sqrt lam
  lam_barrier_dom : bounds.Lk + bounds.Lb * G_B ≤ lam
  (K_lam : ℝ)
  (K_lam_nn : 0 ≤ K_lam)
  K_lam_def : K_lam = (Mdx + 2 * (Umax + Md) + 2 * (bounds.N + Mdt + bounds.M * Mdx)) * Real.sqrt lam
  lam_grad_dom : bounds.Lk + bounds.Lb * K_lam ≤ lam

private lemma zero_linMeasData {P : EquationData} {E ε : ℝ} (hs : SideSmoothInputs P E ε) :
    LinMeasData P (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 :=
  { geometry := hs.geometry, x0_c1 := hs.x0_c1, um_c2 := hs.um_c2, up_c2 := hs.up_c2
    um_periodic := hs.um_periodic, up_periodic := hs.up_periodic
    bm_periodic := fun _ _ => rfl, bp_periodic := fun _ _ => rfl
    hm_periodic := fun _ _ => rfl, hp_periodic := fun _ _ => rfl
    b_meas := by
      have heq : Function.uncurry (combinedSide P.x0 (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ))) = fun _ => 0 := by
        funext ⟨x, t⟩; change (if _ then _ else _) = _; split_ifs <;> rfl
      rw [heq]; exact aestronglyMeasurable_const
    h_meas := by
      have heq : Function.uncurry (combinedSide P.x0 (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ))) = fun _ => 0 := by
        funext ⟨x, t⟩; change (if _ then _ else _) = _; split_ifs <;> rfl
      rw [heq]; exact aestronglyMeasurable_const
    Bdr_nonneg := le_rfl
    bm_bound := fun _ _ => by norm_num
    bp_bound := fun _ _ => by norm_num
    h_bound := ⟨0, le_rfl, fun _ _ => by norm_num, fun _ _ => by norm_num⟩ }

noncomputable def d3_constants {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : BarrierGradientBound P α β) :
    D3Constants P E ε α β :=
  let cb := d3_coeff_bounds hs; let G_B := hb.choose; let hGB := hb.choose_spec
  let haff := affineLift_bounded_strip (zero_linMeasData hs)
  let Md := haff.1.choose; let Mdx := haff.2.1.choose; let Mdt := haff.2.2.choose
  let Umax := max |P.stateLo| |P.stateHi|
  let A := Mdx + 2 * (Umax + Md) + 2 * (cb.N + Mdt + cb.M * Mdx)
  let s := 1 + 2 * cb.M + (cb.Lk + cb.Lb * G_B) + (cb.Lk + cb.Lb * A)
  let lam := s * s
  have hMd0 := haff.1.choose_spec.1; have hMdx0 := haff.2.1.choose_spec.1; have hMdt0 := haff.2.2.choose_spec.1
  have hU0 : 0 ≤ Umax := le_max_of_le_left (abs_nonneg _)
  have hA0 : 0 ≤ A := add_nonneg (add_nonneg hMdx0 (mul_nonneg zero_le_two (add_nonneg hU0 hMd0)))
    (mul_nonneg zero_le_two (add_nonneg (add_nonneg cb.N_nn hMdt0) (mul_nonneg cb.M_nn hMdx0)))
  have h1_nonneg : 0 ≤ 2 * cb.M + (cb.Lk + cb.Lb * G_B) + (cb.Lk + cb.Lb * A) :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two cb.M_nn)
      (add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hGB.1)))
      (add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hA0))
  have hs_ge1 : 1 ≤ s := by
    show 1 ≤ 1 + 2 * cb.M + (cb.Lk + cb.Lb * G_B) + (cb.Lk + cb.Lb * A); linarith
  have hs_pos : 0 < s := by linarith
  have hsqrt_s : Real.sqrt lam = s := Real.sqrt_mul_self hs_pos.le
  { bounds := cb, G_B := G_B, G_B_nn := hGB.1, barrier_dx_bd := hGB.2
    Md := Md, Mdx := Mdx, Mdt := Mdt, Md_nn := hMd0, Mdx_nn := hMdx0, Mdt_nn := hMdt0
    Md_bd := haff.1.choose_spec.2, Mdx_bd := haff.2.1.choose_spec.2, Mdt_bd := haff.2.2.choose_spec.2
    Umax := Umax, Umax_nn := hU0
    Umax_bd := fun u hu => abs_le.mpr
      ⟨by linarith [hu.1, neg_abs_le P.stateLo, le_max_left |P.stateLo| |P.stateHi|],
       by linarith [hu.2, le_abs_self P.stateHi, le_max_right |P.stateLo| |P.stateHi|]⟩
    lam := lam, lam_ge_one := show 1 ≤ s * s by nlinarith, lam_pos := show 0 < s * s by nlinarith
    lam_sqrt_bd := by rw [hsqrt_s]; linarith [add_nonneg (add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hGB.1)) (add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hA0))]
    lam_barrier_dom := by
      have hs_ge_b : cb.Lk + cb.Lb * G_B ≤ s := by
        have : 0 ≤ 2 * cb.M := mul_nonneg zero_le_two cb.M_nn
        have : 0 ≤ cb.Lk + cb.Lb * A := add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hA0)
        change cb.Lk + cb.Lb * G_B ≤ 1 + 2 * cb.M + (cb.Lk + cb.Lb * G_B) + (cb.Lk + cb.Lb * A); linarith
      exact hs_ge_b.trans (by nlinarith)
    K_lam := A * s, K_lam_nn := mul_nonneg hA0 hs_pos.le, K_lam_def := by rw [hsqrt_s]
    lam_grad_dom := by
      have h_le : cb.Lk + cb.Lb * (A * s) ≤ (cb.Lk + cb.Lb * A) * s := by
        have h1 : cb.Lk ≤ cb.Lk * s := by nlinarith [cb.Lk_nn]
        linarith
      have h_s2 : (cb.Lk + cb.Lb * A) * s ≤ s * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs_pos.le
        have : 0 ≤ 2 * cb.M := mul_nonneg zero_le_two cb.M_nn
        have : 0 ≤ cb.Lk + cb.Lb * G_B := add_nonneg cb.Lk_nn (mul_nonneg cb.Lb_nn hGB.1)
        change cb.Lk + cb.Lb * A ≤ 1 + 2 * cb.M + (cb.Lk + cb.Lb * G_B) + (cb.Lk + cb.Lb * A); linarith
      exact h_le.trans h_s2 }

structure D3Admissible (P : EquationData) (v : Field) : Prop where
  continuous : ContinuousOn (Function.uncurry v) closedStrip
  periodic : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, v x (t + P.T) = v x t
  range : StateRangeOn P v closedStrip

private lemma d3_openStrip_sub_closedStrip : openStrip ⊆ closedStrip := fun _ hp =>
  ⟨⟨hp.1.1.le, hp.1.2.le⟩, mem_univ _⟩

private lemma d3_side_continuousOn_match {P : EquationData} {E ε : ℝ} (hs : SideSmoothInputs P E ε)
    {D D_closed : Set (ℝ × ℝ)} (hD_sub : D ⊆ D_closed) (hD_strip : D ⊆ closedStrip)
    {A : DiplomPhysical.Pullback.FirstJet.Coeff}
    (hA_c1 : ContDiffOn ℝ 1 (full A) (box P.stateLo P.stateHi E D_closed))
    {v : Field} (hv : D3Admissible P v) :
    ContinuousOn (fun p : ℝ × ℝ => A (v p.1 p.2) p.1 p.2 ε / ε) D := by
  let φ : ℝ × ℝ → BoxPoint := fun p => ((v p.1 p.2, p), ε)
  have hφ_cont : ContinuousOn φ D :=
    ((hv.continuous.mono hD_strip).prodMk continuousOn_id).prodMk continuousOn_const
  exact (hA_c1.continuousOn.comp hφ_cont fun p hp =>
    ⟨⟨hv.range p (hD_strip hp), hD_sub hp⟩, ⟨hs.eps_pos.le, hs.eps_le⟩⟩).div_const ε

theorem d3_linMeasData {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) :
    LinMeasData P (d3Bm P ε v) (d3Bp P ε v) (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) c.bounds.M := by
  have hL_open := leftOpen_isOpen hs.geometry
  have hR_open := rightOpen_isOpen hs.geometry
  have hL_strip : leftOpen P.x0 ⊆ closedStrip :=
    (leftOpen_subset_openStrip hs.geometry).trans d3_openStrip_sub_closedStrip
  have hR_strip : rightOpen P.x0 ⊆ closedStrip :=
    (rightOpen_subset_openStrip hs.geometry).trans d3_openStrip_sub_closedStrip
  have hL_closed : leftOpen P.x0 ⊆ leftClosed P.x0 := fun _ hp => ⟨hp.1.le, hp.2.le⟩
  have hR_closed : rightOpen P.x0 ⊆ rightClosed P.x0 := fun _ hp => ⟨hp.1.le, hp.2.le⟩
  have hbm_cont := d3_side_continuousOn_match hs hL_closed hL_strip hs.Am_c1 hv
  have hbp_cont := d3_side_continuousOn_match hs hR_closed hR_strip hs.Ap_c1 hv
  have hkm_cont := d3_side_continuousOn_match hs hL_closed hL_strip hs.fm_c1 hv
  have hkp_cont := d3_side_continuousOn_match hs hR_closed hR_strip hs.fp_c1 hv
  have hhm_cont : ContinuousOn (Function.uncurry (d3Hm P ε c.lam v)) (leftOpen P.x0) :=
    (continuousOn_const.mul (hv.continuous.mono hL_strip)).sub hkm_cont
  have hhp_cont : ContinuousOn (Function.uncurry (d3Hp P ε c.lam v)) (rightOpen P.x0) :=
    (continuousOn_const.mul (hv.continuous.mono hR_strip)).sub hkp_cont
  have hcomb_meas : ∀ {fm fp : Field},
      ContinuousOn (Function.uncurry fm) (leftOpen P.x0) →
      ContinuousOn (Function.uncurry fp) (rightOpen P.x0) →
      AEStronglyMeasurable (Function.uncurry (combinedSide P.x0 fm fp)) (volume.restrict closedStrip) := by
    intro fm fp hfm hfp
    have h_ind_L : AEStronglyMeasurable ((leftOpen P.x0).indicator (Function.uncurry fm)) volume :=
      (aestronglyMeasurable_indicator_iff hL_open.measurableSet).mpr
        (hfm.aestronglyMeasurable hL_open.measurableSet)
    have h_ind_R : AEStronglyMeasurable ((rightOpen P.x0).indicator (Function.uncurry fp)) volume :=
      (aestronglyMeasurable_indicator_iff hR_open.measurableSet).mpr
        (hfp.aestronglyMeasurable hR_open.measurableSet)
    have heq : Function.uncurry (combinedSide P.x0 fm fp) =
        fun p => (leftOpen P.x0).indicator (Function.uncurry fm) p +
          (rightOpen P.x0).indicator (Function.uncurry fp) p := by
      funext ⟨x, t⟩
      change combinedSide P.x0 fm fp x t = _
      dsimp only [combinedSide]
      split_ifs with hL hR
      · have hnotR : (x, t) ∉ rightOpen P.x0 := fun hR' => by linarith [hL.2, hR'.1]
        simp [Set.indicator_of_mem hL, Set.indicator_of_notMem hnotR]
      · simp [Set.indicator_of_notMem hL, Set.indicator_of_mem hR]
      · simp [Set.indicator_of_notMem hL, Set.indicator_of_notMem hR]
    rw [heq]; exact (h_ind_L.add h_ind_R).restrict
  have h_side_per_L : ∀ {A : DiplomPhysical.Pullback.FirstJet.Coeff},
      PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0) →
      ∀ p ∈ leftOpen P.x0, A (v p.1 (p.2 + P.T)) p.1 (p.2 + P.T) ε / ε = A (v p.1 p.2) p.1 p.2 ε / ε := by
    intro A hAper p hp
    rw [hv.periodic p.1 (hL_strip hp).1 p.2]
    exact congrArg (· / ε)
      (hAper ((v p.1 p.2, p), ε) ⟨⟨hv.range p (hL_strip hp), hL_closed hp⟩, ⟨hs.eps_pos.le, hs.eps_le⟩⟩)
  have h_side_per_R : ∀ {A : DiplomPhysical.Pullback.FirstJet.Coeff},
      PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0) →
      ∀ p ∈ rightOpen P.x0, A (v p.1 (p.2 + P.T)) p.1 (p.2 + P.T) ε / ε = A (v p.1 p.2) p.1 p.2 ε / ε := by
    intro A hAper p hp
    rw [hv.periodic p.1 (hR_strip hp).1 p.2]
    exact congrArg (· / ε)
      (hAper ((v p.1 p.2, p), ε) ⟨⟨hv.range p (hR_strip hp), hR_closed hp⟩, ⟨hs.eps_pos.le, hs.eps_le⟩⟩)
  refine
    { geometry := hs.geometry
      x0_c1 := hs.x0_c1
      um_c2 := hs.um_c2
      up_c2 := hs.up_c2
      um_periodic := hs.um_periodic
      up_periodic := hs.up_periodic
      bm_periodic := h_side_per_L hs.Am_per
      bp_periodic := h_side_per_R hs.Ap_per
      hm_periodic := fun p hp => by
        have h2 := h_side_per_L hs.fm_per p hp
        show c.lam * v p.1 (p.2 + P.T) - P.fm (v p.1 (p.2 + P.T)) p.1 (p.2 + P.T) ε / ε =
          c.lam * v p.1 p.2 - P.fm (v p.1 p.2) p.1 p.2 ε / ε
        rw [hv.periodic p.1 (hL_strip hp).1 p.2] at h2 ⊢; rw [h2]
      hp_periodic := fun p hp => by
        have h2 := h_side_per_R hs.fp_per p hp
        show c.lam * v p.1 (p.2 + P.T) - P.fp (v p.1 (p.2 + P.T)) p.1 (p.2 + P.T) ε / ε =
          c.lam * v p.1 p.2 - P.fp (v p.1 p.2) p.1 p.2 ε / ε
        rw [hv.periodic p.1 (hR_strip hp).1 p.2] at h2 ⊢; rw [h2]
      b_meas := hcomb_meas hbm_cont hbp_cont
      h_meas := hcomb_meas hhm_cont hhp_cont
      Bdr_nonneg := c.bounds.M_nn
      bm_bound := fun p hp => c.bounds.Am_bd (v p.1 p.2) p (hL_closed hp) (hv.range p (hL_strip hp))
      bp_bound := fun p hp => c.bounds.Ap_bd (v p.1 p.2) p (hR_closed hp) (hv.range p (hR_strip hp))
      h_bound := ⟨c.lam * c.Umax + c.bounds.N, add_nonneg (mul_nonneg c.lam_pos.le c.Umax_nn) c.bounds.N_nn,
        fun p hp => by
          have h1 : |c.lam * v p.1 p.2| ≤ c.lam * c.Umax := by
            rw [abs_mul, abs_of_pos c.lam_pos]
            exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range p (hL_strip hp))) c.lam_pos.le
          exact (abs_sub _ _).trans (add_le_add h1
            (c.bounds.fm_bd (v p.1 p.2) p (hL_closed hp) (hv.range p (hL_strip hp)))),
        fun p hp => by
          have h1 : |c.lam * v p.1 p.2| ≤ c.lam * c.Umax := by
            rw [abs_mul, abs_of_pos c.lam_pos]
            exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range p (hR_strip hp))) c.lam_pos.le
          exact (abs_sub _ _).trans (add_le_add h1
            (c.bounds.fp_bd (v p.1 p.2) p (hR_closed hp) (hv.range p (hR_strip hp))))⟩ }

noncomputable def mildMapFP {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) :
    FixedPointData P (d3Bm P ε v) (d3Bp P ε v) (d3Hm P ε c.lam v) (d3Hp P ε c.lam v)
      c.bounds.M c.lam :=
  solve_fixedPoint (d3_linMeasData hs c hv) c.lam_pos c.lam_sqrt_bd

noncomputable def mildMap {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) : Field :=
  (mildMapFP hs c hv).u

lemma mildMap_dx_le {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) :
    ∀ p ∈ openStrip, |dx (mildMap hs c hv) p.1 p.2| ≤ c.K_lam := by
  intro p hp
  let fp := mildMapFP hs c hv
  have hdx : dx fp.u p.1 p.2 = affineLiftDx P p.1 p.2 + fp.p p.1 p.2 := fp.u_dx p.1 p.2
  have hMdx : |affineLiftDx P p.1 p.2| ≤ c.Mdx := c.Mdx_bd p (d3_openStrip_sub_closedStrip hp)
  let hdata := d3_linMeasData hs c hv
  let S_F := stripSupNorm (affineLiftRHS P (d3Bm P ε v) (d3Bp P ε v)
    (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) c.lam) closedStrip
  have hS_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ 0⟩⟩
  have hS_F_bd : S_F ≤ (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) := by
    have hB0 : 0 ≤ (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) :=
      add_nonneg (mul_nonneg (add_nonneg c.Umax_nn c.Md_nn) c.lam_pos.le)
        (add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn))
    refine stripSupNorm_le hS_ne hB0 fun q hq => ?_
    have h_comb_h : |combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2| ≤
        c.lam * c.Umax + c.bounds.N := by
      obtain ⟨Mh, _, _, _⟩ := hdata.h_bound
      dsimp [combinedSide]
      split_ifs with hL hR
      · have h1 : |c.lam * v q.1 q.2| ≤ c.lam * c.Umax := by
          rw [abs_mul, abs_of_pos c.lam_pos]
          exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range q hq)) c.lam_pos.le
        exact (abs_sub _ _).trans (add_le_add h1 (c.bounds.fm_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv.range q hq)))
      · have h1 : |c.lam * v q.1 q.2| ≤ c.lam * c.Umax := by
          rw [abs_mul, abs_of_pos c.lam_pos]
          exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range q hq)) c.lam_pos.le
        exact (abs_sub _ _).trans (add_le_add h1 (c.bounds.fp_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv.range q hq)))
      · rw [abs_zero]; exact add_nonneg (mul_nonneg c.lam_pos.le c.Umax_nn) c.bounds.N_nn
    have h_comb_b : |combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2| ≤ c.bounds.M := by
      dsimp [combinedSide]; split_ifs with hL hR
      · exact hdata.bm_bound q hL
      · exact hdata.bp_bound q hR
      · simpa using c.bounds.M_nn
    dsimp [affineLiftRHS]
    have h1 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2 -
      affineLiftDt P q.1 q.2 - combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 *
      affineLiftDx P q.1 q.2) (c.lam * affineLift P q.1 q.2)
    have h2 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2 -
      affineLiftDt P q.1 q.2) (combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 *
      affineLiftDx P q.1 q.2)
    have h3 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2)
      (affineLiftDt P q.1 q.2)
    have hmul_b : |combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 * affineLiftDx P q.1 q.2| ≤
        c.bounds.M * c.Mdx := by
      rw [abs_mul]; exact mul_le_mul h_comb_b (c.Mdx_bd q hq) (abs_nonneg _) c.bounds.M_nn
    have hmul_l : |c.lam * affineLift P q.1 q.2| ≤ c.lam * c.Md := by
      rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Md_bd q hq) c.lam_pos.le
    linarith [c.Mdt_bd q hq]
  let s := Real.sqrt c.lam
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr c.lam_ge_one
  have hs_pos : 0 < s := by linarith
  have hlam_sq : c.lam = s * s := (Real.mul_self_sqrt c.lam_pos.le).symm
  have hC0 : 0 ≤ c.bounds.N + c.Mdt + c.bounds.M * c.Mdx := by
    have := c.bounds.N_nn; have := c.Mdt_nn; have := c.bounds.M_nn; have := c.Mdx_nn; positivity
  have hnum_le : S_F ≤ (c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s) := by
    have h1 : c.bounds.N + c.Mdt + c.bounds.M * c.Mdx ≤
        (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) * (s * s) := by nlinarith [c.lam_ge_one, hlam_sq]
    rw [hlam_sq] at hS_F_bd; linarith
  have hp_bd : |fp.p p.1 p.2| ≤ (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
    have hdiv1 : S_F / (s - c.bounds.M) ≤ S_F / (s / 2) :=
      div_le_div_of_nonneg_left (stripSupNorm_nonneg hS_ne) (by linarith) (by linarith [c.lam_sqrt_bd])
    have hdiv2 : S_F / (s / 2) ≤ ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    have hdiv3 : ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) =
        (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
      field_simp [hs_pos.ne']
    exact (fp.p_bound p.1 p.2).trans (hdiv1.trans (hdiv2.trans_eq hdiv3))
  have hMdx_s : c.Mdx ≤ c.Mdx * s := by nlinarith [c.Mdx_nn, hs_ge1]
  change |dx fp.u p.1 p.2| ≤ c.K_lam
  rw [hdx, c.K_lam_def]
  calc |affineLiftDx P p.1 p.2 + fp.p p.1 p.2|
      ≤ |affineLiftDx P p.1 p.2| + |fp.p p.1 p.2| := abs_add_le _ _
    _ ≤ c.Mdx * s + (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s :=
        add_le_add (hMdx.trans hMdx_s) hp_bd
    _ = (c.Mdx + 2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by ring

end Rev129PeriodicTransmission
