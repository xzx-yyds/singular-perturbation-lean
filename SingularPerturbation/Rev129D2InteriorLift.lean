import SingularPerturbation.Rev129D2InteriorJEps

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma leftOpen_isOpen {P : EquationData} (hgeom : PhysicalGeometry P) :
    IsOpen (leftOpen P.x0) :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (hgeom.interface_continuous.comp continuous_snd))

lemma rightOpen_isOpen {P : EquationData} (hgeom : PhysicalGeometry P) :
    IsOpen (rightOpen P.x0) :=
  (isOpen_lt (hgeom.interface_continuous.comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)

lemma leftOpen_subset_openStrip {P : EquationData} (hgeom : PhysicalGeometry P) :
    leftOpen P.x0 ⊆ openStrip := fun p hp =>
  ⟨⟨hp.1, hp.2.trans (hgeom.interface_inside p.2).2⟩, mem_univ _⟩

lemma rightOpen_subset_openStrip {P : EquationData} (hgeom : PhysicalGeometry P) :
    rightOpen P.x0 ⊆ openStrip := fun p hp =>
  ⟨⟨(hgeom.interface_inside p.2).1.trans hp.1, hp.2⟩, mem_univ _⟩

lemma open_nested_box {S : Set (ℝ × ℝ)} (hopen : IsOpen S) (hsub : S ⊆ openStrip)
    {x₀ t₀ : ℝ} (hp₀ : (x₀, t₀) ∈ S) :
    ∃ L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ : ℝ,
      -1 < L ∧ L < a₁ ∧ a₁ < x₀ ∧ x₀ < a₂ ∧ a₂ < R ∧ R < 1 ∧
      s₀ < t₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₂ < s₁ ∧ 0 < r₀ ∧ s₀ + r₀ ≤ t₁ ∧
      Icc L R ×ˢ Icc s₀ s₁ ⊆ S := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (x₀, t₀) hp₀
  have hx₀ : -1 < x₀ ∧ x₀ < 1 := (hsub hp₀).1
  let δ' : ℝ := min δ (min ((x₀ + 1) / 2) ((1 - x₀) / 2))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (by linarith) (by linarith))
  let ρ : ℝ := δ' / 2
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨x₀ - ρ, x₀ - ρ / 2, x₀ + ρ / 2, x₀ + ρ,
    t₀ - ρ, t₀ - ρ / 2, t₀ + ρ / 2, t₀ + ρ, ρ / 2, ?_⟩
  have h_sub : Icc (x₀ - ρ) (x₀ + ρ) ×ˢ Icc (t₀ - ρ) (t₀ + ρ) ⊆ S := by
    intro q hq
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist q.1 x₀ ≤ ρ := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hq.1.1, hq.1.2]
    have h2 : dist q.2 t₀ ≤ ρ := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hq.2.1, hq.2.2]
    have h_δ' : δ' ≤ δ := min_le_left _ _
    have hρ_lt : ρ < δ := lt_of_lt_of_le (by dsimp [ρ]; linarith [hδ'_pos]) h_δ'
    exact (max_le h1 h2).trans_lt hρ_lt
  have hL1 : -1 < x₀ - ρ := by
    have hle : ρ ≤ (x₀ + 1) / 4 := by
      have := min_le_right δ (min ((x₀ + 1) / 2) ((1 - x₀) / 2))
      have := min_le_left ((x₀ + 1) / 2) ((1 - x₀) / 2)
      dsimp [ρ]; linarith
    linarith
  have hR1 : x₀ + ρ < 1 := by
    have hle : ρ ≤ (1 - x₀) / 4 := by
      have := min_le_right δ (min ((x₀ + 1) / 2) ((1 - x₀) / 2))
      have := min_le_right ((x₀ + 1) / 2) ((1 - x₀) / 2)
      dsimp [ρ]; linarith
    linarith
  refine ⟨hL1, by linarith, by linarith, by linarith, by linarith, hR1,
    by linarith, by linarith, by linarith, by linarith, by positivity, by linarith, h_sub⟩

private lemma zEps_time_integrableOn {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {g : Field} {G0 : ℝ} (hg : MeasBounded g G0) (x a b : ℝ) :
    IntegrableOn (fun v => JEps ε lam g x v) (Icc a b) ∧
    IntegrableOn (fun v => Z2Eps ε lam g x v) (Icc a b) ∧
    IntegrableOn (fun v => zEps ε lam g x v) (Icc a b) := by
  have hint_J := JEps_prod_integrable (t₀ := a) (t₁ := b) (x := x) (lam := lam) hε hg
  have hint_0 := GderivX_prod3D_integrable 0 (t₀ := a) (t₁ := b) (x := x) hε hlam hg
  have hint_2 := GderivX_prod3D_integrable 2 (t₀ := a) (t₁ := b) (x := x) hε hlam hg
  refine ⟨?_, ?_, ?_⟩
  · refine hint_J.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    dsimp [JEps]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
  · refine hint_2.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    exact (GderivXPotIci_eq_integral_prod 2 hε hlam hg x v).symm
  · refine hint_0.integral_prod_left.congr (Eventually.of_forall fun v => ?_)
    exact (GderivXPotIci_eq_integral_prod 0 hε hlam hg x v).symm.trans
      (zEps_eq_GderivXPotIci_zero hε lam g x v).symm

lemma Rlam_interior_c21_box {L a₁ a₂ R s₀ t₁ t₂ s₁ r₀ lam η G0 C_h : ℝ}
    {g : Field} (hL1 : -1 < L) (hLa : L < a₁) (ha : a₁ ≤ a₂) (haR : a₂ < R) (hR1 : R < 1)
    (hs₀ : s₀ < t₁) (ht : t₁ ≤ t₂) (ht₁ : t₂ < s₁) (hr₀ : 0 < r₀) (hs₀r₀ : s₀ + r₀ ≤ t₁)
    (hlam : 0 < lam) (hη : η ∈ Ioo (0 : ℝ) 1) (hg : MeasBounded g G0) (hCh : 0 ≤ C_h)
    (hh : ∀ p ∈ Icc L R ×ˢ Icc s₀ s₁, ∀ q ∈ Icc L R ×ˢ Icc s₀ s₁,
      |g p.1 p.2 - g q.1 q.2| ≤ C_h * (parabolicDist p q) ^ η) :
    ContinuousOn (Function.uncurry (Z2Limit r₀ lam g)) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) ∧
    (∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo t₁ t₂,
      HasDerivAt (fun x => Plam lam g x p.2) (Z2Limit r₀ lam g p.1 p.2) p.1) ∧
    (∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo t₁ t₂,
      HasDerivAt (fun t => Rlam lam g p.1 t)
        (g p.1 p.2 + Z2Limit r₀ lam g p.1 p.2 - lam * Rlam lam g p.1 p.2) p.2) := by
  obtain ⟨C₂, hC2_nn, hZ2_rate, hW_cont⟩ := Z2Eps_tendsto_Z2Limit hL1 hLa ha haR hR1
    hs₀ ht ht₁ hr₀ hs₀r₀ hlam hη hg hCh hh
  obtain ⟨C_J, hCJ_nn, hJ_ae⟩ := JEps_ae_rate hL1 hLa ha haR hR1
    hs₀ ht ht₁ hr₀ hs₀r₀ hlam hη hg hCh hh
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc L R ×ˢ Icc s₀ s₁) :=
    ParabolicHolderOn.continuousOn_uncurry hη.1 ⟨C_h, hCh, hh⟩
  let seq_eps : ℕ → ℝ := fun n => r₀ / ((n : ℝ) + 2)
  have h_rn_pos : ∀ n : ℕ, 0 < seq_eps n := fun n => by positivity
  have h_rn_le : ∀ n : ℕ, seq_eps n ≤ r₀ := fun n =>
    div_le_self hr₀.le (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have h_den_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun n hn => by
      have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have h2 : (Nat.ceil b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith⟩
  have h_rn_tend : Tendsto seq_eps atTop (𝓝 0) := tendsto_const_nhds.div_atTop h_den_atTop
  have h_pow_tend : Tendsto (fun n : ℕ => (seq_eps n) ^ (η / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (seq_eps n) ^ (η / 2)) atTop (𝓝 ((0 : ℝ) ^ (η / 2))) :=
      (continuousAt_id.rpow_const (Or.inr (by linarith [hη.1]))).tendsto.comp h_rn_tend
    rwa [Real.zero_rpow (by linarith [hη.1])] at h1
  refine ⟨hW_cont, ?_, ?_⟩
  · rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
    have ht₀_cc : t₀ ∈ Icc t₁ t₂ := ⟨ht₀.1.le, ht₀.2.le⟩
    have hW_x : ContinuousOn (fun u => Z2Limit r₀ lam g u t₀) (Icc a₁ a₂) :=
      (hW_cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => t₀)).continuousOn
        fun u hu => ⟨hu, ht₀_cc⟩).congr fun _ _ => rfl
    have h_ftc_eq : ∀ x ∈ Icc a₁ a₂,
        Plam lam g x t₀ - Plam lam g a₁ t₀ = ∫ u in a₁..x, Z2Limit r₀ lam g u t₀ := by
      intro x hx
      have h_lhs_tend : Tendsto (fun n => Z1Eps (seq_eps n) lam g x t₀ - Z1Eps (seq_eps n) lam g a₁ t₀)
          atTop (𝓝 (Plam lam g x t₀ - Plam lam g a₁ t₀)) := by
        have h_lim : ∀ y : ℝ, Tendsto (fun n => Z1Eps (seq_eps n) lam g y t₀) atTop (𝓝 (Plam lam g y t₀)) := by
          intro y
          have h_bd : ∀ n, |Z1Eps (seq_eps n) lam g y t₀ - Plam lam g y t₀| ≤
              2 * G0 * Real.sqrt (seq_eps n / Real.pi) :=
            fun n => Z1Eps_sub_Plam_abs_le (h_rn_pos n) hlam hg y t₀
          have h_zero : Tendsto (fun n => 2 * G0 * Real.sqrt (seq_eps n / Real.pi)) atTop (𝓝 0) := by
            have hdiv := h_rn_tend.div_const Real.pi
            rw [zero_div] at hdiv
            simpa using (hdiv.sqrt.const_mul (2 * G0))
          exact tendsto_iff_norm_sub_tendsto_zero.mpr
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
              (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using h_bd n))
        exact (h_lim x).sub (h_lim a₁)
      have h_rhs_tend : Tendsto (fun n => ∫ u in a₁..x, Z2Eps (seq_eps n) lam g u t₀) atTop
          (𝓝 (∫ u in a₁..x, Z2Limit r₀ lam g u t₀)) := by
        have h_rate0 : Tendsto (fun n => C₂ * (seq_eps n) ^ (η / 2) * |x - a₁|) atTop (𝓝 0) := by
          simpa using (h_pow_tend.const_mul C₂).mul_const |x - a₁|
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rate0
            (fun _ => norm_nonneg _) fun n => ?_)
        have hcont_n : Continuous (fun u => Z2Eps (seq_eps n) lam g u t₀) :=
          GderivXPotIci_continuous_x 2 (h_rn_pos n) hlam hg t₀
        have hi_n : IntervalIntegrable (fun u => Z2Eps (seq_eps n) lam g u t₀) volume a₁ x :=
          hcont_n.intervalIntegrable a₁ x
        have hi_lim : IntervalIntegrable (fun u => Z2Limit r₀ lam g u t₀) volume a₁ x :=
          (hW_x.mono (uIcc_subset_Icc ⟨le_rfl, ha⟩ hx)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi_n hi_lim]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have hu_cc : u ∈ Icc a₁ a₂ := uIcc_subset_Icc ⟨le_rfl, ha⟩ hx (Set.uIoc_subset_uIcc hu)
        rw [Real.norm_eq_abs]
        exact hZ2_rate (h_rn_pos n) (h_rn_le n) hu_cc ht₀_cc
      have h_eq_n : ∀ n : ℕ, Z1Eps (seq_eps n) lam g x t₀ - Z1Eps (seq_eps n) lam g a₁ t₀ =
          ∫ u in a₁..x, Z2Eps (seq_eps n) lam g u t₀ := fun n => by
        simpa [Z1Eps, Z2Eps] using (GderivXPotIci_ftc_integral 1 (h_rn_pos n) hlam hg a₁ x t₀).symm
      exact tendsto_nhds_unique (h_lhs_tend.congr fun n => h_eq_n n) h_rhs_tend
    have h_prim : HasDerivAt (fun x => (∫ u in a₁..x, Z2Limit r₀ lam g u t₀) + Plam lam g a₁ t₀)
        (Z2Limit r₀ lam g x₀ t₀) x₀ := by
      have hi : IntervalIntegrable (fun u => Z2Limit r₀ lam g u t₀) volume a₁ x₀ :=
        (hW_x.mono (uIcc_subset_Icc ⟨le_rfl, ha⟩ ⟨hx₀.1.le, hx₀.2.le⟩)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter (fun u => Z2Limit r₀ lam g u t₀) (𝓝 x₀) :=
        (hW_x.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x₀ hx₀
      have hca : ContinuousAt (fun u => Z2Limit r₀ lam g u t₀) x₀ :=
        hW_x.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
      simpa using (intervalIntegral.integral_hasDerivAt_right hi hsm hca).add_const (Plam lam g a₁ t₀)
    refine h_prim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hx₀.1 hx₀.2] with x hx
    linarith [h_ftc_eq x hx]
  · rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
    have hx₀_cc : x₀ ∈ Icc a₁ a₂ := ⟨hx₀.1.le, hx₀.2.le⟩
    have hx₀_LR : x₀ ∈ Icc L R := ⟨hLa.le.trans hx₀_cc.1, hx₀_cc.2.trans haR.le⟩
    let RHS : ℝ → ℝ := fun v => g x₀ v + Z2Limit r₀ lam g x₀ v - lam * Rlam lam g x₀ v
    have hRHS_cont : ContinuousOn RHS (Icc t₁ t₂) := by
      have hg_t : ContinuousOn (fun v => g x₀ v) (Icc t₁ t₂) :=
        (hg_cont.comp ((continuous_const : Continuous fun _ : ℝ => x₀).prodMk continuous_id).continuousOn
          fun v hv => ⟨hx₀_LR, ⟨hs₀.le.trans hv.1, hv.2.trans ht₁.le⟩⟩).congr fun _ _ => rfl
      have hW_t : ContinuousOn (fun v => Z2Limit r₀ lam g x₀ v) (Icc t₁ t₂) :=
        (hW_cont.comp ((continuous_const : Continuous fun _ : ℝ => x₀).prodMk continuous_id).continuousOn
          fun v hv => ⟨hx₀_cc, hv⟩).congr fun _ _ => rfl
      have hR_t : ContinuousOn (fun v => Rlam lam g x₀ v) (Icc t₁ t₂) :=
        ((Rlam_continuous hlam hg).comp
          ((continuous_const : Continuous fun _ : ℝ => x₀).prodMk continuous_id)).continuousOn
      exact (hg_t.add hW_t).sub (continuousOn_const.mul hR_t)
    have h_ftc_eq : ∀ t ∈ Icc t₁ t₂,
        Rlam lam g x₀ t - Rlam lam g x₀ t₁ = ∫ v in t₁..t, RHS v := by
      intro t ht_mem
      have h_lhs_tend : Tendsto (fun n => zEps (seq_eps n) lam g x₀ t - zEps (seq_eps n) lam g x₀ t₁)
          atTop (𝓝 (Rlam lam g x₀ t - Rlam lam g x₀ t₁)) := by
        have h_lim : ∀ s : ℝ, Tendsto (fun n => zEps (seq_eps n) lam g x₀ s) atTop (𝓝 (Rlam lam g x₀ s)) := by
          intro s
          have h_zero : Tendsto (fun n => G0 * seq_eps n) atTop (𝓝 0) := by
            simpa using h_rn_tend.const_mul G0
          exact tendsto_iff_norm_sub_tendsto_zero.mpr
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
              (fun _ => norm_nonneg _) fun n => by
                simpa [Real.norm_eq_abs] using zEps_sub_Rlam_abs_le (h_rn_pos n) hlam hg x₀ s)
        exact (h_lim t).sub (h_lim t₁)
      have h_rhs_tend : Tendsto (fun n => ∫ v in t₁..t,
            (JEps (seq_eps n) lam g x₀ v + Z2Eps (seq_eps n) lam g x₀ v -
              lam * zEps (seq_eps n) lam g x₀ v)) atTop (𝓝 (∫ v in t₁..t, RHS v)) := by
        have h_rate0 : Tendsto (fun n => ((C_J + C₂) * (seq_eps n) ^ (η / 2) + lam * G0 * seq_eps n) *
            (t - t₁)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => (C_J + C₂) * (seq_eps n) ^ (η / 2) + lam * G0 * seq_eps n)
              atTop (𝓝 0) := by
            simpa using (h_pow_tend.const_mul (C_J + C₂)).add (h_rn_tend.const_mul (lam * G0))
          simpa using h1.mul_const (t - t₁)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rate0
            (fun _ => norm_nonneg _) fun n => ?_)
        obtain ⟨hint_J, hint_Z2, hint_z⟩ := zEps_time_integrableOn (h_rn_pos n) hlam hg x₀ t₁ t
        have hint_lhs_Icc : IntegrableOn (fun v => JEps (seq_eps n) lam g x₀ v +
            Z2Eps (seq_eps n) lam g x₀ v - lam * zEps (seq_eps n) lam g x₀ v) (Icc t₁ t) :=
          (hint_J.add hint_Z2).sub (hint_z.const_mul lam)
        have hint_rhs_Icc : IntegrableOn RHS (Icc t₁ t) :=
          (hRHS_cont.mono (Icc_subset_Icc_right ht_mem.2)).integrableOn_Icc
        rw [Real.norm_eq_abs, intervalIntegral.integral_of_le ht_mem.1,
          intervalIntegral.integral_of_le ht_mem.1, ← integral_Icc_eq_integral_Ioc,
          ← integral_Icc_eq_integral_Ioc, ← integral_sub hint_lhs_Icc hint_rhs_Icc]
        have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Icc t₁ t))
          (fun v => (JEps (seq_eps n) lam g x₀ v + Z2Eps (seq_eps n) lam g x₀ v -
            lam * zEps (seq_eps n) lam g x₀ v) - RHS v)
        have h_ae_diff : ∀ᵐ v ∂(volume.restrict (Icc t₁ t)),
            ‖(JEps (seq_eps n) lam g x₀ v + Z2Eps (seq_eps n) lam g x₀ v -
                lam * zEps (seq_eps n) lam g x₀ v) - RHS v‖ ≤
              (C_J + C₂) * (seq_eps n) ^ (η / 2) + lam * G0 * seq_eps n := by
          have h_sub_Icc : Icc t₁ t ⊆ Icc t₁ t₂ := Icc_subset_Icc_right ht_mem.2
          have hJ_sub := ae_mono (Measure.restrict_mono h_sub_Icc le_rfl)
            (hJ_ae (h_rn_pos n) (h_rn_le n))
          filter_upwards [ae_restrict_mem measurableSet_Icc, hJ_sub] with v hv hvJ
          have hv12 : v ∈ Icc t₁ t₂ := h_sub_Icc hv
          have h1 := hvJ x₀ hx₀_cc
          have h2 := hZ2_rate (h_rn_pos n) (h_rn_le n) hx₀_cc hv12
          have h3 := zEps_sub_Rlam_abs_le (h_rn_pos n) hlam hg x₀ v
          have heq : (JEps (seq_eps n) lam g x₀ v + Z2Eps (seq_eps n) lam g x₀ v -
                lam * zEps (seq_eps n) lam g x₀ v) - RHS v =
              (JEps (seq_eps n) lam g x₀ v - g x₀ v) +
                (Z2Eps (seq_eps n) lam g x₀ v - Z2Limit r₀ lam g x₀ v) -
                lam * (zEps (seq_eps n) lam g x₀ v - Rlam lam g x₀ v) := by
            dsimp [RHS]; ring
          rw [Real.norm_eq_abs, heq]
          have htri1 := abs_sub ((JEps (seq_eps n) lam g x₀ v - g x₀ v) +
              (Z2Eps (seq_eps n) lam g x₀ v - Z2Limit r₀ lam g x₀ v))
            (lam * (zEps (seq_eps n) lam g x₀ v - Rlam lam g x₀ v))
          have htri2 := abs_add_le (JEps (seq_eps n) lam g x₀ v - g x₀ v)
            (Z2Eps (seq_eps n) lam g x₀ v - Z2Limit r₀ lam g x₀ v)
          rw [abs_mul, abs_of_pos hlam] at htri1
          have hlam_z := mul_le_mul_of_nonneg_left h3 hlam.le
          linarith
        have hmono := integral_mono_ae (hint_lhs_Icc.sub hint_rhs_Icc).norm
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) h_ae_diff
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht_mem.1] at hmono
        exact hnorm.trans (hmono.trans_eq (by ring))
      have h_eq_n : ∀ n : ℕ, zEps (seq_eps n) lam g x₀ t - zEps (seq_eps n) lam g x₀ t₁ =
          ∫ v in t₁..t, (JEps (seq_eps n) lam g x₀ v + Z2Eps (seq_eps n) lam g x₀ v -
            lam * zEps (seq_eps n) lam g x₀ v) :=
        fun n => zEps_time_integral_identity (h_rn_pos n) hlam hg x₀ t₁ t
      exact tendsto_nhds_unique (h_lhs_tend.congr fun n => h_eq_n n) h_rhs_tend
    have h_prim : HasDerivAt (fun t => (∫ v in t₁..t, RHS v) + Rlam lam g x₀ t₁)
        (RHS t₀) t₀ := by
      have hi : IntervalIntegrable RHS volume t₁ t₀ :=
        (hRHS_cont.mono (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht₀.1.le, ht₀.2.le⟩)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter RHS (𝓝 t₀) :=
        (hRHS_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀
      have hca : ContinuousAt RHS t₀ := hRHS_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      simpa using (intervalIntegral.integral_hasDerivAt_right hi hsm hca).add_const (Rlam lam g x₀ t₁)
    refine h_prim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht_mem
    linarith [h_ftc_eq t ht_mem]

lemma fixedPoint_side_parabolic_and_pde {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (hlam : 0 < lam)
    (fp : FixedPointData P bm bp hm hp Bdr lam)
    {S : Set (ℝ × ℝ)} (hS_open : IsOpen S) (hS_sub : S ⊆ openStrip)
    (hS_side : S ⊆ leftOpen P.x0 ∨ S ⊆ rightOpen P.x0) :
    ParabolicC21On fp.u S ∧
      ∀ p ∈ S, dt fp.u p.1 p.2 - dxx fp.u p.1 p.2 +
        combinedSide P.x0 bm bp p.1 p.2 * dx fp.u p.1 p.2 + lam * fp.u p.1 p.2 =
          combinedSide P.x0 hm hp p.1 p.2 := by
  obtain ⟨η, hη, h_loc⟩ := fixedPointData_local_holder hdata hlam fp
  let g := fp.g_eff
  have h_local_box : ∀ p ∈ S, ∃ a₁ a₂ t₁ t₂ r₀ : ℝ,
      p ∈ Ioo a₁ a₂ ×ˢ Ioo t₁ t₂ ∧ Ioo a₁ a₂ ×ˢ Ioo t₁ t₂ ⊆ S ∧
      (∀ q ∈ Ioo a₁ a₂ ×ˢ Ioo t₁ t₂,
        dxx fp.u q.1 q.2 = Z2Limit r₀ lam g q.1 q.2 ∧
        dt fp.u q.1 q.2 = affineLiftDt P q.1 q.2 + g q.1 q.2 +
          Z2Limit r₀ lam g q.1 q.2 - lam * fp.z q.1 q.2 ∧
        HasDerivAt (fun x => dx fp.u x q.2) (dxx fp.u q.1 q.2) q.1 ∧
        HasDerivAt (fun t => fp.u q.1 t) (dt fp.u q.1 q.2) q.2) ∧
      ContinuousOn (Function.uncurry (Z2Limit r₀ lam g)) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
    intro p hp
    obtain ⟨L, a₁, a₂, R, s₀, t₁, t₂, s₁, r₀, hL1, hLa, _, _, haR, hR1,
      hs₀, _, _, ht₁, hr₀, hs₀r₀, hbox_sub⟩ := open_nested_box hS_open hS_sub hp
    have hbox_side : Icc L R ×ˢ Icc s₀ s₁ ⊆ leftOpen P.x0 ∨ Icc L R ×ˢ Icc s₀ s₁ ⊆ rightOpen P.x0 := by
      rcases hS_side with hSL | hSR
      · exact Or.inl (hbox_sub.trans hSL)
      · exact Or.inr (hbox_sub.trans hSR)
    obtain ⟨C_h, hCh, hh⟩ := h_loc L R s₀ s₁ (by linarith) (by linarith) hbox_side
    obtain ⟨hW_cont, h_dxx, h_dt⟩ := Rlam_interior_c21_box hL1 hLa (by linarith) haR hR1
      hs₀ (by linarith) ht₁ hr₀ hs₀r₀ hlam hη fp.g_eff_meas hCh hh
    refine ⟨a₁, a₂, t₁, t₂, r₀, ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩, ?_, ?_, hW_cont⟩
    · exact (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans
        ((Set.prod_mono (Icc_subset_Icc hLa.le haR.le) (Icc_subset_Icc hs₀.le ht₁.le)).trans hbox_sub)
    · intro q hq
      have h_dx_eq : (fun x => dx fp.u x q.2) = fun x => affineLiftDx P x q.2 + Plam lam g x q.2 := by
        funext x; rw [fp.u_dx x q.2, fp.p_fixed x q.2]
      have h_aff_dx : HasDerivAt (fun x => affineLiftDx P x q.2) 0 q.1 := by
        simpa [affineLiftDx] using hasDerivAt_const q.1 ((P.up q.2 - P.um q.2) / 2)
      have h_dxx_q : HasDerivAt (fun x => dx fp.u x q.2) (Z2Limit r₀ lam g q.1 q.2) q.1 := by
        rw [h_dx_eq]
        convert h_aff_dx.add (h_dxx q hq) using 1
        ring
      have h_dxx_val : dxx fp.u q.1 q.2 = Z2Limit r₀ lam g q.1 q.2 := h_dxx_q.deriv
      have h_u_eq : (fun t => fp.u q.1 t) = fun t => affineLift P q.1 t + Rlam lam g q.1 t := by
        funext t; rw [fp.u_eq q.1 t, fp.z_eq]
      have h_dt_q : HasDerivAt (fun t => fp.u q.1 t)
          (affineLiftDt P q.1 q.2 + g q.1 q.2 + Z2Limit r₀ lam g q.1 q.2 - lam * fp.z q.1 q.2) q.2 := by
        rw [h_u_eq]
        have h1 := affineLift_hasDerivAt_t hdata.toLinMeasData q.1 q.2
        have h2 := h_dt q hq
        rw [← fp.z_eq] at h2
        convert h1.add h2 using 1; ring
      have h_dt_val : dt fp.u q.1 q.2 =
          affineLiftDt P q.1 q.2 + g q.1 q.2 + Z2Limit r₀ lam g q.1 q.2 - lam * fp.z q.1 q.2 :=
        h_dt_q.deriv
      exact ⟨h_dxx_val, h_dt_val, h_dxx_val ▸ h_dxx_q, h_dt_val ▸ h_dt_q⟩
  have h_sp : SpatialC1On fp.u S :=
    { continuous := fp.u_spatial.continuous.mono hS_sub
      has_dx := fun p hp => fp.u_spatial.has_dx p (hS_sub hp)
      continuous_dx := fp.u_spatial.continuous_dx.mono hS_sub }
  have h_dxx_all : ∀ p ∈ S, HasDerivAt (fun x => dx fp.u x p.2) (dxx fp.u p.1 p.2) p.1 := by
    intro p hp
    obtain ⟨a₁, a₂, t₁, t₂, r₀, hp_box, _, hbox, _⟩ := h_local_box p hp
    exact (hbox p hp_box).2.2.1
  have h_dt_all : ∀ p ∈ S, HasDerivAt (fun t => fp.u p.1 t) (dt fp.u p.1 p.2) p.2 := by
    intro p hp
    obtain ⟨a₁, a₂, t₁, t₂, r₀, hp_box, _, hbox, _⟩ := h_local_box p hp
    exact (hbox p hp_box).2.2.2
  have h_cont_dxx : ContinuousOn (fun p : ℝ × ℝ => dxx fp.u p.1 p.2) S := by
    rw [hS_open.continuousOn_iff]
    intro p hp
    obtain ⟨a₁, a₂, t₁, t₂, r₀, hp_box, _, hbox, hW_cont⟩ := h_local_box p hp
    have hW_at : ContinuousAt (Function.uncurry (Z2Limit r₀ lam g)) p :=
      (hW_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).continuousAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_box)
    refine hW_at.congr ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_box] with q hq
    exact (hbox q hq).1.symm
  have h_cont_dt : ContinuousOn (fun p : ℝ × ℝ => dt fp.u p.1 p.2) S := by
    rw [hS_open.continuousOn_iff]
    intro p hp
    have h_side_rect : ∃ L R s₀ s₁, p ∈ Ioo L R ×ˢ Ioo s₀ s₁ ∧
        (Icc L R ×ˢ Icc s₀ s₁ ⊆ leftOpen P.x0 ∨ Icc L R ×ˢ Icc s₀ s₁ ⊆ rightOpen P.x0) := by
      obtain ⟨L, _, _, R, s₀, _, _, s₁, _, hL1, hLa, ha1, ha2, haR, hR1, hs₀, ht1, ht2, ht3, _, _, hbox_sub⟩ :=
        open_nested_box hS_open hS_sub hp
      refine ⟨L, R, s₀, s₁, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      rcases hS_side with hSL | hSR
      · exact Or.inl (hbox_sub.trans hSL)
      · exact Or.inr (hbox_sub.trans hSR)
    obtain ⟨L, R, s₀, s₁, hp_LR, hLR_side⟩ := h_side_rect
    obtain ⟨C_h, hCh, hh⟩ := h_loc L R s₀ s₁ (hp_LR.1.1.le.trans hp_LR.1.2.le)
      (hp_LR.2.1.le.trans hp_LR.2.2.le) hLR_side
    have hg_at : ContinuousAt (Function.uncurry g) p :=
      ((ParabolicHolderOn.continuousOn_uncurry hη.1 ⟨C_h, hCh, hh⟩).mono
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).continuousAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_LR)
    obtain ⟨a₁, a₂, t₁, t₂, r₀, hp_box, _, hbox, hW_cont⟩ := h_local_box p hp
    have hW_at : ContinuousAt (Function.uncurry (Z2Limit r₀ lam g)) p :=
      (hW_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).continuousAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_box)
    have haff_at : ContinuousAt (Function.uncurry (affineLiftDt P)) p :=
      (affineLiftDt_continuous hdata.toLinMeasData).continuousAt
    have hz_at : ContinuousAt (Function.uncurry fp.z) p := by
      have hz_c : Continuous (Function.uncurry fp.z) := by
        have heq : Function.uncurry fp.z = Function.uncurry (Rlam lam g) := by
          funext q; exact fp.z_eq q.1 q.2
        rw [heq]; exact Rlam_continuous hlam fp.g_eff_meas
      exact hz_c.continuousAt
    have h_sum_at : ContinuousAt (fun q : ℝ × ℝ =>
        affineLiftDt P q.1 q.2 + g q.1 q.2 + Z2Limit r₀ lam g q.1 q.2 - lam * fp.z q.1 q.2) p :=
      ((haff_at.add hg_at).add hW_at).sub (continuousAt_const.mul hz_at)
    refine h_sum_at.congr ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_box] with q hq
    exact (hbox q hq).2.1.symm
  refine ⟨⟨h_sp, h_dxx_all, h_dt_all, h_cont_dxx, h_cont_dt⟩, fun p hp => ?_⟩
  obtain ⟨a₁, a₂, t₁, t₂, r₀, hp_box, _, hbox, _⟩ := h_local_box p hp
  rcases hbox p hp_box with ⟨hdxx_p, hdt_p, _, _⟩
  rw [hdt_p, hdxx_p, fp.u_dx p.1 p.2, fp.u_eq p.1 p.2]
  dsimp [g]
  rw [fp.g_eff_eq p.1 p.2]
  dsimp [affineLiftRHS]
  ring

theorem linPeriodic_of_fixedPoint {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (hlam : 0 < lam) (hle : 2 * Bdr ≤ Real.sqrt lam) :
    let fp := solve_fixedPoint hdata.toLinMeasData hlam hle
    LinPeriodic P bm bp hm hp lam fp.u := by
  intro fp
  have hm_res := fixedPoint_side_parabolic_and_pde hdata hlam fp
    (leftOpen_isOpen hdata.geometry) (leftOpen_subset_openStrip hdata.geometry) (Or.inl Subset.rfl)
  have hp_res := fixedPoint_side_parabolic_and_pde hdata hlam fp
    (rightOpen_isOpen hdata.geometry) (rightOpen_subset_openStrip hdata.geometry) (Or.inr Subset.rfl)
  refine ⟨fp.u_continuous, fp.u_periodic, fp.u_spatial, hm_res.1, hp_res.1, ?_, ?_,
    fp.u_boundary_m, fp.u_boundary_p⟩
  · intro p hp
    have h1 := hm_res.2 p hp
    rwa [combinedSide_eq_left hp, combinedSide_eq_left hp] at h1
  · intro p hp
    have h1 := hp_res.2 p hp
    rwa [combinedSide_eq_right hp, combinedSide_eq_right hp] at h1

end Rev129PeriodicTransmission
