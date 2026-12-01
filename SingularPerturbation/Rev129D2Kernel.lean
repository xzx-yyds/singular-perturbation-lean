import SingularPerturbation.Rev129D2Theta

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace Rev129PeriodicTransmission

private theorem integrable_comp_sub_left {g : ℝ → ℝ} (hg : Integrable g) (a : ℝ) :
    Integrable (fun y => g (a - y)) := by
  have h1 : Integrable (fun y => g (-y)) := hg.comp_neg
  have h2 : Integrable (fun y => g (-(y - a))) := h1.comp_sub_right a
  refine h2.congr (Eventually.of_forall fun y => ?_)
  ring_nf

private theorem integral_Icc_sub_left_eq {g : ℝ → ℝ} (_hg : Integrable g) (a : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, g (a - y) = ∫ z in Ico (a - 1 : ℝ) (a + 1), g z := by
  have h_int : ∫ y in Icc (-1 : ℝ) 1, g (a - y) = ∫ y in (-1 : ℝ)..1, g (a - y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_Icc_eq_integral_Ioc
  rw [h_int, intervalIntegral.integral_comp_sub_left g a]
  rw [show a - -1 = a + 1 by ring]
  rw [intervalIntegral.integral_of_le (by linarith : a - 1 ≤ a + 1)]
  exact integral_Ico_eq_integral_Ioc.symm

private theorem integral_Icc_add_right_eq {g : ℝ → ℝ} (_hg : Integrable g) (a : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, g (a + y) = ∫ z in Ico (a - 1 : ℝ) (a + 1), g z := by
  have h_int : ∫ y in Icc (-1 : ℝ) 1, g (a + y) = ∫ y in (-1 : ℝ)..1, g (a + y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_Icc_eq_integral_Ioc
  rw [h_int, intervalIntegral.integral_comp_add_left g a]
  rw [show a + -1 = a - 1 by ring]
  rw [intervalIntegral.integral_of_le (by linarith : a - 1 ≤ a + 1)]
  exact integral_Ico_eq_integral_Ioc.symm

private theorem sum_setIntegral_Ico_four {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    ∑' k : ℤ, ∫ z in Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)), g z = ∫ z : ℝ, g z := by
  let S : ℤ → Set ℝ := fun k => Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ))
  have hSm : ∀ k : ℤ, MeasurableSet (S k) := fun k => measurableSet_Ico
  have hSdisj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith [hz₁.2, hz₂.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith [hz₁.1, hz₂.2]
  have hSuniv : (⋃ k : ℤ, S k) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    let k : ℤ := ⌊(z - (x - 1)) / 4⌋
    refine ⟨k, ?_⟩
    have h1 : (k : ℝ) ≤ (z - (x - 1)) / 4 := Int.floor_le _
    have h2 : (z - (x - 1)) / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have hint_u : IntegrableOn g (⋃ k : ℤ, S k) := by
    rw [hSuniv]
    exact hg.integrableOn
  have h_eq := MeasureTheory.integral_iUnion hSm hSdisj hint_u
  rw [hSuniv, setIntegral_univ] at h_eq
  exact h_eq.symm

theorem tiling_nonneg_integral_le {g : ℝ → ℝ} (hg : Integrable g) (hg_nn : ∀ z, 0 ≤ g z)
    {A B T : Set ℝ} (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hTm : MeasurableSet T)
    (hA_sub : A ⊆ Icc (-1 : ℝ) 1) (hB_sub : B ⊆ Icc (-1 : ℝ) 1) (x : ℝ)
    (hAT : ∀ y ∈ A, x - y ∈ T)
    (hBT1 : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ B, x - y + 4 * (k : ℝ) ∈ T)
    (hBT2 : ∀ k : ℤ, ∀ y ∈ B, x + y + 2 + 4 * (k : ℝ) ∈ T) :
    (∫ y in A, g (x - y)) +
      (∑' k : {k : ℤ // k ≠ 0}, ∫ y in B, g (x - y + 4 * (k : ℝ))) +
      (∑' k : ℤ, ∫ y in B, g (x + y + 2 + 4 * (k : ℝ))) ≤
    ∫ z in T, g z := by
  let gT : ℝ → ℝ := T.indicator g
  have hgT : Integrable gT := hg.indicator hTm
  have hgT_nn : ∀ z, 0 ≤ gT z := fun z => Set.indicator_nonneg (fun _ _ => hg_nn z) z
  have hA_eq : ∫ y in A, g (x - y) ≤ ∫ z in Ico (x - 1) (x + 1), gT z := by
    have h1 : ∫ y in A, g (x - y) = ∫ y in A, gT (x - y) := by
      refine setIntegral_congr_fun hAm fun y hy => ?_
      simp [gT, Set.indicator_of_mem (hAT y hy)]
    have h2 : ∫ y in A, gT (x - y) ≤ ∫ y in Icc (-1 : ℝ) 1, gT (x - y) := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hgT_nn _) hA_sub.eventuallyLE
      exact (integrable_comp_sub_left hgT x).integrableOn
    rw [h1]
    exact h2.trans_eq (integral_Icc_sub_left_eq hgT x)
  have hB1_eq : ∀ k : {k : ℤ // k ≠ 0},
      ∫ y in B, g (x - y + 4 * ((k : ℤ) : ℝ)) ≤
        ∫ z in Ico (x - 1 + 4 * ((k : ℤ) : ℝ)) (x + 1 + 4 * ((k : ℤ) : ℝ)), gT z := by
    intro ⟨k, hk⟩
    have h1 : ∫ y in B, g (x - y + 4 * (k : ℝ)) = ∫ y in B, gT (x + 4 * (k : ℝ) - y) := by
      refine setIntegral_congr_fun hBm fun y hy => ?_
      rw [show x + 4 * (k : ℝ) - y = x - y + 4 * (k : ℝ) by ring]
      simp [gT, Set.indicator_of_mem (hBT1 k hk y hy)]
    have h2 : ∫ y in B, gT (x + 4 * (k : ℝ) - y) ≤
        ∫ y in Icc (-1 : ℝ) 1, gT (x + 4 * (k : ℝ) - y) := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hgT_nn _) hB_sub.eventuallyLE
      exact (integrable_comp_sub_left hgT (x + 4 * (k : ℝ))).integrableOn
    rw [h1]
    refine h2.trans_eq ?_
    rw [integral_Icc_sub_left_eq hgT (x + 4 * (k : ℝ))]
    congr 2; ring
  have hB2_eq : ∀ k : ℤ,
      ∫ y in B, g (x + y + 2 + 4 * (k : ℝ)) ≤
        ∫ z in Ico (x + 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)), gT z := by
    intro k
    have h1 : ∫ y in B, g (x + y + 2 + 4 * (k : ℝ)) = ∫ y in B, gT ((x + 2 + 4 * (k : ℝ)) + y) := by
      refine setIntegral_congr_fun hBm fun y hy => ?_
      rw [show x + 2 + 4 * (k : ℝ) + y = x + y + 2 + 4 * (k : ℝ) by ring]
      simp [gT, Set.indicator_of_mem (hBT2 k y hy)]
    have h2 : ∫ y in B, gT ((x + 2 + 4 * (k : ℝ)) + y) ≤
        ∫ y in Icc (-1 : ℝ) 1, gT ((x + 2 + 4 * (k : ℝ)) + y) := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hgT_nn _) hB_sub.eventuallyLE
      exact (hgT.comp_add_left (x + 2 + 4 * (k : ℝ))).integrableOn
    rw [h1]
    refine h2.trans_eq ?_
    rw [integral_Icc_add_right_eq hgT (x + 2 + 4 * (k : ℝ))]
    congr 2; ring
  let I₁ : ℤ → ℝ := fun k => ∫ z in Ico (x - 1 + 4 * (k : ℝ)) (x + 1 + 4 * (k : ℝ)), gT z
  let I₂ : ℤ → ℝ := fun k => ∫ z in Ico (x + 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)), gT z
  have hI₁_nn : ∀ k : ℤ, 0 ≤ I₁ k := fun k => integral_nonneg (fun z => hgT_nn z)
  have hI₂_nn : ∀ k : ℤ, 0 ≤ I₂ k := fun k => integral_nonneg (fun z => hgT_nn z)
  have hsplit_Ico : ∀ k : ℤ,
      I₁ k + I₂ k = ∫ z in Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)), gT z := by
    intro k
    have h_disj : Disjoint (Ico (x - 1 + 4 * (k : ℝ)) (x + 1 + 4 * (k : ℝ)))
        (Ico (x + 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ))) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      linarith [hz1.2, hz2.1]
    have h_union : Ico (x - 1 + 4 * (k : ℝ)) (x + 1 + 4 * (k : ℝ)) ∪
        Ico (x + 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)) =
        Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)) :=
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    rw [← setIntegral_union h_disj measurableSet_Ico hgT.integrableOn hgT.integrableOn, h_union]
  have hsum_big : Summable (fun k : ℤ => I₁ k + I₂ k) := by
    let S : ℤ → Set ℝ := fun k => Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ))
    have hSm : ∀ k : ℤ, MeasurableSet (S k) := fun k => measurableSet_Ico
    have hSdisj : Pairwise (Function.onFun Disjoint S) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith [hz₁.2, hz₂.1]
      · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith [hz₁.1, hz₂.2]
    refine summable_of_sum_le (c := ∫ z : ℝ, gT z)
      (fun k => add_nonneg (hI₁_nn k) (hI₂_nn k)) fun F => ?_
    have heqF : ∑ k ∈ F, (I₁ k + I₂ k) = ∫ z in (⋃ k ∈ F, S k), gT z := by
      simp_rw [hsplit_Ico]
      exact (integral_biUnion_finset F (fun k _ => hSm k)
        (fun k₁ _ k₂ _ hne => hSdisj hne) (fun k _ => hgT.integrableOn)).symm
    rw [heqF]
    exact setIntegral_le_integral hgT (Eventually.of_forall hgT_nn)
  have hsum1 : Summable I₁ :=
    Summable.of_nonneg_of_le hI₁_nn (fun k => le_add_of_nonneg_right (hI₂_nn k)) hsum_big
  have hsum2 : Summable I₂ :=
    Summable.of_nonneg_of_le hI₂_nn (fun k => le_add_of_nonneg_left (hI₁_nn k)) hsum_big
  have hI₁_0 : I₁ 0 = ∫ z in Ico (x - 1) (x + 1), gT z := by simp [I₁]
  have hI₁_split : I₁ 0 + ∑' k : {k : ℤ // k ≠ 0}, I₁ k = ∑' k : ℤ, I₁ k := by
    have h1 := (hsum1.tsum_subtype_add_tsum_subtype_compl {(0 : ℤ)}).symm
    have h2 : ∑' k : ({(0 : ℤ)} : Set ℤ), I₁ k = I₁ 0 := tsum_singleton 0 I₁
    have h3 : (∑' k : ({(0 : ℤ)}ᶜ : Set ℤ), I₁ k) = ∑' k : {k : ℤ // k ≠ 0}, I₁ k := rfl
    linarith [h1, h2, h3]
  have hsub_sum1 : ∑' k : {k : ℤ // k ≠ 0}, ∫ y in B, g (x - y + 4 * ((k : ℤ) : ℝ)) ≤
      ∑' k : {k : ℤ // k ≠ 0}, I₁ k := by
    have hsum_lhs : Summable (fun k : {k : ℤ // k ≠ 0} =>
        ∫ y in B, g (x - y + 4 * ((k : ℤ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun y => hg_nn _)) hB1_eq
        (hsum1.subtype _)
    exact hsum_lhs.tsum_le_tsum hB1_eq (hsum1.subtype _)
  have hsub_sum2 : ∑' k : ℤ, ∫ y in B, g (x + y + 2 + 4 * (k : ℝ)) ≤ ∑' k : ℤ, I₂ k := by
    have hsum_lhs : Summable (fun k : ℤ => ∫ y in B, g (x + y + 2 + 4 * (k : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun y => hg_nn _)) hB2_eq hsum2
    exact hsum_lhs.tsum_le_tsum hB2_eq hsum2
  have hsum_add : (∑' k : ℤ, I₁ k) + (∑' k : ℤ, I₂ k) = ∫ z : ℝ, gT z := by
    rw [← hsum1.tsum_add hsum2]
    have hcongr : (fun k : ℤ => I₁ k + I₂ k) =
        fun k : ℤ => ∫ z in Ico (x - 1 + 4 * (k : ℝ)) (x + 3 + 4 * (k : ℝ)), gT z :=
      funext hsplit_Ico
    rw [hcongr, sum_setIntegral_Ico_four hgT x]
  have hgT_int : ∫ z : ℝ, gT z = ∫ z in T, g z := integral_indicator hTm
  linarith [hA_eq, hI₁_0, hI₁_split, hsub_sum1, hsub_sum2, hsum_add, hgT_int]

theorem GderivX_integrable_y (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    IntegrableOn (fun y => GderivX m r x y) (Icc (-1 : ℝ) 1) := by
  have hc : Continuous (fun y : ℝ => (r, x, y)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hcont : ContinuousOn ((fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2) ∘
      fun y : ℝ => (r, x, y)) (Icc (-1 : ℝ) 1) :=
    (GderivX_continuousOn m).comp hc.continuousOn (fun y _ => ⟨hr, trivial⟩)
  exact hcont.integrableOn_compact isCompact_Icc

theorem G_integrable_y {r : ℝ} (hr : 0 < r) (x : ℝ) :
    IntegrableOn (fun y => G r x y) (Icc (-1 : ℝ) 1) := by
  refine (GderivX_integrable_y 0 hr x).congr_fun (fun y _ => (G_eq_GderivX_zero hr x y).symm)
    measurableSet_Icc

theorem GderivX_L1_integral_le_set (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ)
    {A T : Set ℝ} (hAm : MeasurableSet A) (hTm : MeasurableSet T) (hA_sub : A ⊆ Icc (-1 : ℝ) 1)
    (hAT : ∀ y ∈ A, x - y ∈ T)
    (hBT1 : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ Icc (-1 : ℝ) 1, x - y + 4 * (k : ℝ) ∈ T)
    (hBT2 : ∀ k : ℤ, ∀ y ∈ Icc (-1 : ℝ) 1, x + y + 2 + 4 * (k : ℝ) ∈ T) :
    ∫ y in A, |GderivX m r x y| ≤ ∫ z in T, |Hderiv m r z| := by
  let B : Set ℝ := Icc (-1 : ℝ) 1
  have hBm : MeasurableSet B := measurableSet_Icc
  have hB_sub : B ⊆ Icc (-1 : ℝ) 1 := Subset.rfl
  obtain ⟨M, hM, hbdM⟩ := Theta4Deriv_compact_bound m (a := r) (b := r) (R := |x| + 3)
    hr le_rfl (by positivity)
  have hF1_bd : ∀ (k : ℤ) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      |Hderiv m r (x - y + 4 * (k : ℝ))| ≤ M k := by
    intro k y hy
    have hxy : x - y ∈ Icc (-(|x| + 3)) (|x| + 3) := by
      have : |x - y| ≤ |x| + 3 := by linarith [abs_sub x y, abs_le.mpr hy]
      exact abs_le.mp this
    simpa only [Real.norm_eq_abs] using hbdM k (r, x - y) ⟨⟨le_rfl, le_rfl⟩, hxy⟩
  have hF2_bd : ∀ (k : ℤ) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      |Hderiv m r (x + y + 2 + 4 * (k : ℝ))| ≤ M k := by
    intro k y hy
    have hxy : x + y + 2 ∈ Icc (-(|x| + 3)) (|x| + 3) := by
      have : |x + y + 2| ≤ |x| + |y| + 2 := by
        calc |x + y + 2| ≤ |x + y| + |2| := abs_add_le _ _
          _ ≤ |x| + |y| + 2 := by linarith [abs_add_le x y, show |(2 : ℝ)| = 2 by norm_num]
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      exact abs_le.mp (by linarith)
    simpa only [Real.norm_eq_abs] using hbdM k (r, x + y + 2) ⟨⟨le_rfl, le_rfl⟩, hxy⟩
  let F1 : {k : ℤ // k ≠ 0} → ℝ → ℝ := fun k y => |Hderiv m r (x - y + 4 * ((k : ℤ) : ℝ))|
  let F2 : ℤ → ℝ → ℝ := fun k y => |Hderiv m r (x + y + 2 + 4 * (k : ℝ))|
  have hF1_cont : ∀ k : {k : ℤ // k ≠ 0}, Continuous (F1 k) := fun k => by
    have hc : Continuous (fun y : ℝ => (r, x - y + 4 * ((k : ℤ) : ℝ))) :=
      continuous_const.prodMk ((continuous_const.sub continuous_id).add continuous_const)
    exact ((Hderiv_continuousOn m).comp_continuous hc (fun y => ⟨hr, trivial⟩)).abs
  have hF2_cont : ∀ k : ℤ, Continuous (F2 k) := fun k => by
    have hc : Continuous (fun y : ℝ => (r, x + y + 2 + 4 * (k : ℝ))) :=
      continuous_const.prodMk (((continuous_const.add continuous_id).add continuous_const).add continuous_const)
    exact ((Hderiv_continuousOn m).comp_continuous hc (fun y => ⟨hr, trivial⟩)).abs
  have hS1_cont : ContinuousOn (fun y => ∑' k : {k : ℤ // k ≠ 0}, F1 k y) (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun k : {k : ℤ // k ≠ 0} => M k.1)
      (fun k => (hF1_cont k).continuousOn) (hM.subtype _) (fun k y hy => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hF1_bd k.1 y hy
  have hS2_cont : ContinuousOn (fun y => ∑' k : ℤ, F2 k y) (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := M) (fun k => (hF2_cont k).continuousOn) hM (fun k y hy => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hF2_bd k y hy
  have h0_cont : ContinuousOn (fun y => |Hderiv m r (x - y)|) (Icc (-1 : ℝ) 1) := by
    have hc : Continuous (fun y : ℝ => (r, x - y)) :=
      continuous_const.prodMk (continuous_const.sub continuous_id)
    exact ((Hderiv_continuousOn m).comp_continuous hc (fun y => ⟨hr, trivial⟩)).abs.continuousOn
  have hRHS_int : IntegrableOn (fun y =>
      |Hderiv m r (x - y)| + (∑' k : {k : ℤ // k ≠ 0}, F1 k y) + (∑' k : ℤ, F2 k y)) A :=
    ((h0_cont.add hS1_cont).add hS2_cont).integrableOn_compact isCompact_Icc |>.mono_set hA_sub
  have hA_int : IntegrableOn (fun y => |GderivX m r x y|) A :=
    ((GderivX_integrable_y m hr x).mono_set hA_sub).abs
  have h_pt : ∀ y ∈ A, |GderivX m r x y| ≤
      |Hderiv m r (x - y)| + (∑' k : {k : ℤ // k ≠ 0}, F1 k y) + (∑' k : ℤ, F2 k y) := by
    intro y hy
    have hyB : y ∈ Icc (-1 : ℝ) 1 := hA_sub hy
    have hbd1 : |Theta4Deriv m r (x - y)| ≤ ∑' k : ℤ, |Hderiv m r (x - y + 4 * (k : ℝ))| := by
      have h1 : Summable (fun k : ℤ => ‖Hderiv m r (x - y + 4 * (k : ℝ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by simpa [Real.norm_eq_abs] using hF1_bd k y hyB) hM
      unfold Theta4Deriv
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1
    have hbd2 : |Theta4Deriv m r (x + y + 2)| ≤ ∑' k : ℤ, F2 k y := by
      have h1 : Summable (fun k : ℤ => ‖Hderiv m r (x + y + 2 + 4 * (k : ℝ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by simpa [Real.norm_eq_abs] using hF2_bd k y hyB) hM
      unfold Theta4Deriv
      simpa only [Real.norm_eq_abs, F2] using norm_tsum_le_tsum_norm h1
    have hsum1_abs : Summable (fun k : ℤ => |Hderiv m r (x - y + 4 * (k : ℝ))|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => hF1_bd k y hyB) hM
    have hsplit1 : ∑' k : ℤ, |Hderiv m r (x - y + 4 * (k : ℝ))| =
        |Hderiv m r (x - y)| + ∑' k : {k : ℤ // k ≠ 0}, F1 k y := by
      have h := (hsum1_abs.tsum_subtype_add_tsum_subtype_compl {(0 : ℤ)}).symm
      have hs : ∑' k : ({(0 : ℤ)} : Set ℤ), |Hderiv m r (x - y + 4 * ((k : ℤ) : ℝ))| =
          |Hderiv m r (x - y)| := by
        simp
      rw [hs] at h
      exact h
    have htri : |GderivX m r x y| ≤ |Theta4Deriv m r (x - y)| + |Theta4Deriv m r (x + y + 2)| :=
      abs_sub _ _
    linarith [htri, hbd1, hbd2, hsplit1]
  have h1 := setIntegral_mono_on hA_int hRHS_int hAm h_pt
  have h0_int : IntegrableOn (fun y => |Hderiv m r (x - y)|) A :=
    (h0_cont.integrableOn_compact isCompact_Icc).mono_set hA_sub
  have hS1_int : IntegrableOn (fun y => ∑' k : {k : ℤ // k ≠ 0}, F1 k y) A :=
    (hS1_cont.integrableOn_compact isCompact_Icc).mono_set hA_sub
  have hS2_int : IntegrableOn (fun y => ∑' k : ℤ, F2 k y) A :=
    (hS2_cont.integrableOn_compact isCompact_Icc).mono_set hA_sub
  have hadd1 := integral_add (h0_int.add hS1_int) hS2_int
  have hadd2 := integral_add h0_int hS1_int
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2] at h1
  have hμA_lt : volume A ≤ volume B := measure_mono hA_sub
  have hvolB : volume B = 2 := by
    rw [Real.volume_Icc]; norm_num
  have hvol_le : (volume.restrict B) univ ≤ 2 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvolB]
  have hF1_int : ∀ k : {k : ℤ // k ≠ 0}, Integrable (F1 k) (volume.restrict B) := fun k =>
    (hF1_cont k).continuousOn.integrableOn_compact isCompact_Icc
  have hF2_int : ∀ k : ℤ, Integrable (F2 k) (volume.restrict B) := fun k =>
    (hF2_cont k).continuousOn.integrableOn_compact isCompact_Icc
  have hF1_sum : Summable (fun k : {k : ℤ // k ≠ 0} => ∫ y in B, ‖F1 k y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => ?_) ((hM.subtype _).mul_left 2)
    have hbd : ∀ y ∈ B, ‖F1 k y‖ ≤ M k.1 := fun y hy => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hF1_bd k.1 y hy
    have hi := setIntegral_mono_on (hF1_int k).norm (continuousOn_const.integrableOn_compact isCompact_Icc)
      hBm hbd
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvolB] at hi
    simpa [ENNReal.toReal_ofNat, mul_comm] using hi
  have hF2_sum : Summable (fun k : ℤ => ∫ y in B, ‖F2 k y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => ?_) (hM.mul_left 2)
    have hbd : ∀ y ∈ B, ‖F2 k y‖ ≤ M k := fun y hy => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hF2_bd k y hy
    have hi := setIntegral_mono_on (hF2_int k).norm (continuousOn_const.integrableOn_compact isCompact_Icc)
      hBm hbd
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvolB] at hi
    simpa [ENNReal.toReal_ofNat, mul_comm] using hi
  have htsum1 : ∫ y in A, (∑' k : {k : ℤ // k ≠ 0}, F1 k y) ≤
      ∑' k : {k : ℤ // k ≠ 0}, ∫ y in B, F1 k y := by
    have hmono : ∫ y in A, (∑' k : {k : ℤ // k ≠ 0}, F1 k y) ≤
        ∫ y in B, (∑' k : {k : ℤ // k ≠ 0}, F1 k y) :=
      setIntegral_mono_set (hS1_cont.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun y => tsum_nonneg fun _ => abs_nonneg _) hA_sub.eventuallyLE
    rw [← integral_tsum_of_summable_integral_norm hF1_int hF1_sum] at hmono
    exact hmono
  have htsum2 : ∫ y in A, (∑' k : ℤ, F2 k y) ≤ ∑' k : ℤ, ∫ y in B, F2 k y := by
    have hmono : ∫ y in A, (∑' k : ℤ, F2 k y) ≤ ∫ y in B, (∑' k : ℤ, F2 k y) :=
      setIntegral_mono_set (hS2_cont.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun y => tsum_nonneg fun _ => abs_nonneg _) hA_sub.eventuallyLE
    rw [← integral_tsum_of_summable_integral_norm hF2_int hF2_sum] at hmono
    exact hmono
  have htile := tiling_nonneg_integral_le (g := fun z => |Hderiv m r z|)
    (Hderiv_integrable m hr).abs (fun _ => abs_nonneg _) hAm hBm hTm hA_sub hB_sub x
    hAT hBT1 hBT2
  linarith [h1, htsum1, htsum2, htile]

theorem GderivX_L1_le (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX m r x y| ≤ Cconst m * r ^ (-(m : ℝ) / 2) := by
  have h1 := GderivX_L1_integral_le_set m hr x measurableSet_Icc MeasurableSet.univ Subset.rfl
    (fun _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _)
  rw [setIntegral_univ] at h1
  exact h1.trans (Hderiv_L1_bound m hr)

theorem G_L1_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |G r x y| ≤ 1 := by
  rw [show (fun y => |G r x y|) = fun y => |GderivX 0 r x y| from
    funext fun y => by rw [G_eq_GderivX_zero hr x y]]
  simpa [Cconst] using GderivX_L1_le 0 hr x

theorem G_dx_L1_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX 1 r x y| ≤ 1 / Real.sqrt (Real.pi * r) := by
  have h := GderivX_L1_le 1 hr x
  refine h.trans_eq ?_
  simp only [Cconst, one_ne_zero, ↓reduceIte, Nat.cast_one]
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul Real.pi_pos.le]
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  field_simp

theorem G_dxx_L1_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX 2 r x y| ≤ 1 / r := by
  have h := GderivX_L1_le 2 hr x
  refine h.trans_eq ?_
  simp only [Cconst, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat]
  rw [show -((2 : ℝ)) / 2 = -1 by ring, Real.rpow_neg_one, one_mul, one_div]

theorem G_drdx_L1_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, |GderivX 3 r x y| ≤ 5 / (2 * Real.sqrt Real.pi * r * Real.sqrt r) := by
  have h := GderivX_L1_le 3 hr x
  refine h.trans_eq ?_
  simp only [Cconst, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat]
  rw [show -((3 : ℝ)) / 2 = -(1 + 1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_add hr,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  field_simp

theorem GderivX_tail_integral_le (m : ℕ) {r d x : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hd_le2 : d ≤ 2) (hx_dist : d ≤ 1 - |x|)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA_sub : A ⊆ Icc (-1 : ℝ) 1)
    (hAd : ∀ y ∈ A, d ≤ |x - y|) :
    ∫ y in A, |GderivX m r x y| ≤
      4 * Real.sqrt Real.pi * Dconst m * r ^ (-(m : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r)) := by
  let T : Set ℝ := {z : ℝ | d ≤ |z|}
  have hTm : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have hx_bd : -1 + d ≤ x ∧ x ≤ 1 - d := by
    have := abs_le.mp (show |x| ≤ 1 - d by linarith)
    exact ⟨by linarith, by linarith⟩
  have h1 := GderivX_L1_integral_le_set m hr x hAm hTm hA_sub hAd ?_ ?_
  · exact h1.trans (Hderiv_tail_bound m hr hd)
  · intro k hk y hy
    have hxy : |x - y| ≤ 2 := by
      have hx1 : |x| ≤ 1 := by linarith [abs_nonneg x]
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      linarith [abs_sub x y]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h4 : |4 * (k : ℝ)| = 4 * |(k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have habs : |4 * (k : ℝ)| ≤ |x - y + 4 * (k : ℝ)| + |x - y| := by
      calc |4 * (k : ℝ)| = |(x - y + 4 * (k : ℝ)) + -(x - y)| := by congr 1; ring
        _ ≤ |x - y + 4 * (k : ℝ)| + |-(x - y)| := abs_add_le _ _
        _ = |x - y + 4 * (k : ℝ)| + |x - y| := by rw [abs_neg]
    show d ≤ |x - y + 4 * (k : ℝ)|
    linarith
  · intro k y hy
    show d ≤ |x + y + 2 + 4 * (k : ℝ)|
    have hlow : d ≤ x + y + 2 := by linarith [hy.1, hx_bd.1]
    have hhigh : x + y + 2 ≤ 4 - d := by linarith [hy.2, hx_bd.2]
    rcases le_or_gt (0 : ℤ) k with hk | hk
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : d ≤ x + y + 2 + 4 * (k : ℝ) := by linarith
      exact this.trans (le_abs_self _)
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have : x + y + 2 + 4 * (k : ℝ) ≤ -d := by linarith
      exact (by linarith : d ≤ -(x + y + 2 + 4 * (k : ℝ))).trans (neg_le_abs _)

end Rev129PeriodicTransmission
