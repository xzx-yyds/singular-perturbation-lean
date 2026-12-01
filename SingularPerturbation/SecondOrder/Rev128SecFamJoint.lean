import SingularPerturbation.SecondOrder.Rev128SecPhiLowerFinal

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem exists_posWindow {Φ : ℝ → ℝ → ℝ} (hΦ : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2))
    {l r t₀ : ℝ} (hpos : ∀ z ∈ Icc l r, 0 < Φ z t₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, |t - t₀| < ρ → ∀ z ∈ Icc l r, 0 < Φ z t := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < Φ p.1 p.2} := isOpen_lt continuous_const hΦ
  have hK : IsCompact (Icc l r ×ˢ ({t₀} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hsub : Icc l r ×ˢ ({t₀} : Set ℝ) ⊆ {p : ℝ × ℝ | 0 < Φ p.1 p.2} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    exact hpos z hz
  obtain ⟨δ, hδpos, hδ⟩ := hK.exists_cthickening_subset_open hopen hsub
  refine ⟨δ, hδpos, fun t ht z hz => ?_⟩
  exact hδ (Metric.mem_cthickening_of_dist_le (z, t) (z, t₀) δ _
    ⟨hz, mem_singleton t₀⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (t - t₀))]
      exact ht.le))
theorem continuousAt_primitive_param_of_continuousOn {f : ℝ → ℝ → ℝ} {a lo hi tl th u₀ t₀ : ℝ}
    (ha : a ∈ Icc lo hi) (hulo : lo < u₀) (huhi : u₀ < hi) (htlo : tl < t₀) (hthi : t₀ < th)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc lo hi ×ˢ Icc tl th)) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ z in a..p.1, f z p.2) (u₀, t₀) := by
  set F : ℝ × ℝ → ℝ := fun p => f p.1 p.2 with hF
  have hFc : ContinuousOn F (Icc lo hi ×ˢ Icc tl th) := hf
  have hK : IsCompact (Icc lo hi ×ˢ Icc tl th) := isCompact_Icc.prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous hFc
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have hM1 : (0 : ℝ) < max M 0 + 1 := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hA1 : (0 : ℝ) < 1 + |u₀ - a| := by positivity
  obtain ⟨η, hηpos, hη⟩ := hUC (ε / 4 / (1 + |u₀ - a|)) (by positivity)
  set δ : ℝ := min (min (min η (ε / 4 / (max M 0 + 1))) (min (u₀ - lo) (hi - u₀)))
    (min (t₀ - tl) (th - t₀)) with hδdef
  have hδ1 : δ ≤ η := by
    rw [hδdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδM : δ ≤ ε / 4 / (max M 0 + 1) := by
    rw [hδdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδu₁ : δ ≤ u₀ - lo := by
    rw [hδdef]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδu₂ : δ ≤ hi - u₀ := by
    rw [hδdef]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδt₁ : δ ≤ t₀ - tl := by
    rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδt₂ : δ ≤ th - t₀ := by
    rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (lt_min hηpos (by positivity))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδpos, ?_⟩
  rintro ⟨s, t⟩ hdist
  have hdist1 : |s - u₀| ≤ dist (s, t) (u₀, t₀) := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inl le_rfl
  have hdist2 : |t - t₀| ≤ dist (s, t) (u₀, t₀) := by
    simp only [Prod.dist_eq, Real.dist_eq, le_max_iff]; exact Or.inr le_rfl
  have hsδ : |s - u₀| < δ := lt_of_le_of_lt hdist1 hdist
  have htδ : |t - t₀| < δ := lt_of_le_of_lt hdist2 hdist
  have hsI : s ∈ Icc lo hi := by
    rw [abs_lt] at hsδ
    exact ⟨by linarith [hsδ.1, hδu₁], by linarith [hsδ.2, hδu₂]⟩
  have htcd : t ∈ Icc tl th := by
    rw [abs_lt] at htδ
    exact ⟨by linarith [htδ.1, hδt₁], by linarith [htδ.2, hδt₂]⟩
  have ht0cd : t₀ ∈ Icc tl th := ⟨htlo.le, hthi.le⟩
  have hu0I : u₀ ∈ Icc lo hi := ⟨hulo.le, huhi.le⟩
  have hcont1 : ContinuousOn (fun z => f z t) (Icc lo hi) := by
    have := hFc.comp (f := fun z : ℝ => (z, t))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, htcd⟩)
    simpa only [Function.comp_def, hF] using this
  have hcont0 : ContinuousOn (fun z => f z t₀) (Icc lo hi) := by
    have := hFc.comp (f := fun z : ℝ => (z, t₀))
      (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, ht0cd⟩)
    simpa only [Function.comp_def, hF] using this
  have hsub01 : uIcc a u₀ ⊆ Icc lo hi := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hu0I.2⟩
    · exact ⟨hu0I.1.trans h1, h2.trans ha.2⟩
  have hsub1s : uIcc u₀ s ⊆ Icc lo hi := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hu0I.1.trans h1, h2.trans hsI.2⟩
    · exact ⟨hsI.1.trans h1, h2.trans hu0I.2⟩
  have hint1 : IntervalIntegrable (fun z => f z t) volume a u₀ :=
    (hcont1.mono hsub01).intervalIntegrable
  have hint2 : IntervalIntegrable (fun z => f z t) volume u₀ s :=
    (hcont1.mono hsub1s).intervalIntegrable
  have hint0 : IntervalIntegrable (fun z => f z t₀) volume a u₀ :=
    (hcont0.mono hsub01).intervalIntegrable
  have hmemS : ∀ z ∈ uIoc u₀ s, z ∈ Icc lo hi := by
    intro z hz
    rw [mem_uIoc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hu0I.1.trans h1.le, h2.trans hsI.2⟩
    · exact ⟨hsI.1.trans h1.le, h2.trans hu0I.2⟩
  have hmemV : ∀ z ∈ uIoc a u₀, z ∈ Icc lo hi := by
    intro z hz
    rw [mem_uIoc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1.le, h2.trans hu0I.2⟩
    · exact ⟨hu0I.1.trans h1.le, h2.trans ha.2⟩
  have hslant : ‖∫ z in u₀..s, f z t‖ ≤ max M 0 * |s - u₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀) (b := s)
      (f := fun z => f z t) (fun z hz => ?_)
    have hb : ‖F (z, t)‖ ≤ M := hM (z, t) ⟨hmemS z hz, htcd⟩
    rw [hF] at hb
    exact hb.trans (le_max_left _ _)
  have hvert : ‖∫ z in a..u₀, (f z t - f z t₀)‖
      ≤ ε / 4 / (1 + |u₀ - a|) * |u₀ - a| := by
    have hCmaj : ∀ z ∈ uIoc a u₀, ‖f z t - f z t₀‖ ≤ ε / 4 / (1 + |u₀ - a|) := by
      intro z hz
      have hzI : z ∈ Icc lo hi := hmemV z hz
      have hd' : dist (z, t) (z, t₀) < η := by
        rw [dist_prod_same_left, Real.dist_eq]
        exact lt_of_lt_of_le htδ hδ1
      exact le_of_lt (by
        simpa only [Real.dist_eq, Real.norm_eq_abs, hF] using
          hη (z, t) ⟨hzI, htcd⟩ (z, t₀) ⟨hzI, ht0cd⟩ hd')
    simpa only [sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := u₀)
        (f := fun z => f z t - f z t₀) hCmaj
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := a) (b := u₀) (c := s) hint1 hint2
  have hsub_int := intervalIntegral.integral_sub hint1 hint0
  have hsplit1 : (∫ z in a..s, f z t) - (∫ z in a..u₀, f z t)
      = ∫ z in u₀..s, f z t := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact hadj.symm
  have hsplit2 : (∫ z in a..u₀, f z t) - (∫ z in a..u₀, f z t₀)
      = ∫ z in a..u₀, (f z t - f z t₀) := hsub_int.symm
  have hkey : (∫ z in a..s, f z t) - (∫ z in a..u₀, f z t₀)
      = (∫ z in u₀..s, f z t) + (∫ z in a..u₀, (f z t - f z t₀)) := by
    rw [← hsplit1, ← hsplit2]; ring
  have hb1 : ‖∫ z in u₀..s, f z t‖ ≤ ε / 4 := by
    have h4 : max M 0 * |s - u₀| ≤ (max M 0 + 1) * (ε / 4 / (max M 0 + 1)) := by
      have h5 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
      have h6 : |s - u₀| ≤ δ := hsδ.le
      nlinarith [hM1.le, h6, hδM, abs_nonneg (s - u₀)]
    have h5 : (max M 0 + 1) * (ε / 4 / (max M 0 + 1)) = ε / 4 := by
      field_simp
    exact hslant.trans (h4.trans h5.le)
  have hb2 : ‖∫ z in a..u₀, (f z t - f z t₀)‖ ≤ ε / 4 := by
    have h3 : ε / 4 / (1 + |u₀ - a|) * |u₀ - a|
        ≤ ε / 4 / (1 + |u₀ - a|) * (1 + |u₀ - a|) := by
      refine mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u₀ - a)]) (by positivity)
    have h4 : ε / 4 / (1 + |u₀ - a|) * (1 + |u₀ - a|) = ε / 4 := by
      field_simp
    exact hvert.trans (h3.trans_eq h4)
  rw [Real.dist_eq, hkey]
  calc |(∫ z in u₀..s, f z t) + ∫ z in a..u₀, f z t - f z t₀|
      ≤ ‖∫ z in u₀..s, f z t‖ + ‖∫ z in a..u₀, (f z t - f z t₀)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (∫ z in u₀..s, f z t) (∫ z in a..u₀, (f z t - f z t₀))
    _ ≤ ε / 4 + ε / 4 := add_le_add hb1 hb2
    _ = ε / 2 := by ring
    _ < ε := by linarith
theorem continuousAt_famPsi_joint {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {b l r u₀ t₀ : ℝ}
    (hΦ : Continuous (fun z : ℝ × ℝ => Diplom.FF (A z.2) (φ z.2) z.1))
    (hpm : Continuous pm)
    (hwin : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Icc l r, 0 < Diplom.FF (A t) (φ t) z)
    (hlb : l < b) (hbr : b < r) (hlu : l < u₀) (hur : u₀ < r)
    (hpmwin : ∀ᶠ t in 𝓝 t₀, pm t ∈ Ioo l r) :
    ContinuousAt (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) (u₀, t₀) := by
  obtain ⟨ρw, hρwpos, hρw⟩ := Metric.eventually_nhds_iff.mp hwin
  obtain ⟨ρp, hρppos, hρp⟩ := Metric.eventually_nhds_iff.mp hpmwin
  set q : ℝ := min ρw ρp / 2 with hqdef
  have hqpos : 0 < q := by rw [hqdef]; positivity
  have hqρw : q < ρw := by
    rw [hqdef]; have := min_le_left ρw ρp; linarith
  have hqρp : q < ρp := by
    rw [hqdef]; have := min_le_right ρw ρp; linarith
  have htwin : ∀ t, |t - t₀| < q → |t - t₀| < ρw ∧ |t - t₀| < ρp :=
    fun t ht => ⟨lt_trans ht hqρw, lt_trans ht hqρp⟩

  have hbox : ContinuousOn (fun p : ℝ × ℝ => (Diplom.FF (A p.2) (φ p.2) p.1)⁻¹)
      (Icc l r ×ˢ Icc (t₀ - q) (t₀ + q)) := by
    refine hΦ.continuousOn.inv₀ ?_
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    have ht' : |t - t₀| < ρw := by
      have h1 : |t - t₀| ≤ q := by
        rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    exact ne_of_gt (hρw (y := t) ht' z hz)

  have hg : ContinuousOn (fun p : ℝ × ℝ => (Diplom.FF (A p.2) (φ p.2) (b + p.1))⁻¹)
      (Icc (l - b) (r - b) ×ˢ Icc (t₀ - q) (t₀ + q)) := by
    refine hbox.comp (f := fun p : ℝ × ℝ => (b + p.1, p.2)) (by fun_prop) ?_
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, ht⟩
  have hpm₀ : pm t₀ ∈ Ioo l r := hρp (y := t₀) (by simpa using hρppos)
  have hP₁ := continuousAt_primitive_param_of_continuousOn
    (f := fun w t => (Diplom.FF (A t) (φ t) (b + w))⁻¹) (a := 0) (lo := l - b) (hi := r - b)
    (tl := t₀ - q) (th := t₀ + q) (u₀ := u₀ - b) (t₀ := t₀)
    ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith) hg
  have hP₂ := continuousAt_primitive_param_of_continuousOn
    (f := fun w t => (Diplom.FF (A t) (φ t) (b + w))⁻¹) (a := 0) (lo := l - b) (hi := r - b)
    (tl := t₀ - q) (th := t₀ + q) (u₀ := pm t₀ - b) (t₀ := t₀)
    ⟨by linarith, by linarith⟩ (by linarith [hpm₀.1]) (by linarith [hpm₀.2])
    (by linarith) (by linarith) hg
  have hcont : ContinuousAt (fun z : ℝ × ℝ =>
      (∫ w in (0:ℝ)..(z.1 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹)
        - (∫ w in (0:ℝ)..(pm z.2 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹)) (u₀, t₀) := by
    refine ContinuousAt.sub ?_ ?_
    · have hmap : ContinuousAt (fun z : ℝ × ℝ => (z.1 - b, z.2)) (u₀, t₀) := by fun_prop
      exact hP₁.comp (x := (u₀, t₀)) (f := fun z : ℝ × ℝ => (z.1 - b, z.2)) hmap
    · have hmap : ContinuousAt (fun z : ℝ × ℝ => (pm z.2 - b, z.2)) (u₀, t₀) := by
        have h1 : ContinuousAt (fun z : ℝ × ℝ => pm z.2 - b) (u₀, t₀) :=
          (hpm.continuousAt.comp continuous_snd.continuousAt).sub continuousAt_const
        exact h1.prodMk continuous_snd.continuousAt
      exact hP₂.comp (x := (u₀, t₀)) (f := fun z : ℝ × ℝ => (pm z.2 - b, z.2)) hmap

  have huin : ∀ x : ℝ, |x - u₀| < min (u₀ - l) (r - u₀) → x ∈ Ioo l r := by
    intro x hx
    rw [abs_lt] at hx
    have h1 : min (u₀ - l) (r - u₀) ≤ u₀ - l := min_le_left _ _
    have h2 : min (u₀ - l) (r - u₀) ≤ r - u₀ := min_le_right _ _
    exact ⟨by linarith [hx.1, h1], by linarith [hx.2, h2]⟩
  have huwin : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, t₀), z.1 ∈ Ioo l r := by
    refine (continuous_fst.continuousAt.tendsto).eventually ?_
    rw [Metric.eventually_nhds_iff]
    exact ⟨min (u₀ - l) (r - u₀), lt_min (by linarith) (by linarith),
      fun x hx => huin x (by simpa [Real.dist_eq] using hx)⟩
  have htwin' : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, t₀), z.2 ∈ Ioo (t₀ - q) (t₀ + q) := by
    refine (continuous_snd.continuousAt.tendsto).eventually ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨q, hqpos, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx
    rw [abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hident : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, t₀),
      famPsi (A z.2) (φ z.2) (pm z.2) z.1
        = (∫ w in (0:ℝ)..(z.1 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹)
          - (∫ w in (0:ℝ)..(pm z.2 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹) := by
    filter_upwards [huwin, htwin'] with z hzu hzt
    have hgc : ContinuousOn (fun x => (Diplom.FF (A z.2) (φ z.2) x)⁻¹) (Icc l r) := by
      have hm : ContinuousOn (fun x : ℝ => (x, z.2)) (Icc l r) := by fun_prop
      have hcomp := hbox.comp hm (fun x hx =>
        ⟨hx, ⟨by linarith [hzt.1], by linarith [hzt.2]⟩⟩)
      simpa only [Function.comp_def] using hcomp
    have hz2q : |z.2 - t₀| < q := by
      rw [abs_lt]; exact ⟨by linarith [hzt.1], by linarith [hzt.2]⟩
    have hpmz : pm z.2 ∈ Ioo l r := hρp (y := z.2) (lt_trans hz2q hqρp)
    have hpmI : pm z.2 ∈ Icc l r := ⟨hpmz.1.le, hpmz.2.le⟩
    have hbI : b ∈ Icc l r := ⟨hlb.le, hbr.le⟩
    have huI : z.1 ∈ Icc l r := ⟨hzu.1.le, hzu.2.le⟩
    have hsub1 : (∫ w in (0:ℝ)..(z.1 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹)
        = ∫ x in b..z.1, (Diplom.FF (A z.2) (φ z.2) x)⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun x => (Diplom.FF (A z.2) (φ z.2) x)⁻¹) (a := (0:ℝ)) (b := z.1 - b) (d := b)
      simpa only [add_zero, show b + (z.1 - b) = z.1 by ring] using hcomp
    have hsub2 : (∫ w in (0:ℝ)..(pm z.2 - b), (Diplom.FF (A z.2) (φ z.2) (b + w))⁻¹)
        = ∫ x in b..pm z.2, (Diplom.FF (A z.2) (φ z.2) x)⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun x => (Diplom.FF (A z.2) (φ z.2) x)⁻¹) (a := (0:ℝ)) (b := pm z.2 - b) (d := b)
      simpa only [add_zero, show b + (pm z.2 - b) = pm z.2 by ring] using hcomp
    have hintb : IntervalIntegrable (fun x => (Diplom.FF (A z.2) (φ z.2) x)⁻¹) volume b z.1 :=
      (hgc.mono (by
        intro x hx
        rw [mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hbI.1.trans h1, h2.trans huI.2⟩
        · exact ⟨huI.1.trans h1, h2.trans hbI.2⟩)).intervalIntegrable
    have hintp : IntervalIntegrable (fun x => (Diplom.FF (A z.2) (φ z.2) x)⁻¹) volume b (pm z.2) :=
      (hgc.mono (by
        intro x hx
        rw [mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hbI.1.trans h1, h2.trans hpmI.2⟩
        · exact ⟨hpmI.1.trans h1, h2.trans hbI.2⟩)).intervalIntegrable
    have hsplit := intervalIntegral.integral_interval_sub_left hintb hintp
    simp only [famPsi]
    rw [hsub1, hsub2, ← hsplit]
  refine hcont.congr ?_
  filter_upwards [hident] with z hz
  exact hz.symm
noncomputable def phiTrace (P : EquationData) (φm φp : Field) : Side → ℝ → ℝ
  | .minus => traceM P φm
  | .plus => fun t => -traceP P φp t
noncomputable def pmTrace (P : EquationData) (φm φp : Field) : Side → ℝ → ℝ
  | .minus => traceP P φp
  | .plus => fun t => -traceM P φm t
noncomputable def famCoeff (P : EquationData) : Side → ℝ → ℝ → ℝ
  | .minus => fun t => sideCoeff P .minus t
  | .plus => fun t => reflCoeff (sideCoeff P .plus t)
theorem famCore_side (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    FamCore (famCoeff P side t) (phiTrace P φm φp side t) (pmTrace P φm φp side t) := by
  cases side
  · simpa only [famCoeff, phiTrace, pmTrace, traceM, traceP] using famCoreM i t
  · simpa only [famCoeff, phiTrace, pmTrace, traceM, traceP] using famCoreP i t
theorem continuous_phiTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (phiTrace P φm φp side) := by
  cases side
  · have h : phiTrace P φm φp .minus = traceOut P φm φp .minus := by
      funext t; exact traceM_eq t
    rw [h]; exact continuous_trace i .minus
  · have h : phiTrace P φm φp .plus = fun t => -(traceOut P φm φp .plus t) := by
      funext t; simp only [phiTrace, traceP, traceOut]
    rw [h]; exact (continuous_trace i .plus).neg
theorem continuous_pmTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (pmTrace P φm φp side) := by
  cases side
  · have h : pmTrace P φm φp .minus = traceOut P φm φp .plus := by
      funext t; exact traceP_eq t
    rw [h]; exact continuous_trace i .plus
  · have h : pmTrace P φm φp .plus = fun t => -(traceOut P φm φp .minus t) := by
      funext t; simp only [pmTrace, traceM, traceOut]
    rw [h]; exact (continuous_trace i .minus).neg
theorem continuous_PhiTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (fun z : ℝ × ℝ => Diplom.FF (famCoeff P side z.2) (phiTrace P φm φp side z.2) z.1) := by
  cases side
  · have h : (fun z : ℝ × ℝ => Diplom.FF (famCoeff P .minus z.2) (phiTrace P φm φp .minus z.2) z.1)
        = (fun z : ℝ × ℝ => Diplom.FF (sideCoeff P .minus z.2) (traceOut P φm φp .minus z.2) z.1) := by
      funext z; simp only [famCoeff, phiTrace, traceM, traceOut]
    rw [h]; exact continuous_phi_joint i .minus
  · have h := continuous_phi_joint i .plus
    have hmap : Continuous (fun z : ℝ × ℝ => (-z.1, z.2)) := by fun_prop
    have hcomp := h.comp hmap
    refine hcomp.congr (fun z => ?_)
    simp only [Function.comp_def, famCoeff, phiTrace, traceP, traceOut]
    exact (FF_reflCoeff (sideCoeff P .plus z.2) (traceP P φp z.2) z.1).symm
theorem id_pos_of_beyond {Φ : ℝ → ℝ} (hcont : Continuous Φ) {pm : ℝ} (hpos : 0 < Φ pm) :
    ∃ q : ℝ, 0 < q ∧ ∀ z, |z - pm| < q → 0 < Φ z := by
  have h : ∀ᶠ z in 𝓝 pm, 0 < Φ z :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hpos)
  obtain ⟨q, hqpos, hq⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨q, hqpos, fun z hz => hq (by simpa [Real.dist_eq] using hz)⟩
theorem continuousAt_famPsi_side (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u₀ t₀ : ℝ} (hlo : phiTrace P φm φp side t₀ < u₀)
    (hhi : u₀ ≤ pmTrace P φm φp side t₀) :
    ContinuousAt (fun z : ℝ × ℝ => famPsi (famCoeff P side z.2) (phiTrace P φm φp side z.2)
      (pmTrace P φm φp side z.2) z.1) (u₀, t₀) := by
  set A : ℝ → ℝ := famCoeff P side t₀ with hAdef
  set φ : ℝ := phiTrace P φm φp side t₀ with hφdef
  set pm : ℝ := pmTrace P φm φp side t₀ with hpmdef
  have hcore : FamCore A φ pm := by
    simpa only [hAdef, hφdef, hpmdef] using famCore_side i side t₀
  have hlt : φ < pm := hcore.lt
  have hpospm : 0 < Diplom.FF A φ pm := hcore.pos pm ⟨hlt, le_rfl⟩
  obtain ⟨q₂, hq₂pos, hq₂⟩ := id_pos_of_beyond hcore.phi_cont hpospm
  set b : ℝ := (φ + pm) / 2 with hbdef
  have hbφ : φ < b := by rw [hbdef]; linarith
  have hbpm : b < pm := by rw [hbdef]; linarith
  set q : ℝ := min (min ((b - φ) / 2) ((u₀ - φ) / 2)) (q₂ / 2) with hqdef
  have hqpos : 0 < q := by
    rw [hqdef]
    exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hqb : q ≤ (b - φ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hqu : q ≤ (u₀ - φ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hqq₂ : q ≤ q₂ / 2 := min_le_right _ _
  set l : ℝ := φ + q with hldef
  set r : ℝ := pm + q with hrdef
  have hlφ : φ < l := by rw [hldef]; linarith
  have hlr : l < r := by rw [hldef, hrdef]; linarith
  have hlb : l < b := by rw [hldef]; linarith [hbdef]
  have hbr : b < r := by rw [hrdef]; linarith
  have hlu : l < u₀ := by rw [hldef]; linarith
  have hur : u₀ < r := by rw [hrdef]; linarith
  have hposbox : ∀ z ∈ Icc l r, 0 < Diplom.FF A φ z := by
    intro z hz
    rcases le_or_gt z pm with hzle | hzgt
    · exact hcore.pos z ⟨by linarith [hz.1, hlφ], hzle⟩
    · have hzd : |z - pm| < q₂ := by
        have h2 : 0 < z - pm := by linarith
        have h3 : z - pm ≤ q := by
          have : z ≤ pm + q := by rw [← hrdef]; exact hz.2
          linarith
        rw [abs_of_pos h2]; linarith [hqq₂]
      exact hq₂ z hzd
  have hwin : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Icc l r,
      0 < Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) z := by
    obtain ⟨ρ, hρpos, hρ⟩ := exists_posWindow
      (Φ := fun z t => Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) z)
      (continuous_PhiTrace i side) (l := l) (r := r) (t₀ := t₀) (by
        intro z hz
        have h := hposbox z hz
        simpa only [← hAdef, ← hφdef] using h)
    filter_upwards [Metric.ball_mem_nhds t₀ hρpos] with t ht
    exact hρ (t := t) (by simpa [Real.dist_eq] using ht)
  have hpmwin : ∀ᶠ t in 𝓝 t₀, pmTrace P φm φp side t ∈ Ioo l r := by
    have hmem : pm ∈ Ioo l r := ⟨by linarith, by linarith⟩
    have h1 : ∀ᶠ t in 𝓝 t₀, l < pmTrace P φm φp side t :=
      (continuous_pmTrace i side).continuousAt.eventually (Ioi_mem_nhds hmem.1)
    have h2 : ∀ᶠ t in 𝓝 t₀, pmTrace P φm φp side t < r :=
      (continuous_pmTrace i side).continuousAt.eventually (Iio_mem_nhds hmem.2)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  exact continuousAt_famPsi_joint (A := famCoeff P side) (φ := phiTrace P φm φp side)
    (pm := pmTrace P φm φp side) (b := b) (l := l) (r := r) (u₀ := u₀) (t₀ := t₀)
    (continuous_PhiTrace i side) (continuous_pmTrace i side) hwin hlb hbr hlu hur hpmwin
theorem continuousOn_famPsi_side (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContinuousOn (fun z : ℝ × ℝ => famPsi (famCoeff P side z.2) (phiTrace P φm φp side z.2)
      (pmTrace P φm φp side z.2) z.1)
      {z : ℝ × ℝ | phiTrace P φm φp side z.2 < z.1 ∧ z.1 < pmTrace P φm φp side z.2} := by
  rintro ⟨u, t⟩ ⟨h1, h2⟩
  exact (continuousAt_famPsi_side i side h1 h2.le).continuousWithinAt
theorem isOpen_traceWindow (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    IsOpen {z : ℝ × ℝ | phiTrace P φm φp side z.2 < z.1 ∧ z.1 < pmTrace P φm φp side z.2} := by
  have h1 : Continuous (fun z : ℝ × ℝ => phiTrace P φm φp side z.2) :=
    (continuous_phiTrace i side).comp continuous_snd
  have h2 : Continuous (fun z : ℝ × ℝ => pmTrace P φm φp side z.2) :=
    (continuous_pmTrace i side).comp continuous_snd
  exact (isOpen_lt h1 continuous_fst).inter (isOpen_lt continuous_fst h2)
theorem continuousAt_famPsi_side' (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u t : ℝ} (h1 : phiTrace P φm φp side t < u) (h2 : u < pmTrace P φm φp side t) :
    ContinuousAt (fun z : ℝ × ℝ => famPsi (famCoeff P side z.2) (phiTrace P φm φp side z.2)
      (pmTrace P φm φp side z.2) z.1) (u, t) :=
  (continuousOn_famPsi_side i side).continuousAt
    ((isOpen_traceWindow i side).mem_nhds ⟨h1, h2⟩)
theorem continuousAt_famInv_param {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {t₀ y₀ : ℝ}
    (hcore : ∀ t, FamCore (A t) (φ t) (pm t))
    (hφ : Continuous φ) (hpm : Continuous pm)
    (hΨ : ∀ u, φ t₀ < u → u < pm t₀ →
      ContinuousAt (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) (u, t₀))
    (hy₀ : y₀ < 0) :
    ContinuousAt (fun z : ℝ × ℝ => famInv (A z.2) (φ z.2) (pm z.2) z.1) (y₀, t₀) := by
  set u₀ : ℝ := famInv (A t₀) (φ t₀) (pm t₀) y₀ with hu₀def
  have hc := hcore t₀
  have hu : u₀ ∈ Ioc (φ t₀) (pm t₀) := by
    rw [hu₀def]; exact hc.famInv_mem hy₀.le
  have hΨu₀ : famPsi (A t₀) (φ t₀) (pm t₀) u₀ = y₀ := by
    rw [hu₀def]; exact hc.famPsi_famInv hy₀.le
  have hu_lt : u₀ < pm t₀ := by
    rcases eq_or_lt_of_le hu.2 with hpm | hlt
    · rw [hpm, FamCore.famPsi_self] at hΨu₀
      linarith
    · exact hlt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨e, hepos, hele, hue, hpe⟩ :
      ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ (u₀ - φ t₀) / 2 ∧ e ≤ (pm t₀ - u₀) / 2 :=
    ⟨min (min ε ((u₀ - φ t₀) / 2)) ((pm t₀ - u₀) / 2),
      lt_min (lt_min hε (by linarith [hu.1])) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hlo : φ t₀ < u₀ - e := by linarith
  have hhi : u₀ + e < pm t₀ := by linarith
  have hlo₂ : u₀ - e ∈ Ioc (φ t₀) (pm t₀) := ⟨hlo, by linarith [hu.2]⟩
  have hhi₂ : u₀ + e ∈ Ioc (φ t₀) (pm t₀) := ⟨by linarith [hu.1], hhi.le⟩
  have hb₁ : famPsi (A t₀) (φ t₀) (pm t₀) (u₀ - e) < y₀ := by
    have hm := hc.famPsi_strictMonoOn hlo₂ ⟨hu.1, hu.2⟩ (by linarith)
    rwa [hΨu₀] at hm
  have hb₂ : y₀ < famPsi (A t₀) (φ t₀) (pm t₀) (u₀ + e) := by
    have hm := hc.famPsi_strictMonoOn ⟨hu.1, hu.2⟩ hhi₂ (by linarith)
    rwa [hΨu₀] at hm

  have htend : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 (y₀, t₀)) (𝓝 t₀) :=
    (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2)).continuousAt
  have hfend : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 (y₀, t₀)) (𝓝 y₀) :=
    (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1)).continuousAt
  have hwin₁ : ∀ᶠ t in 𝓝 t₀, famPsi (A t) (φ t) (pm t) (u₀ - e) < y₀ - (y₀ - famPsi (A t₀) (φ t₀) (pm t₀) (u₀ - e)) / 2 := by
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 ((u₀ - e), t₀),
        famPsi (A p.2) (φ p.2) (pm p.2) p.1
          < y₀ - (y₀ - famPsi (A t₀) (φ t₀) (pm t₀) (u₀ - e)) / 2 :=
      (hΨ (u₀ - e) hlo (by linarith)).eventually (Iio_mem_nhds (by linarith))
    exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hev
  have hwin₂ : ∀ᶠ t in 𝓝 t₀, y₀ + (famPsi (A t₀) (φ t₀) (pm t₀) (u₀ + e) - y₀) / 2 < famPsi (A t) (φ t) (pm t) (u₀ + e) := by
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 ((u₀ + e), t₀),
        y₀ + (famPsi (A t₀) (φ t₀) (pm t₀) (u₀ + e) - y₀) / 2 < famPsi (A p.2) (φ p.2) (pm p.2) p.1 :=
      (hΨ (u₀ + e) (by linarith [hu.1]) (by linarith [hu_lt])).eventually
        (Ioi_mem_nhds (by linarith))
    exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hev
  have hφwin : ∀ᶠ t in 𝓝 t₀, φ t < u₀ - e :=
    hφ.continuousAt.eventually (Iio_mem_nhds hlo)
  have hpmwin : ∀ᶠ t in 𝓝 t₀, u₀ + e < pm t :=
    hpm.continuousAt.eventually (Ioi_mem_nhds hhi)
  set g₁ : ℝ := y₀ - famPsi (A t₀) (φ t₀) (pm t₀) (u₀ - e) with hg₁def
  set g₂ : ℝ := famPsi (A t₀) (φ t₀) (pm t₀) (u₀ + e) - y₀ with hg₂def
  have hg₁pos : 0 < g₁ := by rw [hg₁def]; linarith
  have hg₂pos : 0 < g₂ := by rw [hg₂def]; linarith
  have hbig : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀),
      (famPsi (A z.2) (φ z.2) (pm z.2) (u₀ - e) < z.1 ∧
        z.1 < famPsi (A z.2) (φ z.2) (pm z.2) (u₀ + e) ∧
        φ z.2 < u₀ - e ∧ u₀ + e < pm z.2 ∧ z.1 < 0) := by
    have hA : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀), famPsi (A z.2) (φ z.2) (pm z.2) (u₀ - e) < z.1 := by
      filter_upwards [htend.eventually hwin₁,
        hfend.eventually (Ioi_mem_nhds (by rw [hg₁def]; linarith : y₀ - g₁ / 2 < y₀))]
        with z hz1 hz2
      rw [hg₁def] at hz1
      exact lt_trans hz1 hz2
    have hB : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀), z.1 < famPsi (A z.2) (φ z.2) (pm z.2) (u₀ + e) := by
      filter_upwards [htend.eventually hwin₂,
        hfend.eventually (Iio_mem_nhds (by rw [hg₂def]; linarith : y₀ < y₀ + g₂ / 2))]
        with z hz1 hz2
      rw [hg₂def] at hz1
      exact lt_trans hz2 hz1
    have hC : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀), φ z.2 < u₀ - e := htend.eventually hφwin
    have hD : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀), u₀ + e < pm z.2 := htend.eventually hpmwin
    have hE : ∀ᶠ z : ℝ × ℝ in 𝓝 (y₀, t₀), z.1 < 0 := hfend.eventually (Iio_mem_nhds hy₀)
    filter_upwards [hA, hB, hC, hD, hE] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hbig
  refine ⟨δ₀, hδ₀pos, ?_⟩
  intro z hz
  have hz₀ : dist z (y₀, t₀) < δ₀ := hz
  obtain ⟨h1, h2, h3, h4, h5⟩ := hδ₀ hz₀
  have hIic : z.1 ∈ Iic (0:ℝ) := h5.le
  have hzu : famInv (A z.2) (φ z.2) (pm z.2) z.1 ∈ Ioc (φ z.2) (pm z.2) :=
    (hcore z.2).famInv_mem hIic
  have hΨz : famPsi (A z.2) (φ z.2) (pm z.2)
      (famInv (A z.2) (φ z.2) (pm z.2) z.1) = z.1 := (hcore z.2).famPsi_famInv hIic
  have hm₁ : u₀ - e ∈ Ioc (φ z.2) (pm z.2) := ⟨h3, (by linarith [h4])⟩
  have hm₂ : u₀ + e ∈ Ioc (φ z.2) (pm z.2) := ⟨by linarith [h3], h4.le⟩
  have hupper : famInv (A z.2) (φ z.2) (pm z.2) z.1 < u₀ + e := by
    by_contra hcon
    have hle : u₀ + e ≤ famInv (A z.2) (φ z.2) (pm z.2) z.1 := le_of_not_gt hcon
    have hm := (hcore z.2).famPsi_strictMonoOn.monotoneOn hm₂ hzu hle
    rw [hΨz] at hm
    linarith
  have hlower : u₀ - e < famInv (A z.2) (φ z.2) (pm z.2) z.1 := by
    by_contra hcon
    have hle : famInv (A z.2) (φ z.2) (pm z.2) z.1 ≤ u₀ - e := le_of_not_gt hcon
    have hm := (hcore z.2).famPsi_strictMonoOn.monotoneOn hzu hm₁ hle
    rw [hΨz] at hm
    linarith
  have h3' : |famInv (A z.2) (φ z.2) (pm z.2) z.1 - u₀| < e := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h4' : |famInv (A z.2) (φ z.2) (pm z.2) z.1 - u₀| < ε := by linarith
  have hgoal : famInv (A t₀) (φ t₀) (pm t₀) y₀ = u₀ := hu₀def.symm
  rw [Real.dist_eq, hgoal]
  exact h4'
theorem continuousAt_famQ0_joint {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ}
    (hcore : ∀ t, FamCore (A t) (φ t) (pm t))
    (hφ : Continuous φ) (hpm : Continuous pm)
    (hΨ : ∀ t₀ u, φ t₀ < u → u < pm t₀ →
      ContinuousAt (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) (u, t₀))
    {ξ₀ t₀ q₀ : ℝ} (hξ : ξ₀ ≤ 0) (hlo : φ t₀ < q₀) (hhi : q₀ < pm t₀) :
    ContinuousAt (fun z : ℝ × (ℝ × ℝ) => famQ0 (A z.2.1) (φ z.2.1) (pm z.2.1) z.1 z.2.2)
      (ξ₀, (t₀, q₀)) := by
  have hc := hcore t₀
  have hψneg : famPsi (A t₀) (φ t₀) (pm t₀) q₀ < 0 := by
    have hm := hc.famPsi_strictMonoOn ⟨hlo, hhi.le⟩ ⟨hc.lt, le_rfl⟩ hhi
    rwa [FamCore.famPsi_self] at hm
  have hy₀ : ξ₀ + famPsi (A t₀) (φ t₀) (pm t₀) q₀ < 0 := by linarith
  have hinv := continuousAt_famInv_param (A := A) (φ := φ) (pm := pm) hcore hφ hpm
    (fun u h1 h2 => hΨ t₀ u h1 h2) hy₀
  have hmap : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      (z.1 + famPsi (A z.2.1) (φ z.2.1) (pm z.2.1) z.2.2, z.2.1)) (ξ₀, (t₀, q₀)) := by
    refine ContinuousAt.prodMk ?_ ?_
    · refine ContinuousAt.add continuousAt_fst ?_
      have hmap' : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.2.1)) (ξ₀, (t₀, q₀)) := by
        fun_prop
      exact (hΨ t₀ q₀ hlo hhi).comp (x := (ξ₀, (t₀, q₀)))
        (f := fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.2.1)) hmap'
    · fun_prop
  have hcomp := hinv.comp (x := (ξ₀, (t₀, q₀)))
    (f := fun z : ℝ × (ℝ × ℝ) =>
      (z.1 + famPsi (A z.2.1) (φ z.2.1) (pm z.2.1) z.2.2, z.2.1)) hmap
  have hsub : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => φ z.2.1) (ξ₀, (t₀, q₀)) :=
    hφ.continuousAt.comp (by fun_prop)
  have hfin := hcomp.sub hsub
  refine hfin.congr (Filter.Eventually.of_forall (fun z => ?_))
  simp only [Pi.sub_apply, Function.comp_apply, famQ0]
theorem continuousOn_Q0cand_joint_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp .minus z.1 z.2.1 z.2.2)
      (Iic 0 ×ˢ parameterDomain p₀ r) := by
  rintro ⟨ξ, t, p⟩ ⟨hξ, hp⟩
  have htp := htube t p hp
  have hmain := continuousAt_famQ0_joint (A := famCoeff P .minus) (φ := phiTrace P φm φp .minus)
    (pm := pmTrace P φm φp .minus) (famCore_side i .minus) (continuous_phiTrace i .minus)
    (continuous_pmTrace i .minus)
    (fun t₀ u h1 h2 => continuousAt_famPsi_side' i .minus h1 h2) hξ htp.1 htp.2
  exact hmain.continuousWithinAt
theorem continuousOn_Q0cand_joint_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp .plus z.1 z.2.1 z.2.2)
      (Ici 0 ×ˢ parameterDomain p₀ r) := by
  rintro ⟨ξ, t, p⟩ ⟨hξ, hp⟩
  have htp := htube t p hp
  have hφp : phiTrace P φm φp .plus t = -traceP P φp t := rfl
  have hφm : pmTrace P φm φp .plus t = -traceM P φm t := rfl
  have hmain := continuousAt_famQ0_joint (A := famCoeff P .plus) (φ := phiTrace P φm φp .plus)
    (pm := pmTrace P φm φp .plus) (famCore_side i .plus) (continuous_phiTrace i .plus)
    (continuous_pmTrace i .plus)
    (fun t₀ u h1 h2 => continuousAt_famPsi_side' i .plus h1 h2)
    (ξ₀ := -ξ) (t₀ := t) (q₀ := -p) (by
      have hξ' : (0:ℝ) ≤ ξ := hξ
      linarith)
    (by rw [hφp]; linarith [htp.2]) (by rw [hφm]; linarith [htp.1])
  have hmap : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (-z.1, (z.2.1, -z.2.2))) (ξ, (t, p)) := by
    fun_prop
  have hcomp := hmain.comp (x := (ξ, (t, p)))
    (f := fun z : ℝ × (ℝ × ℝ) => (-z.1, (z.2.1, -z.2.2))) hmap
  exact hcomp.neg.continuousWithinAt
theorem continuousOn_Q0cand_joint_side (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  cases side
  · exact continuousOn_Q0cand_joint_minus i htube
  · exact continuousOn_Q0cand_joint_plus i htube
theorem exists_Q0cand_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ side,
      ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
        (layerDomain side ×ˢ parameterDomain p₀ r) := by
  obtain ⟨r, hr, htube⟩ := tube_inside_cand i
  exact ⟨r, hr, fun side => continuousOn_Q0cand_joint_side i htube side⟩
end Rev128SecondOrderBarrier
