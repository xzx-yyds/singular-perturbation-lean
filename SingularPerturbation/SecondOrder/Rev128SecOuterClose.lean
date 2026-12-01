import SingularPerturbation.SecondOrder.Rev128SecOuterData

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem side_partials_of_contDiffOn_two {D : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hp : D ∈ 𝓝 p) (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 2 (Function.uncurry g) D) :
    HasDerivAt (fun y => g y p.2) (dx g p.1 p.2) p.1 ∧
    HasDerivAt (fun y => dx g y p.2) (dxx g p.1 p.2) p.1 ∧
    HasDerivAt (fun s => g p.1 s) (dt g p.1 p.2) p.2 := by
  have hd : DifferentiableOn ℝ (Function.uncurry g) D := hg.differentiableOn (by norm_num)
  obtain ⟨h1, h2⟩ := DiplomPhysical.Pullback.SideJets.interior_partials (D := D) hp hd
  refine ⟨?_, ?_, ?_⟩
  · have hval : dx g p.1 p.2 =
        DiplomPhysical.Pullback.SideJets.direction D (Function.uncurry g) (1, 0) p := h1.deriv
    rw [hval]
    exact h1
  · have h3 := DiplomPhysical.Pullback.SideJets.interior_second (D := D) hp hu hg
    simpa only [dxx] using h3.differentiableAt.hasDerivAt
  · have hval : dt g p.1 p.2 =
        DiplomPhysical.Pullback.SideJets.direction D (Function.uncurry g) (0, 1) p := h2.deriv
    rw [hval]
    exact h2
theorem slice_second_of_box {A : ℝ → ℝ → ℝ → ℝ → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hA : ContDiffOn ℝ n (full A) (box l r E D)) (hn : (2 : ℕ∞ω) ≤ n)
    {x t : ℝ} (hx : (x, t) ∈ D) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2) (Icc l r ×ˢ Icc 0 E) := by
  have hg : ContDiff ℝ 2 (fun q : ℝ × ℝ => (((q.1, (x, t)), q.2) : BoxPoint)) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk contDiff_snd
  have hm : MapsTo (fun q : ℝ × ℝ => (((q.1, (x, t)), q.2) : BoxPoint))
      (Icc l r ×ˢ Icc (0 : ℝ) E) (box l r E D) := by
    intro q hq
    exact ⟨⟨hq.1, hx⟩, hq.2⟩
  have := (hA.of_le hn).comp hg.contDiffOn hm
  simpa only [Function.comp_def, full] using this
theorem exists_window_in_stateBox {l r φx ux E : ℝ} (hE : 0 < E) (hl : l < φx) (hr : φx < r) :
    ∃ δ > 0, δ ≤ E ∧ ∀ s ∈ Icc (0 : ℝ) δ, φx + s * ux ∈ Ioo l r := by
  set m := min (φx - l) (r - φx) with _hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ φx - l := min_le_left _ _
  have hm2 : m ≤ r - φx := min_le_right _ _
  have hden : (0 : ℝ) < |ux| + 1 := by positivity
  refine ⟨min E (m / (|ux| + 1)), lt_min hE (div_pos hm0 hden), min_le_left _ _, ?_⟩
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  have hsδ : s ≤ min E (m / (|ux| + 1)) := hs.2
  have hδm : s * (|ux| + 1) ≤ m := by
    have h1 : s ≤ m / (|ux| + 1) := le_trans hsδ (min_le_right _ _)
    calc s * (|ux| + 1) ≤ (m / (|ux| + 1)) * (|ux| + 1) :=
          mul_le_mul_of_nonneg_right h1 hden.le
      _ = m := div_mul_cancel₀ _ hden.ne'
  have hbound : |s * ux| ≤ s * (|ux| + 1) := by
    have hle : |ux| ≤ |ux| + 1 := by linarith [abs_nonneg ux]
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left hle hs0
  have habs : |s * ux| < m := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using hm0
    · have hlt : |ux| < |ux| + 1 := by linarith [abs_nonneg ux]
      calc |s * ux| = s * |ux| := by rw [abs_mul, abs_of_nonneg hs0]
        _ < s * (|ux| + 1) := mul_lt_mul_of_pos_left hlt h
        _ ≤ m := hδm
  constructor <;> linarith [neg_abs_le (s * ux), le_abs_self (s * ux)]
theorem dx_add_smul {φ u₁ : ℝ → ℝ → ℝ} {x t s ρ : ℝ} (hρ : 0 < ρ)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y) :
    dx (fun y z => φ y z + s * u₁ y z) x t = dx φ x t + s * dx u₁ x t := by
  have hmem : x ∈ Metric.ball x ρ := by simp [hρ]
  have hy := hφ x (by simpa [Metric.mem_ball, Real.dist_eq] using hmem)
  have hz := hu x (by simpa [Metric.mem_ball, Real.dist_eq] using hmem)
  exact (hy.add (hz.const_mul s)).deriv
theorem dxx_add_smul {φ u₁ : ℝ → ℝ → ℝ} {x t s ρ : ℝ} (hρ : 0 < ρ)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y)
    (hφ2 : HasDerivAt (fun y => dx φ y t) (dxx φ x t) x)
    (hu2 : HasDerivAt (fun y => dx u₁ y t) (dxx u₁ x t) x) :
    dxx (fun y z => φ y z + s * u₁ y z) x t = dxx φ x t + s * dxx u₁ x t := by
  have hnear : (fun y => deriv (fun r => φ r t + s * u₁ r t) y) =ᶠ[𝓝 x]
      (fun y => dx φ y t + s * dx u₁ y t) := by
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
    have hy' : |y - x| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact ((hφ y hy').add ((hu y hy').const_mul s)).deriv
  rw [show dxx (fun y z => φ y z + s * u₁ y z) x t
      = deriv (fun y => dx (fun y z => φ y z + s * u₁ y z) y t) x from rfl]
  rw [show (fun y => dx (fun y z => φ y z + s * u₁ y z) y t)
      = (fun y => deriv (fun r => φ r t + s * u₁ r t) y) from rfl]
  rw [Filter.EventuallyEq.deriv_eq hnear]
  exact (hφ2.add (hu2.const_mul s)).deriv
theorem dt_add_smul {φ u₁ : ℝ → ℝ → ℝ} {x t s : ℝ}
    (hφ : DifferentiableAt ℝ (fun r => φ x r) t)
    (hu : DifferentiableAt ℝ (fun r => u₁ x r) t) :
    dt (fun y z => φ y z + s * u₁ y z) x t = dt φ x t + s * dt u₁ x t :=
  (hφ.hasDerivAt.add (hu.hasDerivAt.const_mul s)).deriv
theorem residualCurve_affine {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u₁ : ℝ → ℝ → ℝ} {x t s ρ : ℝ}
    (hρ : 0 < ρ)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y)
    (hφ2 : HasDerivAt (fun y => dx φ y t) (dxx φ x t) x)
    (hu2 : HasDerivAt (fun y => dx u₁ y t) (dxx u₁ x t) x)
    (hφt : DifferentiableAt ℝ (fun r => φ x r) t)
    (hut : DifferentiableAt ℝ (fun r => u₁ x r) t) :
    physicalResidual A f s (fun y z => φ y z + s * u₁ y z) x t
      = s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t))
        - (fun q : ℝ × ℝ => A q.1 x t q.2) (φ x t + s * u₁ x t, s)
          * (dx φ x t + s * dx u₁ x t)
        - (fun q : ℝ × ℝ => f q.1 x t q.2) (φ x t + s * u₁ x t, s) := by
  have hdx := dx_add_smul hρ hφ hu (s := s)
  have hdxx := dxx_add_smul hρ hφ hu hφ2 hu2 (s := s)
  have hdt := dt_add_smul hφt hut (s := s)
  simp only [physicalResidual]
  rw [hdxx, hdt, hdx]
theorem residualCurve_contDiffOn_two {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u₁ : ℝ → ℝ → ℝ}
    {x t E δ l r ρ : ℝ} (hδE : δ ≤ E) (hρ : 0 < ρ)
    (hA2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hf2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, φ x t + s * u₁ x t ∈ Ioo l r)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y)
    (hφ2 : HasDerivAt (fun y => dx φ y t) (dxx φ x t) x)
    (hu2 : HasDerivAt (fun y => dx u₁ y t) (dxx u₁ x t) x)
    (hφt : DifferentiableAt ℝ (fun r => φ x r) t)
    (hut : DifferentiableAt ℝ (fun r => u₁ x r) t) :
    ContDiffOn ℝ 2 (fun s => physicalResidual A f s (fun y z => φ y z + s * u₁ y z) x t)
      (Icc 0 δ) := by
  set G : ℝ → ℝ × ℝ := fun s => (φ x t + s * u₁ x t, s) with hGdef
  have hGc : ContDiff ℝ 2 G :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_id
  have hmap : MapsTo G (Icc (0 : ℝ) δ) (Icc l r ×ˢ Icc (0 : ℝ) E) := by
    intro s hs
    exact ⟨⟨(hbox s hs).1.le, (hbox s hs).2.le⟩, hs.1, le_trans hs.2 hδE⟩
  have hAG : ContDiffOn ℝ 2 (fun s => (fun q : ℝ × ℝ => A q.1 x t q.2) (G s)) (Icc 0 δ) :=
    hA2.comp hGc.contDiffOn hmap
  have hfG : ContDiffOn ℝ 2 (fun s => (fun q : ℝ × ℝ => f q.1 x t q.2) (G s)) (Icc 0 δ) :=
    hf2.comp hGc.contDiffOn hmap
  have hinner : ContDiffOn ℝ 2
      (fun s => (dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t)) (Icc 0 δ) :=
    (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)).sub
      (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const))
  have hcoef : ContDiffOn ℝ 2 (fun s => dx φ x t + s * dx u₁ x t) (Icc 0 δ) :=
    contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
  have hmain : ContDiffOn ℝ 2 (fun s =>
      s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t))
        - (fun q : ℝ × ℝ => A q.1 x t q.2) (G s) * (dx φ x t + s * dx u₁ x t)
        - (fun q : ℝ × ℝ => f q.1 x t q.2) (G s)) (Icc 0 δ) :=
    ((contDiffOn_id.mul hinner).sub (hAG.mul hcoef)).sub hfG
  refine hmain.congr ?_
  intro s _
  exact residualCurve_affine hρ hφ hu hφ2 hu2 hφt hut (s := s)
theorem field_partials_nearby {D : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {x t ρ : ℝ}
    (hρ : 0 < ρ) (hu : UniqueDiffOn ℝ D)
    (hD : ∀ y, |y - x| < ρ → D ∈ 𝓝 (y, t))
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) D) :
    (∀ y, |y - x| < ρ → HasDerivAt (fun z => g z t) (dx g y t) y) ∧
      HasDerivAt (fun y => dx g y t) (dxx g x t) x ∧
      HasDerivAt (fun s => g x s) (dt g x t) t := by
  refine ⟨fun y hy => (side_partials_of_contDiffOn_two (hD y hy) hu hg).1, ?_, ?_⟩
  · have hball : (x : ℝ) ∈ Metric.ball x ρ := by simp [hρ]
    have hy : |x - x| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hball
    exact (side_partials_of_contDiffOn_two (hD x hy) hu hg).2.1
  · have hball : (x : ℝ) ∈ Metric.ball x ρ := by simp [hρ]
    have hy : |x - x| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hball
    exact (side_partials_of_contDiffOn_two (hD x hy) hu hg).2.2
theorem outer2_phi_partials {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side) :
    (∀ y, |y - x| < ρ → HasDerivAt (fun z => outer φm φp side z t)
        (dx (outer φm φp side) y t) y) ∧
      HasDerivAt (fun y => dx (outer φm φp side) y t) (dxx (outer φm φp side) x t) x ∧
      HasDerivAt (fun s => outer φm φp side x s) (dt (outer φm φp side) x t) t := by
  have hx : ContDiff ℝ 3 P.x0 := i.toInputs.hx
  have hxc : Continuous P.x0 := hx.continuous
  cases side with
  | minus =>
    have hC2 : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
      (DiplomPhysical.Pullback.JointCThree.left_physical_c3 i.toInputs.h hx
        i.toInputs.sAm i.toInputs.sfm i.toInputs.hum).of_le (by norm_num)
    have hD : ∀ y, |y - x| < ρ → leftClosed P.x0 ∈ 𝓝 (y, t) := fun y hy =>
      DiplomPhysical.Pullback.SideJets.left_nhds hxc (hball y hy)
    have := field_partials_nearby (D := leftClosed P.x0) (g := φm) (x := x) (t := t)
      hρ (DiplomPhysical.Pullback.SideJets.uniqueDiff_left i.toInputs.h.geometry
        (hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)))
      hD hC2
    simpa only [outer_minus] using this
  | plus =>
    have hC2 : ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) :=
      (DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.toInputs.h hx
        i.toInputs.sAp i.toInputs.sfp i.toInputs.hup).of_le (by norm_num)
    have hD : ∀ y, |y - x| < ρ → rightClosed P.x0 ∈ 𝓝 (y, t) := fun y hy =>
      DiplomPhysical.Pullback.SideJets.right_nhds hxc (hball y hy)
    have := field_partials_nearby (D := rightClosed P.x0) (g := φp) (x := x) (t := t)
      hρ (DiplomPhysical.Pullback.SideJets.uniqueDiff_right i.toInputs.h.geometry
        (hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)))
      hD hC2
    simpa only [outer_plus] using this
theorem outer2_u1_dx_partials {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t ρ : ℝ}
    (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side) :
    ∀ y, |y - x| < ρ → HasDerivAt (fun z => regular1 P φm φp E side z t)
      (dx (regular1 P φm φp E side) y t) y := by
  cases side with
  | minus =>
    have hsolves := DiplomPhysical.Pullback.RegularData.left_correction (P := P) (φm := φm)
      (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
      (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hum.of_le (by norm_num))
      i.toInputs.hAm i.toInputs.hfm i.toInputs.pAm i.toInputs.pfm
    obtain ⟨_, _, _, hmain⟩ := hsolves
    intro y hy
    have hchart : (y - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0 : ℝ) 1 :=
      chart_minus_open i.toInputs.h.geometry.interface_inside (y, t) (hball y hy)
    have h := hmain y t hchart
    rw [show dx (regular1 P φm φp E Side.minus) y t =
      (source P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
        (Function.uncurry φm) (y, t) - weightW P.Am P.fm
        (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0) (Function.uncurry φm) (y, t) *
        correction P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (-1) P.x0 y t) /
        weightA P.Am (Function.uncurry φm) (y, t) from h.deriv]
    exact h
  | plus =>
    have hsolves := DiplomPhysical.Pullback.RegularData.right_correction (P := P) (φm := φm)
      (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
      (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hup.of_le (by norm_num))
      i.toInputs.hAp i.toInputs.hfp i.toInputs.pAp i.toInputs.pfp
    obtain ⟨_, _, _, hmain⟩ := hsolves
    intro y hy
    have hchart : (y - 1) / (P.x0 t - 1) ∈ Ioo (0 : ℝ) 1 :=
      chart_plus_open i.toInputs.h.geometry.interface_inside (y, t) (hball y hy)
    have h := hmain y t hchart
    rw [show dx (regular1 P φm φp E Side.plus) y t =
      (source P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (y, t) - weightW P.Ap P.fp
        (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0) (Function.uncurry φp) (y, t) *
        correction P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (1) P.x0 y t) /
        weightA P.Ap (Function.uncurry φp) (y, t) from h.deriv]
    exact h
theorem outer2_slice_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => sideA P side q.1 x t q.2)
        (Icc P.stateLo P.stateHi ×ˢ Icc 0 E) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ => sideF P side q.1 x t q.2)
        (Icc P.stateLo P.stateHi ×ˢ Icc 0 E) := by
  cases side with
  | minus =>
    refine ⟨?_, ?_⟩
    · exact slice_second_of_box (A := P.Am) (l := P.stateLo) (r := P.stateHi) (E := E)
        (D := leftClosed P.x0) i.hAm4 (by norm_num) ⟨hx.1.le, hx.2.le⟩
    · exact slice_second_of_box (A := P.fm) (l := P.stateLo) (r := P.stateHi) (E := E)
        (D := leftClosed P.x0) i.hfm3 (by norm_num) ⟨hx.1.le, hx.2.le⟩
  | plus =>
    refine ⟨?_, ?_⟩
    · exact slice_second_of_box (A := P.Ap) (l := P.stateLo) (r := P.stateHi) (E := E)
        (D := rightClosed P.x0) i.hAp4 (by norm_num) ⟨hx.1.le, hx.2.le⟩
    · exact slice_second_of_box (A := P.fp) (l := P.stateLo) (r := P.stateHi) (E := E)
        (D := rightClosed P.x0) i.hfp3 (by norm_num) ⟨hx.1.le, hx.2.le⟩
theorem outer2_curve_contDiffOn_two {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) {x t ρ : ℝ} (hx : (x, t) ∈ sideOpen P side)
    (hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi)
    (hρ : 0 < ρ) (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => regular1 P φm φp E side z t)
      (dx (regular1 P φm φp E side) y t) y)
    (hu2 : HasDerivAt (fun y => dx (regular1 P φm φp E side) y t)
      (dxx (regular1 P φm φp E side) x t) x)
    (hut : DifferentiableAt ℝ (fun r => regular1 P φm φp E side x r) t) :
    ∃ δ > 0, δ ≤ E ∧ ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ) := by
  obtain ⟨δ, hδ0, hδE, hbox⟩ :=
    exists_window_in_stateBox (l := P.stateLo) (r := P.stateHi)
      (φx := outer φm φp side x t) (ux := regular1 P φm φp E side x t) (E := E)
      i.toInputs.hE hmargin.1 hmargin.2
  obtain ⟨hA2, hf2⟩ := outer2_slice_c2 i side hx
  obtain ⟨hφ, hφ2, hφt⟩ := outer2_phi_partials i side hρ hball
  refine ⟨δ, hδ0, hδE, ?_⟩
  exact residualCurve_contDiffOn_two (A := sideA P side) (f := sideF P side)
    (φ := outer φm φp side) (u₁ := regular1 P φm φp E side)
    (l := P.stateLo) (r := P.stateHi) (x := x) (t := t) (E := E) (δ := δ) (ρ := ρ)
    hδE hρ hA2 hf2 hbox hφ hu hφ2 hu2 hφt.differentiableAt hut
theorem outer2_curve_contDiffOn_two_time {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) {x t ρ : ℝ} (hx : (x, t) ∈ sideOpen P side)
    (hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi)
    (hρ : 0 < ρ) (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side)
    (hu2 : HasDerivAt (fun y => dx (regular1 P φm φp E side) y t)
      (dxx (regular1 P φm φp E side) x t) x)
    (hut : DifferentiableAt ℝ (fun r => regular1 P φm φp E side x r) t) :
    ∃ δ > 0, δ ≤ E ∧ ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ) :=
  outer2_curve_contDiffOn_two i side hx hmargin hρ hball
    (outer2_u1_dx_partials i side hball) hu2 hut
theorem outer2_source_limit_local {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ}
    (side : Side) (x t : ℝ) (hred : ReducedOnSides P φm φp)
    (hx : (x, t) ∈ sideOpen P side) {δ : ℝ} (hδ : 0 < δ)
    (hcurve2 : ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ))
    (hcurved : HasDerivAt (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 0) :
    Tendsto (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) :=
  residualCurve_tendsto_source (A := sideA P side) (f := sideF P side)
    (φ := outer φm φp side) (u1 := regular1 P φm φp E side) (x := x) (t := t) (E := δ)
    hδ hcurve2 (outer2_curve_zero_of_reduced side hred x t hx) hcurved
end Rev128SecondOrderBarrier
