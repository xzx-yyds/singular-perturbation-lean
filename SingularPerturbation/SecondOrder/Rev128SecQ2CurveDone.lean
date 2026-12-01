import SingularPerturbation.SecondOrder.Rev128SecQ2CurveExp

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem tendsto_centerBase_zero {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s : ℝ => centerBase P φm φp E D side s ξ t p) (𝓝[>] (0 : ℝ))
      (𝓝 (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)) := by
  have hJ : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t)
      (i.toInputs.h.geometry.interface_inside t)
  have hray := tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hφ : Tendsto (fun s : ℝ => outer φm φp side (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (outer φm φp side (P.x0 t) t)) :=
    Filter.Tendsto.comp
      ((slice_contDiffOn (P := P) (side := side) (t := t)
        (outer_contDiffOn_three (P := P) (i := i) side)).continuousOn.continuousWithinAt hJ) hray
  have hv1 : Tendsto (fun s : ℝ => regular1 P φm φp E side (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (regular1 P φm φp E side (P.x0 t) t)) :=
    Filter.Tendsto.comp
      ((slice_contDiffOn (P := P) (side := side) (t := t)
        (regular1_contDiffOn_one_closed (P := P) (i := i) (side := side))).continuousOn.continuousWithinAt
        hJ) hray
  have hv2 : Tendsto (fun s : ℝ => D.outer2 side (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (D.outer2 side (P.x0 t) t)) :=
    Filter.Tendsto.comp
      ((slice_contDiffOn (P := P) (side := side) (t := t) hO).continuousOn.continuousWithinAt hJ) hray
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℝ => outer φm φp side (P.x0 t + s * ξ) t
      - outer φm φp side (P.x0 t) t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hφ.sub_const (outer φm φp side (P.x0 t) t)
    simpa using h
  have h2 : Tendsto (fun s : ℝ => s * regular1 P φm φp E side (P.x0 t + s * ξ) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hid.mul hv1
    simpa using h
  have h3 : Tendsto (fun s : ℝ => s ^ 2 * D.outer2 side (P.x0 t + s * ξ) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hid.pow 2).mul hv2
    simpa using h
  have h4 : Tendsto (fun s : ℝ => s * D.Q1 side ξ t p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const (D.Q1 side ξ t p)
  have hsum : Tendsto (fun s : ℝ =>
      (outer φm φp side (P.x0 t + s * ξ) t - outer φm φp side (P.x0 t) t)
        + s * regular1 P φm φp E side (P.x0 t + s * ξ) t
        + s ^ 2 * D.outer2 side (P.x0 t + s * ξ) t + s * D.Q1 side ξ t p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((h1.add h2).add h3).add h4
    simpa using h
  have heq : (fun s : ℝ => centerBase P φm φp E D side s ξ t p
        - (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p))
      = (fun s : ℝ => (outer φm φp side (P.x0 t + s * ξ) t - outer φm φp side (P.x0 t) t)
        + s * regular1 P φm φp E side (P.x0 t + s * ξ) t
        + s ^ 2 * D.outer2 side (P.x0 t + s * ξ) t + s * D.Q1 side ξ t p) := by
    funext s
    simp only [centerBase, regPoly]
    ring
  have hzero : Tendsto (fun s : ℝ => centerBase P φm φp E D side s ξ t p
      - (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [heq]
    exact hsum
  have hfinal := hzero.add_const (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
  simpa using hfinal
theorem eventually_centerBase_mem_box {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ e ∈ Icc (0 : ℝ) s,
        ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), e) ∈ boxT P E side t := by
  have hV := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
    i hO hξ
  have hVint : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Ioo P.stateLo P.stateHi :=
    hV.eventually (Ioo_mem_nhds hu.1 hu.2)
  have hXmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsE : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < E := hid.eventually (Iio_mem_nhds i.toInputs.hE)
  filter_upwards [hVint, hXmem, hsE] with s h1 h2 h3 e he
  exact ⟨⟨Ioo_subset_Icc_self h1, h2⟩, ⟨he.1, le_of_lt (lt_of_le_of_lt he.2 h3)⟩⟩
theorem eventually_centerBase_mem_box_x {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x' ∈ Icc (min (P.x0 t) (P.x0 t + s * ξ)) (max (P.x0 t) (P.x0 t + s * ξ)),
        ((centerBase P φm φp E D side s ξ t p, x'), (0 : ℝ)) ∈ boxT P E side t := by
  have hV := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
    i hO hξ
  have hVic : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Icc P.stateLo P.stateHi :=
    (hV.eventually (Ioo_mem_nhds hu.1 hu.2)).mono fun s hs => Ioo_subset_Icc_self hs
  have hXmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t)
      (i.toInputs.h.geometry.interface_inside t)
  filter_upwards [hVic, hXmem] with s h1 h2 x' hx'
  have hx'J : x' ∈ sideInterval P side t :=
    Ioo_subset_of_convex (sideInterval_convex (P := P) side t) hX0 h2 hx'
  exact ⟨⟨h1, hx'J⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
theorem eventually_centerBase_mem_box_u {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ u' ∈ Icc (min (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
          (centerBase P φm φp E D side s ξ t p))
        (max (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
          (centerBase P φm φp E D side s ξ t p)),
        ((u', P.x0 t), (0 : ℝ)) ∈ boxT P E side t := by
  have hV := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
    i hO hξ
  have hVint : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Ioo P.stateLo P.stateHi :=
    hV.eventually (Ioo_mem_nhds hu.1 hu.2)
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t)
      (i.toInputs.h.geometry.interface_inside t)
  filter_upwards [hVint] with s h1 u' hu'
  have hu'Ioo : u' ∈ Ioo P.stateLo P.stateHi :=
    Ioo_subset_of_convex (convex_Ioo P.stateLo P.stateHi) hu h1 hu'
  exact ⟨⟨Ioo_subset_Icc_self hu'Ioo, hX0⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
theorem eventually_interior_sideInterval {side : Side} {ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x' ∈ Ioo (min (P.x0 t) (P.x0 t + s * ξ)) (max (P.x0 t) (P.x0 t + s * ξ)),
        x' ∈ interior (sideInterval P side t) := by
  have hXmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  filter_upwards [hXmem, self_mem_nhdsWithin] with s h2 hs
  intro x' hx'
  exact mem_interior_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) (s := s) i hξ hs h2 hx'
theorem eventually_interior_stateInterval {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ u' ∈ Ioo (min (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
          (centerBase P φm φp E D side s ξ t p))
        (max (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
          (centerBase P φm φp E D side s ξ t p)),
        u' ∈ interior (Icc P.stateLo P.stateHi) := by
  have hV := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
    i hO hξ
  have hVint : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Ioo P.stateLo P.stateHi :=
    hV.eventually (Ioo_mem_nhds hu.1 hu.2)
  filter_upwards [hVint] with s h1
  intro u' hu'
  exact mem_interior_stateInterval (P := P) hu (Ioo_subset_Icc_self h1) hu'
abbrev box3 (l r : ℝ) (J : Set ℝ) (E : ℝ) : Set ((ℝ × ℝ) × ℝ) := (Icc l r ×ˢ J) ×ˢ Icc 0 E
theorem taylor1_eps {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {u x : ℝ → ℝ} {s ε : ℝ}
    (hF : ContDiffOn ℝ 2 F (box3 l r J E))
    (hmem : ∀ e ∈ Icc (0 : ℝ) s, ((u s, x s), e) ∈ box3 l r J E)
    (hs0 : 0 < s) (hsE : s ≤ E)
    (hC : ∀ e ∈ Ioo (0 : ℝ) s,
      |direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)
        - direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), 0)| ≤ ε) :
    |F ((u s, x s), s) - F ((u s, x s), 0)
        - s * direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), 0)| ≤ ε * s := by
  have hpath : ContinuousOn (fun e : ℝ => ((u s, x s), e)) (Icc (0 : ℝ) s) :=
    ((continuous_const.prodMk continuous_id).continuousOn).mono (subset_univ _)
  have hcont : ContinuousOn (fun e : ℝ => F ((u s, x s), e)) (Icc (0 : ℝ) s) :=
    hF.continuousOn.comp' hpath (fun e he => hmem e he)
  have hd : ∀ e ∈ Ioo (0 : ℝ) s, HasDerivAt (fun e : ℝ => F ((u s, x s), e))
      (direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)) e := by
    intro e he
    have hq : ((u s, x s), e) ∈ box3 l r J E := hmem e (Ioo_subset_Icc_self he)
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u s, x s), e))
        (box3 l r J E) ((u s, x s), e) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotE_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u s, x s), e))
      hq.1.1 hq.1.2 hdF he.1 (lt_of_lt_of_le he.2 hsE)
  have hcont' : ContinuousOn (fun e : ℝ => F ((u s, x s), e))
      (Icc (min (0:ℝ) s) (max (0:ℝ) s)) := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]
    exact hcont
  have hd' : ∀ e ∈ Ioo (min (0:ℝ) s) (max (0:ℝ) s),
      HasDerivAt (fun e : ℝ => F ((u s, x s), e))
        (direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)) e := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]
    exact hd
  have hC' : ∀ e ∈ Ioo (min (0:ℝ) s) (max (0:ℝ) s),
      |direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)
        - direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), (0:ℝ))| ≤ ε := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]
    exact hC
  have h := abs_sub_slope_taylor_one_between (f := fun e : ℝ => F ((u s, x s), e))
    (f' := fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e))
    (a := 0) (b := s) (C := ε) hcont' hd' hC'
  simpa [min_eq_left hs0.le, max_eq_right hs0.le] using h
theorem taylor2_eps {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {u x : ℝ → ℝ} {s c ε : ℝ}
    (hF : ContDiffOn ℝ 3 F (box3 l r J E))
    (hKdiff : UniqueDiffOn ℝ (box3 l r J E))
    (hmem : ∀ e ∈ Icc (0 : ℝ) s, ((u s, x s), e) ∈ box3 l r J E)
    (hs0 : 0 < s) (hsE : s ≤ E)
    (hC : ∀ e ∈ Ioo (0 : ℝ) s,
      |direction (box3 l r J E) (direction (box3 l r J E) F ((0, 0), 1)) ((0, 0), 1)
        ((u s, x s), e) - c| ≤ ε) :
    |F ((u s, x s), s) - F ((u s, x s), 0)
        - s * direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), 0)
        - s ^ 2 / 2 * c| ≤ ε * s ^ 2 := by
  have hF2 : ContDiffOn ℝ 2 (direction (box3 l r J E) F ((0, 0), 1)) (box3 l r J E) :=
    direction_smooth hKdiff (n := 2) hF ((0, 0), 1)
  have hpath : ContinuousOn (fun e : ℝ => ((u s, x s), e)) (Icc (0 : ℝ) s) :=
    ((continuous_const.prodMk continuous_id).continuousOn).mono (subset_univ _)
  have hcont : ContinuousOn (fun e : ℝ => F ((u s, x s), e)) (Icc (0 : ℝ) s) :=
    hF.continuousOn.comp' hpath (fun e he => hmem e he)
  have hcont2 : ContinuousOn
      (fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)) (Icc (0 : ℝ) s) :=
    hF2.continuousOn.comp' hpath (fun e he => hmem e he)
  have hd : ∀ e ∈ Ioo (0 : ℝ) s, HasDerivAt (fun e : ℝ => F ((u s, x s), e))
      (direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)) e := by
    intro e he
    have hq : ((u s, x s), e) ∈ box3 l r J E := hmem e (Ioo_subset_Icc_self he)
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u s, x s), e))
        (box3 l r J E) ((u s, x s), e) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotE_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u s, x s), e))
      hq.1.1 hq.1.2 hdF he.1 (lt_of_lt_of_le he.2 hsE)
  have hd2 : ∀ e ∈ Ioo (0 : ℝ) s,
      HasDerivAt (fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e))
        (direction (box3 l r J E) (direction (box3 l r J E) F ((0, 0), 1)) ((0, 0), 1)
          ((u s, x s), e)) e := by
    intro e he
    have hq : ((u s, x s), e) ∈ box3 l r J E := hmem e (Ioo_subset_Icc_self he)
    have hdF : HasFDerivWithinAt (direction (box3 l r J E) F ((0, 0), 1))
        (fderivWithin ℝ (direction (box3 l r J E) F ((0, 0), 1)) (box3 l r J E) ((u s, x s), e))
        (box3 l r J E) ((u s, x s), e) :=
      ((hF2.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotE_hasDerivAt
      (F := direction (box3 l r J E) F ((0, 0), 1))
      (L := fderivWithin ℝ (direction (box3 l r J E) F ((0, 0), 1)) (box3 l r J E) ((u s, x s), e))
      hq.1.1 hq.1.2 hdF he.1 (lt_of_lt_of_le he.2 hsE)
  have hcont1' : ContinuousOn (fun e : ℝ => F ((u s, x s), e))
      (Icc (min (0:ℝ) s) (max (0:ℝ) s)) := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]; exact hcont
  have hcont2' : ContinuousOn
      (fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e))
      (Icc (min (0:ℝ) s) (max (0:ℝ) s)) := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]; exact hcont2
  have hd' : ∀ e ∈ Ioo (min (0:ℝ) s) (max (0:ℝ) s),
      HasDerivAt (fun e : ℝ => F ((u s, x s), e))
        (direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e)) e := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]; exact hd
  have hd2' : ∀ e ∈ Ioo (min (0:ℝ) s) (max (0:ℝ) s),
      HasDerivAt (fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e))
        (direction (box3 l r J E) (direction (box3 l r J E) F ((0, 0), 1)) ((0, 0), 1)
          ((u s, x s), e)) e := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]; exact hd2
  have hC' : ∀ e ∈ Ioo (min (0:ℝ) s) (max (0:ℝ) s),
      |direction (box3 l r J E) (direction (box3 l r J E) F ((0, 0), 1)) ((0, 0), 1)
        ((u s, x s), e) - c| ≤ ε := by
    rw [min_eq_left hs0.le, max_eq_right hs0.le]; exact hC
  have h := abs_sub_slope_taylor_two_between (f := fun e : ℝ => F ((u s, x s), e))
    (f' := fun e : ℝ => direction (box3 l r J E) F ((0, 0), 1) ((u s, x s), e))
    (f'' := fun e : ℝ => direction (box3 l r J E) (direction (box3 l r J E) F ((0, 0), 1))
      ((0, 0), 1) ((u s, x s), e))
    (a := 0) (b := s) (c := c) (C := ε) hcont1' hcont2' hd' hd2' hC'
  simpa [min_eq_left hs0.le, max_eq_right hs0.le] using h
theorem taylor1_x {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {u : ℝ} {a b ε : ℝ}
    (hF : ContDiffOn ℝ 2 F (box3 l r J E))
    (hu : u ∈ Icc l r) (he0 : (0 : ℝ) ∈ Icc 0 E)
    (hJmem : ∀ x' ∈ Icc (min a b) (max a b), x' ∈ J)
    (hint : ∀ x' ∈ Ioo (min a b) (max a b), x' ∈ interior J)
    (hC : ∀ x' ∈ Ioo (min a b) (max a b),
      |direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0)
        - direction (box3 l r J E) F ((0, 1), 0) ((u, a), 0)| ≤ ε) :
    |F ((u, b), 0) - F ((u, a), 0)
        - (b - a) * direction (box3 l r J E) F ((0, 1), 0) ((u, a), 0)|
      ≤ ε * (max a b - min a b) := by
  have hpath : ∀ x' ∈ Icc (min a b) (max a b), ((u, x'), (0:ℝ)) ∈ box3 l r J E :=
    fun x' hx' => ⟨⟨hu, hJmem x' hx'⟩, he0⟩
  have hcont : ContinuousOn (fun x' : ℝ => F ((u, x'), 0)) (Icc (min a b) (max a b)) :=
    hF.continuousOn.comp'
      (((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn)
      hpath
  have hd : ∀ x' ∈ Ioo (min a b) (max a b), HasDerivAt (fun x' : ℝ => F ((u, x'), 0))
      (direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0)) x' := by
    intro x' hx'
    have hq : ((u, x'), (0:ℝ)) ∈ box3 l r J E := hpath x' (Ioo_subset_Icc_self hx')
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u, x'), 0))
        (box3 l r J E) ((u, x'), 0) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotX_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u, x'), 0))
      hu he0 hdF (hint x' hx')
  exact abs_sub_slope_taylor_one_between (f := fun x' : ℝ => F ((u, x'), 0))
    (f' := fun x' : ℝ => direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0))
    (a := a) (b := b) (C := ε) hcont hd hC
theorem taylor2_x {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {u : ℝ} {a b c ε : ℝ}
    (hF : ContDiffOn ℝ 3 F (box3 l r J E))
    (hKdiff : UniqueDiffOn ℝ (box3 l r J E))
    (hu : u ∈ Icc l r) (he0 : (0 : ℝ) ∈ Icc 0 E)
    (hJmem : ∀ x' ∈ Icc (min a b) (max a b), x' ∈ J)
    (hint : ∀ x' ∈ Ioo (min a b) (max a b), x' ∈ interior J)
    (hC : ∀ x' ∈ Ioo (min a b) (max a b),
      |direction (box3 l r J E) (direction (box3 l r J E) F ((0, 1), 0)) ((0, 1), 0)
        ((u, x'), 0) - c| ≤ ε) :
    |F ((u, b), 0) - F ((u, a), 0)
        - (b - a) * direction (box3 l r J E) F ((0, 1), 0) ((u, a), 0)
        - (b - a) ^ 2 / 2 * c| ≤ ε * (max a b - min a b) ^ 2 := by
  have hF2 : ContDiffOn ℝ 2 (direction (box3 l r J E) F ((0, 1), 0)) (box3 l r J E) :=
    direction_smooth hKdiff (n := 2) hF ((0, 1), 0)
  have hpath : ∀ x' ∈ Icc (min a b) (max a b), ((u, x'), (0:ℝ)) ∈ box3 l r J E :=
    fun x' hx' => ⟨⟨hu, hJmem x' hx'⟩, he0⟩
  have hpathc : ContinuousOn (fun x' : ℝ => ((u, x'), (0:ℝ))) (Icc (min a b) (max a b)) :=
    (((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn).mono
      (subset_univ _)
  have hcont : ContinuousOn (fun x' : ℝ => F ((u, x'), 0)) (Icc (min a b) (max a b)) :=
    hF.continuousOn.comp' hpathc hpath
  have hcont2 : ContinuousOn
      (fun x' : ℝ => direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0))
      (Icc (min a b) (max a b)) :=
    hF2.continuousOn.comp' hpathc hpath
  have hd : ∀ x' ∈ Ioo (min a b) (max a b), HasDerivAt (fun x' : ℝ => F ((u, x'), 0))
      (direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0)) x' := by
    intro x' hx'
    have hq : ((u, x'), (0:ℝ)) ∈ box3 l r J E := hpath x' (Ioo_subset_Icc_self hx')
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u, x'), 0))
        (box3 l r J E) ((u, x'), 0) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotX_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u, x'), 0))
      hu he0 hdF (hint x' hx')
  have hd2 : ∀ x' ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun x' : ℝ => direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0))
        (direction (box3 l r J E) (direction (box3 l r J E) F ((0, 1), 0)) ((0, 1), 0)
          ((u, x'), 0)) x' := by
    intro x' hx'
    have hq : ((u, x'), (0:ℝ)) ∈ box3 l r J E := hpath x' (Ioo_subset_Icc_self hx')
    have hdF : HasFDerivWithinAt (direction (box3 l r J E) F ((0, 1), 0))
        (fderivWithin ℝ (direction (box3 l r J E) F ((0, 1), 0)) (box3 l r J E) ((u, x'), 0))
        (box3 l r J E) ((u, x'), 0) :=
      ((hF2.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotX_hasDerivAt
      (F := direction (box3 l r J E) F ((0, 1), 0))
      (L := fderivWithin ℝ (direction (box3 l r J E) F ((0, 1), 0)) (box3 l r J E) ((u, x'), 0))
      hu he0 hdF (hint x' hx')
  exact abs_sub_slope_taylor_two_between (f := fun x' : ℝ => F ((u, x'), 0))
    (f' := fun x' : ℝ => direction (box3 l r J E) F ((0, 1), 0) ((u, x'), 0))
    (f'' := fun x' : ℝ => direction (box3 l r J E) (direction (box3 l r J E) F ((0, 1), 0)) ((0, 1), 0)
      ((u, x'), 0))
    (a := a) (b := b) (c := c) (C := ε) hcont hcont2 hd hd2 hC
theorem taylor1_u {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {x : ℝ} {a b ε : ℝ}
    (hF : ContDiffOn ℝ 2 F (box3 l r J E))
    (hx : x ∈ J) (he0 : (0 : ℝ) ∈ Icc 0 E)
    (hint : ∀ u' ∈ Icc (min a b) (max a b), u' ∈ interior (Icc l r))
    (hC : ∀ u' ∈ Ioo (min a b) (max a b),
      |direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0)
        - direction (box3 l r J E) F ((1, 0), 0) ((a, x), 0)| ≤ ε) :
    |F ((b, x), 0) - F ((a, x), 0)
        - (b - a) * direction (box3 l r J E) F ((1, 0), 0) ((a, x), 0)|
      ≤ ε * (max a b - min a b) := by
  have hpath : ∀ u' ∈ Icc (min a b) (max a b), ((u', x), (0:ℝ)) ∈ box3 l r J E := by
    intro u' hu'
    have hu'J : u' ∈ Icc l r := interior_subset (hint u' hu')
    exact ⟨⟨hu'J, hx⟩, he0⟩
  have hpathc : ContinuousOn (fun u' : ℝ => ((u', x), (0:ℝ))) (Icc (min a b) (max a b)) :=
    (((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn).mono
      (subset_univ _)
  have hcont : ContinuousOn (fun u' : ℝ => F ((u', x), 0)) (Icc (min a b) (max a b)) :=
    hF.continuousOn.comp' hpathc hpath
  have hd : ∀ u' ∈ Ioo (min a b) (max a b), HasDerivAt (fun u' : ℝ => F ((u', x), 0))
      (direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0)) u' := by
    intro u' hu'
    have hq : ((u', x), (0:ℝ)) ∈ box3 l r J E := hpath u' (Ioo_subset_Icc_self hu')
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u', x), 0))
        (box3 l r J E) ((u', x), 0) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotU_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u', x), 0))
      hx he0 hdF (hint u' (Ioo_subset_Icc_self hu'))
  exact abs_sub_slope_taylor_one_between (f := fun u' : ℝ => F ((u', x), 0))
    (f' := fun u' : ℝ => direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0))
    (a := a) (b := b) (C := ε) hcont hd hC
theorem taylor2_u {F : ((ℝ × ℝ) × ℝ) → ℝ} {l r : ℝ} {J : Set ℝ} {E : ℝ}
    {x : ℝ} {a b c ε : ℝ}
    (hF : ContDiffOn ℝ 3 F (box3 l r J E))
    (hKdiff : UniqueDiffOn ℝ (box3 l r J E))
    (hx : x ∈ J) (he0 : (0 : ℝ) ∈ Icc 0 E)
    (hint : ∀ u' ∈ Icc (min a b) (max a b), u' ∈ interior (Icc l r))
    (hC : ∀ u' ∈ Ioo (min a b) (max a b),
      |direction (box3 l r J E) (direction (box3 l r J E) F ((1, 0), 0)) ((1, 0), 0)
        ((u', x), 0) - c| ≤ ε) :
    |F ((b, x), 0) - F ((a, x), 0)
        - (b - a) * direction (box3 l r J E) F ((1, 0), 0) ((a, x), 0)
        - (b - a) ^ 2 / 2 * c| ≤ ε * (max a b - min a b) ^ 2 := by
  have hF2 : ContDiffOn ℝ 2 (direction (box3 l r J E) F ((1, 0), 0)) (box3 l r J E) :=
    direction_smooth hKdiff (n := 2) hF ((1, 0), 0)
  have hpath : ∀ u' ∈ Icc (min a b) (max a b), ((u', x), (0:ℝ)) ∈ box3 l r J E := by
    intro u' hu'
    have hu'J : u' ∈ Icc l r := interior_subset (hint u' hu')
    exact ⟨⟨hu'J, hx⟩, he0⟩
  have hpathc : ContinuousOn (fun u' : ℝ => ((u', x), (0:ℝ))) (Icc (min a b) (max a b)) :=
    (((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn).mono
      (subset_univ _)
  have hcont : ContinuousOn (fun u' : ℝ => F ((u', x), 0)) (Icc (min a b) (max a b)) :=
    hF.continuousOn.comp' hpathc hpath
  have hcont2 : ContinuousOn
      (fun u' : ℝ => direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0))
      (Icc (min a b) (max a b)) :=
    hF2.continuousOn.comp' hpathc hpath
  have hd : ∀ u' ∈ Ioo (min a b) (max a b), HasDerivAt (fun u' : ℝ => F ((u', x), 0))
      (direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0)) u' := by
    intro u' hu'
    have hq : ((u', x), (0:ℝ)) ∈ box3 l r J E := hpath u' (Ioo_subset_Icc_self hu')
    have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (box3 l r J E) ((u', x), 0))
        (box3 l r J E) ((u', x), 0) :=
      ((hF.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotU_hasDerivAt (F := F) (L := fderivWithin ℝ F (box3 l r J E) ((u', x), 0))
      hx he0 hdF (hint u' (Ioo_subset_Icc_self hu'))
  have hd2 : ∀ u' ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun u' : ℝ => direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0))
        (direction (box3 l r J E) (direction (box3 l r J E) F ((1, 0), 0)) ((1, 0), 0)
          ((u', x), 0)) u' := by
    intro u' hu'
    have hq : ((u', x), (0:ℝ)) ∈ box3 l r J E := hpath u' (Ioo_subset_Icc_self hu')
    have hdF : HasFDerivWithinAt (direction (box3 l r J E) F ((1, 0), 0))
        (fderivWithin ℝ (direction (box3 l r J E) F ((1, 0), 0)) (box3 l r J E) ((u', x), 0))
        (box3 l r J E) ((u', x), 0) :=
      ((hF2.differentiableOn (by norm_num)) _ hq).hasFDerivWithinAt
    exact slotU_hasDerivAt
      (F := direction (box3 l r J E) F ((1, 0), 0))
      (L := fderivWithin ℝ (direction (box3 l r J E) F ((1, 0), 0)) (box3 l r J E) ((u', x), 0))
      hx he0 hdF (hint u' (Ioo_subset_Icc_self hu'))
  exact abs_sub_slope_taylor_two_between (f := fun u' : ℝ => F ((u', x), 0))
    (f' := fun u' : ℝ => direction (box3 l r J E) F ((1, 0), 0) ((u', x), 0))
    (f'' := fun u' : ℝ => direction (box3 l r J E) (direction (box3 l r J E) F ((1, 0), 0))
      ((1, 0), 0) ((u', x), 0))
    (a := a) (b := b) (c := c) (C := ε) hcont hcont2 hd hd2 hC
theorem eventually_abs_le_of_tendsto_zero {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) {d : ℝ} (hd : 0 < d) : ∀ᶠ s in l, |f s| ≤ d := by
  have h := hf.eventually (Metric.ball_mem_nhds (0 : ℝ) hd)
  filter_upwards [h] with s hs
  rw [Real.dist_eq, sub_zero] at hs
  exact le_of_lt hs
theorem div_of_div_sq {f : ℝ → ℝ}
    (h : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => f s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s * (f s / s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul h
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp
set_option maxHeartbeats 2000000 in
theorem A_curve_expansion {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    Tendsto (fun s : ℝ => (sideA P side (centerBase P φm φp E D side s ξ t p) (P.x0 t + s * ξ) t s
        - (asl P side t (base3 P φm φp D side ξ t p)
          + s * coefA1 P E side t (base3 P φm φp D side ξ t p) ξ
              (Bcoef P φm φp D E side ξ t p)
          + s ^ 2 * coefA2 P E side t (base3 P φm φp D side ξ t p) ξ
              (Bcoef P φm φp D E side ξ t p) (Mcoef P φm φp D E side ξ t))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hE : 0 < E := i.toInputs.hE
  have hX0J : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t)
      (i.toInputs.h.geometry.interface_inside t)
  set zb : ℝ × ℝ := (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t) with hzb
  have hzb1 : zb.1 ∈ Ioo P.stateLo P.stateHi := by rw [hzb]; exact hu
  have hzb2 : zb.2 ∈ sideInterval P side t := by rw [hzb]; exact hX0J
  have hz0K : ((zb.1, zb.2), (0 : ℝ)) ∈ boxT P E side t :=
    ⟨⟨Ioo_subset_Icc_self hzb1, hzb2⟩, ⟨le_rfl, hE.le⟩⟩
  set B : ℝ := Bcoef P φm φp D E side ξ t p with hB
  set M : ℝ := Mcoef P φm φp D E side ξ t with hM
  have hA4 : ContDiffOn ℝ 4 (asl P side t) (boxT P E side t) := asl_contDiffOn i side t
  have hA3 : ContDiffOn ℝ 3 (asl P side t) (boxT P E side t) := hA4.of_le (by norm_num)
  have hA2 : ContDiffOn ℝ 2 (asl P side t) (boxT P E side t) := hA4.of_le (by norm_num)
  have hKdiff : UniqueDiffOn ℝ (boxT P E side t) := boxT_uniqueDiff i side t
  set Ae : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (asl P side t) ((0, 0), 1) q with hAe
  set Ax : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (asl P side t) ((0, 1), 0) q with hAx
  set Au : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (asl P side t) ((1, 0), 0) q with hAu
  set Aee : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((0, 0), 1))
      ((0, 0), 1) q with hAee
  set Axx : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((0, 1), 0))
      ((0, 1), 0) q with hAxx
  set Auu : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((1, 0), 0))
      ((1, 0), 0) q with hAuu
  set Aux : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((0, 1), 0))
      ((1, 0), 0) q with hAux
  set Aue : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((0, 0), 1))
      ((1, 0), 0) q with hAue
  set Axe : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (asl P side t) ((0, 0), 1))
      ((0, 1), 0) q with hAxe
  have cAe : ContinuousWithinAt Ae (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAe]
    exact (direction_smooth hKdiff (n := 1) hA2 ((0, 0), 1)).continuousOn.continuousWithinAt hz0K
  have cAx : ContinuousWithinAt Ax (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAx]
    exact (direction_smooth hKdiff (n := 1) hA2 ((0, 1), 0)).continuousOn.continuousWithinAt hz0K
  have cAxx : ContinuousWithinAt Axx (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAxx]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((0, 1), 0)) (w := ((0, 1), 0))).continuousWithinAt hz0K
  have cAuu : ContinuousWithinAt Auu (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAuu]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((1, 0), 0)) (w := ((1, 0), 0))).continuousWithinAt hz0K
  have cAee : ContinuousWithinAt Aee (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAee]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((0, 0), 1)) (w := ((0, 0), 1))).continuousWithinAt hz0K
  have cAux : ContinuousWithinAt Aux (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAux]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((0, 1), 0)) (w := ((1, 0), 0))).continuousWithinAt hz0K
  have cAue : ContinuousWithinAt Aue (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAue]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((0, 0), 1)) (w := ((1, 0), 0))).continuousWithinAt hz0K
  have cAxe : ContinuousWithinAt Axe (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hAxe]
    exact (direction_two_continuousOn hKdiff hA3
      (v := ((0, 0), 1)) (w := ((0, 1), 0))).continuousWithinAt hz0K
  have hVt : Tendsto (fun s : ℝ => centerBase P φm φp E D side s ξ t p) (𝓝[>] (0 : ℝ)) (𝓝 zb.1) := by
    have h := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      i hO hξ
    simpa [hzb] using h
  have hXt : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 zb.2) := by
    have h1 : Tendsto (fun s : ℝ => s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ξ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ξ
    have h2 : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t + 0 * ξ)) :=
      tendsto_const_nhds.add h1
    simpa [hzb] using h2
  have hboxE := eventually_centerBase_mem_box (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hboxX := eventually_centerBase_mem_box_x (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hboxU := eventually_centerBase_mem_box_u (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hintX := eventually_interior_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hintU := eventually_interior_stateInterval (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hXmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hJmemX : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x' ∈ Icc (min (P.x0 t) (P.x0 t + s * ξ)) (max (P.x0 t) (P.x0 t + s * ξ)),
        x' ∈ sideInterval P side t := by
    filter_upwards [hXmem] with s hs x' hx'
    exact Ioo_subset_of_convex (sideInterval_convex (P := P) side t) hX0J hs hx'
  have hVic : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Icc P.stateLo P.stateHi :=
    (hVt.eventually (Ioo_mem_nhds hzb1.1 hzb1.2)).mono fun s hs => Ioo_subset_Icc_self hs
  have hUmem : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ u' ∈ Icc (min zb.1 (centerBase P φm φp E D side s ξ t p))
          (max zb.1 (centerBase P φm φp E D side s ξ t p)),
        u' ∈ interior (Icc P.stateLo P.stateHi) := by
    filter_upwards [hVt.eventually (Ioo_mem_nhds hzb1.1 hzb1.2)] with s hs u' hu'
    rw [interior_Icc]
    exact Ioo_subset_of_convex (convex_Ioo P.stateLo P.stateHi) hzb1 hs hu'
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsE : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < E := hid.eventually (Iio_mem_nhds hE)
  have hs1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 := hid.eventually (Iio_mem_nhds one_pos)

  have hM0 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M)
      / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := centerBase_sq_expansion (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      i hO hξ
    refine h.congr' ?_
    filter_upwards [] with s
    simp only [hzb, hB, hM, Bcoef, Mcoef]
  have hM1 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsq := div_of_div_sq (f := fun s : ℝ =>
      centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M) hM0
    have hsm : Tendsto (fun s : ℝ => s * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.mul_const M
    have hsum : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M)
        / s + s * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := hsq.add hsm
      simpa using h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
  have hMu : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
      * (centerBase P φm φp E D side s ξ t p - zb.1 + s * B) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 + s * B) / s)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * B)) := by
      have h2' : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s
          + 2 * B) (𝓝[>] (0 : ℝ)) (𝓝 (2 * B)) := by
        simpa using hM1.add_const (2 * B)
      refine h2'.congr' ?_
      filter_upwards [eventually_ne_zero_gt] with s hs
      field_simp
      ring
    have hprod : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s
        * ((centerBase P φm φp E D side s ξ t p - zb.1 + s * B) / s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hM1.mul h2
      simpa using h
    refine hprod.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
  have hMxi : Tendsto (fun s : ℝ => (s * ξ) * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
      / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => ξ * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := hM1.const_mul ξ
      simpa using h2
    refine h.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
  have hMeps : Tendsto (fun s : ℝ => s * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
      / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hM1.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
  set R1 : ℝ → ℝ := fun s => asl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), s)
      - asl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - s * Ae ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - s ^ 2 / 2 * Aee ((zb.1, zb.2), 0) with hR1
  set R2 : ℝ → ℝ := fun s => asl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - asl P side t ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - (P.x0 t + s * ξ - zb.2) * Ax ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - (P.x0 t + s * ξ - zb.2) ^ 2 / 2 * Axx ((zb.1, zb.2), 0) with hR2
  set R4 : ℝ → ℝ := fun s => asl P side t ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - asl P side t ((zb.1, zb.2), 0)
      - (centerBase P φm φp E D side s ξ t p - zb.1) * Au ((zb.1, zb.2), 0)
      - (centerBase P φm φp E D side s ξ t p - zb.1) ^ 2 / 2 * Auu ((zb.1, zb.2), 0) with hR4
  set R3 : ℝ → ℝ := fun s => Ae ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - Ae ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - (P.x0 t + s * ξ - zb.2) * Axe ((centerBase P φm φp E D side s ξ t p, zb.2), 0) with hR3
  set R8 : ℝ → ℝ := fun s => Axe ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - Axe ((zb.1, zb.2), 0) with hR8
  set R5 : ℝ → ℝ := fun s => Ax ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - Ax ((zb.1, zb.2), 0)
      - (centerBase P φm φp E D side s ξ t p - zb.1) * Aux ((zb.1, zb.2), 0) with hR5
  set R7 : ℝ → ℝ := fun s => Ae ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - Ae ((zb.1, zb.2), 0)
      - (centerBase P φm φp E D side s ξ t p - zb.1) * Aue ((zb.1, zb.2), 0) with hR7
  set RM : ℝ → ℝ := fun s =>
      (centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M) * Au ((zb.1, zb.2), 0)
      + ((centerBase P φm φp E D side s ξ t p - zb.1) ^ 2 - (s * B) ^ 2) / 2 * Auu ((zb.1, zb.2), 0)
      + (s * ξ) * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) * Aux ((zb.1, zb.2), 0)
      + s * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) * Aue ((zb.1, zb.2), 0) with hRM
  set Rsum : ℝ → ℝ := fun s => ((((((R1 s + R2 s) + R4 s) + s * R3 s)
      + (P.x0 t + s * ξ - zb.2) * R5 s) + s * R7 s)
      + s * (P.x0 t + s * ξ - zb.2) * R8 s) + RM s with hRsum
  have hbM : Tendsto (fun s : ℝ => RM s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M)
        * Au ((zb.1, zb.2), 0) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_comm] using div_sq_const_mul (Au ((zb.1, zb.2), 0)) hM0
    have h2 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * (centerBase P φm φp E D side s ξ t p - zb.1 + s * B) / s ^ 2
        * ((2 : ℝ)⁻¹ * Auu ((zb.1, zb.2), 0))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := div_sq_const_mul ((2 : ℝ)⁻¹ * Auu ((zb.1, zb.2), 0)) hMu
      refine h.congr' ?_
      filter_upwards [] with s
      ring
    have h3 : Tendsto (fun s : ℝ => (s * ξ)
        * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) * Aux ((zb.1, zb.2), 0) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := div_sq_const_mul (Aux ((zb.1, zb.2), 0)) hMxi
      refine h.congr' ?_
      filter_upwards [] with s
      ring
    have h4 : Tendsto (fun s : ℝ => s * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * Aue ((zb.1, zb.2), 0) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := div_sq_const_mul (Aue ((zb.1, zb.2), 0)) hMeps
      refine h.congr' ?_
      filter_upwards [] with s
      ring
    have hsum : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * M)
        * Au ((zb.1, zb.2), 0) / s ^ 2
        + (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * (centerBase P φm φp E D side s ξ t p - zb.1 + s * B) / s ^ 2
        * ((2 : ℝ)⁻¹ * Auu ((zb.1, zb.2), 0))
        + (s * ξ) * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * Aux ((zb.1, zb.2), 0) / s ^ 2
        + s * (centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * Aue ((zb.1, zb.2), 0) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((h1.add h2).add h3).add h4
      simpa using h
    refine hsum.congr' ?_
    filter_upwards [] with s
    simp only [hRM]
    ring
  set Cc : ℝ := |B| + 1 with hCc
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hDu : ∀ᶠ s in 𝓝[>] (0 : ℝ), |centerBase P φm φp E D side s ξ t p - zb.1| ≤ s * Cc := by
    have h1 := eventually_abs_le_of_tendsto_zero hM1 one_pos
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hsp
    have hsp' : (0 : ℝ) < s := hsp
    have hsplit : centerBase P φm φp E D side s ξ t p - zb.1
        = s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s) + s * B := by
      field_simp
      ring
    rw [hsplit]
    calc |s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s) + s * B|
        ≤ |s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s)| + |s * B| :=
          abs_add_le _ _
      _ = s * |(centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s| + s * |B| := by
          rw [abs_mul, abs_mul, abs_of_pos hsp']
      _ ≤ s * 1 + s * |B| := by
          have h2 : (0:ℝ) ≤ s := hsp'.le
          nlinarith [abs_nonneg B, hs]
      _ = s * Cc := by rw [hCc]; ring
  have hb1 : Tendsto (fun s : ℝ => R1 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 1) (by norm_num) ?_
    intro d hd
    have osc := eventually_eps_slab (F := Aee) (K := boxT P E side t) (zb := zb) cAee
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxE hd
    filter_upwards [osc, hboxE, hsE, self_mem_nhdsWithin] with s hosc hmem hsE' hsp
    have hsp' : (0:ℝ) < s := hsp
    have ht := taylor2_eps (F := asl P side t)
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      (s := s) (c := Aee ((zb.1, zb.2), 0)) (ε := d)
      hA3 hKdiff hmem hsp' hsE'.le
      (fun e he => by simpa only [hAee, boxT] using hosc e (Ioo_subset_Icc_self he))
    have h1 : |R1 s| ≤ d * s ^ 2 := by
      rw [hR1]
      simpa only [hAe, hAee, boxT] using ht
    have hs2 : (0:ℝ) < s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    calc |R1 s| ≤ d * s ^ 2 := h1
      _ = 1 * d * s ^ 2 := by ring
  have hb2 : Tendsto (fun s : ℝ => R2 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := ξ ^ 2) (by positivity) ?_
    intro d hd
    have osc := eventually_x_slab (F := Axx) (K := boxT P E side t) (zb := zb) cAxx
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxX hd
    filter_upwards [osc, hboxX, hVic, hJmemX, hintX, self_mem_nhdsWithin] with s hosc hmem hvic hJmem hint hsp
    have hsp' : (0:ℝ) < s := hsp
    have ht := taylor2_x (F := asl P side t) (u := centerBase P φm φp E D side s ξ t p)
      (a := zb.2) (b := P.x0 t + s * ξ) (c := Axx ((zb.1, zb.2), 0)) (ε := d)
      hA3 hKdiff hvic ⟨le_rfl, hE.le⟩ hJmem hint
      (fun x' hx' => by simpa only [hAxx, boxT] using hosc x' (Ioo_subset_Icc_self hx'))
    have hsq : (max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)) ^ 2
        = ξ ^ 2 * s ^ 2 := by
      have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
      rw [max_sub_min_eq_abs, hba, abs_mul, abs_of_pos hsp', mul_pow, sq_abs]
      ring
    have h1 : |R2 s| ≤ d * ξ ^ 2 * s ^ 2 := by
      have h2 : |R2 s| ≤ d * (max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)) ^ 2 := by
        rw [hR2]
        simpa only [hAx, hAxx, boxT] using ht
      rw [hsq] at h2
      calc |R2 s| ≤ d * (ξ ^ 2 * s ^ 2) := h2
        _ = d * ξ ^ 2 * s ^ 2 := by ring
    have hs2 : (0:ℝ) < s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    calc |R2 s| ≤ d * ξ ^ 2 * s ^ 2 := h1
      _ = ξ ^ 2 * d * s ^ 2 := by ring
  have hb4 : Tendsto (fun s : ℝ => R4 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := Cc ^ 2) (by positivity) ?_
    intro d hd
    have osc := eventually_u_slab (F := Auu) (K := boxT P E side t) (zb := zb) cAuu
      (u := fun s => centerBase P φm φp E D side s ξ t p) hVt hboxU hd
    filter_upwards [osc, hboxU, hUmem, hDu, self_mem_nhdsWithin] with s hosc hmem hint hDu' hsp
    have hsp' : (0:ℝ) < s := hsp
    have ht := taylor2_u (F := asl P side t) (x := zb.2) (a := zb.1)
      (b := centerBase P φm φp E D side s ξ t p) (c := Auu ((zb.1, zb.2), 0)) (ε := d)
      hA3 hKdiff hzb2 ⟨le_rfl, hE.le⟩ hint
      (fun u' hu' => by simpa only [hAuu, boxT] using hosc u' (Ioo_subset_Icc_self hu'))
    have hsq : (max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p))
        = |centerBase P φm φp E D side s ξ t p - zb.1| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    have h2 : |R4 s| ≤ d * (max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)) ^ 2 := by
      rw [hR4]
      simpa only [hAu, hAuu, boxT] using ht
    rw [hsq, sq_abs] at h2
    have hs2 : (0:ℝ) < s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    have hd2 : (centerBase P φm φp E D side s ξ t p - zb.1) ^ 2 ≤ (s * Cc) ^ 2 := by
      have h4 : (centerBase P φm φp E D side s ξ t p - zb.1) ^ 2
          = |centerBase P φm φp E D side s ξ t p - zb.1| ^ 2 := (sq_abs _).symm
      rw [h4]
      exact pow_le_pow_left₀ (abs_nonneg _) hDu' 2
    calc |R4 s| ≤ d * (centerBase P φm φp E D side s ξ t p - zb.1) ^ 2 := h2
      _ ≤ d * (s * Cc) ^ 2 := by
          have hd' : (0:ℝ) ≤ d := hd.le
          exact mul_le_mul_of_nonneg_left hd2 hd'
      _ = Cc ^ 2 * d * s ^ 2 := by ring
  have hb3 : Tendsto (fun s : ℝ => (s * R3 s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 2 * |ξ|) (by positivity) ?_
    intro d hd
    have osc := eventually_x_slab (F := Axe) (K := boxT P E side t) (zb := zb) cAxe
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxX hd
    filter_upwards [osc, hboxX, hVic, hJmemX, hintX, self_mem_nhdsWithin] with s hosc hmem hvic hJmem hint hsp
    have hsp' : (0:ℝ) < s := hsp
    have hC : ∀ x' ∈ Ioo (min zb.2 (P.x0 t + s * ξ)) (max zb.2 (P.x0 t + s * ξ)),
        |Axe ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - Axe ((centerBase P φm φp E D side s ξ t p, zb.2), 0)| ≤ 2 * d := by
      intro x' hx'
      have h1 := hosc x' (Ioo_subset_Icc_self hx')
      have h2 := hosc zb.2 ⟨min_le_left _ _, le_max_left _ _⟩
      have hsplit : Axe ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - Axe ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
          = (Axe ((centerBase P φm φp E D side s ξ t p, x'), 0) - Axe ((zb.1, zb.2), 0))
            - (Axe ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - Axe ((zb.1, zb.2), 0)) := by
        ring
      rw [hsplit, abs_le]
      constructor <;> nlinarith [abs_le.mp h1, abs_le.mp h2]
    have hAe2 : ContDiffOn ℝ 2 Ae (boxT P E side t) := by
      rw [hAe]
      exact direction_smooth hKdiff (n := 2) hA3 ((0, 0), 1)
    have ht := taylor1_x (F := Ae) (u := centerBase P φm φp E D side s ξ t p)
      (a := zb.2) (b := P.x0 t + s * ξ) (ε := 2 * d)
      hAe2 hvic ⟨le_rfl, hE.le⟩ hJmem hint
      (fun x' hx' => by simpa only [hAe, hAxe, boxT] using hC x' hx')
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    have h1 : |R3 s| ≤ 2 * d * (s * |ξ|) := by
      have h2 : |R3 s| ≤ (2 * d) * (max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)) := by
        rw [hR3]
        simpa only [hAe, hAxe, boxT] using ht
      have hsq : max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)
          = s * |ξ| := by
        rw [max_sub_min_eq_abs, hba, abs_mul, abs_of_pos hsp']
      rw [hsq] at h2
      exact h2
    have hrw : s * R3 s / s ^ 2 = R3 s / s := by field_simp
    rw [hrw, abs_div, abs_of_pos hsp', div_le_iff₀ hsp']
    calc |R3 s| ≤ 2 * d * (s * |ξ|) := h1
      _ = (2 * |ξ|) * d * s := by ring
  have hb5 : Tendsto (fun s : ℝ => ((P.x0 t + s * ξ - zb.2) * R5 s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := |ξ| * Cc) (by positivity) ?_
    intro d hd
    have osc := eventually_u_slab (F := Aux) (K := boxT P E side t) (zb := zb) cAux
      (u := fun s => centerBase P φm φp E D side s ξ t p) hVt hboxU hd
    filter_upwards [osc, hboxU, hUmem, hDu, self_mem_nhdsWithin] with s hosc hmem hint hDu' hsp
    have hsp' : (0:ℝ) < s := hsp
    have hAx2 : ContDiffOn ℝ 2 Ax (boxT P E side t) := by
      rw [hAx]
      exact direction_smooth hKdiff (n := 2) hA3 ((0, 1), 0)
    have ht := taylor1_u (F := Ax) (x := zb.2) (a := zb.1)
      (b := centerBase P φm φp E D side s ξ t p) (ε := d)
      hAx2 hzb2 ⟨le_rfl, hE.le⟩ hint
      (fun u' hu' => by simpa only [hAx, hAux, boxT] using hosc u' (Ioo_subset_Icc_self hu'))
    have hsq : max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)
        = |centerBase P φm φp E D side s ξ t p - zb.1| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    have h2 : |R5 s| ≤ d * (max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)) := by
      rw [hR5]
      simpa only [hAx, hAux, boxT] using ht
    rw [hsq] at h2
    have h3 : |R5 s| ≤ d * (s * Cc) := by
      calc |R5 s| ≤ d * |centerBase P φm φp E D side s ξ t p - zb.1| := h2
        _ ≤ d * (s * Cc) := by
            have hd' : (0:ℝ) ≤ d := hd.le
            exact mul_le_mul_of_nonneg_left hDu' hd'
    have hs2 : (0:ℝ) < s ^ 2 := by positivity
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    rw [hba, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    rw [show s * ξ * R5 s = s * (ξ * R5 s) by ring, abs_mul, abs_mul, abs_of_pos hsp']
    calc s * (|ξ| * |R5 s|) ≤ s * (|ξ| * (d * (s * Cc))) := by
          have h0 : (0:ℝ) ≤ |ξ| := abs_nonneg ξ
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h0) hsp'.le
      _ = (|ξ| * Cc) * d * s ^ 2 := by ring
  have hb7 : Tendsto (fun s : ℝ => (s * R7 s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := Cc) (by positivity) ?_
    intro d hd
    have osc := eventually_u_slab (F := Aue) (K := boxT P E side t) (zb := zb) cAue
      (u := fun s => centerBase P φm φp E D side s ξ t p) hVt hboxU hd
    filter_upwards [osc, hboxU, hUmem, hDu, self_mem_nhdsWithin] with s hosc hmem hint hDu' hsp
    have hsp' : (0:ℝ) < s := hsp
    have hAe2 : ContDiffOn ℝ 2 Ae (boxT P E side t) := by
      rw [hAe]
      exact direction_smooth hKdiff (n := 2) hA3 ((0, 0), 1)
    have ht := taylor1_u (F := Ae) (x := zb.2) (a := zb.1)
      (b := centerBase P φm φp E D side s ξ t p) (ε := d)
      hAe2 hzb2 ⟨le_rfl, hE.le⟩ hint
      (fun u' hu' => by simpa only [hAe, hAue, boxT] using hosc u' (Ioo_subset_Icc_self hu'))
    have hsq : max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)
        = |centerBase P φm φp E D side s ξ t p - zb.1| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    have h2 : |R7 s| ≤ d * (max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)) := by
      rw [hR7]
      simpa only [hAe, hAue, boxT] using ht
    rw [hsq] at h2
    have hrw : s * R7 s / s ^ 2 = R7 s / s := by field_simp
    rw [hrw, abs_div, abs_of_pos hsp', div_le_iff₀ hsp']
    calc |R7 s| ≤ d * |centerBase P φm φp E D side s ξ t p - zb.1| := h2
      _ ≤ d * (s * Cc) := by
          have hd' : (0:ℝ) ≤ d := hd.le
          exact mul_le_mul_of_nonneg_left hDu' hd'
      _ = Cc * d * s := by ring
  have hb6 : Tendsto (fun s : ℝ => (s * (P.x0 t + s * ξ - zb.2) * R8 s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := |ξ|) (by positivity) ?_
    intro d hd
    have osc := eventually_u_slab (F := Axe) (K := boxT P E side t) (zb := zb) cAxe
      (u := fun s => centerBase P φm φp E D side s ξ t p) hVt hboxU hd
    filter_upwards [osc, hboxU, self_mem_nhdsWithin] with s hosc hmem hsp
    have hsp' : (0:ℝ) < s := hsp
    have h1 : |R8 s| ≤ d := by
      rw [hR8]
      exact hosc (centerBase P φm φp E D side s ξ t p) ⟨min_le_right _ _, le_max_right _ _⟩
    have hs2 : (0:ℝ) < s ^ 2 := by positivity
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    rw [hba, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    rw [show s * (s * ξ) * R8 s = s ^ 2 * (ξ * R8 s) by ring, abs_mul, abs_of_pos hs2, abs_mul]
    calc s ^ 2 * (|ξ| * |R8 s|) ≤ s ^ 2 * (|ξ| * d) := by
          have h0 : (0:ℝ) ≤ s ^ 2 * |ξ| := by positivity
          calc s ^ 2 * (|ξ| * |R8 s|) = s ^ 2 * |ξ| * |R8 s| := by ring
            _ ≤ s ^ 2 * |ξ| * d := mul_le_mul_of_nonneg_left h1 h0
            _ = s ^ 2 * (|ξ| * d) := by ring
      _ = |ξ| * d * s ^ 2 := by ring
  have hc1 : coefA1 P E side t (base3 P φm φp D side ξ t p) ξ (Bcoef P φm φp D E side ξ t p)
      = Au ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * B + ξ * Ax ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) + Ae ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) := rfl
  have hc2 : coefA2 P E side t (base3 P φm φp D side ξ t p) ξ (Bcoef P φm φp D E side ξ t p)
      (Mcoef P φm φp D E side ξ t)
      = Au ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * M + (2 : ℝ)⁻¹ * Auu ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * B ^ 2
        + ξ * Aux ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * B + Aue ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * B
        + (2 : ℝ)⁻¹ * ξ ^ 2 * Axx ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) + ξ * Axe ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0)
        + (2 : ℝ)⁻¹ * Aee ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) := rfl
  have hcomb : Tendsto (fun s : ℝ => Rsum s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h12 := div_sq_add hb1 hb2
    have h124 := div_sq_add h12 hb4
    have h1243 := div_sq_add h124 hb3
    have h12435 := div_sq_add h1243 hb5
    have h124357 := div_sq_add h12435 hb7
    have h1243578 := div_sq_add h124357 hb6
    have hAll := div_sq_add h1243578 hbM
    refine hAll.congr' ?_
    filter_upwards [] with s
    simp only [hRsum]
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hsp
  have hsp' : (0:ℝ) < s := hsp
  have hsne : s ≠ 0 := ne_of_gt hsp'
  rw [hc1, hc2]
  simp only [hRsum, hR1, hR2, hR4, hR3, hR8, hR5, hR7, hRM, hzb, hB, hM, asl, base3]
  field_simp
  ring
theorem div_s_add {f g : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : Tendsto (fun s => g s / s) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (f s + g s) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => f s / s + g s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 := hf.add hg
    simpa using h2
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  rw [add_div]
set_option maxHeartbeats 2000000 in
theorem f_curve_expansion {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side)
    (hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi) :
    Tendsto (fun s : ℝ => (sideF P side (centerBase P φm φp E D side s ξ t p) (P.x0 t + s * ξ) t s
        - (fsl P side t (base3 P φm φp D side ξ t p)
          + s * coefF1 P E side t (base3 P φm φp D side ξ t p) ξ
              (Bcoef P φm φp D E side ξ t p))) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hE : 0 < E := i.toInputs.hE
  have hX0J : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t)
      (i.toInputs.h.geometry.interface_inside t)
  set zb : ℝ × ℝ := (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t) with hzb
  have hzb1 : zb.1 ∈ Ioo P.stateLo P.stateHi := by rw [hzb]; exact hu
  have hzb2 : zb.2 ∈ sideInterval P side t := by rw [hzb]; exact hX0J
  have hz0K : ((zb.1, zb.2), (0 : ℝ)) ∈ boxT P E side t :=
    ⟨⟨Ioo_subset_Icc_self hzb1, hzb2⟩, ⟨le_rfl, hE.le⟩⟩
  set B : ℝ := Bcoef P φm φp D E side ξ t p with hB
  have hf3 : ContDiffOn ℝ 3 (fsl P side t) (boxT P E side t) := fsl_contDiffOn i side t
  have hf2 : ContDiffOn ℝ 2 (fsl P side t) (boxT P E side t) := hf3.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fsl P side t) (boxT P E side t) := hf3.of_le (by norm_num)
  have hKdiff : UniqueDiffOn ℝ (boxT P E side t) := boxT_uniqueDiff i side t
  set fE : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (fsl P side t) ((0, 0), 1) q with hfE
  set fX : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (fsl P side t) ((0, 1), 0) q with hfX
  set fU : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (fsl P side t) ((1, 0), 0) q with hfU
  set fXE : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun q => direction (boxT P E side t) (direction (boxT P E side t) (fsl P side t) ((0, 0), 1))
      ((0, 1), 0) q with hfXE
  have cfE : ContinuousWithinAt fE (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hfE]
    exact (direction_smooth hKdiff (n := 1) hf2 ((0, 0), 1)).continuousOn.continuousWithinAt hz0K
  have cfX : ContinuousWithinAt fX (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hfX]
    exact (direction_smooth hKdiff (n := 1) hf2 ((0, 1), 0)).continuousOn.continuousWithinAt hz0K
  have cfU : ContinuousWithinAt fU (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hfU]
    exact (direction_smooth hKdiff (n := 1) hf2 ((1, 0), 0)).continuousOn.continuousWithinAt hz0K
  have cfXE : ContinuousWithinAt fXE (boxT P E side t) ((zb.1, zb.2), 0) := by
    rw [hfXE]
    exact (direction_two_continuousOn hKdiff hf3
      (v := ((0, 0), 1)) (w := ((0, 1), 0))).continuousWithinAt hz0K
  have hVt : Tendsto (fun s : ℝ => centerBase P φm φp E D side s ξ t p) (𝓝[>] (0 : ℝ)) (𝓝 zb.1) := by
    have h := tendsto_centerBase_zero (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      i hO hξ
    simpa [hzb] using h
  have hXt : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 zb.2) := by
    have h1 : Tendsto (fun s : ℝ => s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ξ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ξ
    have h2 : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t + 0 * ξ)) :=
      tendsto_const_nhds.add h1
    simpa [hzb] using h2
  have hboxE := eventually_centerBase_mem_box (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hboxX := eventually_centerBase_mem_box_x (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hboxU := eventually_centerBase_mem_box_u (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hintX := eventually_interior_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hintU := eventually_interior_stateInterval (P := P) (side := side) (D := D) (ξ := ξ) (t := t)
    (p := p) i hO hξ hu
  have hXmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hJmemX : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x' ∈ Icc (min (P.x0 t) (P.x0 t + s * ξ)) (max (P.x0 t) (P.x0 t + s * ξ)),
        x' ∈ sideInterval P side t := by
    filter_upwards [hXmem] with s hs x' hx'
    exact Ioo_subset_of_convex (sideInterval_convex (P := P) side t) hX0J hs hx'
  have hVic : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      centerBase P φm φp E D side s ξ t p ∈ Icc P.stateLo P.stateHi :=
    (hVt.eventually (Ioo_mem_nhds hzb1.1 hzb1.2)).mono fun s hs => Ioo_subset_Icc_self hs
  have hUmem : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ u' ∈ Icc (min zb.1 (centerBase P φm φp E D side s ξ t p))
          (max zb.1 (centerBase P φm φp E D side s ξ t p)),
        u' ∈ interior (Icc P.stateLo P.stateHi) := by
    filter_upwards [hVt.eventually (Ioo_mem_nhds hzb1.1 hzb1.2)] with s hs u' hu'
    rw [interior_Icc]
    exact Ioo_subset_of_convex (convex_Ioo P.stateLo P.stateHi) hzb1 hs hu'
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsE : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < E := hid.eventually (Iio_mem_nhds hE)
  have hs1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 := hid.eventually (Iio_mem_nhds one_pos)
  have hM1 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hM0 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B
        - s ^ 2 * Mcoef P φm φp D E side ξ t) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := centerBase_sq_expansion (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
        i hO hξ
      refine h.congr' ?_
      filter_upwards [] with s
      simp only [hzb, hB, Bcoef, Mcoef]
    have hsq := div_of_div_sq (f := fun s : ℝ =>
      centerBase P φm φp E D side s ξ t p - zb.1 - s * B - s ^ 2 * Mcoef P φm φp D E side ξ t) hM0
    have hsm : Tendsto (fun s : ℝ => s * Mcoef P φm φp D E side ξ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.mul_const (Mcoef P φm φp D E side ξ t)
    have hsum : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B
        - s ^ 2 * Mcoef P φm φp D E side ξ t) / s + s * Mcoef P φm φp D E side ξ t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := hsq.add hsm
      simpa using h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
  set Cc : ℝ := |B| + 1 with hCc
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hDu : ∀ᶠ s in 𝓝[>] (0 : ℝ), |centerBase P φm φp E D side s ξ t p - zb.1| ≤ s * Cc := by
    have h1 := eventually_abs_le_of_tendsto_zero hM1 one_pos
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hsp
    have hsp' : (0 : ℝ) < s := hsp
    have hsplit : centerBase P φm φp E D side s ξ t p - zb.1
        = s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s) + s * B := by
      field_simp
      ring
    rw [hsplit]
    calc |s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s) + s * B|
        ≤ |s * ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s)| + |s * B| :=
          abs_add_le _ _
      _ = s * |(centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s| + s * |B| := by
          rw [abs_mul, abs_mul, abs_of_pos hsp']
      _ ≤ s * 1 + s * |B| := by
          have h2 : (0:ℝ) ≤ s := hsp'.le
          nlinarith [abs_nonneg B, hs]
      _ = s * Cc := by rw [hCc]; ring

  have hpathU : Tendsto (fun s : ℝ => ((centerBase P φm φp E D side s ξ t p, zb.2), (0 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝[boxT P E side t] ((zb.1, zb.2), 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p, zb.2))
          (𝓝[>] (0 : ℝ)) (𝓝 (zb.1, zb.2)) := by
        have h2 := hVt.prodMk (tendsto_const_nhds (x := zb.2))
        rw [← nhds_prod_eq] at h2
        simpa using h2
      have h3 := h1.prodMk (tendsto_const_nhds (x := (0 : ℝ)))
      rw [← nhds_prod_eq] at h3
      simpa using h3
    · filter_upwards [hVic] with s hs
      exact ⟨⟨hs, hzb2⟩, ⟨le_rfl, hE.le⟩⟩
  have hlimFX : Tendsto (fun s : ℝ => fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (fX ((zb.1, zb.2), 0))) := by
    have h := Filter.Tendsto.comp (show Tendsto fX (𝓝[boxT P E side t] ((zb.1, zb.2), 0))
      (𝓝 (fX ((zb.1, zb.2), 0))) from cfX) hpathU
    simpa [Function.comp_def] using h
  have hlimFE : Tendsto (fun s : ℝ => fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (fE ((zb.1, zb.2), 0))) := by
    have h := Filter.Tendsto.comp (show Tendsto fE (𝓝[boxT P E side t] ((zb.1, zb.2), 0))
      (𝓝 (fE ((zb.1, zb.2), 0))) from cfE) hpathU
    simpa [Function.comp_def] using h
  have hlimFXE : Tendsto (fun s : ℝ => fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (fXE ((zb.1, zb.2), 0))) := by
    have h := Filter.Tendsto.comp (show Tendsto fXE (𝓝[boxT P E side t] ((zb.1, zb.2), 0))
      (𝓝 (fXE ((zb.1, zb.2), 0))) from cfXE) hpathU
    simpa [Function.comp_def] using h

  set N1 : ℝ → ℝ := fun s => fsl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), s)
      - fsl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - s * fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0) with hN1
  set N2 : ℝ → ℝ := fun s => fsl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - fsl P side t ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - (P.x0 t + s * ξ - zb.2) * fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) with hN2
  set N4 : ℝ → ℝ := fun s => fsl P side t ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - fsl P side t ((zb.1, zb.2), 0)
      - (centerBase P φm φp E D side s ξ t p - zb.1) * fU ((zb.1, zb.2), 0) with hN4
  set N3 : ℝ → ℝ := fun s => s * (fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
      - fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
      - (P.x0 t + s * ξ - zb.2) * fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)) with hN3
  set N8 : ℝ → ℝ := fun s => s * (P.x0 t + s * ξ - zb.2)
      * (fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fXE ((zb.1, zb.2), 0)) with hN8
  set NA : ℝ → ℝ := fun s =>
      (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) * fU ((zb.1, zb.2), 0)
      + s * ξ * (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fX ((zb.1, zb.2), 0))
      + s * (fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fE ((zb.1, zb.2), 0))
      + s * (P.x0 t + s * ξ - zb.2) * fXE ((zb.1, zb.2), 0) with hNA

  have hP1 : Tendsto (fun s : ℝ => N1 s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 2) (by norm_num) ?_
    intro d hd
    have osc := eventually_eps_slab (F := fE) (K := boxT P E side t) (zb := zb) cfE
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxE hd
    filter_upwards [osc, hboxE, hsE, self_mem_nhdsWithin] with s hosc hmem hsE' hsp
    have hsp' : (0:ℝ) < s := hsp
    have hC : ∀ e ∈ Ioo (0 : ℝ) s,
        |fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), e)
          - fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), (0:ℝ))| ≤ 2 * d := by
      intro e he
      have h1 := hosc e (Ioo_subset_Icc_self he)
      have h2 := hosc 0 ⟨le_rfl, hsp'.le⟩
      have hsplit : fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), e)
          - fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
          = (fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), e) - fE ((zb.1, zb.2), 0))
            - (fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0) - fE ((zb.1, zb.2), 0)) := by
        ring
      rw [hsplit]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp h1, abs_le.mp h2]
    have ht := taylor1_eps (F := fsl P side t)
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      (s := s) (ε := 2 * d) hf2 hmem hsp' hsE'.le
      (fun e he => by simpa only [hfE, boxT] using hC e he)
    have h1 : |N1 s| ≤ 2 * d * s := by
      rw [hN1]
      simpa only [hfE, boxT] using ht
    have hs2 : (0:ℝ) < s := hsp'
    rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    calc |N1 s| ≤ 2 * d * s := h1
      _ = 2 * d * s := rfl
  have hP2 : Tendsto (fun s : ℝ => N2 s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 2 * |ξ|) (by positivity) ?_
    intro d hd
    have osc := eventually_x_slab (F := fX) (K := boxT P E side t) (zb := zb) cfX
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxX hd
    filter_upwards [osc, hboxX, hVic, hJmemX, hintX, self_mem_nhdsWithin] with s hosc hmem hvic hJmem hint hsp
    have hsp' : (0:ℝ) < s := hsp
    have hC : ∀ x' ∈ Ioo (min zb.2 (P.x0 t + s * ξ)) (max zb.2 (P.x0 t + s * ξ)),
        |fX ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0)| ≤ 2 * d := by
      intro x' hx'
      have h1 := hosc x' (Ioo_subset_Icc_self hx')
      have h2 := hosc zb.2 ⟨min_le_left _ _, le_max_left _ _⟩
      have hsplit : fX ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
          = (fX ((centerBase P φm φp E D side s ξ t p, x'), 0) - fX ((zb.1, zb.2), 0))
            - (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fX ((zb.1, zb.2), 0)) := by
        ring
      rw [hsplit]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp h1, abs_le.mp h2]
    have ht := taylor1_x (F := fsl P side t) (u := centerBase P φm φp E D side s ξ t p)
      (a := zb.2) (b := P.x0 t + s * ξ) (ε := 2 * d)
      hf2 hvic ⟨le_rfl, hE.le⟩ hJmem hint
      (fun x' hx' => by simpa only [hfX, boxT] using hC x' hx')
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    have hsq : max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ) = s * |ξ| := by
      rw [max_sub_min_eq_abs, hba, abs_mul, abs_of_pos hsp']
    have h1 : |N2 s| ≤ 2 * d * (s * |ξ|) := by
      have h2 : |N2 s| ≤ (2 * d) * (max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)) := by
        rw [hN2]
        simpa only [hfX, boxT] using ht
      rw [hsq] at h2
      exact h2
    rw [abs_div, abs_of_pos hsp', div_le_iff₀ hsp']
    calc |N2 s| ≤ 2 * d * (s * |ξ|) := h1
      _ = (2 * |ξ|) * d * s := by ring
  have hP4 : Tendsto (fun s : ℝ => N4 s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 2 * Cc) (by positivity) ?_
    intro d hd
    have osc := eventually_u_slab (F := fU) (K := boxT P E side t) (zb := zb) cfU
      (u := fun s => centerBase P φm φp E D side s ξ t p) hVt hboxU hd
    filter_upwards [osc, hboxU, hUmem, hDu, self_mem_nhdsWithin] with s hosc hmem hint hDu' hsp
    have hsp' : (0:ℝ) < s := hsp
    have ht := taylor1_u (F := fsl P side t) (x := zb.2) (a := zb.1)
      (b := centerBase P φm φp E D side s ξ t p) (ε := d)
      hf2 hzb2 ⟨le_rfl, hE.le⟩ hint
      (fun u' hu' => by simpa only [hfU, boxT] using hosc u' (Ioo_subset_Icc_self hu'))
    have hsq : max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)
        = |centerBase P φm φp E D side s ξ t p - zb.1| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    have h2 : |N4 s| ≤ d * (max (zb.1) (centerBase P φm φp E D side s ξ t p)
        - min (zb.1) (centerBase P φm φp E D side s ξ t p)) := by
      rw [hN4]
      simpa only [hfU, boxT] using ht
    rw [hsq] at h2
    have h3 : |N4 s| ≤ d * (s * Cc) := by
      calc |N4 s| ≤ d * |centerBase P φm φp E D side s ξ t p - zb.1| := h2
        _ ≤ d * (s * Cc) := by
            have hd' : (0:ℝ) ≤ d := hd.le
            exact mul_le_mul_of_nonneg_left hDu' hd'
    rw [abs_div, abs_of_pos hsp', div_le_iff₀ hsp']
    calc |N4 s| ≤ d * (s * Cc) := h3
      _ ≤ (2 * Cc) * d * s := by
          have hx : (0:ℝ) ≤ Cc * d * s := by positivity
          nlinarith [hd.le, hCc0, hsp'.le]
  have hP3 : Tendsto (fun s : ℝ => N3 s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := 2 * |ξ|) (by positivity) ?_
    intro d hd
    have osc := eventually_x_slab (F := fXE) (K := boxT P E side t) (zb := zb) cfXE
      (u := fun s => centerBase P φm φp E D side s ξ t p) (x := fun s => P.x0 t + s * ξ)
      hVt hXt hboxX hd
    filter_upwards [osc, hboxX, hVic, hJmemX, hintX, hs1, self_mem_nhdsWithin] with s hosc hmem hvic hJmem hint hs1' hsp
    have hsp' : (0:ℝ) < s := hsp
    have hfXE2 : ContDiffOn ℝ 2 fE (boxT P E side t) := by
      rw [hfE]
      exact direction_smooth hKdiff (n := 2) hf3 ((0, 0), 1)
    have hC : ∀ x' ∈ Ioo (min zb.2 (P.x0 t + s * ξ)) (max zb.2 (P.x0 t + s * ξ)),
        |fXE ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)| ≤ 2 * d := by
      intro x' hx'
      have h1 := hosc x' (Ioo_subset_Icc_self hx')
      have h2 := hosc zb.2 ⟨min_le_left _ _, le_max_left _ _⟩
      have hsplit : fXE ((centerBase P φm φp E D side s ξ t p, x'), 0)
          - fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
          = (fXE ((centerBase P φm φp E D side s ξ t p, x'), 0) - fXE ((zb.1, zb.2), 0))
            - (fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fXE ((zb.1, zb.2), 0)) := by
        ring
      rw [hsplit]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp h1, abs_le.mp h2]
    have ht := taylor1_x (F := fE) (u := centerBase P φm φp E D side s ξ t p)
      (a := zb.2) (b := P.x0 t + s * ξ) (ε := 2 * d)
      hfXE2 hvic ⟨le_rfl, hE.le⟩ hJmem hint
      (fun x' hx' => by simpa only [hfE, hfXE, boxT] using hC x' hx')
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    have hsq : max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ) = s * |ξ| := by
      rw [max_sub_min_eq_abs, hba, abs_mul, abs_of_pos hsp']
    have h1 : |fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
        - fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - (P.x0 t + s * ξ - zb.2) * fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)|
        ≤ 2 * d * (s * |ξ|) := by
      have h2 : |fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
          - fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
          - (P.x0 t + s * ξ - zb.2) * fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)|
          ≤ (2 * d) * (max (zb.2) (P.x0 t + s * ξ) - min (zb.2) (P.x0 t + s * ξ)) := by
        simpa only [hfE, hfXE, boxT] using ht
      rw [hsq] at h2
      exact h2
    have hrw : N3 s / s = fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
        - fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - (P.x0 t + s * ξ - zb.2) * fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) := by
      rw [hN3]
      field_simp
    rw [hrw]
    calc |fE ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), 0)
          - fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
          - (P.x0 t + s * ξ - zb.2) * fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)|
        ≤ 2 * d * (s * |ξ|) := h1
      _ ≤ (2 * |ξ|) * d := by
          have h0 : (0:ℝ) ≤ 2 * |ξ| * d := by positivity
          nlinarith [h1, hsp'.le, abs_nonneg ξ, hd.le]
  have hP8 : Tendsto (fun s : ℝ => N8 s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_mul (K := |ξ|) (by positivity) ?_
    intro d hd
    have hlim : Tendsto (fun s : ℝ => fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - fXE ((zb.1, zb.2), 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hlimFXE.sub_const (fXE ((zb.1, zb.2), 0))
      simpa using h
    filter_upwards [eventually_abs_le_of_tendsto_zero hlim (by positivity : (0:ℝ) < d), hs1,
      self_mem_nhdsWithin] with s hs hs1' hsp'
    have hba : P.x0 t + s * ξ - zb.2 = s * ξ := by rw [hzb]; ring
    have hrw : N8 s / s = s * ξ * (fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - fXE ((zb.1, zb.2), 0)) := by
      simp only [hN8]
      rw [hba]
      field_simp
    rw [hrw, abs_mul, abs_mul]
    calc |s| * |ξ| * |fXE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fXE ((zb.1, zb.2), 0)|
        ≤ |s| * |ξ| * d := by
          have h0 : (0:ℝ) ≤ |s| * |ξ| := by positivity
          exact mul_le_mul_of_nonneg_left hs h0
      _ ≤ 1 * |ξ| * d := by
          have h0 : (0:ℝ) ≤ |ξ| * d := by positivity
          have h1 : |s| ≤ 1 := by rw [abs_of_pos hsp']; exact hs1'.le
          calc |s| * |ξ| * d = |s| * (|ξ| * d) := by ring
            _ ≤ 1 * (|ξ| * d) := mul_le_mul_of_nonneg_right h1 h0
            _ = 1 * |ξ| * d := by ring
      _ = |ξ| * d := by ring
  have hPA : Tendsto (fun s : ℝ => NA s / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (centerBase P φm φp E D side s ξ t p - zb.1 - s * B) / s
        * fU ((zb.1, zb.2), 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hM1.mul_const (fU ((zb.1, zb.2), 0))
      simpa using h
    have hb : Tendsto (fun s : ℝ => ξ * (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - fX ((zb.1, zb.2), 0))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (hlimFX.sub_const (fX ((zb.1, zb.2), 0))).const_mul ξ
      simpa using h0
    have hc : Tendsto (fun s : ℝ => fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0)
        - fE ((zb.1, zb.2), 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := hlimFE.sub_const (fE ((zb.1, zb.2), 0))
      simpa using h0
    have hd' : Tendsto (fun s : ℝ => (s * (P.x0 t + s * ξ - zb.2) * fXE ((zb.1, zb.2), 0)) / s)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ - zb.2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hid.mul_const ξ
        have h2 : Tendsto (fun s : ℝ => (P.x0 t - zb.2) + s * ξ) (𝓝[>] (0 : ℝ))
            (𝓝 ((P.x0 t - zb.2) + 0)) := tendsto_const_nhds.add h1
        have h3 : Tendsto (fun s : ℝ => P.x0 t + s * ξ - zb.2) (𝓝[>] (0 : ℝ))
            (𝓝 ((P.x0 t - zb.2) + 0)) := by
          refine h2.congr' ?_
          filter_upwards [] with s
          ring
        have hzb2' : P.x0 t - zb.2 = 0 := by rw [hzb]; ring
        simpa [hzb2'] using h3
      have h0 : Tendsto (fun s : ℝ => (P.x0 t + s * ξ - zb.2) * fXE ((zb.1, zb.2), 0))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := hbase.mul_const (fXE ((zb.1, zb.2), 0))
        simpa using h
      refine h0.congr' ?_
      filter_upwards [eventually_ne_zero_gt] with s hsn
      field_simp

    have hsum1 : Tendsto (fun s : ℝ => ((centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * fU ((zb.1, zb.2), 0)
        + s * ξ * (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fX ((zb.1, zb.2), 0)))
        / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply div_s_add
      · refine h1.congr' ?_
        filter_upwards [eventually_ne_zero_gt] with s hs
        field_simp
      · refine hb.congr' ?_
        filter_upwards [eventually_ne_zero_gt] with s hs
        field_simp
    have hsum2 : Tendsto (fun s : ℝ => (((centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * fU ((zb.1, zb.2), 0)
        + s * ξ * (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fX ((zb.1, zb.2), 0)))
        + s * (fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fE ((zb.1, zb.2), 0)))
        / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply div_s_add hsum1
      refine hc.congr' ?_
      filter_upwards [eventually_ne_zero_gt] with s hs
      field_simp
    have hsum3 : Tendsto (fun s : ℝ => ((((centerBase P φm φp E D side s ξ t p - zb.1 - s * B)
        * fU ((zb.1, zb.2), 0)
        + s * ξ * (fX ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fX ((zb.1, zb.2), 0)))
        + s * (fE ((centerBase P φm φp E D side s ξ t p, zb.2), 0) - fE ((zb.1, zb.2), 0)))
        + s * (P.x0 t + s * ξ - zb.2) * fXE ((zb.1, zb.2), 0)) / s)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply div_s_add hsum2
      refine hd'.congr' ?_
      filter_upwards [eventually_ne_zero_gt] with s hs
      field_simp
    refine hsum3.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hNA]

  have hkey : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (fsl P side t ((centerBase P φm φp E D side s ξ t p, P.x0 t + s * ξ), s)
        - (fsl P side t (base3 P φm φp D side ξ t p)
          + s * coefF1 P E side t (base3 P φm φp D side ξ t p) ξ (Bcoef P φm φp D E side ξ t p))) / s
      = (N1 s + N2 s + N4 s + N3 s + N8 s + NA s) / s := by
    have hcf1 : coefF1 P E side t (base3 P φm φp D side ξ t p) ξ (Bcoef P φm φp D E side ξ t p)
        = fU ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) * B
          + ξ * fX ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0)
          + fE ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0) := rfl
    filter_upwards [self_mem_nhdsWithin] with s hsp
    have hsne : s ≠ 0 := ne_of_gt hsp
    rw [hcf1]
    simp only [hN1, hN2, hN4, hN3, hN8, hNA, hzb, hB, fsl, base3]
    field_simp
    ring
  have hsplit : Tendsto (fun s : ℝ => (N1 s + N2 s + N4 s + N3 s + N8 s + NA s) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h12 := div_s_add hP1 hP2
    have h124 := div_s_add h12 hP4
    have h1243 := div_s_add h124 hP3
    have h12438 := div_s_add h1243 hP8
    have hAll := div_s_add h12438 hPA
    refine hAll.congr' ?_
    filter_upwards [] with s
    ring
  refine hsplit.congr' ?_
  filter_upwards [hkey] with s hs
  simpa [fsl] using hs.symm
end Rev128SecondOrderBarrier
