import SingularPerturbation.SecondOrder.Rev128SecOuterSource2

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
noncomputable def spaceField (A f : Coeff) (φ : Field) (x t : ℝ) : ℝ :=
  - weightA f (Function.uncurry φ) (x, t) / weightA A (Function.uncurry φ) (x, t)
theorem spaceField_apply (A f : Coeff) (φ : Field) (x t : ℝ) :
    spaceField A f φ x t
      = -f (φ x t) x t 0 / A (φ x t) x t 0 := rfl
theorem weightA_contDiffOn_three {l r E : ℝ} {D : Set (ℝ × ℝ)} {A : Coeff} {g : ℝ × ℝ → ℝ}
    (hE : 0 < E) (hA : ContDiffOn ℝ 3 (full A) (box l r E D))
    (hg : ContDiffOn ℝ 3 g D) (hr : MapsTo g D (Icc l r)) :
    ContDiffOn ℝ 3 (weightA A g) D := by
  have hgr : ContDiffOn ℝ 3 (graph g) D := hg.prodMk contDiffOn_id |>.prodMk contDiffOn_const
  refine hA.comp hgr ?_
  intro p hp
  exact ⟨⟨hr hp, hp⟩, le_rfl, hE.le⟩
theorem range_of_side {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    MapsTo (Function.uncurry (outer φm φp side)) (sideDomain P side)
      (Icc P.stateLo P.stateHi) := by
  cases side with
  | minus => exact i.toInputs.h.range_m
  | plus => exact i.toInputs.h.range_p
theorem outer_contDiffOn_three {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (Function.uncurry (outer φm φp side)) (sideDomain P side) := by
  cases side with
  | minus =>
    exact Pullback.JointCThree.left_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAm
      i.toInputs.sfm i.toInputs.hum
  | plus =>
    exact Pullback.JointCThree.right_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAp
      i.toInputs.sfp i.toInputs.hup
theorem sideA_ne_zero {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {p : ℝ × ℝ}
    (hp : p ∈ sideDomain P side) :
    sideA P side (outer φm φp side p.1 p.2) p.1 p.2 0 ≠ 0 := by
  cases side with
  | minus =>
    have h := i.toInputs.h.sign_m p hp
    simpa only [sideA, outer] using h.ne'
  | plus =>
    have h := i.toInputs.h.sign_p p hp
    simpa only [sideA, outer] using h.ne
theorem uncurry_spaceField (A f : Coeff) (φ : Field) :
    Function.uncurry (spaceField A f φ)
      = fun p : ℝ × ℝ =>
          -weightA f (Function.uncurry φ) p / weightA A (Function.uncurry φ) p := by
  funext p
  obtain ⟨x, t⟩ := p
  rfl
theorem spaceField_contDiffOn_three {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3
      (Function.uncurry (spaceField (sideA P side) (sideF P side) (outer φm φp side)))
      (sideDomain P side) := by
  have hE := i.toInputs.hE
  have hg := outer_contDiffOn_three i side
  have hr := range_of_side i side
  have hA3 : ContDiffOn ℝ 3 (full (sideA P side)) (box P.stateLo P.stateHi E
      (sideDomain P side)) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 (full (sideF P side)) (box P.stateLo P.stateHi E
      (sideDomain P side)) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  have hnum : ContDiffOn ℝ 3
      (fun p : ℝ × ℝ => weightA (sideF P side) (Function.uncurry (outer φm φp side)) p)
      (sideDomain P side) := weightA_contDiffOn_three hE hf3 hg hr
  have hden : ContDiffOn ℝ 3
      (fun p : ℝ × ℝ => weightA (sideA P side) (Function.uncurry (outer φm φp side)) p)
      (sideDomain P side) := weightA_contDiffOn_three hE hA3 hg hr
  have hdiv := hnum.neg.div hden (fun p hp => by
    obtain ⟨x, t⟩ := p
    have := sideA_ne_zero i side hp
    simp only [weightA, graph, full, Function.uncurry_apply_pair]
    exact this)
  rw [uncurry_spaceField]
  exact hdiv
theorem outer_hasDerivAt_open {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    HasDerivAt (fun y => outer φm φp side y t)
      (spaceField (sideA P side) (sideF P side) (outer φm φp side) x t) x := by
  cases side with
  | minus =>
    have h := i.toInputs.h.ode_m (x, t) hx
    simpa only [sideA, sideF, outer, spaceField, weightA, graph, full,
      Function.uncurry_apply_pair] using h
  | plus =>
    have h := i.toInputs.h.ode_p (x, t) hx
    simpa only [sideA, sideF, outer, spaceField, weightA, graph, full,
      Function.uncurry_apply_pair] using h
theorem leftClosed_subset_closure_leftOpen {x₀ : ℝ → ℝ}
    (hgeo : ∀ t, x₀ t ∈ Ioo (-1 : ℝ) 1) :
    leftClosed x₀ ⊆ closure (leftOpen x₀) := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hlt : -1 < x₀ p.2 := (hgeo p.2).1
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hcase : p.1 = -1
  · refine ⟨(-1 + min ((x₀ p.2 + 1) / 2) (ε / 2), p.2), ⟨?_, ?_⟩, ?_⟩
    · have hpos : 0 < min ((x₀ p.2 + 1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    · have hle : min ((x₀ p.2 + 1) / 2) (ε / 2) ≤ (x₀ p.2 + 1) / 2 := min_le_left _ _
      linarith
    · have hle : min ((x₀ p.2 + 1) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hpos : 0 < min ((x₀ p.2 + 1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      have hd : |p.1 - (-1 + min ((x₀ p.2 + 1) / 2) (ε / 2))|
          = min ((x₀ p.2 + 1) / 2) (ε / 2) := by
        rw [show p.1 - (-1 + min ((x₀ p.2 + 1) / 2) (ε / 2))
            = -min ((x₀ p.2 + 1) / 2) (ε / 2) by rw [hcase]; ring, abs_neg,
          abs_of_pos hpos]
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, hd,
        max_eq_left (le_of_lt hpos)]
      linarith
  · have hgt : -1 < p.1 := lt_of_le_of_ne h1 (Ne.symm hcase)
    refine ⟨(p.1 - min ((p.1 + 1) / 2) (ε / 2), p.2), ⟨?_, ?_⟩, ?_⟩
    · have hle : min ((p.1 + 1) / 2) (ε / 2) ≤ (p.1 + 1) / 2 := min_le_left _ _
      linarith
    · have hpos : 0 < min ((p.1 + 1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    · have hle : min ((p.1 + 1) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hpos : 0 < min ((p.1 + 1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      have hd : |p.1 - (p.1 - min ((p.1 + 1) / 2) (ε / 2))|
          = min ((p.1 + 1) / 2) (ε / 2) := by
        rw [show p.1 - (p.1 - min ((p.1 + 1) / 2) (ε / 2))
            = min ((p.1 + 1) / 2) (ε / 2) by ring, abs_of_pos hpos]
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, hd,
        max_eq_left (le_of_lt hpos)]
      linarith
theorem rightClosed_subset_closure_rightOpen {x₀ : ℝ → ℝ}
    (hgeo : ∀ t, x₀ t ∈ Ioo (-1 : ℝ) 1) :
    rightClosed x₀ ⊆ closure (rightOpen x₀) := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hlt : x₀ p.2 < 1 := (hgeo p.2).2
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hcase : p.1 = 1
  · refine ⟨(1 - min ((1 - x₀ p.2) / 2) (ε / 2), p.2), ⟨?_, ?_⟩, ?_⟩
    · have hle : min ((1 - x₀ p.2) / 2) (ε / 2) ≤ (1 - x₀ p.2) / 2 := min_le_left _ _
      linarith
    · have hpos : 0 < min ((1 - x₀ p.2) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    · have hle : min ((1 - x₀ p.2) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hpos : 0 < min ((1 - x₀ p.2) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      have hd : |p.1 - (1 - min ((1 - x₀ p.2) / 2) (ε / 2))|
          = min ((1 - x₀ p.2) / 2) (ε / 2) := by
        rw [show p.1 - (1 - min ((1 - x₀ p.2) / 2) (ε / 2))
            = min ((1 - x₀ p.2) / 2) (ε / 2) by rw [hcase]; ring, abs_of_pos hpos]
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, hd,
        max_eq_left (le_of_lt hpos)]
      linarith
  · have hgt : p.1 < 1 := lt_of_le_of_ne h2 hcase
    refine ⟨(p.1 + min ((1 - p.1) / 2) (ε / 2), p.2), ⟨?_, ?_⟩, ?_⟩
    · have hpos : 0 < min ((1 - p.1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    · have hle : min ((1 - p.1) / 2) (ε / 2) ≤ (1 - p.1) / 2 := min_le_left _ _
      linarith
    · have hle : min ((1 - p.1) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hpos : 0 < min ((1 - p.1) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      have hd : |p.1 - (p.1 + min ((1 - p.1) / 2) (ε / 2))|
          = min ((1 - p.1) / 2) (ε / 2) := by
        rw [show p.1 - (p.1 + min ((1 - p.1) / 2) (ε / 2))
            = -min ((1 - p.1) / 2) (ε / 2) by ring, abs_neg, abs_of_pos hpos]
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, hd,
        max_eq_left (le_of_lt hpos)]
      linarith
theorem sideOpen_subset_sideDomain (P : EquationData) (side : Side) :
    sideOpen P side ⊆ sideDomain P side := by
  cases side with
  | minus => intro p hp; exact ⟨hp.1.le, hp.2.le⟩
  | plus => intro p hp; exact ⟨hp.1.le, hp.2.le⟩
theorem sideDomain_subset_closure_sideOpen {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    sideDomain P side ⊆ closure (sideOpen P side) := by
  have hgeo := i.toInputs.h.geometry
  have hinside : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1 := hgeo.interface_inside
  cases side with
  | minus => exact leftClosed_subset_closure_leftOpen hinside
  | plus => exact rightClosed_subset_closure_rightOpen hinside
theorem uniqueDiff_sideDomain {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    UniqueDiffOn ℝ (sideDomain P side) := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  cases side with
  | minus => exact uniqueDiff_left hgeo hx1
  | plus => exact uniqueDiff_right hgeo hx1
theorem phiX_eq_spaceField {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ p ∈ sideDomain P side,
      direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) p
        = spaceField (sideA P side) (sideF P side) (outer φm φp side) p.1 p.2 := by
  have hgeo := i.toInputs.h.geometry
  have hc : Continuous P.x0 := hgeo.interface_continuous
  have hu := uniqueDiff_sideDomain i side
  have hg := outer_contDiffOn_three i side
  have hdir : ContinuousOn
      (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0))
      (sideDomain P side) :=
    (direction_smooth (n := 0) hu (hg.of_le (by norm_num)) (1, 0)).continuousOn
  have hFc : ContinuousOn
      (fun p : ℝ × ℝ => spaceField (sideA P side) (sideF P side) (outer φm φp side) p.1 p.2)
      (sideDomain P side) := (spaceField_contDiffOn_three i side).continuousOn
  have heq : EqOn
      (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0))
      (fun p : ℝ × ℝ => spaceField (sideA P side) (sideF P side) (outer φm φp side) p.1 p.2)
      (sideOpen P side) := by
    intro p hp
    have hD : sideDomain P side ∈ 𝓝 p := by
      cases side with
      | minus => exact left_nhds hc hp
      | plus => exact right_nhds hc hp
    have hp' : HasDerivAt (fun x => outer φm φp side x p.2)
        (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0) p) p.1 :=
      (interior_partials (D := sideDomain P side) (g := outer φm φp side) hD
        (hg.differentiableOn (by norm_num))).1
    exact hp'.unique (outer_hasDerivAt_open i side hp)
  intro p hp
  have hmem : p ∈ closure (sideOpen P side) := sideDomain_subset_closure_sideOpen i side hp
  have hnb : (𝓝[sideOpen P side] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have h1 : Tendsto (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0))
      (𝓝[sideOpen P side] p) (𝓝 (direction (sideDomain P side)
        (Function.uncurry (outer φm φp side)) (1, 0) p)) :=
    (hdir p hp).mono_left (nhdsWithin_mono p (sideOpen_subset_sideDomain P side))
  have h2 : Tendsto
      (fun q : ℝ × ℝ => spaceField (sideA P side) (sideF P side) (outer φm φp side) q.1 q.2)
      (𝓝[sideOpen P side] p)
      (𝓝 (spaceField (sideA P side) (sideF P side) (outer φm φp side) p.1 p.2)) :=
    (hFc p hp).mono_left (nhdsWithin_mono p (sideOpen_subset_sideDomain P side))
  have hEq : (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0))
      =ᶠ[𝓝[sideOpen P side] p]
      (fun q : ℝ × ℝ => spaceField (sideA P side) (sideF P side) (outer φm φp side) q.1 q.2) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact heq hq
  exact tendsto_nhds_unique (h1.congr' hEq) h2
noncomputable def spaceFx (D : Set (ℝ × ℝ)) (A f : Coeff) (φ : Field) (x t : ℝ) : ℝ :=
  direction D (Function.uncurry (spaceField A f φ)) (1, 0) (x, t)
theorem uncurry_spaceFx (D : Set (ℝ × ℝ)) (A f : Coeff) (φ : Field) :
    Function.uncurry (spaceFx D A f φ)
      = direction D (Function.uncurry (spaceField A f φ)) (1, 0) := by
  funext p
  obtain ⟨x, t⟩ := p
  rfl
theorem spaceFx_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2
      (Function.uncurry (spaceFx (sideDomain P side) (sideA P side) (sideF P side)
        (outer φm φp side)))
      (sideDomain P side) := by
  have hu := uniqueDiff_sideDomain i side
  have hF := spaceField_contDiffOn_three i side
  have hF' : ContDiffOn ℝ ((2 : ℕ∞ω) + 1)
      (Function.uncurry (spaceField (sideA P side) (sideF P side) (outer φm φp side)))
      (sideDomain P side) := by
    rw [show ((2 : ℕ∞ω) + 1) = 3 from by norm_num]
    exact hF
  rw [uncurry_spaceFx]
  have h := direction_smooth (n := 2) hu hF' ((1, 0) : ℝ × ℝ)
  simpa only [Nat.cast_ofNat] using h
theorem spaceFx_eq_second {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    spaceFx (sideDomain P side) (sideA P side) (sideF P side) (outer φm φp side) x t
      = direction (sideDomain P side)
          (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0)
          (x, t) := by
  have hgeo := i.toInputs.h.geometry
  have hc : Continuous P.x0 := hgeo.interface_continuous
  have hu := uniqueDiff_sideDomain i side
  have hg3 := outer_contDiffOn_three i side
  have hg2 : ContDiffOn ℝ 2 (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    hg3.of_le (by norm_num)
  have hD : sideDomain P side ∈ 𝓝 (x, t) := by
    cases side with
    | minus => exact left_nhds hc hx
    | plus => exact right_nhds hc hx

  have hlit : HasDerivAt (fun y => dx (outer φm φp side) y t)
      (direction (sideDomain P side)
        (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0)
        (x, t)) x :=
    interior_second hD hu hg2

  have hball : ∀ᶠ y in 𝓝 x, (y, t) ∈ sideOpen P side := by
    have hopen : sideOpen P side ∈ 𝓝 (x, t) := by
      have ho : IsOpen (sideOpen P side) := by
        cases side with
        | minus =>
          exact (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst (hc.comp continuous_snd))
        | plus =>
          exact (isOpen_lt (hc.comp continuous_snd) continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)
      exact ho.mem_nhds hx
    exact (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hopen
  have hdx_eq : (fun y => dx (outer φm φp side) y t)
      =ᶠ[𝓝 x] (fun y => spaceField (sideA P side) (sideF P side) (outer φm φp side) y t) := by
    filter_upwards [hball] with y hy
    exact (outer_hasDerivAt_open i side hy).deriv

  have hval : HasDerivAt (fun y => spaceField (sideA P side) (sideF P side) (outer φm φp side)
      y t) (spaceFx (sideDomain P side) (sideA P side) (sideF P side) (outer φm φp side) x t) x := by
    have := (interior_partials (D := sideDomain P side)
      (g := spaceField (sideA P side) (sideF P side) (outer φm φp side)) hD
      ((spaceField_contDiffOn_three i side).differentiableOn (by norm_num))).1
    simpa only [spaceFx, Function.uncurry_apply_pair] using this
  exact hval.unique (hlit.congr_of_eventuallyEq hdx_eq.symm)
end Rev128SecondOrderBarrier
