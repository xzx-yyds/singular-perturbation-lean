import SingularPerturbation.Rev127D4Nonlin

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

variable {P : EquationData} {ε E : ℝ}

theorem spatialC1On_mono {u : Function2} {s t : Set (ℝ × ℝ)} (h : SpatialC1On u s)
    (hst : t ⊆ s) : SpatialC1On u t where
  continuous := h.continuous.mono hst
  has_dx := fun p hp => h.has_dx p (hst hp)
  continuous_dx := h.continuous_dx.mono hst

theorem parabolicC21On_mono {u : Function2} {s t : Set (ℝ × ℝ)} (h : ParabolicC21On u s)
    (hst : t ⊆ s) : ParabolicC21On u t where
  toSpatialC1On := spatialC1On_mono h.toSpatialC1On hst
  has_dxx := fun p hp => h.has_dxx p (hst hp)
  has_dt := fun p hp => h.has_dt p (hst hp)
  continuous_dxx := h.continuous_dxx.mono hst
  continuous_dt := h.continuous_dt.mono hst

theorem rightClosed_subset_closedStrip (hgeom : PhysicalGeometry P) :
    rightClosed P.x0 ⊆ closedStrip := by
  rintro p ⟨h1, h2⟩
  have h3 := (hgeom.interface_inside p.2).1
  exact mem_closedStrip_iff.mpr ⟨by linarith, h2⟩

theorem leftOpen_subset_union : leftOpen P.x0 ⊆ leftOpen P.x0 ∪ rightOpen P.x0 := fun _ h => Or.inl h
theorem rightOpen_subset_union : rightOpen P.x0 ⊆ leftOpen P.x0 ∪ rightOpen P.x0 := fun _ h => Or.inr h

theorem mem_openStrip_of_inside (hgeom : PhysicalGeometry P) (t : ℝ) :
    (P.x0 t, t) ∈ openStrip := ⟨hgeom.interface_inside t, trivial⟩

theorem interfaceTraces_of_spatial (hgeom : PhysicalGeometry P) {u : Function2}
    (hsp : SpatialC1On u openStrip) : InterfaceTraces u P.x0 where
  left := fun t => by
    have hp := mem_openStrip_of_inside hgeom t
    have h := hsp.has_dx (P.x0 t, t) hp
    rw [derivWithin_Iio_eq_of_hasDerivAt h]
    exact h.hasDerivWithinAt
  right := fun t => by
    have hp := mem_openStrip_of_inside hgeom t
    have h := hsp.has_dx (P.x0 t, t) hp
    rw [derivWithin_Ioi_eq_of_hasDerivAt h]
    exact h.hasDerivWithinAt

theorem futureTraces_of_spatial (hgeom : PhysicalGeometry P) (τ : ℝ) {u : Function2}
    (hsp : SpatialC1On u (futureOpen τ)) : FutureTraces P τ u where
  left := fun t ht => by
    have hp : (P.x0 t, t) ∈ futureOpen τ := ⟨hgeom.interface_inside t, ht⟩
    have h := hsp.has_dx (P.x0 t, t) hp
    rw [derivWithin_Iio_eq_of_hasDerivAt h]
    exact h.hasDerivWithinAt
  right := fun t ht => by
    have hp : (P.x0 t, t) ∈ futureOpen τ := ⟨hgeom.interface_inside t, ht⟩
    have h := hsp.has_dx (P.x0 t, t) hp
    rw [derivWithin_Ioi_eq_of_hasDerivAt h]
    exact h.hasDerivWithinAt

theorem periodicClass_of_barrier_lower {α β : Function2}
    (hB : OrderedBarrierPair P ε α β) : PeriodicClass P α where
  continuous := hB.continuous_lower
  parabolic_m := parabolicC21On_mono hB.parabolic_lower
    (fun _ h => leftOpen_subset_union h)
  parabolic_p := parabolicC21On_mono hB.parabolic_lower
    (fun _ h => rightOpen_subset_union h)
  traces := hB.traces_lower
  periodic := hB.periodic_lower

theorem periodicClass_of_barrier_upper {α β : Function2}
    (hB : OrderedBarrierPair P ε α β) : PeriodicClass P β where
  continuous := hB.continuous_upper
  parabolic_m := parabolicC21On_mono hB.parabolic_upper
    (fun _ h => leftOpen_subset_union h)
  parabolic_p := parabolicC21On_mono hB.parabolic_upper
    (fun _ h => rightOpen_subset_union h)
  traces := hB.traces_upper
  periodic := hB.periodic_upper

theorem periodicClass_of_solution {u : Function2} (hgeom : PhysicalGeometry P)
    (hu : PeriodicSolution P ε u) : PeriodicClass P u where
  continuous := hu.continuous
  parabolic_m := hu.parabolic_m
  parabolic_p := hu.parabolic_p
  traces := interfaceTraces_of_spatial hgeom hu.spatial
  periodic := hu.periodic

theorem periodic_shift_invariant {A : Coeff}
    (hx0per : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (hpA : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0))
    {u : Function2} (huper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t)
    (huRange : StateRangeOn P u closedStrip) (he0 : 0 ≤ ε) (heE : ε ≤ E)
    {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hxl : x < P.x0 t) :
    ∀ m : ℤ, A (u x (t + (m : ℝ) * P.T)) x (t + (m : ℝ) * P.T) ε = A (u x t) x t ε := by
  have hx0perZ : ∀ m : ℤ, P.x0 (t + (m : ℝ) * P.T) = P.x0 t := by
    intro m
    have hper : Function.Periodic P.x0 ((m : ℝ) * P.T) :=
      Function.Periodic.int_mul hx0per m
    exact hper t
  have hmemP : ∀ s : ℝ, x < P.x0 s →
      ((u x s, (x, s)), ε) ∈ box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s hs
    exact ⟨⟨huRange (x, s) ⟨hx, trivial⟩, ⟨hx.1, hs.le⟩⟩, he0, heE⟩
  intro m
  refine Int.induction_on m ?_ ?_ ?_
  · simp
  · intro n ih
    push_cast at ih ⊢
    have hxl' : x < P.x0 (t + (n : ℝ) * P.T) := by
      have hz : P.x0 (t + (n : ℝ) * P.T) = P.x0 t := by
        have h := hx0perZ (n : ℤ)
        push_cast at h
        exact h
      rw [hz]; exact hxl
    have e : t + ((n : ℝ) + 1) * P.T = (t + (n : ℝ) * P.T) + P.T := by ring
    rw [e, huper x hx (t + (n : ℝ) * P.T)]
    have hp : A (u x (t + (n : ℝ) * P.T)) x ((t + (n : ℝ) * P.T) + P.T) ε
        = A (u x (t + (n : ℝ) * P.T)) x (t + (n : ℝ) * P.T) ε :=
      hpA _ (hmemP _ hxl')
    rw [hp]
    exact ih
  · intro n ih
    push_cast at ih ⊢
    have hxl' : x < P.x0 (t + (-(n : ℝ) - 1) * P.T) := by
      have hz : P.x0 (t + (-(n : ℝ) - 1) * P.T) = P.x0 t := by
        have h := hx0perZ (-(n : ℤ) - 1)
        push_cast at h
        exact h
      rw [hz]; exact hxl
    have hp : A (u x (t + (-(n : ℝ) - 1) * P.T))
        x ((t + (-(n : ℝ) - 1) * P.T) + P.T) ε
        = A (u x (t + (-(n : ℝ) - 1) * P.T)) x (t + (-(n : ℝ) - 1) * P.T) ε :=
      hpA _ (hmemP _ hxl')
    have hu' : u x ((t + (-(n : ℝ) - 1) * P.T) + P.T) = u x (t + (-(n : ℝ) - 1) * P.T) :=
      huper x hx _
    have e : t + (-(n : ℝ)) * P.T = (t + (-(n : ℝ) - 1) * P.T) + P.T := by ring
    rw [e] at ih
    rw [hu'] at ih
    rw [hp] at ih
    exact ih

theorem periodic_coeff_bound {A : Coeff} (hgeom : PhysicalGeometry P)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (hpA : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0))
    {u : Function2} (huper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t)
    (huRange : StateRangeOn P u closedStrip) (he0 : 0 ≤ ε) (heE : ε ≤ E) :
    ∃ M ≥ 0, ∀ p ∈ leftOpen P.x0, |A (u p.1 p.2) p.1 p.2 ε| ≤ M := by
  have hK : IsCompact (leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T}) :=
    isCompact_leftClosed_slab hgeom
  have hAs : ContDiffOn ℝ 2 (full A)
      (box P.stateLo P.stateHi E (leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T})) :=
    hA.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩)
  obtain ⟨C, hCnn, hC⟩ := side_coeff_bound (A := A)
    (D := leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T}) hK hAs
  refine ⟨C, hCnn, ?_⟩
  intro p hp
  have hxIcc : p.1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_of_lt hp.1, le_of_lt (lt_trans hp.2 (hgeom.interface_inside p.2).2)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, p.2 - (n : ℝ) * P.T ∈ Icc (0 : ℝ) P.T := by
    refine ⟨⌊p.2 / P.T⌋, ?_⟩
    constructor
    · have h1 : (⌊p.2 / P.T⌋ : ℝ) * P.T ≤ p.2 := by
        have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (p.2 / P.T)) hgeom.period_pos.le
        rwa [div_mul_cancel₀ _ hgeom.period_pos.ne'] at h2
      linarith
    · have h1 : p.2 < ((⌊p.2 / P.T⌋ : ℝ) + 1) * P.T := by
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (p.2 / P.T)) hgeom.period_pos
        rwa [div_mul_cancel₀ _ hgeom.period_pos.ne'] at h2
      nlinarith
  have hxlt : p.1 < P.x0 (p.2 - (n : ℝ) * P.T) := by
    have hper : Function.Periodic P.x0 ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hgeom.interface_periodic n
    rw [Function.Periodic.sub_eq hper p.2]; exact hp.2
  have hinv := periodic_shift_invariant (A := A) (t := p.2 - (n : ℝ) * P.T)
    hgeom.interface_periodic hpA huper huRange he0 heE hxIcc hxlt n
  have harg : p.2 - (n : ℝ) * P.T + (n : ℝ) * P.T = p.2 := by ring
  rw [harg] at hinv
  rw [hinv]
  refine hC p.1 (p.2 - (n : ℝ) * P.T) ε (u p.1 (p.2 - (n : ℝ) * P.T)) ⟨?_, hn⟩ he0 heE ?_
  · refine ⟨le_of_lt hp.1, ?_⟩
    have hper : Function.Periodic P.x0 ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hgeom.interface_periodic n
    exact le_of_lt (by rw [Function.Periodic.sub_eq hper p.2]; exact hp.2)
  · exact huRange (p.1, p.2 - (n : ℝ) * P.T) ⟨hxIcc, trivial⟩

theorem periodic_shift_invariant_right {A : Coeff}
    (hx0per : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (hpA : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0))
    {u : Function2} (huper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t)
    (huRange : StateRangeOn P u closedStrip) (he0 : 0 ≤ ε) (heE : ε ≤ E)
    {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hxr : P.x0 t < x) :
    ∀ m : ℤ, A (u x (t + (m : ℝ) * P.T)) x (t + (m : ℝ) * P.T) ε = A (u x t) x t ε := by
  have hx0perZ : ∀ m : ℤ, P.x0 (t + (m : ℝ) * P.T) = P.x0 t := by
    intro m
    have hper : Function.Periodic P.x0 ((m : ℝ) * P.T) :=
      Function.Periodic.int_mul hx0per m
    exact hper t
  have hmemP : ∀ s : ℝ, P.x0 s < x →
      ((u x s, (x, s)), ε) ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s hs
    exact ⟨⟨huRange (x, s) ⟨hx, trivial⟩, ⟨hs.le, hx.2⟩⟩, he0, heE⟩
  intro m
  refine Int.induction_on m ?_ ?_ ?_
  · simp
  · intro n ih
    push_cast at ih ⊢
    have hxr' : P.x0 (t + (n : ℝ) * P.T) < x := by
      have hz : P.x0 (t + (n : ℝ) * P.T) = P.x0 t := by
        have h := hx0perZ (n : ℤ)
        push_cast at h
        exact h
      rw [hz]; exact hxr
    have e : t + ((n : ℝ) + 1) * P.T = (t + (n : ℝ) * P.T) + P.T := by ring
    rw [e, huper x hx (t + (n : ℝ) * P.T)]
    have hp : A (u x (t + (n : ℝ) * P.T)) x ((t + (n : ℝ) * P.T) + P.T) ε
        = A (u x (t + (n : ℝ) * P.T)) x (t + (n : ℝ) * P.T) ε :=
      hpA _ (hmemP _ hxr')
    rw [hp]
    exact ih
  · intro n ih
    push_cast at ih ⊢
    have hxr' : P.x0 (t + (-(n : ℝ) - 1) * P.T) < x := by
      have hz : P.x0 (t + (-(n : ℝ) - 1) * P.T) = P.x0 t := by
        have h := hx0perZ (-(n : ℤ) - 1)
        push_cast at h
        exact h
      rw [hz]; exact hxr
    have hp : A (u x (t + (-(n : ℝ) - 1) * P.T))
        x ((t + (-(n : ℝ) - 1) * P.T) + P.T) ε
        = A (u x (t + (-(n : ℝ) - 1) * P.T)) x (t + (-(n : ℝ) - 1) * P.T) ε :=
      hpA _ (hmemP _ hxr')
    have hu' : u x ((t + (-(n : ℝ) - 1) * P.T) + P.T) = u x (t + (-(n : ℝ) - 1) * P.T) :=
      huper x hx _
    have e : t + (-(n : ℝ)) * P.T = (t + (-(n : ℝ) - 1) * P.T) + P.T := by ring
    rw [e] at ih
    rw [hu'] at ih
    rw [hp] at ih
    exact ih

theorem periodic_coeff_bound_right {A : Coeff} (hgeom : PhysicalGeometry P)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (hpA : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0))
    {u : Function2} (huper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t)
    (huRange : StateRangeOn P u closedStrip) (he0 : 0 ≤ ε) (heE : ε ≤ E) :
    ∃ M ≥ 0, ∀ p ∈ rightOpen P.x0, |A (u p.1 p.2) p.1 p.2 ε| ≤ M := by
  have hK : IsCompact (rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T}) :=
    isCompact_rightClosed_slab hgeom
  have hAs : ContDiffOn ℝ 2 (full A)
      (box P.stateLo P.stateHi E (rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T})) :=
    hA.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩)
  obtain ⟨C, hCnn, hC⟩ := side_coeff_bound (A := A)
    (D := rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc 0 P.T}) hK hAs
  refine ⟨C, hCnn, ?_⟩
  intro p hp
  have hxIcc : p.1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_of_lt (lt_trans (hgeom.interface_inside p.2).1 hp.1), le_of_lt hp.2⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, p.2 - (n : ℝ) * P.T ∈ Icc (0 : ℝ) P.T := by
    refine ⟨⌊p.2 / P.T⌋, ?_⟩
    constructor
    · have h1 : (⌊p.2 / P.T⌋ : ℝ) * P.T ≤ p.2 := by
        have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (p.2 / P.T)) hgeom.period_pos.le
        rwa [div_mul_cancel₀ _ hgeom.period_pos.ne'] at h2
      linarith
    · have h1 : p.2 < ((⌊p.2 / P.T⌋ : ℝ) + 1) * P.T := by
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (p.2 / P.T)) hgeom.period_pos
        rwa [div_mul_cancel₀ _ hgeom.period_pos.ne'] at h2
      nlinarith
  have hxr : P.x0 (p.2 - (n : ℝ) * P.T) < p.1 := by
    have hper : Function.Periodic P.x0 ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hgeom.interface_periodic n
    rw [Function.Periodic.sub_eq hper p.2]; exact hp.1
  have hinv := periodic_shift_invariant_right (A := A) (t := p.2 - (n : ℝ) * P.T)
    hgeom.interface_periodic hpA huper huRange he0 heE hxIcc hxr n
  have harg : p.2 - (n : ℝ) * P.T + (n : ℝ) * P.T = p.2 := by ring
  rw [harg] at hinv
  rw [hinv]
  refine hC p.1 (p.2 - (n : ℝ) * P.T) ε (u p.1 (p.2 - (n : ℝ) * P.T)) ⟨?_, hn⟩ he0 heE ?_
  · refine ⟨?_, le_of_lt hp.2⟩
    have hper : Function.Periodic P.x0 ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hgeom.interface_periodic n
    exact le_of_lt (by rw [Function.Periodic.sub_eq hper p.2]; exact hp.1)
  · exact huRange (p.1, p.2 - (n : ℝ) * P.T) ⟨hxIcc, trivial⟩

theorem ibClass_of_barrier_lower {α β : Function2} (hB : OrderedBarrierPair P ε α β)
    (τ : ℝ) : IBClass P τ α where
  continuous := hB.continuous_lower.mono (fun _ hp => ⟨hp.1, trivial⟩)
  parabolic_m := parabolicC21On_mono hB.parabolic_lower (fun _ h => Or.inl h.1)
  parabolic_p := parabolicC21On_mono hB.parabolic_lower (fun _ h => Or.inr h.1)
  traces := ⟨fun t _ => hB.traces_lower.left t, fun t _ => hB.traces_lower.right t⟩

theorem ibClass_of_barrier_upper {α β : Function2} (hB : OrderedBarrierPair P ε α β)
    (τ : ℝ) : IBClass P τ β where
  continuous := hB.continuous_upper.mono (fun _ hp => ⟨hp.1, trivial⟩)
  parabolic_m := parabolicC21On_mono hB.parabolic_upper (fun _ h => Or.inl h.1)
  parabolic_p := parabolicC21On_mono hB.parabolic_upper (fun _ h => Or.inr h.1)
  traces := ⟨fun t _ => hB.traces_upper.left t, fun t _ => hB.traces_upper.right t⟩

theorem ibClass_of_solution {τ : ℝ} {u0 : ℝ → ℝ} {u : Function2}
    (hgeom : PhysicalGeometry P) (hu : IBSolutionAt P ε τ u0 u) : IBClass P τ u where
  continuous := hu.continuous
  parabolic_m := hu.parabolic_m
  parabolic_p := hu.parabolic_p
  traces := futureTraces_of_spatial hgeom τ hu.spatial

theorem gradientBound_of_barrier {α β : Function2} {τ : ℝ} (hG : BarrierGradientBound P α β) :
    FiniteHorizonGradientBound P τ α ∧ FiniteHorizonGradientBound P τ β := by
  obtain ⟨K, hKnn, hK⟩ := hG
  constructor
  · intro S _
    exact ⟨K, hKnn, fun p hp _ => (hK p hp.1).1⟩
  · intro S _
    exact ⟨K, hKnn, fun p hp _ => (hK p hp.1).2⟩

theorem ib_barrier_enclosure_proof : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε τ : ℝ) (u0 : ℝ → ℝ) (u α β : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    OrderedBarrierPair P ε α β → BarrierGradientBound P α β →
    IBSolutionAt P ε τ u0 u →
    (∀ x ∈ Icc (-1 : ℝ) 1, α x τ ≤ u0 x ∧ u0 x ≤ β x τ) →
    ∀ p ∈ futureClosed τ, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 := by
  intro P φm φp p₀ E ε τ u0 u α β hinp hε hεE hB hG hu hinit
  have hgeom : PhysicalGeometry P := hB.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := hinp.hx.of_le (by norm_num)
  have hclsα : IBClass P τ α := ibClass_of_barrier_lower hB τ
  have hclsβ : IBClass P τ β := ibClass_of_barrier_upper hB τ
  have hclsU : IBClass P τ u := ibClass_of_solution hgeom hu
  have hRα : StateRangeOn P α (futureClosed τ) :=
    fun p hp => hB.range_lower p ⟨hp.1, trivial⟩
  have hRβ : StateRangeOn P β (futureClosed τ) :=
    fun p hp => hB.range_upper p ⟨hp.1, trivial⟩
  have hftU : FutureTraces P τ u := futureTraces_of_spatial hgeom τ hu.spatial
  have hgrad := gradientBound_of_barrier (τ := τ) hG

  have hjumpα : NegativeJumpOn P (fun x t => u x t - α x t) (Ioi τ) := by
    intro t ht _
    have hpif : (P.x0 t, t) ∈ futureOpen τ := ⟨hgeom.interface_inside t, ht⟩
    have hu1 : DifferentiableWithinAt ℝ (fun x => u x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hftU.right t ht).differentiableWithinAt
    have hu2 : DifferentiableWithinAt ℝ (fun x => u x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hftU.left t ht).differentiableWithinAt
    have ha1 : DifferentiableWithinAt ℝ (fun x => α x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hB.traces_lower.right t).differentiableWithinAt
    have ha2 : DifferentiableWithinAt ℝ (fun x => α x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hB.traces_lower.left t).differentiableWithinAt
    rw [interfaceJump_sub hu1 hu2 ha1 ha2]
    have hju : interfaceJump P u t = 0 :=
      interfaceJump_eq_zero_of_hasDerivAt (hu.spatial.has_dx _ hpif)
    have hja := hB.jump_lower t
    rw [hju]
    simp only [interfaceJump] at hja ⊢
    linarith
  have hresα : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Am P.fm ε u p.1 p.2 ≤ physicalResidual P.Am P.fm ε α p.1 p.2 := by
    intro p hp
    rw [hu.equation_m p hp]
    exact hB.operator_lower_m p hp.1
  have hrespα : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Ap P.fp ε u p.1 p.2 ≤ physicalResidual P.Ap P.fp ε α p.1 p.2 := by
    intro p hp
    rw [hu.equation_p p hp]
    exact hB.operator_lower_p p hp.1
  have hinitα : ∀ x ∈ Icc (-1 : ℝ) 1, α x τ ≤ u x τ := by
    intro x hx
    rw [hu.initial_value x hx]
    exact (hinit x hx).1
  have hbdyα : ∀ t : ℝ, τ ≤ t → α (-1) t ≤ u (-1) t ∧ α 1 t ≤ u 1 t := by
    intro t ht
    obtain ⟨b1, _⟩ := hB.boundary_m t
    obtain ⟨b3, _⟩ := hB.boundary_p t
    rw [hu.boundary_m t ht, hu.boundary_p t ht]
    exact ⟨b1, b3⟩
  have hαu : ∀ p ∈ futureClosed τ, α p.1 p.2 ≤ u p.1 p.2 :=
    ib_nonlinear_weak_proof P φm φp p₀ E ε τ α u hinp hε hεE hclsα hclsU hRα hu.range
      (Or.inl hgrad.1) hjumpα hinitα hbdyα hresα hrespα

  have hjumpβ : NegativeJumpOn P (fun x t => β x t - u x t) (Ioi τ) := by
    intro t ht _
    have hpif : (P.x0 t, t) ∈ futureOpen τ := ⟨hgeom.interface_inside t, ht⟩
    have hu1 : DifferentiableWithinAt ℝ (fun x => u x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hftU.right t ht).differentiableWithinAt
    have hu2 : DifferentiableWithinAt ℝ (fun x => u x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hftU.left t ht).differentiableWithinAt
    have ha1 : DifferentiableWithinAt ℝ (fun x => β x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hB.traces_upper.right t).differentiableWithinAt
    have ha2 : DifferentiableWithinAt ℝ (fun x => β x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hB.traces_upper.left t).differentiableWithinAt
    rw [interfaceJump_sub ha1 ha2 hu1 hu2]
    have hju : interfaceJump P u t = 0 :=
      interfaceJump_eq_zero_of_hasDerivAt (hu.spatial.has_dx _ hpif)
    have hjb := hB.jump_upper t
    rw [hju]
    simp only [interfaceJump] at hjb ⊢
    linarith
  have hresβ : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Am P.fm ε β p.1 p.2 ≤ physicalResidual P.Am P.fm ε u p.1 p.2 := by
    intro p hp
    rw [hu.equation_m p hp]
    exact hB.operator_upper_m p hp.1
  have hrespβ : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Ap P.fp ε β p.1 p.2 ≤ physicalResidual P.Ap P.fp ε u p.1 p.2 := by
    intro p hp
    rw [hu.equation_p p hp]
    exact hB.operator_upper_p p hp.1
  have hinitβ : ∀ x ∈ Icc (-1 : ℝ) 1, u x τ ≤ β x τ := by
    intro x hx
    rw [hu.initial_value x hx]
    exact (hinit x hx).2
  have hbdyβ : ∀ t : ℝ, τ ≤ t → u (-1) t ≤ β (-1) t ∧ u 1 t ≤ β 1 t := by
    intro t ht
    obtain ⟨_, b2⟩ := hB.boundary_m t
    obtain ⟨_, b4⟩ := hB.boundary_p t
    rw [hu.boundary_m t ht, hu.boundary_p t ht]
    exact ⟨b2, b4⟩
  have huβ : ∀ p ∈ futureClosed τ, u p.1 p.2 ≤ β p.1 p.2 :=
    ib_nonlinear_weak_proof P φm φp p₀ E ε τ u β hinp hε hεE hclsU hclsβ hu.range hRβ
      (Or.inr hgrad.2) hjumpβ hinitβ hbdyβ hresβ hrespβ
  exact fun p hp => ⟨hαu p hp, huβ p hp⟩

theorem periodic_barrier_enclosure_proof : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε : ℝ) (u α β θlo θhi : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    OrderedBarrierPair P ε α β → PeriodicSolution P ε u →
    PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (secantZero P P.Am P.fm ε α u α) (secantZero P P.Ap P.fp ε α u α) θlo →
    PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (secantZero P P.Am P.fm ε u β β) (secantZero P P.Ap P.fp ε u β β) θhi →
    ∀ p ∈ closedStrip, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 := by
  intro P φm φp p₀ E ε u α β θlo θhi hinp hε hεE hB hu hWlo hWhi
  have hgeom : PhysicalGeometry P := hB.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := hinp.hx.of_le (by norm_num)
  have hpcu : PeriodicClass P u := periodicClass_of_solution hgeom hu
  have hpcα : PeriodicClass P α := periodicClass_of_barrier_lower hB
  have hpcβ : PeriodicClass P β := periodicClass_of_barrier_upper hB
  have hRα : StateRangeOn P α closedStrip := hB.range_lower
  have hRβ : StateRangeOn P β closedStrip := hB.range_upper

  obtain ⟨MAm, hMAmnn, hMAm⟩ := periodic_coeff_bound (A := P.Am) hgeom hinp.hAm hinp.pAm
    hu.periodic hu.range hε.le hεE
  obtain ⟨MAp, hMApnn, hMAp⟩ := periodic_coeff_bound_right (A := P.Ap) hgeom hinp.hAp hinp.pAp
    hu.periodic hu.range hε.le hεE
  have hdrift : PeriodicDriftBound P (drift P.Am ε u) (drift P.Ap ε u) := by
    refine ⟨max MAm MAp, le_trans hMAmnn (le_max_left _ _), ?_, ?_⟩
    · intro p hp
      have h := hMAm p hp
      simpa [drift] using le_trans h (le_max_left MAm MAp)
    · intro p hp
      have h := hMAp p hp
      simpa [drift] using le_trans h (le_max_right MAm MAp)

  have hsem : secantZero P P.Am P.fm ε α u α
      = fun x t => stateMean P P.Am ε α u x t * dx α x t + stateMean P P.fm ε α u x t := rfl
  have hsep : secantZero P P.Ap P.fp ε α u α
      = fun x t => stateMean P P.Ap ε α u x t * dx α x t + stateMean P P.fp ε α u x t := rfl
  have hsem2 : secantZero P P.Am P.fm ε u β β
      = fun x t => stateMean P P.Am ε u β x t * dx β x t + stateMean P P.fm ε u β x t := rfl
  have hsep2 : secantZero P P.Ap P.fp ε u β β
      = fun x t => stateMean P P.Ap ε u β x t * dx β x t + stateMean P P.fp ε u β x t := rfl
  have hWlo' : PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (fun x t => stateMean P P.Am ε α u x t * dx α x t + stateMean P P.fm ε α u x t)
      (fun x t => stateMean P P.Ap ε α u x t * dx α x t + stateMean P P.fp ε α u x t) θlo := by
    rw [hsem, hsep] at hWlo
    exact hWlo
  have hWhi' : PeriodicWeight P ε (drift P.Am ε u) (drift P.Ap ε u)
      (fun x t => stateMean P P.Am ε u β x t * dx β x t + stateMean P P.fm ε u β x t)
      (fun x t => stateMean P P.Ap ε u β x t * dx β x t + stateMean P P.fp ε u β x t) θhi := by
    rw [hsem2, hsep2] at hWhi
    exact hWhi

  have hjumpα : NegativeJumpOn P (fun x t => u x t - α x t) univ := by
    intro t _ _
    have hpif : (P.x0 t, t) ∈ openStrip := mem_openStrip_of_inside hgeom t
    have hu1 : DifferentiableWithinAt ℝ (fun x => u x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hpcu.traces.right t).differentiableWithinAt
    have hu2 : DifferentiableWithinAt ℝ (fun x => u x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hpcu.traces.left t).differentiableWithinAt
    have ha1 : DifferentiableWithinAt ℝ (fun x => α x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hpcα.traces.right t).differentiableWithinAt
    have ha2 : DifferentiableWithinAt ℝ (fun x => α x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hpcα.traces.left t).differentiableWithinAt
    rw [interfaceJump_sub hu1 hu2 ha1 ha2]
    have hju : interfaceJump P u t = 0 :=
      interfaceJump_eq_zero_of_hasDerivAt (hu.spatial.has_dx _ hpif)
    have hja := hB.jump_lower t
    rw [hju]
    simp only [interfaceJump] at hja ⊢
    linarith
  have hjumpβ : NegativeJumpOn P (fun x t => β x t - u x t) univ := by
    intro t _ _
    have hpif : (P.x0 t, t) ∈ openStrip := mem_openStrip_of_inside hgeom t
    have hu1 : DifferentiableWithinAt ℝ (fun x => u x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hpcu.traces.right t).differentiableWithinAt
    have hu2 : DifferentiableWithinAt ℝ (fun x => u x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hpcu.traces.left t).differentiableWithinAt
    have ha1 : DifferentiableWithinAt ℝ (fun x => β x t) (Ioi (P.x0 t)) (P.x0 t) :=
      (hpcβ.traces.right t).differentiableWithinAt
    have ha2 : DifferentiableWithinAt ℝ (fun x => β x t) (Iio (P.x0 t)) (P.x0 t) :=
      (hpcβ.traces.left t).differentiableWithinAt
    rw [interfaceJump_sub ha1 ha2 hu1 hu2]
    have hju : interfaceJump P u t = 0 :=
      interfaceJump_eq_zero_of_hasDerivAt (hu.spatial.has_dx _ hpif)
    have hjb := hB.jump_upper t
    rw [hju]
    simp only [interfaceJump] at hjb ⊢
    linarith

  have hbdyα : ∀ t : ℝ, 0 ≤ (fun x t => u x t - α x t) (-1) t ∧
      0 ≤ (fun x t => u x t - α x t) 1 t := by
    intro t
    obtain ⟨b1, _⟩ := hB.boundary_m t
    obtain ⟨b3, _⟩ := hB.boundary_p t
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ u (-1) t - α (-1) t
      rw [hu.boundary_m t]; linarith
    · show (0 : ℝ) ≤ u 1 t - α 1 t
      rw [hu.boundary_p t]; linarith
  have hbdyβ : ∀ t : ℝ, 0 ≤ (fun x t => β x t - u x t) (-1) t ∧
      0 ≤ (fun x t => β x t - u x t) 1 t := by
    intro t
    obtain ⟨_, b2⟩ := hB.boundary_m t
    obtain ⟨_, b4⟩ := hB.boundary_p t
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ β (-1) t - u (-1) t
      rw [hu.boundary_m t]; linarith
    · show (0 : ℝ) ≤ β 1 t - u 1 t
      rw [hu.boundary_p t]; linarith

  have heqLα : ∀ p ∈ leftOpen P.x0,
      linearOp ε (drift P.Am ε u)
        (fun x t => stateMean P P.Am ε α u x t * dx α x t + stateMean P P.fm ε α u x t)
        (fun x t => u x t - α x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hplc : p ∈ leftClosed P.x0 := ⟨hp.1.le, hp.2.le⟩
    have hpcs : p ∈ closedStrip := leftClosed_subset_closedStrip hgeom hplc
    have hsub := physicalResidual_sub_left (A := P.Am) (f := P.fm) (S := leftOpen P.x0)
      (isOpen_leftOpen hgeom.interface_continuous) hpcα.parabolic_m hpcu.parabolic_m hp
      (stateMean_sub hinp.hAm hplc hε.le hεE (hRα p hpcs) (hu.range p hpcs))
      (stateMean_sub hinp.hfm hplc hε.le hεE (hRα p hpcs) (hu.range p hpcs))
    rw [hu.equation_m p hp] at hsub
    linarith [hB.operator_lower_m p hp, hsub]
  have heqRα : ∀ p ∈ rightOpen P.x0,
      linearOp ε (drift P.Ap ε u)
        (fun x t => stateMean P P.Ap ε α u x t * dx α x t + stateMean P P.fp ε α u x t)
        (fun x t => u x t - α x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hprc : p ∈ rightClosed P.x0 := ⟨hp.1.le, hp.2.le⟩
    have hpcs : p ∈ closedStrip := rightClosed_subset_closedStrip hgeom hprc
    have hsub := physicalResidual_sub_left (A := P.Ap) (f := P.fp) (S := rightOpen P.x0)
      (isOpen_rightOpen hgeom.interface_continuous) hpcα.parabolic_p hpcu.parabolic_p hp
      (stateMean_sub hinp.hAp hprc hε.le hεE (hRα p hpcs) (hu.range p hpcs))
      (stateMean_sub hinp.hfp hprc hε.le hεE (hRα p hpcs) (hu.range p hpcs))
    rw [hu.equation_p p hp] at hsub
    linarith [hB.operator_lower_p p hp, hsub]
  have heqLβ : ∀ p ∈ leftOpen P.x0,
      linearOp ε (drift P.Am ε u)
        (fun x t => stateMean P P.Am ε u β x t * dx β x t + stateMean P P.fm ε u β x t)
        (fun x t => β x t - u x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hplc : p ∈ leftClosed P.x0 := ⟨hp.1.le, hp.2.le⟩
    have hpcs : p ∈ closedStrip := leftClosed_subset_closedStrip hgeom hplc
    have hsub := physicalResidual_sub_right (A := P.Am) (f := P.fm) (S := leftOpen P.x0)
      (isOpen_leftOpen hgeom.interface_continuous) hpcu.parabolic_m hpcβ.parabolic_m hp
      (stateMean_sub hinp.hAm hplc hε.le hεE (hu.range p hpcs) (hRβ p hpcs))
      (stateMean_sub hinp.hfm hplc hε.le hεE (hu.range p hpcs) (hRβ p hpcs))
    rw [hu.equation_m p hp] at hsub
    linarith [hB.operator_upper_m p hp, hsub]
  have heqRβ : ∀ p ∈ rightOpen P.x0,
      linearOp ε (drift P.Ap ε u)
        (fun x t => stateMean P P.Ap ε u β x t * dx β x t + stateMean P P.fp ε u β x t)
        (fun x t => β x t - u x t) p.1 p.2 ≤ 0 := by
    intro p hp
    have hprc : p ∈ rightClosed P.x0 := ⟨hp.1.le, hp.2.le⟩
    have hpcs : p ∈ closedStrip := rightClosed_subset_closedStrip hgeom hprc
    have hsub := physicalResidual_sub_right (A := P.Ap) (f := P.fp) (S := rightOpen P.x0)
      (isOpen_rightOpen hgeom.interface_continuous) hpcu.parabolic_p hpcβ.parabolic_p hp
      (stateMean_sub hinp.hAp hprc hε.le hεE (hu.range p hpcs) (hRβ p hpcs))
      (stateMean_sub hinp.hfp hprc hε.le hεE (hu.range p hpcs) (hRβ p hpcs))
    rw [hu.equation_p p hp] at hsub
    linarith [hB.operator_upper_p p hp, hsub]
  intro p hp
  constructor
  · have h := periodic_weighted_proof P ε (drift P.Am ε u) (drift P.Ap ε u)
      (fun x t => stateMean P P.Am ε α u x t * dx α x t + stateMean P P.fm ε α u x t)
      (fun x t => stateMean P P.Ap ε α u x t * dx α x t + stateMean P P.fp ε α u x t)
      (fun x t => u x t - α x t) θlo hgeom hx1 hε
      (periodicClass_sub hgeom.interface_continuous hpcu hpcα) hdrift hWlo' hjumpα hbdyα
      heqLα heqRα p hp
    linarith
  · have h := periodic_weighted_proof P ε (drift P.Am ε u) (drift P.Ap ε u)
      (fun x t => stateMean P P.Am ε u β x t * dx β x t + stateMean P P.fm ε u β x t)
      (fun x t => stateMean P P.Ap ε u β x t * dx β x t + stateMean P P.fp ε u β x t)
      (fun x t => β x t - u x t) θhi hgeom hx1 hε
      (periodicClass_sub hgeom.interface_continuous hpcβ hpcu) hdrift hWhi' hjumpβ hbdyβ
      heqLβ heqRβ p hp
    linarith

end Rev126ReviewPlanD4
