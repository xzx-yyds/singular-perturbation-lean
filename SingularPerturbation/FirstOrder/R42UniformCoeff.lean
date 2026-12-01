import SingularPerturbation.FirstOrder.R41NonlinearDiff

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.InterfaceJets
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR41
namespace DiplomPhysical.Pullback.ProtoR42
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem slices_at {A : Coeff} {l r E x t y ε : ℝ} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hl : l < r)
    (hy : y ∈ Icc l r) (hxt : (x, t) ∈ D) (hε : ε ∈ Icc 0 E) :
    derivWithin (fun z => A z x t ε) (Icc l r) y
      = direction (box l r E D) (full A) ((1, 0, 0), 0) ((y, x, t), ε) := by
  let K := box l r E D
  let p : BoxPoint := ((y, x, t), ε)
  have hp : p ∈ K := ⟨⟨hy, hxt⟩, hε⟩
  have H := (hA.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have du := ((hasDerivAt_id y).prodMk (hasDerivAt_const y (x, t))).prodMk (hasDerivAt_const y ε)
  have U : HasDerivWithinAt (fun z => A z x t ε) (direction K (full A) ((1, 0, 0), 0) p) (Icc l r) y :=
    H.comp_hasDerivWithinAt_of_eq (l := full A) y du.hasDerivWithinAt
      (fun z hz => (show ((z, x, t), ε) ∈ K from ⟨⟨hz, hxt⟩, hε⟩)) rfl
  exact U.derivWithin (uniqueDiffOn_Icc hl y hy)
theorem shift_iterate {D : Set (ℝ × ℝ)} {T x : ℝ}
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    {g : ℝ → ℝ} (hstep : ∀ s : ℝ, (x, s) ∈ D → g (s + T) = g s) :
    ∀ k : ℤ, ∀ s : ℝ, (x, s) ∈ D → (x, s + (k : ℝ) * T) ∈ D ∧ g (s + (k : ℝ) * T) = g s := by
  intro k
  refine Int.induction_on k ?_ ?_ ?_
  · intro s hs
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact ⟨hs, trivial⟩
  · intro n ih s hs
    obtain ⟨hmem, heq⟩ := ih s hs
    have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) + 1 := by push_cast; ring
    have h2 : (x, (s + ((n : ℤ) : ℝ) * T) + T) ∈ D := (hd _).mpr hmem
    have h3 : g ((s + ((n : ℤ) : ℝ) * T) + T) = g (s + ((n : ℤ) : ℝ) * T) := hstep _ hmem
    constructor
    · convert h2 using 2
      rw [hcast]; ring
    · convert h3.trans heq using 2
      rw [hcast]; ring
  · intro n ih s hs
    obtain ⟨hmem, heq⟩ := ih s hs
    have hT2 : (s + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * T) + T = s + ((-((n : ℤ)) : ℤ) : ℝ) * T := by
      push_cast; ring
    have hmemr : (x, s + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * T) ∈ D := by
      refine (hd _).mp ?_
      rw [hT2]
      exact hmem
    have hgr : g (s + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * T)
        = g (s + ((-((n : ℤ)) : ℤ) : ℝ) * T) := by
      have h := hstep (s + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * T) hmemr
      rw [hT2] at h
      exact h.symm
    exact ⟨hmemr, by rw [hgr, heq]⟩
theorem state_deriv_bound {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T)
    (hDclosed : IsClosed D) (hu : UniqueDiffOn ℝ D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hDsub : D ⊆ Icc (-1) 1 ×ˢ univ)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    ∃ C ≥ 0, ∀ x t, (x, t) ∈ D → ∀ y ∈ Icc l r, ∀ ε ∈ Icc 0 E,
      |derivWithin (fun z => A z x t ε) (Icc l r) y| ≤ C := by
  let K := box l r E D
  let Cb : Set BoxPoint := (Icc l r ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T)) ×ˢ Icc 0 E
  have huk : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hl).prod hu |>.prod (uniqueDiffOn_Icc hE)
  have hcont : ContinuousOn (direction K (full A) ((1, 0, 0), 0)) K :=
    (direction_smooth (n := 0) huk hA ((1, 0, 0), 0)).continuousOn
  have hKc : IsClosed K := (isClosed_Icc.prod hDclosed).prod isClosed_Icc
  have hCbc : IsClosed Cb := (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).prod isClosed_Icc
  have hCbcpt : IsCompact Cb := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hcomp : IsCompact (K ∩ Cb) := hCbcpt.of_isClosed_subset (hKc.inter hCbc) inter_subset_right
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  have eb : ∀ q : BoxPoint, q + ((0, 0, T), 0) = ((q.1.1, q.1.2.1, q.1.2.2 + T), q.2) := by
    intro q; ext <;> simp
  have ha : ∀ q : BoxPoint, q + ((0, 0, T), 0) ∈ K ↔ q ∈ K := by
    intro q
    rw [eb]
    exact and_congr (and_congr_right (fun _ => hd _)) Iff.rfl
  have hf : ∀ q ∈ K, full A (q + ((0, 0, T), 0)) = full A q := by
    intro q hq
    rw [eb]
    exact pa q hq
  refine ⟨max C 0, le_max_right _ _, fun x t hxt y hy ε hε => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht' : t - k • T ∈ Icc (0 : ℝ) T := ⟨hk.1, by simpa using hk.2.le⟩
  have hstep : ∀ s : ℝ, (x, s) ∈ D →
      direction K (full A) ((1, 0, 0), 0) ((y, x, s + T), ε)
        = direction K (full A) ((1, 0, 0), 0) ((y, x, s), ε) := by
    intro s hs
    have hmem : ((y, x, s), ε) ∈ K := ⟨⟨hy, hs⟩, hε⟩
    have h := direction_shift ha hf ((1, 0, 0), 0) ((y, x, s), ε) hmem
    rwa [eb] at h
  have hred := shift_iterate (D := D) (T := T) (x := x) hd (g := fun s =>
    direction K (full A) ((1, 0, 0), 0) ((y, x, s), ε)) hstep (-k) t hxt
  have hmemD : (x, t - k • T) ∈ D := by
    have he : t + (((-k : ℤ)) : ℝ) * T = t - k • T := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [← he]; exact hred.1
  have heq : direction K (full A) ((1, 0, 0), 0) ((y, x, t - k • T), ε)
      = direction K (full A) ((1, 0, 0), 0) ((y, x, t), ε) := by
    have he : t + (((-k : ℤ)) : ℝ) * T = t - k • T := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [← he]; exact hred.2
  rw [slices_at hA hl hy hxt hε, ← heq]
  have hmem : ((y, x, t - k • T), ε) ∈ K ∩ Cb :=
    ⟨⟨⟨hy, hmemD⟩, hε⟩, ⟨⟨hy, (hDsub hmemD).1, ht'⟩, hε⟩⟩
  have := hC _ hmem
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
theorem coeff_bound {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)}
    (_hl : l < r) (_hE : 0 < E) (hT : 0 < T)
    (hDclosed : IsClosed D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hDsub : D ⊆ Icc (-1) 1 ×ˢ univ)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    ∃ C ≥ 0, ∀ x t, (x, t) ∈ D → ∀ y ∈ Icc l r, ∀ ε ∈ Icc 0 E, |A y x t ε| ≤ C := by
  let K := box l r E D
  let Cb : Set BoxPoint := (Icc l r ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T)) ×ˢ Icc 0 E
  have hcont : ContinuousOn (full A) K := hA.continuousOn
  have hKc : IsClosed K := (isClosed_Icc.prod hDclosed).prod isClosed_Icc
  have hCbc : IsClosed Cb := (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).prod isClosed_Icc
  have hCbcpt : IsCompact Cb := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hcomp : IsCompact (K ∩ Cb) := hCbcpt.of_isClosed_subset (hKc.inter hCbc) inter_subset_right
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  have eb : ∀ q : BoxPoint, q + ((0, 0, T), 0) = ((q.1.1, q.1.2.1, q.1.2.2 + T), q.2) := by
    intro q; ext <;> simp
  have ha : ∀ q : BoxPoint, q + ((0, 0, T), 0) ∈ K ↔ q ∈ K := by
    intro q
    rw [eb]
    exact and_congr (and_congr_right (fun _ => hd _)) Iff.rfl
  refine ⟨max C 0, le_max_right _ _, fun x t hxt y hy ε hε => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht' : t - k • T ∈ Icc (0 : ℝ) T := ⟨hk.1, by simpa using hk.2.le⟩
  have hstep : ∀ s : ℝ, (x, s) ∈ D → full A ((y, x, s + T), ε) = full A ((y, x, s), ε) := by
    intro s hs
    have hmem : ((y, x, s), ε) ∈ K := ⟨⟨hy, hs⟩, hε⟩
    exact pa ((y, x, s), ε) hmem
  have hred := shift_iterate (D := D) (T := T) (x := x) hd (g := fun s => full A ((y, x, s), ε))
    hstep (-k) t hxt
  have hmemD : (x, t - k • T) ∈ D := by
    have he : t + (((-k : ℤ)) : ℝ) * T = t - k • T := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [← he]; exact hred.1
  have heq : full A ((y, x, t - k • T), ε) = full A ((y, x, t), ε) := by
    have he : t + (((-k : ℤ)) : ℝ) * T = t - k • T := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [← he]; exact hred.2
  change |full A ((y, x, t), ε)| ≤ max C 0
  rw [← heq]
  have hmem : ((y, x, t - k • T), ε) ∈ K ∩ Cb :=
    ⟨⟨⟨hy, hmemD⟩, hε⟩, ⟨⟨hy, (hDsub hmemD).1, ht'⟩, hε⟩⟩
  have hb := hC _ hmem
  rw [Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left _ _)
theorem coeff_lip {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hDclosed : IsClosed D) (hu : UniqueDiffOn ℝ D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hDsub : D ⊆ Icc (-1 : ℝ) 1 ×ˢ univ)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    ∃ Amax ≥ 0, ∃ LA ≥ 0,
      (∀ x t, (x, t) ∈ D → ∀ ε ∈ Icc 0 E, ∀ y ∈ Icc l r, |full A ((y, x, t), ε)| ≤ Amax) ∧
      (∀ x t, (x, t) ∈ D → ∀ ε ∈ Icc 0 E, ∀ y₁ ∈ Icc l r, ∀ y₂ ∈ Icc l r,
        |full A ((y₂, x, t), ε) - full A ((y₁, x, t), ε)| ≤ LA * |y₂ - y₁|) := by
  obtain ⟨Amax, hAmax, hb⟩ := coeff_bound hl hE hT hDclosed hd hDsub hA pa
  obtain ⟨C, hC, hderv⟩ := state_deriv_bound hl hE hT hDclosed hu hd hDsub hA pa
  refine ⟨Amax, hAmax, C, hC, fun x t hxt ε hεE y hy => hb x t hxt y hy ε hεE,
    fun x t hxt ε hεE y₁ hy₁ y₂ hy₂ => ?_⟩
  let K := box l r E D
  have hderiv : ∀ y ∈ Icc l r, HasDerivWithinAt (fun z => A z x t ε)
      (direction K (full A) ((1, 0, 0), 0) ((y, x, t), ε)) (Icc l r) y := by
    intro y hy
    have hp : ((y, x, t), ε) ∈ K := ⟨⟨hy, hxt⟩, hεE⟩
    have H := (hA.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
    have du := ((hasDerivAt_id y).prodMk (hasDerivAt_const y (x, t))).prodMk (hasDerivAt_const y ε)
    exact H.comp_hasDerivWithinAt_of_eq (l := full A) y du.hasDerivWithinAt
      (fun z hz => (show ((z, x, t), ε) ∈ K from ⟨⟨hz, hxt⟩, hεE⟩)) rfl
  have hbound : ∀ y ∈ Icc l r, ‖direction K (full A) ((1, 0, 0), 0) ((y, x, t), ε)‖ ≤ C := by
    intro y hy
    rw [Real.norm_eq_abs, ← slices_at (A := A) hA hl hy hxt hεE]
    exact hderv x t hxt y hy ε hεE
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc l r) hy₁ hy₂
  rwa [Real.norm_eq_abs] at H
theorem leftClosed_isClosed (i : Inputs P φm φp p₀ E) : IsClosed (leftClosed P.x0) := by
  have c : Continuous (fun p : ℝ × ℝ => P.x0 p.2) :=
    i.h.geometry.interface_continuous.comp continuous_snd
  exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst c)
theorem rightClosed_isClosed (i : Inputs P φm φp p₀ E) : IsClosed (rightClosed P.x0) := by
  have c : Continuous (fun p : ℝ × ℝ => P.x0 p.2) :=
    i.h.geometry.interface_continuous.comp continuous_snd
  exact (isClosed_le c continuous_fst).inter (isClosed_le continuous_fst continuous_const)
theorem leftClosed_shift (i : Inputs P φm φp p₀ E) :
    ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
  intro p
  simp [leftClosed, i.h.geometry.interface_periodic]
theorem rightClosed_shift (i : Inputs P φm φp p₀ E) :
    ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
  intro p
  simp [rightClosed, i.h.geometry.interface_periodic]
theorem leftClosed_sub_box (i : Inputs P φm φp p₀ E) :
    leftClosed P.x0 ⊆ Icc (-1 : ℝ) 1 ×ˢ univ := by
  rintro ⟨x, t⟩ ⟨h1, h2⟩
  exact ⟨⟨h1, h2.trans (i.h.geometry.interface_inside t).2.le⟩, trivial⟩
theorem rightClosed_sub_box (i : Inputs P φm φp p₀ E) :
    rightClosed P.x0 ⊆ Icc (-1 : ℝ) 1 ×ˢ univ := by
  rintro ⟨x, t⟩ ⟨h1, h2⟩
  exact ⟨⟨(i.h.geometry.interface_inside t).1.le.trans h1, h2⟩, trivial⟩
set_option maxHeartbeats 8000000 in
theorem coeff_left (i : Inputs P φm φp p₀ E) :
    ∃ Amax ≥ 0, ∃ LA ≥ 0,
      (∀ x t, (x, t) ∈ leftClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y ∈ Icc P.stateLo P.stateHi,
        |full P.Am ((y, x, t), ε)| ≤ Amax) ∧
      (∀ x t, (x, t) ∈ leftClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y₁ ∈ Icc P.stateLo P.stateHi,
        ∀ y₂ ∈ Icc P.stateLo P.stateHi,
        |full P.Am ((y₂, x, t), ε) - full P.Am ((y₁, x, t), ε)| ≤ LA * |y₂ - y₁|) := by
  have hl := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hu : UniqueDiffOn ℝ (leftClosed P.x0) := uniqueDiff_left i.h.geometry (i.hx.of_le h13)
  exact coeff_lip hl i.hE i.h.geometry.period_pos (leftClosed_isClosed i) hu (leftClosed_shift i)
    (leftClosed_sub_box i) (i.hAm.of_le h12) i.pAm
set_option maxHeartbeats 8000000 in
theorem coefff_left (i : Inputs P φm φp p₀ E) :
    ∃ Fmax ≥ 0, ∃ Lf ≥ 0,
      (∀ x t, (x, t) ∈ leftClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y ∈ Icc P.stateLo P.stateHi,
        |full P.fm ((y, x, t), ε)| ≤ Fmax) ∧
      (∀ x t, (x, t) ∈ leftClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y₁ ∈ Icc P.stateLo P.stateHi,
        ∀ y₂ ∈ Icc P.stateLo P.stateHi,
        |full P.fm ((y₂, x, t), ε) - full P.fm ((y₁, x, t), ε)| ≤ Lf * |y₂ - y₁|) := by
  have hl := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hu : UniqueDiffOn ℝ (leftClosed P.x0) := uniqueDiff_left i.h.geometry (i.hx.of_le h13)
  exact coeff_lip hl i.hE i.h.geometry.period_pos (leftClosed_isClosed i) hu (leftClosed_shift i)
    (leftClosed_sub_box i) (i.hfm.of_le h12) i.pfm
set_option maxHeartbeats 8000000 in
theorem coeff_right (i : Inputs P φm φp p₀ E) :
    ∃ Amax ≥ 0, ∃ LA ≥ 0,
      (∀ x t, (x, t) ∈ rightClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y ∈ Icc P.stateLo P.stateHi,
        |full P.Ap ((y, x, t), ε)| ≤ Amax) ∧
      (∀ x t, (x, t) ∈ rightClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y₁ ∈ Icc P.stateLo P.stateHi,
        ∀ y₂ ∈ Icc P.stateLo P.stateHi,
        |full P.Ap ((y₂, x, t), ε) - full P.Ap ((y₁, x, t), ε)| ≤ LA * |y₂ - y₁|) := by
  have hl := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hu : UniqueDiffOn ℝ (rightClosed P.x0) := uniqueDiff_right i.h.geometry (i.hx.of_le h13)
  exact coeff_lip hl i.hE i.h.geometry.period_pos (rightClosed_isClosed i) hu (rightClosed_shift i)
    (rightClosed_sub_box i) (i.hAp.of_le h12) i.pAp
set_option maxHeartbeats 8000000 in
theorem coefff_right (i : Inputs P φm φp p₀ E) :
    ∃ Fmax ≥ 0, ∃ Lf ≥ 0,
      (∀ x t, (x, t) ∈ rightClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y ∈ Icc P.stateLo P.stateHi,
        |full P.fp ((y, x, t), ε)| ≤ Fmax) ∧
      (∀ x t, (x, t) ∈ rightClosed P.x0 → ∀ ε ∈ Icc 0 E, ∀ y₁ ∈ Icc P.stateLo P.stateHi,
        ∀ y₂ ∈ Icc P.stateLo P.stateHi,
        |full P.fp ((y₂, x, t), ε) - full P.fp ((y₁, x, t), ε)| ≤ Lf * |y₂ - y₁|) := by
  have hl := state_interval_nondegenerate (P := P) (φm := φm) (φp := φp) i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hu : UniqueDiffOn ℝ (rightClosed P.x0) := uniqueDiff_right i.h.geometry (i.hx.of_le h13)
  exact coeff_lip hl i.hE i.h.geometry.period_pos (rightClosed_isClosed i) hu (rightClosed_shift i)
    (rightClosed_sub_box i) (i.hfp.of_le h12) i.pfp
theorem corrTerm_abs_le (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε → ∀ x t, |corrTerm P φm φp Qm Qp E ε x t| ≤ B * ε ^ 2 := by
  obtain ⟨B, hB, hb⟩ := Un2corr_sub_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨B, hB, fun ε hε x t => ?_⟩
  have e : Un2corr P φm φp Qm Qp E ε x t
      - Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
      = corrTerm P φm φp Qm Qp E ε x t := by
    simp only [Un2corr, corrTerm]
    ring
  rw [← e]
  exact hb ε hε x t
noncomputable abbrev U2 (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε x t : ℝ) : ℝ :=
  Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
noncomputable abbrev KK (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε x t : ℝ) : ℝ :=
  corrTerm P φm φp Qm Qp E ε x t
set_option maxHeartbeats 16000000 in
theorem nonlinear_diff_uniform (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ε < E → ∀ t : ℝ,
      (∀ x : ℝ, x ∈ Ioo (-1) (P.x0 t) →
        uIcc (U2 P φm φp Qm Qp E ε x t) (U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t)
          ⊆ Icc P.stateLo P.stateHi →
        |-(full P.Am ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.Am ((U2 P φm φp Qm Qp E ε x t, x, t), ε))
            * deriv (fun y => U2 P φm φp Qm Qp E ε y t) x
          - full P.Am ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
            * deriv (fun y => KK P φm φp Qm Qp E ε y t) x
          - (full P.fm ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.fm ((U2 P φm φp Qm Qp E ε x t, x, t), ε))| ≤ C) ∧
      (∀ x : ℝ, x ∈ Ioo (P.x0 t) 1 →
        uIcc (U2 P φm φp Qm Qp E ε x t) (U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t)
          ⊆ Icc P.stateLo P.stateHi →
        |-(full P.Ap ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.Ap ((U2 P φm φp Qm Qp E ε x t, x, t), ε))
            * deriv (fun y => U2 P φm φp Qm Qp E ε y t) x
          - full P.Ap ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
            * deriv (fun y => KK P φm φp Qm Qp E ε y t) x
          - (full P.fp ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.fp ((U2 P φm φp Qm Qp E ε x t, x, t), ε))| ≤ C) := by
  obtain ⟨Amax, hAmax, LA, hLA, hbdA, hlipA⟩ := coeff_left (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Fmax, hFmax, LF, hLF, hbdF, hlipF⟩ := coefff_left (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Amaxp, hAmaxp, LAp, hLAp, hbdAp, hlipAp⟩ := coeff_right (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Fmaxp, hFmaxp, LFp, hLFp, hbdFp, hlipFp⟩ := coefff_right (P := P) (φm := φm) (φp := φp) i
  obtain ⟨C_U, hC_U, hU⟩ := eps_abs_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨B, hB, hKsub⟩ := corrTerm_abs_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C_K, hC_K, hKx⟩ := corrTerm_x_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨max (LA * C_U * B + LF * B + Amax * C_K)
    (LAp * C_U * B + LFp * B + Amaxp * C_K) + 1, by positivity, ?_⟩
  intro ε hε hε1 hεE t
  constructor
  · intro x hx hseg
    have hxtm : (x, t) ∈ leftClosed P.x0 := ⟨hx.1.le, hx.2.le⟩
    have hεE' : ε ∈ Icc 0 E := ⟨hε.le, hεE.le⟩
    have hpt := diff_term_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx (A := fun z => full P.Am ((z, x, t), ε))
      (f := fun z => full P.fm ((z, x, t), ε)) hseg
      (fun a b ha hb => hlipA x t hxtm ε hεE' a ha b hb)
      (fun a b ha hb => hlipF x t hxtm ε hεE' a ha b hb)
      (fun a ha => hbdA x t hxtm ε hεE' a ha)
    have hkxl : |deriv (fun y => KK P φm φp Qm Qp E ε y t) x| ≤ C_K * ε := by
      have h0 := (corrTerm_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2).deriv
      rw [h0, abs_zero]
      exact mul_nonneg hC_K.le hε.le
    have hscal := scalar_diff_compose (p := deriv (fun y => U2 P φm φp Qm Qp E ε y t) x)
      (K := KK P φm φp Qm Qp E ε x t) (q := deriv (fun y => KK P φm φp Qm Qp E ε y t) x)
      (LA := LA) (Lf := LF) (Amax := Amax) (C_U := C_U) (B := B) (C_K := C_K)
      hε hε1.le hLA hLF hAmax hB.le hC_K.le
      ((hU ε hε hε1 hεE t).1 x hx) (hKsub ε hε x t) hkxl
    have hmaxL : LA * C_U * B + LF * B + Amax * C_K
        ≤ max (LA * C_U * B + LF * B + Amax * C_K)
            (LAp * C_U * B + LFp * B + Amaxp * C_K) := le_max_left _ _
    have hCL : 0 ≤ LA * C_U * B + LF * B + Amax * C_K := by positivity
    have hCLε : (LA * C_U * B + LF * B + Amax * C_K) * ε
        ≤ LA * C_U * B + LF * B + Amax * C_K := by
      calc (LA * C_U * B + LF * B + Amax * C_K) * ε
          ≤ (LA * C_U * B + LF * B + Amax * C_K) * 1 := mul_le_mul_of_nonneg_left hε1.le hCL
        _ = LA * C_U * B + LF * B + Amax * C_K := mul_one _
    exact hpt.trans (hscal.trans (by linarith))
  · intro x hx hseg
    have hxtm : (x, t) ∈ rightClosed P.x0 := ⟨hx.1.le, hx.2.le⟩
    have hεE' : ε ∈ Icc 0 E := ⟨hε.le, hεE.le⟩
    have hpt := diff_term_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx (A := fun z => full P.Ap ((z, x, t), ε))
      (f := fun z => full P.fp ((z, x, t), ε)) hseg
      (fun a b ha hb => hlipAp x t hxtm ε hεE' a ha b hb)
      (fun a b ha hb => hlipFp x t hxtm ε hεE' a ha b hb)
      (fun a ha => hbdAp x t hxtm ε hεE' a ha)
    have hscal := scalar_diff_compose (p := deriv (fun y => U2 P φm φp Qm Qp E ε y t) x)
      (K := KK P φm φp Qm Qp E ε x t) (q := deriv (fun y => KK P φm φp Qm Qp E ε y t) x)
      (LA := LAp) (Lf := LFp) (Amax := Amaxp) (C_U := C_U) (B := B) (C_K := C_K)
      hε hε1.le hLAp hLFp hAmaxp hB.le hC_K.le
      ((hU ε hε hε1 hεE t).2 x hx) (hKsub ε hε x t) (hKx ε hε x t hx.1)
    have hmaxR : LAp * C_U * B + LFp * B + Amaxp * C_K
        ≤ max (LA * C_U * B + LF * B + Amax * C_K)
            (LAp * C_U * B + LFp * B + Amaxp * C_K) := le_max_right _ _
    have hCL : 0 ≤ LAp * C_U * B + LFp * B + Amaxp * C_K := by positivity
    have hCLε : (LAp * C_U * B + LFp * B + Amaxp * C_K) * ε
        ≤ LAp * C_U * B + LFp * B + Amaxp * C_K := by
      calc (LAp * C_U * B + LFp * B + Amaxp * C_K) * ε
          ≤ (LAp * C_U * B + LFp * B + Amaxp * C_K) * 1 := mul_le_mul_of_nonneg_left hε1.le hCL
        _ = LAp * C_U * B + LFp * B + Amaxp * C_K := mul_one _
    exact hpt.trans (hscal.trans (by linarith))
end DiplomPhysical.Pullback.ProtoR42
