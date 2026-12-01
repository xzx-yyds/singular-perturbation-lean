import SingularPerturbation.SecondOrder.Rev128SecOuterLimit

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem affineSlice_deriv {F : ℝ × ℝ → ℝ} {l r E a b δ : ℝ}
    (hl : l < r) (hE : 0 < E) (hδ : 0 < δ) (hδE : δ ≤ E)
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, a + s * b ∈ Ioo l r)
    (hF : DifferentiableOn ℝ F (Icc l r ×ˢ Icc 0 E)) :
    HasDerivWithinAt (fun s : ℝ => F (a + s * b, s))
      (b * derivWithin (fun u => F (u, 0)) (Icc l r) a
        + derivWithin (fun e => F (a, e)) (Icc 0 E) 0) (Icc 0 δ) 0 := by
  have hm0 : a ∈ Ioo l r := by simpa using hbox 0 ⟨le_rfl, hδ.le⟩
  have hmem0 : (a, (0 : ℝ)) ∈ Icc l r ×ˢ Icc 0 E :=
    ⟨⟨hm0.1.le, hm0.2.le⟩, le_rfl, hE.le⟩
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, 0))
      (Icc l r ×ˢ Icc 0 E) (a, 0) := (hF (a, 0) hmem0).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun s : ℝ => (a + s * b, s)) (b, (1 : ℝ)) (Icc 0 δ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
      simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact h1.hasDerivWithinAt.prodMk (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => (a + s * b, s)) (Icc 0 δ) (Icc l r ×ˢ Icc 0 E) := by
    intro s hs
    exact ⟨⟨(hbox s hs).1.le, (hbox s hs).2.le⟩, hs.1, le_trans hs.2 hδE⟩
  have hcomp := hL.comp_hasDerivWithinAt_of_eq (f := fun s : ℝ => (a + s * b, s)) 0 hcurve hmaps
    (by simp)
  have hcoord := fderivWithin_prod_box_coord (F := F) hl hE hmem0 hL
  have hval : (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, 0)) (b, 1)
      = b * derivWithin (fun u => F (u, 0)) (Icc l r) a
        + derivWithin (fun e => F (a, e)) (Icc 0 E) 0 := by
    have hv : ((b, (1 : ℝ)) : ℝ × ℝ) = b • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul, hcoord.1, hcoord.2]
  simpa only [Function.comp_def, hval] using hcomp
theorem clm_apply_comp {L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (e w : ℝ × ℝ) :
    ((ContinuousLinearMap.apply ℝ ℝ e).comp L2) w = (L2 w) e := by
  simp
theorem iteratedDerivWithin_two_affine {F : ℝ × ℝ → ℝ} {l r E a b δ : ℝ}
    (hl : l < r) (hE : 0 < E) (hδ : 0 < δ) (hδE : δ ≤ E)
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, a + s * b ∈ Ioo l r)
    (hF : DifferentiableOn ℝ F (Icc l r ×ˢ Icc 0 E))
    {L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hL2 : HasFDerivWithinAt (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
      L2 (Icc l r ×ˢ Icc 0 E) (a, 0)) :
    iteratedDerivWithin 2 (fun s : ℝ => F (a + s * b, s)) (Icc 0 δ) 0
      = L2 (b, 1) (b, 1) := by
  have hm0 : a ∈ Ioo l r := by simpa using hbox 0 ⟨le_rfl, hδ.le⟩
  have hmem0 : (a, (0 : ℝ)) ∈ Icc l r ×ˢ Icc 0 E :=
    ⟨⟨hm0.1.le, hm0.2.le⟩, le_rfl, hE.le⟩
  have hmaps : MapsTo (fun s : ℝ => (a + s * b, s)) (Icc 0 δ) (Icc l r ×ˢ Icc 0 E) := by
    intro s hs
    exact ⟨⟨(hbox s hs).1.le, (hbox s hs).2.le⟩, hs.1, le_trans hs.2 hδE⟩

  have hcurveD : ∀ s : ℝ,
      HasDerivWithinAt (fun r : ℝ => (a + r * b, r)) (b, (1 : ℝ)) (Icc 0 δ) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => a + r * b) b s := by
      simpa [one_mul] using ((hasDerivAt_id s).mul_const b).const_add a
    exact h1.hasDerivWithinAt.prodMk (hasDerivAt_id s).hasDerivWithinAt

  have hderiv : ∀ s ∈ Ioo (0 : ℝ) δ,
      HasDerivWithinAt (fun r : ℝ => F (a + r * b, r))
        ((fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a + s * b, s)) (b, 1)) (Icc 0 δ) s := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2.le⟩
    have hsE : s ∈ Icc (0 : ℝ) E := ⟨hs.1.le, le_trans hs.2.le hδE⟩
    have hsK : (a + s * b, s) ∈ Icc l r ×ˢ Icc 0 E :=
      ⟨⟨(hbox s hsI).1.le, (hbox s hsI).2.le⟩, hsE⟩
    have hFs : HasFDerivWithinAt F (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a + s * b, s))
        (Icc l r ×ˢ Icc 0 E) (a + s * b, s) := (hF _ hsK).hasFDerivWithinAt
    have hc := hFs.comp_hasDerivWithinAt_of_eq (f := fun r : ℝ => (a + r * b, r)) s (hcurveD s)
      hmaps (by simp)
    simpa only [Function.comp_def] using hc

  have hfirst := affineSlice_deriv (F := F) hl hE hδ hδE hbox hF
  have hL1 : HasFDerivWithinAt F (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, 0))
      (Icc l r ×ˢ Icc 0 E) (a, 0) := (hF (a, 0) hmem0).hasFDerivWithinAt
  have hcoord := fderivWithin_prod_box_coord (F := F) hl hE hmem0 hL1
  have hval0 : derivWithin (fun r : ℝ => F (a + r * b, r)) (Icc 0 δ) 0
      = (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, 0)) (b, 1) := by
    rw [hfirst.derivWithin (uniqueDiffOn_Icc hδ (0 : ℝ) ⟨le_rfl, hδ.le⟩)]
    have hv : ((b, (1 : ℝ)) : ℝ × ℝ) = b • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul, hcoord.1, hcoord.2]

  have hevent : (fun s : ℝ => derivWithin (fun r : ℝ => F (a + r * b, r)) (Icc 0 δ) s)
      =ᶠ[𝓝[Icc 0 δ] (0 : ℝ)]
        (fun s : ℝ => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a + s * b, s)) (b, 1)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (show -(δ) < (0 : ℝ) by linarith) hδ), self_mem_nhdsWithin]
      with s hmem hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · rw [← h0]
      simpa only [zero_mul, add_zero] using hval0
    · exact (hderiv s ⟨hpos, hmem.2⟩).derivWithin (uniqueDiffOn_Icc hδ s hs)
  have hval0' : derivWithin (fun r : ℝ => F (a + r * b, r)) (Icc 0 δ) 0
      = (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a + 0 * b, 0)) (b, 1) := by
    simpa only [zero_mul, add_zero] using hval0
  have hcongr := Filter.EventuallyEq.derivWithin_eq hevent hval0'

  have hG : HasDerivWithinAt
      (fun s : ℝ => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a + s * b, s)) (b, 1))
      ((L2 (b, 1)) (b, 1)) (Icc 0 δ) 0 := by
    have hΦ : HasFDerivWithinAt
        (fun p : ℝ × ℝ => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((b, 1) : ℝ × ℝ))
        ((ContinuousLinearMap.apply ℝ ℝ ((b, 1) : ℝ × ℝ)).comp L2)
        (Icc l r ×ˢ Icc 0 E) (a, 0) :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.apply ℝ ℝ ((b, 1) : ℝ × ℝ))).comp_hasFDerivWithinAt (x := (a, 0)) hL2
    have hc := hΦ.comp_hasDerivWithinAt_of_eq (f := fun r : ℝ => (a + r * b, r)) 0 (hcurveD 0)
      hmaps (by simp)
    simpa only [Function.comp_def, clm_apply_comp] using hc
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ', iteratedDerivWithin_one,
    hcongr, hG.derivWithin (uniqueDiffOn_Icc hδ (0 : ℝ) ⟨le_rfl, hδ.le⟩)]
theorem fderivWithin_second_coords {F : ℝ × ℝ → ℝ} {l r E a : ℝ}
    (hl : l < r) (hE : 0 < E) (ha : a ∈ Ioo l r)
    (hF : DifferentiableOn ℝ F (Icc l r ×ˢ Icc 0 E))
    {L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hL2 : HasFDerivWithinAt (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
      L2 (Icc l r ×ˢ Icc 0 E) (a, 0)) :
    L2 ((1, 0) : ℝ × ℝ) ((1, 0) : ℝ × ℝ)
        = iteratedDerivWithin 2 (fun u => F (u, 0)) (Icc l r) a ∧
      L2 ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
        = derivWithin (fun u => derivWithin (fun e => F (u, e)) (Icc 0 E) 0) (Icc l r) a ∧
      L2 ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ)
        = derivWithin (fun e => derivWithin (fun u => F (u, e)) (Icc l r) a) (Icc 0 E) 0 ∧
      L2 ((0, 1) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
        = iteratedDerivWithin 2 (fun e => F (a, e)) (Icc 0 E) 0 := by
  have hmem0 : (a, (0 : ℝ)) ∈ Icc l r ×ˢ Icc 0 E :=
    ⟨⟨ha.1.le, ha.2.le⟩, le_rfl, hE.le⟩
  have hL1 : ∀ p ∈ Icc l r ×ˢ Icc 0 E,
      HasFDerivWithinAt F (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
        (Icc l r ×ˢ Icc 0 E) p := fun p hp => (hF p hp).hasFDerivWithinAt

  have hc1 : ∀ u ∈ Icc l r,
      (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (u, 0)) ((1, 0) : ℝ × ℝ)
        = derivWithin (fun u' => F (u', 0)) (Icc l r) u := by
    intro u hu
    exact (fderivWithin_prod_box_coord (F := F) hl hE
      (show (u, (0 : ℝ)) ∈ Icc l r ×ˢ Icc 0 E from ⟨hu, le_rfl, hE.le⟩)
      (hL1 (u, 0) ⟨hu, le_rfl, hE.le⟩)).1
  have hc2 : ∀ u ∈ Icc l r,
      (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (u, 0)) ((0, 1) : ℝ × ℝ)
        = derivWithin (fun e => F (u, e)) (Icc 0 E) 0 := by
    intro u hu
    exact (fderivWithin_prod_box_coord (F := F) hl hE
      (show (u, (0 : ℝ)) ∈ Icc l r ×ˢ Icc 0 E from ⟨hu, le_rfl, hE.le⟩)
      (hL1 (u, 0) ⟨hu, le_rfl, hE.le⟩)).2

  have hc3 : ∀ e ∈ Icc (0 : ℝ) E,
      (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, e)) ((1, 0) : ℝ × ℝ)
        = derivWithin (fun u => F (u, e)) (Icc l r) a := by
    intro e he
    exact (fderivWithin_prod_box_coord (F := F) hl hE
      (show (a, e) ∈ Icc l r ×ˢ Icc 0 E from ⟨⟨ha.1.le, ha.2.le⟩, he⟩)
      (hL1 (a, e) ⟨⟨ha.1.le, ha.2.le⟩, he⟩)).1
  have hc4 : ∀ e ∈ Icc (0 : ℝ) E,
      (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, e)) ((0, 1) : ℝ × ℝ)
        = derivWithin (fun e' => F (a, e')) (Icc 0 E) e := by
    intro e he
    exact (fderivWithin_prod_box_coord (F := F) hl hE
      (show (a, e) ∈ Icc l r ×ˢ Icc 0 E from ⟨⟨ha.1.le, ha.2.le⟩, he⟩)
      (hL1 (a, e) ⟨⟨ha.1.le, ha.2.le⟩, he⟩)).2

  have hΨ1 : HasFDerivWithinAt
      (fun p : ℝ × ℝ => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((1, 0) : ℝ × ℝ))
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).comp L2)
        (Icc l r ×ˢ Icc 0 E) (a, 0) :=
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ))).comp_hasFDerivWithinAt (x := (a, 0)) hL2
  have hΨ2 : HasFDerivWithinAt
      (fun p : ℝ × ℝ => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((0, 1) : ℝ × ℝ))
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).comp L2)
        (Icc l r ×ˢ Icc 0 E) (a, 0) :=
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ))).comp_hasFDerivWithinAt (x := (a, 0)) hL2
  have hd1 := fderivWithin_prod_box_coord (F := fun p : ℝ × ℝ =>
    (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((1, 0) : ℝ × ℝ)) hl hE hmem0 hΨ1
  have hd3 := fderivWithin_prod_box_coord (F := fun p : ℝ × ℝ =>
    (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((0, 1) : ℝ × ℝ)) hl hE hmem0 hΨ2
  have hd4 := fderivWithin_prod_box_coord (F := fun p : ℝ × ℝ =>
    (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p) ((0, 1) : ℝ × ℝ)) hl hE hmem0 hΨ2
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h := hd1.1
    rw [clm_apply_comp] at h
    have hfun : Set.EqOn
        (fun u => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (u, 0)) ((1, 0) : ℝ × ℝ))
        (fun u => derivWithin (fun u' => F (u', 0)) (Icc l r) u) (Icc l r) :=
      fun u hu => hc1 u hu
    have hcongr := derivWithin_congr hfun (hc1 a ⟨ha.1.le, ha.2.le⟩)
    rw [h, hcongr, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ',
      iteratedDerivWithin_one]
  ·
    have h := hd3.1
    rw [clm_apply_comp] at h
    have hfun : Set.EqOn
        (fun u => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (u, 0)) ((0, 1) : ℝ × ℝ))
        (fun u => derivWithin (fun e => F (u, e)) (Icc 0 E) 0) (Icc l r) :=
      fun u hu => hc2 u hu
    have hcongr := derivWithin_congr hfun (hc2 a ⟨ha.1.le, ha.2.le⟩)
    rw [h, hcongr]
  ·
    have h := hd1.2
    rw [clm_apply_comp] at h
    have hfun : Set.EqOn
        (fun e => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, e)) ((1, 0) : ℝ × ℝ))
        (fun e => derivWithin (fun u => F (u, e)) (Icc l r) a) (Icc 0 E) :=
      fun e he => hc3 e he
    have hcongr := derivWithin_congr hfun (hc3 0 ⟨le_rfl, hE.le⟩)
    rw [h, hcongr]
  ·
    have h := hd4.2
    rw [clm_apply_comp] at h
    have hfun : Set.EqOn
        (fun e => (fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) (a, e)) ((0, 1) : ℝ × ℝ))
        (fun e => derivWithin (fun e' => F (a, e')) (Icc 0 E) e) (Icc 0 E) :=
      fun e he => hc4 e he
    have hcongr := derivWithin_congr hfun (hc4 0 ⟨le_rfl, hE.le⟩)
    rw [h, hcongr, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ',
      iteratedDerivWithin_one]
theorem bilinear_pair_expansion {L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (b : ℝ) :
    L2 (b, 1) (b, 1) = b ^ 2 * (L2 ((1, 0) : ℝ × ℝ) ((1, 0) : ℝ × ℝ))
      + b * (L2 ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ))
      + b * (L2 ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ))
      + L2 ((0, 1) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) := by
  have hv : ((b, (1 : ℝ)) : ℝ × ℝ) = b • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul,
    map_add, map_smul]
  ring
theorem affineSlice_iteratedDerivWithin_two {F : ℝ × ℝ → ℝ} {l r E a b δ : ℝ}
    (hl : l < r) (hE : 0 < E) (hδ : 0 < δ) (hδE : δ ≤ E)
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, a + s * b ∈ Ioo l r)
    (hF : DifferentiableOn ℝ F (Icc l r ×ˢ Icc 0 E))
    {L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hL2 : HasFDerivWithinAt (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
      L2 (Icc l r ×ˢ Icc 0 E) (a, 0)) :
    iteratedDerivWithin 2 (fun s : ℝ => F (a + s * b, s)) (Icc 0 δ) 0
      = b ^ 2 * iteratedDerivWithin 2 (fun u => F (u, 0)) (Icc l r) a
        + b * derivWithin (fun u => derivWithin (fun e => F (u, e)) (Icc 0 E) 0)
            (Icc l r) a
        + b * derivWithin (fun e => derivWithin (fun u => F (u, e)) (Icc l r) a)
            (Icc 0 E) 0
        + iteratedDerivWithin 2 (fun e => F (a, e)) (Icc 0 E) 0 := by
  have hm0 : a ∈ Ioo l r := by simpa using hbox 0 ⟨le_rfl, hδ.le⟩
  rw [iteratedDerivWithin_two_affine hl hE hδ hδE hbox hF hL2, bilinear_pair_expansion b]
  obtain ⟨h11, h12, h21, h22⟩ := fderivWithin_second_coords hl hE hm0 hF hL2
  rw [h11, h12, h21, h22]
end Rev128SecondOrderBarrier
