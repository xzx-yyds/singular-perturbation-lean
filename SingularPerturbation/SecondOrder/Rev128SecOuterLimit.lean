import SingularPerturbation.SecondOrder.Rev128SecOuterEq

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem fderivWithin_prod_box_coord {F : ℝ × ℝ → ℝ} {l r E : ℝ} {p : ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hl : l < r) (hE : 0 < E)
    (hp : p ∈ Icc l r ×ˢ Icc 0 E)
    (hL : HasFDerivWithinAt F L (Icc l r ×ˢ Icc 0 E) p) :
    L ((1 : ℝ), 0) = derivWithin (fun u => F (u, p.2)) (Icc l r) p.1 ∧
      L ((0 : ℝ), (1 : ℝ)) = derivWithin (fun e => F (p.1, e)) (Icc 0 E) p.2 := by
  constructor
  · have hc := hL.comp_hasDerivWithinAt (x := p.1) (f := fun u : ℝ => (u, p.2))
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
      (fun u hu => ⟨hu, hp.2⟩)
    exact (hc.derivWithin (uniqueDiffOn_Icc hl p.1 hp.1)).symm
  · have hc := hL.comp_hasDerivWithinAt (x := p.2) (f := fun e : ℝ => (p.1, e))
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
      (fun e he => ⟨hp.1, he⟩)
    exact (hc.derivWithin (uniqueDiffOn_Icc hE p.2 hp.2)).symm
theorem residualCurve_hasDerivWithinAt_zero
    {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u₁ : ℝ → ℝ → ℝ} {x t δ ρ l r E : ℝ}
    (hδE : δ ≤ E) (hρ : 0 < ρ)
    (hA2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hf2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hmargin : φ x t ∈ Ioo l r) (hE : 0 < E)
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, φ x t + s * u₁ x t ∈ Ioo l r)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y)
    (hφ2 : HasDerivAt (fun y => dx φ y t) (dxx φ x t) x)
    (hu2 : HasDerivAt (fun y => dx u₁ y t) (dxx u₁ x t) x)
    (hφt : DifferentiableAt ℝ (fun r => φ x r) t)
    (hut : DifferentiableAt ℝ (fun r => u₁ x r) t)
    (hlin : A (φ x t) x t 0 * dx u₁ x t
      + (derivWithin (fun u' => A u' x t 0) (Icc l r) (φ x t) * dx φ x t
          + derivWithin (fun u' => f u' x t 0) (Icc l r) (φ x t)) * u₁ x t
      = (dxx φ x t - dt φ x t)
        - derivWithin (fun e' => A (φ x t) x t e') (Icc 0 E) 0 * dx φ x t
        - derivWithin (fun e' => f (φ x t) x t e') (Icc 0 E) 0) :
    HasDerivWithinAt (fun s => physicalResidual A f s
      (fun y z => φ y z + s * u₁ y z) x t) 0 (Icc 0 δ) 0 := by
  have hl : l < r := lt_trans hmargin.1 hmargin.2
  have hmem : (φ x t, 0) ∈ Icc l r ×ˢ Icc 0 E :=
    ⟨⟨hmargin.1.le, hmargin.2.le⟩, le_rfl, hE.le⟩
  have hmaps : MapsTo (fun s : ℝ => (φ x t + s * u₁ x t, s)) (Icc (0 : ℝ) δ)
      (Icc l r ×ˢ Icc 0 E) := by
    intro s hs
    exact ⟨⟨(hbox s hs).1.le, (hbox s hs).2.le⟩, hs.1, le_trans hs.2 hδE⟩
  have hGd : HasDerivWithinAt (fun s : ℝ => (φ x t + s * u₁ x t, s)) (u₁ x t, (1 : ℝ))
      (Icc 0 δ) 0 := by
    have hl1 : HasDerivAt (fun s : ℝ => φ x t + s * u₁ x t) (u₁ x t) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (u₁ x t)).const_add (φ x t)
      simpa [one_mul] using h
    exact hl1.hasDerivWithinAt.prodMk (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  set LA : (ℝ × ℝ) →L[ℝ] ℝ :=
    fderivWithin ℝ (fun q : ℝ × ℝ => A q.1 x t q.2) (Icc l r ×ˢ Icc 0 E) (φ x t, 0)
  set LF : (ℝ × ℝ) →L[ℝ] ℝ :=
    fderivWithin ℝ (fun q : ℝ × ℝ => f q.1 x t q.2) (Icc l r ×ˢ Icc 0 E) (φ x t, 0)
  have hAfd : HasFDerivWithinAt (fun q : ℝ × ℝ => A q.1 x t q.2) LA
      (Icc l r ×ˢ Icc 0 E) (φ x t, 0) :=
    ((hA2.differentiableOn (by norm_num)) (φ x t, 0) hmem).hasFDerivWithinAt
  have hffd : HasFDerivWithinAt (fun q : ℝ × ℝ => f q.1 x t q.2) LF
      (Icc l r ×ˢ Icc 0 E) (φ x t, 0) :=
    ((hf2.differentiableOn (by norm_num)) (φ x t, 0) hmem).hasFDerivWithinAt
  have hLA1 : LA ((1 : ℝ), 0)
      = derivWithin (fun u' => A u' x t 0) (Icc l r) (φ x t) :=
    (fderivWithin_prod_box_coord hl hE hmem hAfd).1
  have hLA2 : LA ((0 : ℝ), (1 : ℝ))
      = derivWithin (fun e' => A (φ x t) x t e') (Icc 0 E) 0 :=
    (fderivWithin_prod_box_coord hl hE hmem hAfd).2
  have hLF1 : LF ((1 : ℝ), 0)
      = derivWithin (fun u' => f u' x t 0) (Icc l r) (φ x t) :=
    (fderivWithin_prod_box_coord hl hE hmem hffd).1
  have hLF2 : LF ((0 : ℝ), (1 : ℝ))
      = derivWithin (fun e' => f (φ x t) x t e') (Icc 0 E) 0 :=
    (fderivWithin_prod_box_coord hl hE hmem hffd).2
  have hAval : LA (u₁ x t, (1 : ℝ))
      = derivWithin (fun u' => A u' x t 0) (Icc l r) (φ x t) * u₁ x t
        + derivWithin (fun e' => A (φ x t) x t e') (Icc 0 E) 0 := by
    have hsplit : (u₁ x t, (1 : ℝ)) = u₁ x t • ((1 : ℝ), 0) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hLA1, hLA2, smul_eq_mul]
    ring
  have hFval : LF (u₁ x t, (1 : ℝ))
      = derivWithin (fun u' => f u' x t 0) (Icc l r) (φ x t) * u₁ x t
        + derivWithin (fun e' => f (φ x t) x t e') (Icc 0 E) 0 := by
    have hsplit : (u₁ x t, (1 : ℝ)) = u₁ x t • ((1 : ℝ), 0) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hLF1, hLF2, smul_eq_mul]
    ring
  have hAc : HasDerivWithinAt (fun s : ℝ => A (φ x t + s * u₁ x t) x t s) (LA (u₁ x t, 1))
      (Icc 0 δ) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
      (l := fun q : ℝ × ℝ => A q.1 x t q.2) (l' := LA)
      (f := fun s : ℝ => (φ x t + s * u₁ x t, s)) (x := 0) (y := (φ x t, 0))
      hAfd hGd hmaps (by simp)
  have hFc : HasDerivWithinAt (fun s : ℝ => f (φ x t + s * u₁ x t) x t s) (LF (u₁ x t, 1))
      (Icc 0 δ) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
      (l := fun q : ℝ × ℝ => f q.1 x t q.2) (l' := LF)
      (f := fun s : ℝ => (φ x t + s * u₁ x t, s)) (x := 0) (y := (φ x t, 0))
      hffd hGd hmaps (by simp)
  have hinner : HasDerivWithinAt
      (fun s : ℝ => (dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t))
      (dxx u₁ x t - dt u₁ x t) (Icc 0 δ) 0 := by
    have ha : HasDerivAt (fun s : ℝ => dxx φ x t + s * dxx u₁ x t) (dxx u₁ x t) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (dxx u₁ x t)).const_add (dxx φ x t)
      simpa [one_mul] using h
    have hb : HasDerivAt (fun s : ℝ => dt φ x t + s * dt u₁ x t) (dt u₁ x t) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (dt u₁ x t)).const_add (dt φ x t)
      simpa [one_mul] using h
    exact (ha.sub hb).hasDerivWithinAt
  have hterm1 : HasDerivWithinAt
      (fun s : ℝ => s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t)))
      (dxx φ x t - dt φ x t) (Icc 0 δ) 0 := by
    have hm := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.mul hinner
    have hfun : (fun s : ℝ => s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t)))
        = id * (fun s : ℝ => (dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t)) := by
      funext s
      simp only [Pi.mul_apply, id_eq]
    have hval : (1 : ℝ) * ((dxx φ x t + 0 * dxx u₁ x t) - (dt φ x t + 0 * dt u₁ x t))
        + id 0 * (dxx u₁ x t - dt u₁ x t) = dxx φ x t - dt φ x t := by
      simp only [id_eq]
      ring
    rw [← hfun, hval] at hm
    exact hm
  have hcoef : HasDerivWithinAt (fun s : ℝ => dx φ x t + s * dx u₁ x t) (dx u₁ x t)
      (Icc 0 δ) 0 := by
    have h : HasDerivAt (fun s : ℝ => dx φ x t + s * dx u₁ x t) (dx u₁ x t) 0 := by
      have hh := ((hasDerivAt_id (0 : ℝ)).mul_const (dx u₁ x t)).const_add (dx φ x t)
      simpa [one_mul] using hh
    exact h.hasDerivWithinAt
  have hterm2 : HasDerivWithinAt
      (fun s : ℝ => A (φ x t + s * u₁ x t) x t s * (dx φ x t + s * dx u₁ x t))
      (LA (u₁ x t, 1) * dx φ x t + A (φ x t) x t 0 * dx u₁ x t) (Icc 0 δ) 0 := by
    have hm := hAc.mul hcoef
    have hfun : (fun s : ℝ => A (φ x t + s * u₁ x t) x t s * (dx φ x t + s * dx u₁ x t))
        = (fun s : ℝ => A (φ x t + s * u₁ x t) x t s)
          * (fun s : ℝ => dx φ x t + s * dx u₁ x t) := by
      funext s
      simp only [Pi.mul_apply]
    have hval : LA (u₁ x t, 1) * (dx φ x t + 0 * dx u₁ x t)
        + A (φ x t + 0 * u₁ x t) x t 0 * dx u₁ x t
        = LA (u₁ x t, 1) * dx φ x t + A (φ x t) x t 0 * dx u₁ x t := by
      simp only [zero_mul, add_zero]
    rw [← hfun, hval] at hm
    exact hm
  have hterm3 : HasDerivWithinAt
      (fun s : ℝ => f (φ x t + s * u₁ x t) x t s)
      (LF (u₁ x t, 1)) (Icc 0 δ) 0 := hFc
  have hcomb : HasDerivWithinAt
      (fun s : ℝ => s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t))
        - A (φ x t + s * u₁ x t) x t s * (dx φ x t + s * dx u₁ x t)
        - f (φ x t + s * u₁ x t) x t s)
      ((dxx φ x t - dt φ x t)
        - (LA (u₁ x t, 1) * dx φ x t + A (φ x t) x t 0 * dx u₁ x t)
        - LF (u₁ x t, 1)) (Icc 0 δ) 0 :=
    (hterm1.sub hterm2).sub hterm3
  have hcurve : (fun s => physicalResidual A f s (fun y z => φ y z + s * u₁ y z) x t)
      = fun s : ℝ => s * ((dxx φ x t + s * dxx u₁ x t) - (dt φ x t + s * dt u₁ x t))
        - A (φ x t + s * u₁ x t) x t s * (dx φ x t + s * dx u₁ x t)
        - f (φ x t + s * u₁ x t) x t s := by
    funext s
    exact residualCurve_affine hρ hφ hu hφ2 hu2 hφt hut (s := s)
  have hV : (dxx φ x t - dt φ x t)
      - (LA (u₁ x t, 1) * dx φ x t + A (φ x t) x t 0 * dx u₁ x t)
      - LF (u₁ x t, 1) = 0 := by
    rw [hAval, hFval]
    linarith [hlin]
  rw [hcurve]
  simpa only [hV] using hcomb
theorem solves_hlin {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)}
    {φ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {b T : ℝ} {u₁ : ℝ → ℝ → ℝ} {x t : ℝ} {S : Set ℝ}
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D))
    (hf : ContDiffOn ℝ 1 (full f) (box l r E D)) (hl : l < r) (hE : 0 < E)
    (hgm : ContDiffOn ℝ 2 (Function.uncurry φ) D) (hD : D ∈ 𝓝 (x, t))
    (huD : UniqueDiffOn ℝ D) (hyI : φ x t ∈ Ioo l r)
    (hxS : x ∈ S) (huS : UniqueDiffWithinAt ℝ S x) (hmS : ∀ z ∈ S, (z, t) ∈ D)
    (hchart : (x - b) / (x₀ t - b) ∈ Ioo (0 : ℝ) 1)
    (hAn : weightA A (Function.uncurry φ) (x, t) ≠ 0)
    (hSolves : Solves A f (box l r E D) D (Function.uncurry φ) b T x₀ u₁) :
    A (φ x t) x t 0 * dx u₁ x t
      + (derivWithin (fun u' => A u' x t 0) (Icc l r) (φ x t) * dx φ x t
          + derivWithin (fun u' => f u' x t 0) (Icc l r) (φ x t)) * u₁ x t
      = (dxx φ x t - dt φ x t)
        - derivWithin (fun e' => A (φ x t) x t e') (Icc 0 E) 0 * dx φ x t
        - derivWithin (fun e' => f (φ x t) x t e') (Icc 0 E) 0 := by
  obtain ⟨_, _, _, hmain⟩ := hSolves
  have hder := hmain x t hchart
  have hboxA := InterfaceJets.actual_slices (A := A) (l := l) (r := r) (E := E)
    (D := D) (S := S) (x := x) (t := t) (y := φ x t)
    hA hl hE ⟨hyI.1.le, hyI.2.le⟩ hxS huS hmS
  have hboxF := InterfaceJets.actual_slices (A := f) (l := l) (r := r) (E := E)
    (D := D) (S := S) (x := x) (t := t) (y := φ x t)
    hf hl hE ⟨hyI.1.le, hyI.2.le⟩ hxS huS hmS
  have hd2 : DifferentiableOn ℝ (Function.uncurry φ) D := hgm.differentiableOn (by norm_num)
  have hdir1 : dx φ x t = SideJets.direction D (Function.uncurry φ) ((1, 0) : ℝ × ℝ) (x, t) :=
    (SideJets.interior_partials (D := D) hD hd2).1.deriv
  have hdir2 : dt φ x t = SideJets.direction D (Function.uncurry φ) ((0, 1) : ℝ × ℝ) (x, t) :=
    (SideJets.interior_partials (D := D) hD hd2).2.deriv
  have hdir3 : dxx φ x t
      = SideJets.direction D
          (SideJets.direction D (Function.uncurry φ) ((1, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) (x, t) :=
    (SideJets.interior_second (D := D) hD huD hgm).deriv
  have hAu : derivWithin (fun u' => A u' x t 0) (Icc l r) (φ x t)
      = SideJets.direction (box l r E D) (full A) ((1, 0, 0), 0) (graph (Function.uncurry φ) (x, t)) :=
    hboxA.1
  have hFu : derivWithin (fun u' => f u' x t 0) (Icc l r) (φ x t)
      = SideJets.direction (box l r E D) (full f) ((1, 0, 0), 0) (graph (Function.uncurry φ) (x, t)) :=
    hboxF.1
  have hAe : derivWithin (fun e' => A (φ x t) x t e') (Icc 0 E) 0
      = SideJets.direction (box l r E D) (full A) (0, 1) (graph (Function.uncurry φ) (x, t)) :=
    hboxA.2.2
  have hFe : derivWithin (fun e' => f (φ x t) x t e') (Icc 0 E) 0
      = SideJets.direction (box l r E D) (full f) (0, 1) (graph (Function.uncurry φ) (x, t)) :=
    hboxF.2.2
  have hVA : weightA A (Function.uncurry φ) (x, t) = A (φ x t) x t 0 := rfl
  have hVW : weightW A f (box l r E D) D (Function.uncurry φ) (x, t)
      = SideJets.direction (box l r E D) (full A) ((1, 0, 0), 0)
            (graph (Function.uncurry φ) (x, t))
          * SideJets.direction D (Function.uncurry φ) ((1, 0) : ℝ × ℝ) (x, t)
        + SideJets.direction (box l r E D) (full f) ((1, 0, 0), 0)
            (graph (Function.uncurry φ) (x, t)) := rfl
  have hVS : source A f (box l r E D) D (Function.uncurry φ) (x, t)
      = SideJets.direction D
          (SideJets.direction D (Function.uncurry φ) ((1, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) (x, t)
        - SideJets.direction D (Function.uncurry φ) ((0, 1) : ℝ × ℝ) (x, t)
        - SideJets.direction (box l r E D) (full A) (0, 1) (graph (Function.uncurry φ) (x, t))
            * SideJets.direction D (Function.uncurry φ) ((1, 0) : ℝ × ℝ) (x, t)
        - SideJets.direction (box l r E D) (full f) (0, 1)
            (graph (Function.uncurry φ) (x, t)) := rfl
  have hderiv : dx u₁ x t
      = (source A f (box l r E D) D (Function.uncurry φ) (x, t)
          - weightW A f (box l r E D) D (Function.uncurry φ) (x, t) * u₁ x t)
          / weightA A (Function.uncurry φ) (x, t) :=
    hder.deriv
  rw [hAu, hFu, hAe, hFe, hdir1, hdir2, hdir3, ← hVA, ← hVW, ← hVS, hderiv]
  field_simp
  ring
theorem exists_horizontal_ball_in_sideOpen {P : EquationData} (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    ∃ ρ > 0, ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side := by
  cases side with
  | minus =>
    refine ⟨min (x - (-1)) (P.x0 t - x) / 2, ?_, ?_⟩
    · have := hx.1; have := hx.2; positivity
    · intro y hy
      have h1 : x - (-1) > 0 := by linarith [hx.1]
      have h2 : P.x0 t - x > 0 := by linarith [hx.2]
      have hle : |y - x| < min (x - (-1)) (P.x0 t - x) / 2 := hy
      have hlt1 : |y - x| < (x - (-1)) / 2 := lt_of_lt_of_le hle (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact min_le_left _ _)
      have hlt2 : |y - x| < (P.x0 t - x) / 2 := lt_of_lt_of_le hle (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact min_le_right _ _)
      have hyx : |y - x| < P.x0 t - x := by linarith
      have hxy : |y - x| < x - (-1) := by linarith
      constructor
      · have := neg_abs_le (y - x); linarith
      · have := le_abs_self (y - x); linarith
  | plus =>
    refine ⟨min (x - P.x0 t) (1 - x) / 2, ?_, ?_⟩
    · have := hx.1; have := hx.2; positivity
    · intro y hy
      have h1 : x - P.x0 t > 0 := by linarith [hx.1]
      have h2 : 1 - x > 0 := by linarith [hx.2]
      have hle : |y - x| < min (x - P.x0 t) (1 - x) / 2 := hy
      have hlt1 : |y - x| < (x - P.x0 t) / 2 := lt_of_lt_of_le hle (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact min_le_left _ _)
      have hlt2 : |y - x| < (1 - x) / 2 := lt_of_lt_of_le hle (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact min_le_right _ _)
      have hyx : |y - x| < x - P.x0 t := by linarith
      have hxy : |y - x| < 1 - x := by linarith
      constructor
      · have := neg_abs_le (y - x); linarith
      · have := le_abs_self (y - x); linarith
theorem frozen_residualCurve_hasDerivWithinAt_zero {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    {p₀ : ℝ → ℝ} {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x t ρ δ : ℝ} (hx : (x, t) ∈ sideOpen P side) (hρ : 0 < ρ)
    (hball : ∀ y, |y - x| < ρ → (y, t) ∈ sideOpen P side)
    (hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi)
    (hδE : δ ≤ E)
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ,
      outer φm φp side x t + s * regular1 P φm φp E side x t ∈ Ioo P.stateLo P.stateHi) :
    HasDerivWithinAt (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0
      (Icc 0 δ) 0 := by
  have hgeo := i.toInputs.h.geometry
  have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  obtain ⟨hA2, hf2⟩ := outer2_slice_c2 i side hx
  obtain ⟨hφ, hφ2, hφt⟩ := outer2_phi_partials i side hρ hball
  have hu := outer2_u1_dx_partials i side hball
  have hu2 := outer2_u1_dxx_partials i side hx
  have hut := (outer2_u1_dt_partials i side hx).differentiableAt
  cases side with
  | minus =>
    have hgm : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
      (Pullback.JointCThree.left_physical_c3 i.toInputs.h i.toInputs.hx
        i.toInputs.sAm i.toInputs.sfm i.toInputs.hum).of_le (by norm_num)
    have hsolves := Pullback.RegularData.left_correction (P := P) (φm := φm) (φp := φp) (E := E)
      i.toInputs.h i.toInputs.hE (i.toInputs.hx.of_le (by norm_num))
      (i.toInputs.hum.of_le (by norm_num)) i.toInputs.hAm i.toInputs.hfm i.toInputs.pAm
      i.toInputs.pfm
    have hlin := solves_hlin (A := P.Am) (f := P.fm) (l := P.stateLo) (r := P.stateHi)
      (E := E) (D := leftClosed P.x0) (φ := φm) (b := -1) (T := P.T)
      (u₁ := regular1 P φm φp E Side.minus) (S := Ioo (-1) (P.x0 t))
      (i.toInputs.hAm.of_le (by norm_num)) (i.toInputs.hfm.of_le (by norm_num))
      hlr i.toInputs.hE hgm (SideJets.left_nhds i.toInputs.hx.continuous hx)
      (SideJets.uniqueDiff_left hgeo hx1) hmargin hx (uniqueDiffWithinAt_Ioo hx)
      (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (chart_minus_open hgeo.interface_inside (x, t) hx)
      (i.toInputs.h.sign_m (x, t) ⟨hx.1.le, hx.2.le⟩).ne' hsolves
    exact residualCurve_hasDerivWithinAt_zero (A := P.Am) (f := P.fm)
      (φ := φm) (u₁ := regular1 P φm φp E Side.minus) (l := P.stateLo) (r := P.stateHi)
      (E := E) (δ := δ) (ρ := ρ) hδE hρ hA2 hf2 hmargin i.toInputs.hE hbox
      hφ hu hφ2 hu2 hφt.differentiableAt hut hlin
  | plus =>
    have hgm : ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) :=
      (Pullback.JointCThree.right_physical_c3 i.toInputs.h i.toInputs.hx
        i.toInputs.sAp i.toInputs.sfp i.toInputs.hup).of_le (by norm_num)
    have hsolves := Pullback.RegularData.right_correction (P := P) (φm := φm) (φp := φp) (E := E)
      i.toInputs.h i.toInputs.hE (i.toInputs.hx.of_le (by norm_num))
      (i.toInputs.hup.of_le (by norm_num)) i.toInputs.hAp i.toInputs.hfp i.toInputs.pAp
      i.toInputs.pfp
    have hlin := solves_hlin (A := P.Ap) (f := P.fp) (l := P.stateLo) (r := P.stateHi)
      (E := E) (D := rightClosed P.x0) (φ := φp) (b := 1) (T := P.T)
      (u₁ := regular1 P φm φp E Side.plus) (S := Ioo (P.x0 t) 1)
      (i.toInputs.hAp.of_le (by norm_num)) (i.toInputs.hfp.of_le (by norm_num))
      hlr i.toInputs.hE hgm (SideJets.right_nhds i.toInputs.hx.continuous hx)
      (SideJets.uniqueDiff_right hgeo hx1) hmargin hx (uniqueDiffWithinAt_Ioo hx)
      (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (chart_plus_open hgeo.interface_inside (x, t) hx)
      (i.toInputs.h.sign_p (x, t) ⟨hx.1.le, hx.2.le⟩).ne hsolves
    exact residualCurve_hasDerivWithinAt_zero (A := P.Ap) (f := P.fp)
      (φ := φp) (u₁ := regular1 P φm φp E Side.plus) (l := P.stateLo) (r := P.stateHi)
      (E := E) (δ := δ) (ρ := ρ) hδE hρ hA2 hf2 hmargin i.toInputs.hE hbox
      hφ hu hφ2 hu2 hφt.differentiableAt hut hlin
theorem hasDerivWithinAt_Ioi_of_Icc {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (h : HasDerivWithinAt f c (Icc (0 : ℝ) δ) 0) : HasDerivWithinAt f c (Ioi (0 : ℝ)) 0 := by
  have hset : Icc (0 : ℝ) δ =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Ioi (0 : ℝ) := by
    have hmem : Ioo (-(δ)) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with z hz hz0
    have hz2 : z < δ := hz.2
    refine propext ?_
    constructor
    · intro hz1
      exact lt_of_le_of_ne hz1.1 (Ne.symm hz0)
    · intro hz1
      rw [mem_Ioi] at hz1
      exact ⟨le_of_lt hz1, le_of_lt hz2⟩
  exact (hasDerivWithinAt_congr_set' (0 : ℝ) hset).1 h
theorem outer2_source_limit_frozen {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∀ side x t, (x, t) ∈ sideOpen P side → Tendsto
      (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) := by
  intro side x t hx
  obtain ⟨ρ, hρ, hball⟩ := exists_horizontal_ball_in_sideOpen side hx
  have hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi := by
    cases side with
    | minus => exact m.left_strict t x ⟨hx.1.le, hx.2.le⟩
    | plus => exact m.right_strict t x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨δ, hδ, hδE, hbox⟩ :=
    exists_window_in_stateBox (l := P.stateLo) (r := P.stateHi)
      (φx := outer φm φp side x t) (ux := regular1 P φm φp E side x t) (E := E)
      i.toInputs.hE hmargin.1 hmargin.2
  have hA2 := (outer2_slice_c2 i side hx).1
  have hf2 := (outer2_slice_c2 i side hx).2
  obtain ⟨hφ, hφ2, hφt⟩ := outer2_phi_partials i side hρ hball
  have hcurve2 : ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 δ) :=
    residualCurve_contDiffOn_two (A := sideA P side) (f := sideF P side)
      (φ := outer φm φp side) (u₁ := regular1 P φm φp E side)
      (l := P.stateLo) (r := P.stateHi) (x := x) (t := t) (E := E) (δ := δ) (ρ := ρ)
      hδE hρ hA2 hf2 hbox hφ (outer2_u1_dx_partials i side hball)
      hφ2 (outer2_u1_dxx_partials i side hx) hφt.differentiableAt
      (outer2_u1_dt_partials i side hx).differentiableAt
  have hcurved := frozen_residualCurve_hasDerivWithinAt_zero i side hx hρ hball hmargin hδE hbox
  exact outer2_source_limit_of_within side x t i.toInputs.h hx hδ hcurve2 hcurved
end Rev128SecondOrderBarrier
