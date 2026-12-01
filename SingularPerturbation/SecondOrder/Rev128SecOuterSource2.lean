import SingularPerturbation.SecondOrder.Rev128SecCurveSecond

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem affine_derivWithin_one {p q δ : ℝ} (hδ : 0 < δ) :
    iteratedDerivWithin 1 (fun s : ℝ => p + s * q) (Icc 0 δ) 0 = q := by
  have hnc : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  rw [iteratedDerivWithin_one]
  have hd : HasDerivWithinAt (fun s : ℝ => p + s * q) q (Icc 0 δ) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const q).const_add p).hasDerivWithinAt
  exact hd.derivWithin (hud 0 hnc)
theorem affine_iteratedDerivWithin_two {p q δ : ℝ} (hδ : 0 < δ) :
    iteratedDerivWithin 2 (fun s : ℝ => p + s * q) (Icc 0 δ) 0 = 0 := by
  have hnc : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ']
  have heq : Set.EqOn (derivWithin (fun s : ℝ => p + s * q) (Icc 0 δ))
      (fun _ => q) (Icc 0 δ) := by
    intro x hx
    have hd : HasDerivWithinAt (fun s : ℝ => p + s * q) q (Icc 0 δ) x := by
      simpa using (((hasDerivAt_id x).mul_const q).const_add p).hasDerivWithinAt
    exact hd.derivWithin (hud x hx)
  have hcongr := iteratedDerivWithin_congr (n := 1) heq
  rw [hcongr hnc, iteratedDerivWithin_one]
  simp
theorem iteratedDerivWithin_two_quadratic {D0 D1 δ : ℝ} (hδ : 0 < δ) :
    iteratedDerivWithin 2 (fun s : ℝ => s * D0 + s ^ 2 * D1) (Icc 0 δ) 0 = 2 * D1 := by
  have hnc : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  have h1 : ContDiffWithinAt ℝ 2 (fun s : ℝ => s * D0) (Icc 0 δ) 0 := by fun_prop
  have h2 : ContDiffWithinAt ℝ 2 (fun s : ℝ => s ^ 2 * D1) (Icc 0 δ) 0 := by fun_prop
  rw [iteratedDerivWithin_fun_add hnc hud h1 h2]
  have e1 : iteratedDerivWithin 2 (fun s : ℝ => s * D0) (Icc 0 δ) 0 = 0 := by
    rw [iteratedDerivWithin_mul_const_field]
    have h : iteratedDerivWithin 2 (fun s : ℝ => s ^ 1) (Icc 0 δ) 0 = 0 := by
      rw [iteratedDerivWithin_pow hnc hud]; norm_num
    have h' : iteratedDerivWithin 2 (fun s : ℝ => s) (Icc 0 δ) 0 = 0 := by simpa using h
    rw [h']; simp
  have e2 : iteratedDerivWithin 2 (fun s : ℝ => s ^ 2 * D1) (Icc 0 δ) 0 = 2 * D1 := by
    rw [iteratedDerivWithin_mul_const_field, iteratedDerivWithin_pow hnc hud]
    norm_num
  rw [e1, e2]; ring
theorem iteratedDerivWithin_two_affine_mul {f : ℝ → ℝ} {δ p q : ℝ} (hδ : 0 < δ)
    (hf : ContDiffWithinAt ℝ 2 f (Icc 0 δ) 0) :
    iteratedDerivWithin 2 (f * fun s : ℝ => p + s * q) (Icc 0 δ) 0
      = iteratedDerivWithin 2 f (Icc 0 δ) 0 * p + 2 * derivWithin f (Icc 0 δ) 0 * q := by
  have hnc : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  have hg : ContDiffWithinAt ℝ 2 (fun s : ℝ => p + s * q) (Icc 0 δ) 0 := by fun_prop
  rw [iteratedDerivWithin_mul hnc hud hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right]
  have h20 : (2:ℕ) - 0 = 2 := by norm_num
  have h21 : (2:ℕ) - 1 = 1 := by norm_num
  have h22 : (2:ℕ) - 2 = 0 := by norm_num
  rw [h20, h21, h22]
  have hg0 : iteratedDerivWithin 0 (fun s : ℝ => p + s * q) (Icc 0 δ) 0 = p := by simp
  rw [hg0, affine_derivWithin_one hδ, affine_iteratedDerivWithin_two hδ]
  simp
  ring
abbrev slice (B : Coeff) (x t : ℝ) : ℝ × ℝ → ℝ := fun q => B q.1 x t q.2
noncomputable def affineFirst (B : Coeff) (l r E : ℝ) (φ u₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₁ x t * derivWithin (fun u => B u x t 0) (Icc l r) (φ x t)
    + derivWithin (fun e => B (φ x t) x t e) (Icc 0 E) 0
noncomputable def affineSecond (B : Coeff) (l r E : ℝ) (φ u₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u₁ x t) ^ 2 * iteratedDerivWithin 2 (fun u => B u x t 0) (Icc l r) (φ x t)
    + u₁ x t * derivWithin (fun u => derivWithin (fun e => B u x t e) (Icc 0 E) 0)
        (Icc l r) (φ x t)
    + u₁ x t * derivWithin (fun e => derivWithin (fun u => B u x t e) (Icc l r) (φ x t))
        (Icc 0 E) 0
    + iteratedDerivWithin 2 (fun e => B (φ x t) x t e) (Icc 0 E) 0
noncomputable def explicitSource2 (A f : Coeff) (l r E : ℝ) (φ u₁ : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  (dxx u₁ x t - dt u₁ x t)
    - (1 / 2) * (affineSecond A l r E φ u₁ x t * dx φ x t
        + 2 * affineFirst A l r E φ u₁ x t * dx u₁ x t
        + affineSecond f l r E φ u₁ x t)
theorem slice_fderivWithin_hasFDerivWithinAt {F : ℝ × ℝ → ℝ} {l r E : ℝ}
    (hl : l < r) (hE : 0 < E) (hF : ContDiffOn ℝ 2 F (Icc l r ×ˢ Icc 0 E))
    {a : ℝ} (ha : a ∈ Ioo l r) :
    HasFDerivWithinAt (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
      (fderivWithin ℝ (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
        (Icc l r ×ˢ Icc 0 E) (a, 0)) (Icc l r ×ˢ Icc 0 E) (a, 0) := by
  have hK : UniqueDiffOn ℝ (Icc l r ×ˢ Icc 0 E) :=
    (uniqueDiffOn_Icc hl).prod (uniqueDiffOn_Icc hE)
  have hmem : (a, (0:ℝ)) ∈ Icc l r ×ˢ Icc 0 E := ⟨⟨ha.1.le, ha.2.le⟩, le_rfl, hE.le⟩
  have hFd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => fderivWithin ℝ F (Icc l r ×ˢ Icc 0 E) p)
      (Icc l r ×ˢ Icc 0 E) := hF.fderivWithin hK (by norm_num)
  exact (hFd.differentiableOn (by norm_num) (a, 0) hmem).hasFDerivWithinAt
theorem residualCurve_iteratedDerivWithin_two {A f : Coeff} {φ u₁ : ℝ → ℝ → ℝ} {x t E δ l r ρ : ℝ}
    (hl : l < r) (hE : 0 < E) (hδ : 0 < δ) (hδE : δ ≤ E) (hρ : 0 < ρ)
    (hA2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hf2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 x t q.2) (Icc l r ×ˢ Icc 0 E))
    (hbox : ∀ s ∈ Icc (0 : ℝ) δ, φ x t + s * u₁ x t ∈ Ioo l r)
    (hφ : ∀ y, |y - x| < ρ → HasDerivAt (fun z => φ z t) (dx φ y t) y)
    (hu : ∀ y, |y - x| < ρ → HasDerivAt (fun z => u₁ z t) (dx u₁ y t) y)
    (hφ2 : HasDerivAt (fun y => dx φ y t) (dxx φ x t) x)
    (hu2 : HasDerivAt (fun y => dx u₁ y t) (dxx u₁ x t) x)
    (hφt : DifferentiableAt ℝ (fun r => φ x r) t)
    (hut : DifferentiableAt ℝ (fun r => u₁ x r) t) :
    iteratedDerivWithin 2 (fun s => physicalResidual A f s
        (fun y z => φ y z + s * u₁ y z) x t) (Icc 0 δ) 0
      = 2 * (dxx u₁ x t - dt u₁ x t)
        - affineSecond A l r E φ u₁ x t * dx φ x t
        - 2 * affineFirst A l r E φ u₁ x t * dx u₁ x t
        - affineSecond f l r E φ u₁ x t := by
  have hnc : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  have haIoo : φ x t ∈ Ioo l r := by simpa using hbox 0 ⟨le_rfl, hδ.le⟩
  have hmem0 : (φ x t, (0:ℝ)) ∈ Icc l r ×ˢ Icc 0 E :=
    ⟨⟨haIoo.1.le, haIoo.2.le⟩, le_rfl, hE.le⟩
  set G : ℝ → ℝ × ℝ := fun s => (φ x t + s * u₁ x t, s) with hG
  set As : ℝ → ℝ := fun s => (fun q : ℝ × ℝ => A q.1 x t q.2) (G s) with hAs
  set Fs : ℝ → ℝ := fun s => (fun q : ℝ × ℝ => f q.1 x t q.2) (G s) with hFs
  have hGc : ContDiff ℝ 2 G :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_id
  have hmap : MapsTo G (Icc (0 : ℝ) δ) (Icc l r ×ˢ Icc (0 : ℝ) E) := by
    intro s hs
    exact ⟨⟨(hbox s hs).1.le, (hbox s hs).2.le⟩, hs.1, le_trans hs.2 hδE⟩
  have hAs2 : ContDiffOn ℝ 2 As (Icc 0 δ) := hA2.comp hGc.contDiffOn hmap
  have hFs2 : ContDiffOn ℝ 2 Fs (Icc 0 δ) := hf2.comp hGc.contDiffOn hmap

  have hL2A := slice_fderivWithin_hasFDerivWithinAt (F := fun q : ℝ × ℝ => A q.1 x t q.2)
    hl hE hA2 haIoo
  have hL2f := slice_fderivWithin_hasFDerivWithinAt (F := fun q : ℝ × ℝ => f q.1 x t q.2)
    hl hE hf2 haIoo
  have hA2_1 : derivWithin As (Icc 0 δ) 0 = affineFirst A l r E φ u₁ x t := by
    have hd := affineSlice_deriv (F := fun q : ℝ × ℝ => A q.1 x t q.2) (a := φ x t) (b := u₁ x t)
      hl hE hδ hδE hbox (hA2.differentiableOn (by norm_num))
    have h1 := hd.derivWithin (hud 0 hnc)
    rw [h1]
    simp only [affineFirst]
  have hA2_2 : iteratedDerivWithin 2 As (Icc 0 δ) 0 = affineSecond A l r E φ u₁ x t := by
    have h2 := affineSlice_iteratedDerivWithin_two (F := fun q : ℝ × ℝ => A q.1 x t q.2)
      (a := φ x t) (b := u₁ x t) hl hE hδ hδE hbox
      (hA2.differentiableOn (by norm_num)) (L2 := _) hL2A
    rw [h2]
    simp only [affineSecond]
  have hf2_2 : iteratedDerivWithin 2 Fs (Icc 0 δ) 0 = affineSecond f l r E φ u₁ x t := by
    have h2 := affineSlice_iteratedDerivWithin_two (F := fun q : ℝ × ℝ => f q.1 x t q.2)
      (a := φ x t) (b := u₁ x t) hl hE hδ hδE hbox
      (hf2.differentiableOn (by norm_num)) (L2 := _) hL2f
    rw [h2]
    simp only [affineSecond]

  have hEqOn : Set.EqOn
      (fun s => physicalResidual A f s (fun y z => φ y z + s * u₁ y z) x t)
      (fun s => (s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
        - As s * (dx φ x t + s * dx u₁ x t) - Fs s) (Icc 0 δ) := by
    intro s _
    simp only [As, Fs, G]
    rw [residualCurve_affine hρ hφ hu hφ2 hu2 hφt hut (s := s)]
    ring
  have hcongr : iteratedDerivWithin 2
        (fun s => physicalResidual A f s (fun y z => φ y z + s * u₁ y z) x t) (Icc 0 δ) 0
      = iteratedDerivWithin 2
        (fun s => (s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
          - As s * (dx φ x t + s * dx u₁ x t) - Fs s) (Icc 0 δ) 0 :=
    (iteratedDerivWithin_congr hEqOn) hnc
  rw [hcongr]

  have hpoly2 : ContDiffWithinAt ℝ 2
      (fun s : ℝ => s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
      (Icc 0 δ) 0 := by fun_prop
  have hlin2 : ContDiffWithinAt ℝ 2 (fun s : ℝ => dx φ x t + s * dx u₁ x t) (Icc 0 δ) 0 := by
    fun_prop
  have hprod2 : ContDiffWithinAt ℝ 2
      (fun s : ℝ => As s * (dx φ x t + s * dx u₁ x t)) (Icc 0 δ) 0 :=
    (hAs2.contDiffWithinAt hnc).mul hlin2
  have hpA2 : ContDiffWithinAt ℝ 2
      (fun s : ℝ => (s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
        - As s * (dx φ x t + s * dx u₁ x t)) (Icc 0 δ) 0 := hpoly2.sub hprod2
  have hsub_pw : ∀ {g₁ g₂ : ℝ → ℝ}, ContDiffWithinAt ℝ 2 g₁ (Icc 0 δ) 0 →
      ContDiffWithinAt ℝ 2 g₂ (Icc 0 δ) 0 →
      iteratedDerivWithin 2 (fun s => g₁ s - g₂ s) (Icc 0 δ) 0
        = iteratedDerivWithin 2 g₁ (Icc 0 δ) 0 - iteratedDerivWithin 2 g₂ (Icc 0 δ) 0 := by
    intro g₁ g₂ h₁ h₂
    exact iteratedDerivWithin_sub (f := g₁) (g := g₂) hnc hud h₁ h₂
  have hsub1 := hsub_pw (g₁ := fun s => s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t)
      - As s * (dx φ x t + s * dx u₁ x t)) (g₂ := Fs) hpA2 (hFs2.contDiffWithinAt hnc)
  have hsub2 := hsub_pw (g₁ := fun s => s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
    (g₂ := fun s => As s * (dx φ x t + s * dx u₁ x t)) hpoly2 hprod2
  rw [hsub1, hsub2]

  have hprodval : iteratedDerivWithin 2
      (fun s : ℝ => As s * (dx φ x t + s * dx u₁ x t)) (Icc 0 δ) 0
      = iteratedDerivWithin 2 As (Icc 0 δ) 0 * dx φ x t
        + 2 * derivWithin As (Icc 0 δ) 0 * dx u₁ x t :=
    iteratedDerivWithin_two_affine_mul hδ (hAs2.contDiffWithinAt hnc)
  rw [hprodval, hA2_1, hA2_2, hf2_2]
  have hpolyval : iteratedDerivWithin 2
      (fun s : ℝ => s * (dxx φ x t - dt φ x t) + s ^ 2 * (dxx u₁ x t - dt u₁ x t))
      (Icc 0 δ) 0 = 2 * (dxx u₁ x t - dt u₁ x t) :=
    iteratedDerivWithin_two_quadratic hδ
  rw [hpolyval]
  ring
theorem coeff_two_frozen_eq_explicitSource2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ}
    {p₀ : ℝ → ℝ} {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) {x t : ℝ} (hx : (x, t) ∈ sideOpen P side) :
    coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)
      = explicitSource2 (sideA P side) (sideF P side) P.stateLo P.stateHi E
          (outer φm φp side) (regular1 P φm φp E side) x t := by
  obtain ⟨ρ, hρ, hball⟩ := exists_horizontal_ball_in_sideOpen side hx
  have hmargin : P.stateLo < outer φm φp side x t ∧ outer φm φp side x t < P.stateHi := by
    cases side with
    | minus => exact m.left_strict t x ⟨hx.1.le, hx.2.le⟩
    | plus => exact m.right_strict t x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨δ, hδ, hδE, hbox⟩ :=
    exists_window_in_stateBox (l := P.stateLo) (r := P.stateHi)
      (φx := outer φm φp side x t) (ux := regular1 P φm φp E side x t) (E := E)
      i.toInputs.hE hmargin.1 hmargin.2
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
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
  have h0 := outer2_curve_zero_of_reduced (E := E) side i.toInputs.h x t hx
  have hcoeff := coeff_two_eq_of_peano_within (f := fun s => physicalResidual (sideA P side)
      (sideF P side) s (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)
    hδ hcurve2 h0 hcurved
  rw [hcoeff]
  have hidx := residualCurve_iteratedDerivWithin_two (A := sideA P side) (f := sideF P side)
    (φ := outer φm φp side) (u₁ := regular1 P φm φp E side) (x := x) (t := t) (E := E)
    (δ := δ) (l := P.stateLo) (r := P.stateHi) (ρ := ρ)
    hlr i.toInputs.hE hδ hδE hρ hA2 hf2 hbox hφ (outer2_u1_dx_partials i side hball) hφ2
    (outer2_u1_dxx_partials i side hx) hφt.differentiableAt
    (outer2_u1_dt_partials i side hx).differentiableAt
  rw [hidx]
  simp only [explicitSource2]
  ring
end Rev128SecondOrderBarrier
