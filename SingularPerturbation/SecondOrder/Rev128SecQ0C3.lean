import SingularPerturbation.SecondOrder.Rev128SecCoeffC3
import SingularPerturbation.SecondOrder.Rev128SecInverseFamily

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def PsiBase (A : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (c u t : ℝ) : ℝ :=
  ∫ s in c..u, (Diplom.FF (A t) (φ t) s)⁻¹
theorem famPsi_eq_add_interval {A : ℝ → ℝ} {φ pm : ℝ} (h : FamCore A φ pm)
    {c u : ℝ} (hc : c ∈ Ioc φ pm) (hu : u ∈ Ioc φ pm) :
    famPsi A φ pm u = famPsi A φ pm c + ∫ s in c..u, (Diplom.FF A φ s)⁻¹ := by
  have hf : ContinuousOn (fun s => (Diplom.FF A φ s)⁻¹) (Ioc φ pm) := h.inv_phi_continuousOn
  have hsub1 : uIcc pm c ⊆ Ioc φ pm := by
    rintro s hs
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hc.1, hc.2, h1], by linarith [hc.2, h2]⟩
    · exact ⟨by linarith [hc.1, h1], h2⟩
  have hsub2 : uIcc c u ⊆ Ioc φ pm := by
    rintro s hs
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hc.1, h1], by linarith [hc.2, hu.2, h2]⟩
    · exact ⟨by linarith [hc.1, hu.1, h1], by linarith [hc.2, h2]⟩
  have hi1 : IntervalIntegrable (fun s => (Diplom.FF A φ s)⁻¹) volume pm c :=
    (hf.mono hsub1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s => (Diplom.FF A φ s)⁻¹) volume c u :=
    (hf.mono hsub2).intervalIntegrable
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  simp only [famPsi]
  linarith [hsum]
theorem PsiBase_eq {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {c u t : ℝ}
    (h : FamCore (A t) (φ t) (pm t)) (hc : c ∈ Ioc (φ t) (pm t))
    (hu : u ∈ Ioc (φ t) (pm t)) :
    PsiBase A φ c u t = famPsi (A t) (φ t) (pm t) u - famPsi (A t) (φ t) (pm t) c := by
  simp only [PsiBase]
  linarith [famPsi_eq_add_interval h hc hu]
theorem PsiBase_contDiffAt {A : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {u₀ t₀ c : ℝ} {hcu : u₀ ≤ c}
    (hInvPhi : ∀ s ∈ Icc u₀ c, ContDiffAt ℝ 3
      (fun p : ℝ × (ℝ × ℝ) => (Diplom.FF (A p.2.2) (φ p.2.2) p.1)⁻¹) (s, (u₀, t₀))) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀) := by
  refine contDiffAt_intervalIntegral (n := 3) (X := ℝ × ℝ)
    (g := fun s z => (Diplom.FF (A z.2) (φ z.2) s)⁻¹)
    (a := fun _ => c) (b := fun z : ℝ × ℝ => z.1) (x₀ := (u₀, t₀)) ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro s hs
    have hs' : s ∈ Icc u₀ c := by
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [h1, h2, hcu], by linarith [h1, h2, hcu]⟩
      · exact ⟨h1, h2⟩
    exact hInvPhi s hs'
theorem PsiBase_contDiffAt_base {A : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {t₀ c : ℝ}
    (hInvPhiC : ContDiffAt ℝ 3
      (fun p : ℝ × (ℝ × ℝ) => (Diplom.FF (A p.2.2) (φ p.2.2) p.1)⁻¹) (c, (c, t₀))) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (c, t₀) := by
  refine contDiffAt_intervalIntegral (n := 3) (X := ℝ × ℝ)
    (g := fun s z => (Diplom.FF (A z.2) (φ z.2) s)⁻¹)
    (a := fun _ => c) (b := fun z : ℝ × ℝ => z.1) (x₀ := (c, t₀)) ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro s hs
    have hsc : s = c := by
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    subst hsc
    exact hInvPhiC
theorem PsiBase_fderiv_apply_one {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {u₀ t₀ c : ℝ}
    {hcore : ∀ t, FamCore (A t) (φ t) (pm t)} {huI : u₀ ∈ Ioo (φ t₀) (pm t₀)}
    {hcI : c ∈ Ioo (φ t₀) (pm t₀)} {hcu : u₀ ≤ c}
    (hΨu : ContDiffAt ℝ 3 (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀)) :
    fderiv ℝ (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀) (1, 0)
      = (Diplom.FF (A t₀) (φ t₀) u₀)⁻¹ := by
  set L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀)
  have hLd : HasFDerivAt (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) L (u₀, t₀) :=
    (hΨu.differentiableAt (by simp)).hasFDerivAt
  have hinj : HasDerivAt (fun u : ℝ => (u, t₀)) ((1 : ℝ), (0 : ℝ)) u₀ :=
    (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ t₀)
  have hderL : HasDerivAt (fun u => PsiBase A φ c u t₀) (L (1, 0)) u₀ := by
    exact hLd.comp_hasDerivAt (f := fun u : ℝ => (u, t₀))
      (f' := ((1 : ℝ), (0 : ℝ))) u₀ hinj
  have hderF : HasDerivAt (fun u => PsiBase A φ c u t₀)
      ((Diplom.FF (A t₀) (φ t₀) u₀)⁻¹) u₀ := by
    have huIoc : u₀ ∈ Ioc (φ t₀) (pm t₀) := ⟨huI.1, huI.2.le⟩
    have hcont : ContinuousAt (fun s => (Diplom.FF (A t₀) (φ t₀) s)⁻¹) u₀ :=
      (hcore t₀).inv_phi_continuousAt huIoc
    have hmeas : StronglyMeasurableAtFilter (fun s => (Diplom.FF (A t₀) (φ t₀) s)⁻¹)
        (𝓝 u₀) volume := (hcore t₀).inv_phi_stronglyMeasurableAtFilter huIoc
    have hint : IntervalIntegrable (fun s => (Diplom.FF (A t₀) (φ t₀) s)⁻¹) volume c u₀ := by
      refine ((hcore t₀).inv_phi_continuousOn.mono ?_).intervalIntegrable
      rintro s hs
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcI.1, h1], by linarith [hcI.2, huI.2, h2]⟩
      · exact ⟨by linarith [hcI.1, huI.1, h1], by linarith [hcI.2, h2]⟩
    simpa [PsiBase] using intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  exact hderL.unique hderF
theorem famQ0_contDiffAt {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {ξ₀ t₀ c u₀ : ℝ}
    (hcore : ∀ t, FamCore (A t) (φ t) (pm t))
    (hφ3 : ContDiffAt ℝ 3 φ t₀) (hpm3 : ContDiffAt ℝ 3 pm t₀)
    (hInvPhi : ∀ s ∈ Icc u₀ c, ContDiffAt ℝ 3
      (fun p : ℝ × (ℝ × ℝ) => (Diplom.FF (A p.2.2) (φ p.2.2) p.1)⁻¹) (s, (u₀, t₀)))
    (hInvPhiC : ContDiffAt ℝ 3
      (fun p : ℝ × (ℝ × ℝ) => (Diplom.FF (A p.2.2) (φ p.2.2) p.1)⁻¹) (c, (c, t₀)))
    (hcI : c ∈ Ioo (φ t₀) (pm t₀)) (huI : u₀ ∈ Ioo (φ t₀) (pm t₀)) (hcu : u₀ ≤ c)
    (hΨeq : famPsi (A t₀) (φ t₀) (pm t₀) u₀ = ξ₀ + famPsi (A t₀) (φ t₀) (pm t₀) c) :
    ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) =>
      famQ0 (A z.2.1) (φ z.2.1) (pm z.2.1) z.1 z.2.2) (ξ₀, (t₀, c)) := by
  have hΨu : ContDiffAt ℝ 3 (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀) :=
    PsiBase_contDiffAt (A := A) (φ := φ) (u₀ := u₀) (t₀ := t₀) (c := c) (hcu := hcu) hInvPhi
  have hΨc : ContDiffAt ℝ 3 (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (c, t₀) :=
    PsiBase_contDiffAt_base (A := A) (φ := φ) (t₀ := t₀) (c := c) hInvPhiC
  set L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀)
    with hLdef
  have hLval : L (1, 0) = (Diplom.FF (A t₀) (φ t₀) u₀)⁻¹ :=
    PsiBase_fderiv_apply_one (A := A) (φ := φ) (u₀ := u₀) (t₀ := t₀) (c := c)
      (hcore := hcore) (huI := huI) (hcI := hcI) (hcu := hcu) hΨu
  have hLne : L (1, 0) ≠ 0 := by
    rw [hLval]
    exact inv_ne_zero (ne_of_gt ((hcore t₀).phi_pos ⟨huI.1, huI.2.le⟩))
  have hLd : HasFDerivAt (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) L (u₀, t₀) :=
    (hΨu.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2)
      (triLinearRow (L (1, 0)) (L (0, 1))) (u₀, t₀) := by
    rw [← clm_eq_triLinearRow L]
    exact hLd
  have hΨu3 : ContDiffAt ℝ (((2 : ℕ) + 1 : ℕ) : ℕ∞ω)
      (fun z : ℝ × ℝ => PsiBase A φ c z.1 z.2) (u₀, t₀) := by simpa using hΨu
  obtain ⟨S, hS3, hSval, hSinv⟩ := contDiffAt_inverse_family (n := 2) hΨu3 hD hLne

  have huIoc : u₀ ∈ Ioc (φ t₀) (pm t₀) := ⟨huI.1, huI.2.le⟩
  have hcIoc : c ∈ Ioc (φ t₀) (pm t₀) := ⟨hcI.1, hcI.2.le⟩
  have hbase : PsiBase A φ c u₀ t₀ = ξ₀ := by
    rw [PsiBase_eq (A := A) (φ := φ) (pm := pm) (c := c) (hcore t₀) hcIoc huIoc]
    linarith [hΨeq]
  have hSval' : S (ξ₀, t₀) = u₀ := by rw [← hbase]; exact hSval
  have hSinv' : ∀ᶠ w : ℝ × ℝ in 𝓝 (ξ₀ + PsiBase A φ c c t₀, t₀),
      PsiBase A φ c (S w) w.2 = w.1 := by
    have h0 : PsiBase A φ c c t₀ = 0 := by simp [PsiBase]
    have hpt : (ξ₀ + PsiBase A φ c c t₀, t₀) = (ξ₀, t₀) := by rw [h0, add_zero]
    rw [hpt, ← hbase]
    exact hSinv

  have hSpt : ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => PsiBase A φ c z.2.2 z.2.1)
      (ξ₀, (t₀, c)) := by
    have hmap : ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.2.1)) (ξ₀, (t₀, c)) := by
      fun_prop
    exact hΨc.comp (ξ₀, (t₀, c)) hmap
  have harg : ContDiffAt ℝ 3
      (fun z : ℝ × (ℝ × ℝ) => (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1)) (ξ₀, (t₀, c)) :=
    (contDiffAt_fst.add hSpt).prodMk (by fun_prop)
  have hvalpt : (fun z : ℝ × (ℝ × ℝ) => (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1))
      (ξ₀, (t₀, c)) = (ξ₀, t₀) := by
    have h0 : PsiBase A φ c c t₀ = 0 := by simp [PsiBase]
    simp only [h0, add_zero]
  have hS3' : ContDiffAt ℝ 3 S (ξ₀, t₀) := by rw [← hbase]; exact hS3
  have hS3'' : ContDiffAt ℝ 3 S (ξ₀ + PsiBase A φ c c t₀, t₀) := by
    have h0 : PsiBase A φ c c t₀ = 0 := by simp [PsiBase]
    rw [h0, add_zero]
    exact hS3'
  have hComp : ContDiffAt ℝ 3
      (fun z : ℝ × (ℝ × ℝ) => S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1)) (ξ₀, (t₀, c)) :=
    hS3''.comp (ξ₀, (t₀, c)) harg
  have hφcA : ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => φ z.2.1) (ξ₀, (t₀, c)) :=
    hφ3.comp (ξ₀, (t₀, c)) (by fun_prop)
  refine (hComp.sub hφcA).congr_of_eventuallyEq ?_

  have hφc' : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => φ z.2.1) (ξ₀, (t₀, c)) := hφcA.continuousAt
  have hpmc' : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => pm z.2.1) (ξ₀, (t₀, c)) :=
    (hpm3.comp (ξ₀, (t₀, c)) (by fun_prop)).continuousAt
  have hpz' : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => z.2.2) (ξ₀, (t₀, c)) := by fun_prop
  have hc_ev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (ξ₀, (t₀, c)), φ z.2.1 < c ∧ c < pm z.2.1 :=
    (hφc'.eventually_lt continuousAt_const hcI.1).and
      (continuousAt_const.eventually_lt hpmc' hcI.2)
  have hp_ev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (ξ₀, (t₀, c)),
      φ z.2.1 < z.2.2 ∧ z.2.2 < pm z.2.1 :=
    (hφc'.eventually_lt hpz' hcI.1).and (hpz'.eventually_lt hpmc' hcI.2)
  have hCval : S (ξ₀ + PsiBase A φ c c t₀, t₀) = u₀ := by
    have h0 : PsiBase A φ c c t₀ = 0 := by simp [PsiBase]
    rw [h0, add_zero]
    exact hSval'
  have hS_low : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (ξ₀, (t₀, c)),
      φ z.2.1 < S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1) :=
    hφc'.eventually_lt hComp.continuousAt (by rw [hCval]; exact huI.1)
  have hS_up : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (ξ₀, (t₀, c)),
      S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1) < pm z.2.1 :=
    hComp.continuousAt.eventually_lt hpmc' (by rw [hCval]; exact huI.2)
  have hmap_ev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (ξ₀, (t₀, c)),
      PsiBase A φ c (S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1)) z.2.1
        = z.1 + PsiBase A φ c z.2.2 z.2.1 := by
    have h := harg.continuousAt.eventually
      (p := fun w : ℝ × ℝ => PsiBase A φ c (S w) w.2 = w.1) hSinv'
    simpa using h
  filter_upwards [hc_ev, hp_ev, hS_low, hS_up, hmap_ev] with z hcz hpz'' hSlow hSup hmapz
  have hcIoc' : c ∈ Ioc (φ z.2.1) (pm z.2.1) := ⟨hcz.1, hcz.2.le⟩
  have hpIoc' : z.2.2 ∈ Ioc (φ z.2.1) (pm z.2.1) := ⟨hpz''.1, hpz''.2.le⟩
  have huS_Ioc : S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1) ∈ Ioc (φ z.2.1) (pm z.2.1) :=
    ⟨hSlow, hSup.le⟩
  have hb1 := PsiBase_eq (A := A) (φ := φ) (pm := pm) (c := c) (hcore z.2.1) hcIoc' huS_Ioc
  have hb2 := PsiBase_eq (A := A) (φ := φ) (pm := pm) (c := c) (hcore z.2.1) hcIoc' hpIoc'
  have hΨuS : famPsi (A z.2.1) (φ z.2.1) (pm z.2.1)
        (S (z.1 + PsiBase A φ c z.2.2 z.2.1, z.2.1))
      = z.1 + famPsi (A z.2.1) (φ z.2.1) (pm z.2.1) z.2.2 := by
    linarith [hb1, hb2, hmapz]
  simp only [famQ0]
  rw [← hΨuS, FamCore.famInv_famPsi (hcore z.2.1) huS_Ioc]
theorem lift_param {f : ℝ × ℝ → ℝ} {s t₀ a : ℝ} (h : ContDiffAt ℝ 3 f (s, t₀)) :
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => f (p.1, p.2.2)) (s, (a, t₀)) :=
  ContDiffAt.comp (s, (a, t₀)) h (by fun_prop)
end Rev128SecondOrderBarrier
