import SingularPerturbation.SecondOrder.Rev128SecFamQ0
import SingularPerturbation.SecondOrder.Rev128SecParamIntegralC3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace Rev128SecondOrderBarrier
noncomputable def triLinearRow (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
@[simp] theorem triLinearRow_apply (a b x y : ℝ) :
    triLinearRow a b (x, y) = a * x + b * y := by
  simp [triLinearRow]
noncomputable def triLinear (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (triLinearRow a b).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
@[simp] theorem triLinear_apply (a b x y : ℝ) :
    triLinear a b (x, y) = (a * x + b * y, y) := by
  simp [triLinear]
noncomputable def triInv (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((a⁻¹) • (ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
@[simp] theorem triInv_apply (a b x y : ℝ) :
    triInv a b (x, y) = (a⁻¹ * (x - b * y), y) := by
  simp [triInv, sub_eq_add_neg, mul_add, mul_neg]
theorem triInv_comp_triLinear (a b : ℝ) (ha : a ≠ 0) :
    (triInv a b).comp (triLinear a b) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x, y⟩ := z
  simp only [ContinuousLinearMap.comp_apply, triLinear_apply, triInv_apply,
    ContinuousLinearMap.id_apply]
  have hx : a⁻¹ * ((a * x + b * y) - b * y) = x := by
    rw [show a * x + b * y - b * y = a * x by ring, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [hx]
theorem triLinear_comp_triInv (a b : ℝ) (ha : a ≠ 0) :
    (triLinear a b).comp (triInv a b) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x, y⟩ := z
  simp only [ContinuousLinearMap.comp_apply, triLinear_apply, triInv_apply,
    ContinuousLinearMap.id_apply]
  have hx : a * (a⁻¹ * (x - b * y)) + b * y = x := by
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    ring
  rw [hx]
theorem triLinear_ker (a b : ℝ) (ha : a ≠ 0) : (triLinear a b).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hgf : triInv a b (triLinear a b (x, y)) = (x, y) := by
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (x, y))
      (triInv_comp_triLinear a b ha)
    simpa using h
  have h' : triLinear a b (x, y) = 0 := h
  rw [h'] at hgf
  simpa using hgf.symm
theorem triLinear_range (a b : ℝ) (ha : a ≠ 0) : (triLinear a b).range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro w
  refine ⟨triInv a b w, ?_⟩
  have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w)
    (triLinear_comp_triInv a b ha)
  simpa using h
noncomputable def triEquiv (a b : ℝ) (ha : a ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective (triLinear a b) (triLinear_ker a b ha)
    (triLinear_range a b ha)
theorem triEquiv_apply (a b x y : ℝ) (ha : a ≠ 0) :
    triEquiv a b ha (x, y) = (a * x + b * y, y) := by
  simp [triEquiv, triLinear]
theorem contDiffAt_inverse_family :
    ∀ (n : ℕ) {Ψ : ℝ × ℝ → ℝ} {u₀ t₀ a b : ℝ},
      ContDiffAt ℝ ((n : ℕ) + 1) Ψ (u₀, t₀) →
      HasFDerivAt Ψ (triLinearRow a b) (u₀, t₀) → a ≠ 0 →
      ∃ S : ℝ × ℝ → ℝ, ContDiffAt ℝ ((n : ℕ) + 1) S (Ψ (u₀, t₀), t₀) ∧
        S (Ψ (u₀, t₀), t₀) = u₀ ∧
        (∀ᶠ w in 𝓝 (Ψ (u₀, t₀), t₀), Ψ (S w, w.2) = w.1) := by
  intro n Ψ u₀ t₀ a b hΨ hD ha
  set G : ℝ × ℝ → ℝ × ℝ := fun z => (Ψ z, z.2) with hGdef
  have hG : ContDiffAt ℝ ((n : ℕ) + 1) G (u₀, t₀) := hΨ.prodMk contDiffAt_snd
  have hGd0 : HasFDerivAt G (triLinear a b) (u₀, t₀) := by
    have h := hD.prodMk (hasFDerivAt_snd (p := (u₀, t₀)))
    simpa [hGdef, triLinear] using h
  have hcoe : ((triEquiv a b ha : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = triLinear a b := rfl
  have hGd : HasFDerivAt G ((triEquiv a b ha : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u₀, t₀) := hGd0.congr_fderiv hcoe
  have hne : (((n : ℕ) + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have hstrict : HasStrictFDerivAt G
      ((triEquiv a b ha : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u₀, t₀) :=
    hG.hasStrictFDerivAt' hGd hne
  have hbridge : hG.localInverse hGd hne =
      hstrict.localInverse G (triEquiv a b ha) (u₀, t₀) := rfl
  refine ⟨fun w => (hstrict.localInverse G (triEquiv a b ha) (u₀, t₀) w).1, ?_, ?_, ?_⟩
  · have hLI : ContDiffAt ℝ (((n : ℕ) + 1 : ℕ) : ℕ∞ω)
        (hG.localInverse hGd hne) (G (u₀, t₀)) := hG.to_localInverse hGd hne
    rw [hbridge] at hLI
    exact hLI.fst
  · simp [hGdef]
  · filter_upwards [hstrict.eventually_right_inverse (f := G)] with w hw
    have h1 : Ψ ((hstrict.localInverse G (triEquiv a b ha) (u₀, t₀) w).1,
        (hstrict.localInverse G (triEquiv a b ha) (u₀, t₀) w).2) = w.1 := by
      have h := congrArg Prod.fst hw
      simpa [hGdef] using h
    have h2 : (hstrict.localInverse G (triEquiv a b ha) (u₀, t₀) w).2 = w.2 := by
      have h := congrArg Prod.snd hw
      simpa [hGdef] using h
    rw [← h2]
    exact h1
theorem contDiffAt_famInv_family :
    ∀ (n : ℕ) {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {u₀ t₀ a b : ℝ},
      (∀ t, FamCore (A t) (φ t) (pm t)) →
      ContinuousAt φ t₀ → ContinuousAt pm t₀ →
      ContDiffAt ℝ ((n : ℕ) + 1)
        (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) (u₀, t₀) →
      HasFDerivAt (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1)
        (triLinearRow a b) (u₀, t₀) → a ≠ 0 →
      u₀ ∈ Ioo (φ t₀) (pm t₀) →
      ContDiffAt ℝ ((n : ℕ) + 1) (fun z : ℝ × ℝ => famInv (A z.2) (φ z.2) (pm z.2) z.1)
        (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀) := by
  intro n A φ pm u₀ t₀ a b hcore hφc hpmc hΨ hD ha hmem
  obtain ⟨S, hS, hSval, hSinv⟩ := contDiffAt_inverse_family n hΨ hD ha

  have hL : ∀ᶠ w : ℝ × ℝ in 𝓝 (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀),
      φ w.2 < S w := by
    have hf : ContinuousAt (fun w : ℝ × ℝ => φ w.2)
        (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀) := hφc.comp continuous_snd.continuousAt
    refine ContinuousAt.eventually_lt hf hS.continuousAt ?_
    simp only
    rw [hSval]
    exact hmem.1
  have hR : ∀ᶠ w : ℝ × ℝ in 𝓝 (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀),
      S w < pm w.2 := by
    have hg : ContinuousAt (fun w : ℝ × ℝ => pm w.2)
        (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀) := hpmc.comp continuous_snd.continuousAt
    refine ContinuousAt.eventually_lt hS.continuousAt hg ?_
    simp only
    rw [hSval]
    exact hmem.2

  have heq : ∀ᶠ w : ℝ × ℝ in 𝓝 (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀),
      famInv (A w.2) (φ w.2) (pm w.2) w.1 = S w := by
    filter_upwards [hSinv, hL, hR] with w hwin hlt hgt
    have hmemw : S w ∈ Ioc (φ w.2) (pm w.2) := ⟨hlt, hgt.le⟩
    rw [← hwin]
    exact FamCore.famInv_famPsi (hcore w.2) hmemw

  exact hS.congr_of_eventuallyEq heq
theorem clm_eq_triLinearRow (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    L = triLinearRow (L (1, 0)) (L (0, 1)) := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x, y⟩ := z
  have h1 : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    have hdec : (x, y) = x • (1, 0) + y • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h1]
  simp only [triLinearRow_apply]
  ring
theorem contDiffAt_famInv_family_L :
    ∀ (n : ℕ) {A : ℝ → ℝ → ℝ} {φ pm : ℝ → ℝ} {u₀ t₀ : ℝ}
      {L : (ℝ × ℝ) →L[ℝ] ℝ},
      (∀ t, FamCore (A t) (φ t) (pm t)) →
      ContinuousAt φ t₀ → ContinuousAt pm t₀ →
      ContDiffAt ℝ ((n : ℕ) + 1)
        (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) (u₀, t₀) →
      HasFDerivAt (fun z : ℝ × ℝ => famPsi (A z.2) (φ z.2) (pm z.2) z.1) L (u₀, t₀) →
      L (1, 0) ≠ 0 → u₀ ∈ Ioo (φ t₀) (pm t₀) →
      ContDiffAt ℝ ((n : ℕ) + 1)
        (fun z : ℝ × ℝ => famInv (A z.2) (φ z.2) (pm z.2) z.1)
        (famPsi (A t₀) (φ t₀) (pm t₀) u₀, t₀) := by
  intro n A φ pm u₀ t₀ L hcore hφc hpmc hΨ hD ha hmem
  rw [clm_eq_triLinearRow L] at hD
  exact contDiffAt_famInv_family n hcore hφc hpmc hΨ hD ha hmem
end Rev128SecondOrderBarrier
