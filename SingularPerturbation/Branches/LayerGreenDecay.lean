import SingularPerturbation.Archive.Equations
import SingularPerturbation.Branches.ClosedMaximum
import SingularPerturbation.MathlibBridge
import SingularPerturbation.Physical

open Set Classical MeasureTheory
open scoped Topology intervalIntegral

namespace DiplomAsymExpansion
open DiplomAsym DiplomAsymOrdering
noncomputable def levelDeriv (Φ : ℝ → ℝ) (Φ0 : ℝ) (ξ : ℝ) : ℝ := Φ ξ / Φ0
theorem levelDeriv_zero (Φ : ℝ → ℝ) (Φ0 : ℝ) (h0 : Φ 0 = Φ0) (hne : Φ0 ≠ 0) :
    levelDeriv Φ Φ0 0 = 1 := by
  unfold levelDeriv
  rw [h0, div_self hne]
theorem levelDeriv_pos (Φ : ℝ → ℝ) (Φ0 : ℝ) (hΦ : ∀ ξ, 0 < Φ ξ) (h0 : 0 < Φ0) :
    ∀ ξ, 0 < levelDeriv Φ Φ0 ξ := by
  intro ξ
  unfold levelDeriv
  exact div_pos (hΦ ξ) h0
theorem LayerProfile.levelDeriv_pos {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) :
    ∀ ξ, 0 < levelDeriv (deriv Q0) (deriv Q0 0) ξ :=
  DiplomAsymExpansion.levelDeriv_pos (deriv Q0) (deriv Q0 0) h.phi_pos h.Phi_zero
theorem LayerProfile.levelDeriv_zero {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0) :
    levelDeriv (deriv Q0) (deriv Q0 0) 0 = 1 :=
  DiplomAsymExpansion.levelDeriv_zero (deriv Q0) (deriv Q0 0) rfl (ne_of_gt h.Phi_zero)
noncomputable def Qlevel (Q : ℝ → ℝ) (Φ : ℝ → ℝ) (Φ0 p0 p : ℝ) (ξ : ℝ) : ℝ :=
  Q ξ + (p - p0) * levelDeriv Φ Φ0 ξ
theorem Qlevel_sub (Q : ℝ → ℝ) (Φ : ℝ → ℝ) (Φ0 p0 p1 p2 : ℝ) (ξ : ℝ) :
    Qlevel Q Φ Φ0 p0 p1 ξ - Qlevel Q Φ Φ0 p0 p2 ξ
      = (p1 - p2) * levelDeriv Φ Φ0 ξ := by
  unfold Qlevel
  ring
theorem Qlevel_zero (Q : ℝ → ℝ) (Φ : ℝ → ℝ) (hne : Φ 0 ≠ 0) (p0 p : ℝ) :
    Qlevel Q Φ (Φ 0) p0 p 0 = Q 0 + (p - p0) := by
  unfold Qlevel
  rw [levelDeriv_zero Φ (Φ 0) rfl hne]
  ring
theorem linearized_profile (A0 : ℝ → ℝ) (Q0 : ℝ → ℝ) (φs c : ℝ)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ : Differentiable ℝ (deriv Q0))
    (hode : ∀ ξ, deriv (deriv Q0) ξ = A0 (φs + Q0 ξ) * deriv Q0 ξ) :
    ∀ ξ, deriv (deriv (fun η => deriv Q0 η / c)) ξ
      = A0 (φs + Q0 ξ) * deriv (fun η => deriv Q0 η / c) ξ
        + deriv A0 (φs + Q0 ξ) * deriv Q0 ξ * (deriv Q0 ξ / c) := by
  intro ξ
  have hw : deriv (fun η => deriv Q0 η / c) ξ = deriv (deriv Q0) ξ / c := by simp
  have hw2 : deriv (deriv (fun η => deriv Q0 η / c)) ξ
      = deriv (deriv (deriv Q0)) ξ / c := by
    have hd : deriv (fun η => deriv Q0 η / c) = fun η => deriv (deriv Q0) η / c := by
      funext η
      simp
    rw [hd]
    simp
  have hfun : deriv (deriv Q0) = fun η => A0 (φs + Q0 η) * deriv Q0 η := funext hode
  have hchain : deriv (fun η => A0 (φs + Q0 η)) ξ
      = deriv A0 (φs + Q0 ξ) * deriv Q0 ξ := by
    have hinner : HasDerivAt (fun η => φs + Q0 η) (deriv Q0 ξ) ξ := by
      simpa using (hQ ξ).hasDerivAt.const_add φs
    have hcomp : HasDerivAt (fun η => A0 (φs + Q0 η))
        (deriv A0 (φs + Q0 ξ) * deriv Q0 ξ) ξ :=
      HasDerivAt.comp ξ ((hA (φs + Q0 ξ)).hasDerivAt) hinner
    exact hcomp.deriv
  have hprod : deriv (fun η => A0 (φs + Q0 η) * deriv Q0 η) ξ
      = deriv (fun η => A0 (φs + Q0 η)) ξ * deriv Q0 ξ
        + A0 (φs + Q0 ξ) * deriv (deriv Q0) ξ :=
    deriv_mul ((hA.comp (hQ.const_add φs)) ξ) (hΦ ξ)
  rw [hw2, hfun, hprod, hchain, hw, hode ξ]
  ring
theorem LayerProfile.linearized {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ : Differentiable ℝ (deriv Q0)) :
    ∀ ξ, deriv (deriv (fun η => deriv Q0 η / deriv Q0 0)) ξ
      = A0 (φs + Q0 ξ) * deriv (fun η => deriv Q0 η / deriv Q0 0) ξ
        + deriv A0 (φs + Q0 ξ) * deriv Q0 ξ * (deriv Q0 ξ / deriv Q0 0) :=
  linearized_profile A0 Q0 φs (deriv Q0 0) hA hQ hΦ h.ode
theorem beta2_sub_alpha2_expansion
    (x0 : ℝ → ℝ) (U2dP U2dM : ℝ → ℝ → ℝ → ℝ) (muP muM : ℝ → ℝ → ℝ)
    (q0P q0M : ℝ → ℝ → ℝ) (q1P q1M : ℝ → ℝ → ℝ → ℝ)
    (x t ε δ φ φ0 dmu mu0 A φI : ℝ)
    (hlevel : U2dP x t ε - U2dM x t ε = 2 * ε ^ 2 * δ * (φ / φ0))
    (hlayer : ε ^ 2 * ((muP x t - muM x t)
        + (q0P (xi x0 x t ε) t - q0M (xi x0 x t ε) t))
      = 2 * ε ^ 2 * dmu - 2 * ε ^ 2 * mu0 * A * φI) :
    DiplomAsym.beta2 x0 U2dP muP q0P q1P x t ε
        - DiplomAsym.alpha2 x0 U2dM muM q0M q1M x t ε
      = barrierDiff ε δ φ φ0 dmu mu0 A φI
          (q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε) := by
  rw [DiplomAsym.beta2_sub_alpha2]
  unfold barrierDiff
  have hq : ε ^ 2 * (ε * (q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε))
      = ε ^ 3 * (q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε) := by ring
  linear_combination hlevel + hlayer + hq
theorem beta2_sub_alpha2_pos_inner
    (x0 : ℝ → ℝ) (U2dP U2dM : ℝ → ℝ → ℝ → ℝ) (muP muM : ℝ → ℝ → ℝ)
    (q0P q0M : ℝ → ℝ → ℝ) (q1P q1M : ℝ → ℝ → ℝ → ℝ)
    (x t ε δ φ φ0 dmu mu0 A φI cφ K : ℝ)
    (hlevel : U2dP x t ε - U2dM x t ε = 2 * ε ^ 2 * δ * (φ / φ0))
    (hlayer : ε ^ 2 * ((muP x t - muM x t)
        + (q0P (xi x0 x t ε) t - q0M (xi x0 x t ε) t))
      = 2 * ε ^ 2 * dmu - 2 * ε ^ 2 * mu0 * A * φI)
    (hε : 0 < ε) (hδ : 0 < δ) (hcφ : 0 < cφ) (hmu0 : 0 ≤ mu0)
    (hφ : cφ ≤ φ / φ0) (hdmu : 0 ≤ dmu) (hsign : 0 ≤ -(A * φI))
    (hR : |q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε| ≤ K)
    (hsmall : ε * K < 2 * δ * cφ) :
    0 < DiplomAsym.beta2 x0 U2dP muP q0P q1P x t ε
        - DiplomAsym.alpha2 x0 U2dM muM q0M q1M x t ε := by
  rw [beta2_sub_alpha2_expansion x0 U2dP U2dM muP muM q0P q0M q1P q1M
    x t ε δ φ φ0 dmu mu0 A φI hlevel hlayer]
  exact barrierDiff_pos_inner ε δ φ φ0 dmu mu0 A φI _ cφ K
    hε hδ hcφ hmu0 hφ hdmu hsign hR hsmall
theorem beta2_sub_alpha2_pos_outer
    (x0 : ℝ → ℝ) (U2dP U2dM : ℝ → ℝ → ℝ → ℝ) (muP muM : ℝ → ℝ → ℝ)
    (q0P q0M : ℝ → ℝ → ℝ) (q1P q1M : ℝ → ℝ → ℝ → ℝ)
    (x t ε δ φ φ0 dmu mu0 A φI C ϰ M K : ℝ)
    (hlevel : U2dP x t ε - U2dM x t ε = 2 * ε ^ 2 * δ * (φ / φ0))
    (hlayer : ε ^ 2 * ((muP x t - muM x t)
        + (q0P (xi x0 x t ε) t - q0M (xi x0 x t ε) t))
      = 2 * ε ^ 2 * dmu - 2 * ε ^ 2 * mu0 * A * φI)
    (hε : 0 < ε) (hδ : 0 < δ) (hφ : 0 ≤ φ / φ0)
    (hmu : 0 < dmu + mu0) (hmu0 : 0 < mu0)
    (hbracket : |1 + A * φI| ≤ C * Real.exp (-ϰ * M))
    (hR : |q1P (xi x0 x t ε) t ε - q1M (xi x0 x t ε) t ε| ≤ K)
    (hsmall : ε * K < 2 * ((dmu + mu0) - mu0 * (C * Real.exp (-ϰ * M))))
    (hpos : 0 < (dmu + mu0) - mu0 * (C * Real.exp (-ϰ * M))) :
    0 < DiplomAsym.beta2 x0 U2dP muP q0P q1P x t ε
        - DiplomAsym.alpha2 x0 U2dM muM q0M q1M x t ε := by
  rw [beta2_sub_alpha2_expansion x0 U2dP U2dM muP muM q0P q0M q1P q1M
    x t ε δ φ φ0 dmu mu0 A φI hlevel hlayer]
  exact barrierDiff_pos_outer ε δ φ φ0 dmu mu0 A φI _ C ϰ M K
    hε hδ hφ hmu hmu0 hbracket hR hsmall hpos
noncomputable def phiIntegral (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, (Φ s)⁻¹
theorem phiIntegral_zero (Φ : ℝ → ℝ) : phiIntegral Φ 0 = 0 := by
  unfold phiIntegral
  simp
theorem phiIntegral_pos_of_pos (Φ : ℝ → ℝ) (ξ : ℝ)
    (hint : IntervalIntegrable (fun s => (Φ s)⁻¹) volume 0 ξ)
    (hΦ : ∀ s, 0 < Φ s) (hξ : 0 < ξ) : 0 < phiIntegral Φ ξ := by
  unfold phiIntegral
  exact intervalIntegral.intervalIntegral_pos_of_pos hint
    (fun s => inv_pos.mpr (hΦ s)) hξ
theorem phiIntegral_neg_of_pos (Φ : ℝ → ℝ) (ξ : ℝ)
    (hint : IntervalIntegrable (fun s => (Φ s)⁻¹) volume ξ 0)
    (hΦ : ∀ s, 0 < Φ s) (hξ : ξ < 0) : phiIntegral Φ ξ < 0 := by
  unfold phiIntegral
  have h : 0 < ∫ s in ξ..0, (Φ s)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos hint (fun s => inv_pos.mpr (hΦ s)) hξ
  rw [intervalIntegral.integral_symm]
  linarith
theorem phiIntegral_ne_zero_of_pos (Φ : ℝ → ℝ) (ξ : ℝ)
    (hintp : IntervalIntegrable (fun s => (Φ s)⁻¹) volume 0 ξ)
    (hintm : IntervalIntegrable (fun s => (Φ s)⁻¹) volume ξ 0)
    (hΦ : ∀ s, 0 < Φ s) (hξ : ξ ≠ 0) : phiIntegral Φ ξ ≠ 0 := by
  rcases lt_or_gt_of_ne hξ with h | h
  · exact ne_of_lt (phiIntegral_neg_of_pos Φ ξ hintm hΦ h)
  · exact ne_of_gt (phiIntegral_pos_of_pos Φ ξ hintp hΦ h)
theorem beta2_sub_alpha2_expansion_example :
    DiplomAsym.beta2 (fun _ => 0) (fun _ _ _ => 2) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ _ => 0) 0 0 1
      - DiplomAsym.alpha2 (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ _ => 0) 0 0 1
      = barrierDiff 1 1 1 1 0 0 1 0 0 := by
  have h := beta2_sub_alpha2_expansion (fun _ => 0)
    (fun _ _ _ => 2) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    0 0 1 1 1 1 0 0 1 0
    (by norm_num [DiplomAsym.xi]) (by norm_num [DiplomAsym.xi])
  simpa using h
theorem beta2_sub_alpha2_pos_example :
    0 < DiplomAsym.beta2 (fun _ => 0) (fun _ _ _ => 2) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ _ _ => 0) 0 0 1
        - DiplomAsym.alpha2 (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ _ _ => 0) 0 0 1 := by
  rw [beta2_sub_alpha2_expansion_example]
  unfold barrierDiff
  norm_num
theorem levelDeriv_exp_example : levelDeriv Real.exp 1 0 = 1 := by
  unfold levelDeriv
  simp
end DiplomAsymExpansion
namespace DiplomWronskian
open DiplomAsym DiplomAsymExpansion DiplomAsymOrdering
open Filter
noncomputable def linB (A0 Q0 : ℝ → ℝ) (φs ξ : ℝ) : ℝ :=
  deriv A0 (φs + Q0 ξ) * deriv Q0 ξ
def IsLinSolution (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ ξ, deriv (deriv w) ξ = A0 (φs + Q0 ξ) * deriv w ξ + linB A0 Q0 φs ξ * w ξ
theorem isLinSolution_deriv (A0 Q0 : ℝ → ℝ) (φs : ℝ)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ : Differentiable ℝ (deriv Q0))
    (hode : ∀ ξ, deriv (deriv Q0) ξ = A0 (φs + Q0 ξ) * deriv Q0 ξ) :
    IsLinSolution A0 Q0 φs (deriv Q0) := by
  intro ξ
  have h := linearized_profile A0 Q0 φs 1 hA hQ hΦ hode ξ
  simpa [linB] using h
theorem isLinSolution_div (A0 Q0 : ℝ → ℝ) (φs c : ℝ)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ : Differentiable ℝ (deriv Q0))
    (hode : ∀ ξ, deriv (deriv Q0) ξ = A0 (φs + Q0 ξ) * deriv Q0 ξ) :
    IsLinSolution A0 Q0 φs (fun ξ => deriv Q0 ξ / c) := by
  intro ξ
  have h := linearized_profile A0 Q0 φs c hA hQ hΦ hode ξ
  simpa [linB] using h
theorem LayerProfile.isLinSolution {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (h : LayerProfile A0 φs p Q0)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ : Differentiable ℝ (deriv Q0)) :
    IsLinSolution A0 Q0 φs (deriv Q0) :=
  isLinSolution_deriv A0 Q0 φs hA hQ hΦ h.ode
noncomputable def wronskian (Φ w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv w ξ * Φ ξ - w ξ * deriv Φ ξ
theorem wronskian_deriv (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w Φ : ℝ → ℝ)
    (hw : IsLinSolution A0 Q0 φs w) (hΦ : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ) :
    ∀ ξ, deriv (wronskian Φ w) ξ = A0 (φs + Q0 ξ) * wronskian Φ w ξ := by
  intro ξ
  have h1 : HasDerivAt (fun y => deriv w y * Φ y)
      (deriv (deriv w) ξ * Φ ξ + deriv w ξ * deriv Φ ξ) ξ :=
    (hw2 ξ).hasDerivAt.mul ((hΦ1 ξ).hasDerivAt)
  have h2 : HasDerivAt (fun y => w y * deriv Φ y)
      (deriv w ξ * deriv Φ ξ + w ξ * deriv (deriv Φ) ξ) ξ :=
    (hw1 ξ).hasDerivAt.mul ((hΦ2 ξ).hasDerivAt)
  have hW := h1.sub h2
  have hW' : deriv (fun ξ => deriv w ξ * Φ ξ - w ξ * deriv Φ ξ) ξ
      = deriv (deriv w) ξ * Φ ξ + deriv w ξ * deriv Φ ξ
        - (deriv w ξ * deriv Φ ξ + w ξ * deriv (deriv Φ) ξ) := hW.deriv
  unfold wronskian
  rw [hW', hw ξ, hΦ ξ]
  unfold linB
  ring
theorem wronskian_div_deriv (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w Φ : ℝ → ℝ)
    (hW : ∀ ξ, deriv (wronskian Φ w) ξ = A0 (φs + Q0 ξ) * wronskian Φ w ξ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hWdiff : Differentiable ℝ (wronskian Φ w))
    (hΦdiff : Differentiable ℝ Φ) :
    ∀ ξ, deriv (fun η => wronskian Φ w η / Φ η) ξ = 0 := by
  intro ξ
  have hne : Φ ξ ≠ 0 := hΦne ξ
  change deriv (wronskian Φ w / Φ) ξ = 0
  rw [deriv_div (hWdiff ξ) (hΦdiff ξ) hne, hW ξ, hΦ' ξ]
  field_simp
  ring
theorem wronskian_eq_smul (w Φ : ℝ → ℝ) (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hconst : ∀ ξ, deriv (fun η => wronskian Φ w η / Φ η) ξ = 0)
    (hdiff : Differentiable ℝ (fun η => wronskian Φ w η / Φ η)) :
    ∀ ξ, wronskian Φ w ξ = (wronskian Φ w 0 / Φ 0) * Φ ξ := by
  intro ξ
  have h := is_const_of_deriv_eq_zero hdiff hconst ξ 0
  have hmul : wronskian Φ w ξ / Φ ξ * Φ ξ
      = (wronskian Φ w 0 / Φ 0) * Φ ξ := by
    rw [h]
  rwa [div_mul_cancel₀ _ (hΦne ξ)] at hmul
noncomputable def adjointIntegral (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, (Φ s)⁻¹
noncomputable def secondSolution (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Φ ξ * adjointIntegral Φ ξ
theorem adjointIntegral_zero (Φ : ℝ → ℝ) : adjointIntegral Φ 0 = 0 := by
  unfold adjointIntegral
  simp
theorem adjointIntegral_deriv (Φ : ℝ → ℝ) (hcont : Continuous (fun s => (Φ s)⁻¹)) (ξ : ℝ) :
    deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹ := by
  unfold adjointIntegral
  exact intervalIntegral.deriv_integral_right (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt
theorem secondSolution_hasDerivAt (Φ A : ℝ → ℝ)
    (hΦ' : ∀ η, deriv Φ η = A η * Φ η)
    (hI : ∀ η, deriv (adjointIntegral Φ) η = (Φ η)⁻¹)
    (hdiffΦ : Differentiable ℝ Φ) (hdiffI : Differentiable ℝ (adjointIntegral Φ))
    (hΦne : ∀ η, Φ η ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun η => Φ η * adjointIntegral Φ η)
      (A ξ * (Φ ξ * adjointIntegral Φ ξ) + 1) ξ := by
  have hΦh : HasDerivAt Φ (A ξ * Φ ξ) ξ := by
    simpa [hΦ' ξ] using (hdiffΦ ξ).hasDerivAt
  have hIh : HasDerivAt (adjointIntegral Φ) ((Φ ξ)⁻¹) ξ := by
    simpa [hI ξ] using (hdiffI ξ).hasDerivAt
  have hmul := hΦh.mul hIh
  have hne := hΦne ξ
  have hval : (A ξ * Φ ξ) * adjointIntegral Φ ξ + Φ ξ * (Φ ξ)⁻¹
      = A ξ * (Φ ξ * adjointIntegral Φ ξ) + 1 := by
    field_simp
  show HasDerivAt (Φ * adjointIntegral Φ) (A ξ * (Φ ξ * adjointIntegral Φ ξ) + 1) ξ
  simpa [hval] using hmul
theorem secondSolution_solves (A0 Q0 : ℝ → ℝ) (φs : ℝ) (Φ : ℝ → ℝ)
    (hA : Differentiable ℝ A0) (hQ : Differentiable ℝ Q0)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hdiffΦ : Differentiable ℝ Φ) (hdiffI : Differentiable ℝ (adjointIntegral Φ)) :
    IsLinSolution A0 Q0 φs (secondSolution Φ) := by
  intro ξ
  have hS : ∀ η, HasDerivAt (secondSolution Φ)
      (A0 (φs + Q0 η) * secondSolution Φ η + 1) η :=
    fun η => secondSolution_hasDerivAt Φ (fun η => A0 (φs + Q0 η)) hΦ' hI hdiffΦ hdiffI hΦne η
  have hsec' : ∀ η, deriv (secondSolution Φ) η
      = A0 (φs + Q0 η) * secondSolution Φ η + 1 := fun η => (hS η).deriv
  have hfun : deriv (secondSolution Φ)
      = fun η => A0 (φs + Q0 η) * secondSolution Φ η + 1 := funext hsec'
  rw [hfun]
  have hA' : HasDerivAt (fun y => A0 (φs + Q0 y)) (deriv A0 (φs + Q0 ξ) * deriv Q0 ξ) ξ := by
    have hinner : HasDerivAt (fun y => φs + Q0 y) (deriv Q0 ξ) ξ := by
      simpa using (hQ ξ).hasDerivAt.const_add φs
    exact HasDerivAt.comp ξ ((hA (φs + Q0 ξ)).hasDerivAt) hinner
  have hprod : HasDerivAt (fun y => A0 (φs + Q0 y) * secondSolution Φ y)
      (deriv A0 (φs + Q0 ξ) * deriv Q0 ξ * secondSolution Φ ξ
        + A0 (φs + Q0 ξ) * (A0 (φs + Q0 ξ) * secondSolution Φ ξ + 1)) ξ :=
    hA'.mul (hS ξ)
  have htot := hprod.add_const 1
  have htot' : deriv (fun y => A0 (φs + Q0 y) * secondSolution Φ y + 1) ξ
      = deriv A0 (φs + Q0 ξ) * deriv Q0 ξ * secondSolution Φ ξ
        + A0 (φs + Q0 ξ) * (A0 (φs + Q0 ξ) * secondSolution Φ ξ + 1) := htot.deriv
  rw [htot']
  unfold linB
  ring
theorem reduction_of_order_deriv (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w Φ : ℝ → ℝ)
    (hw : IsLinSolution A0 Q0 φs w) (hΦ : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0) :
    ∀ ξ, deriv (fun η => w η / Φ η) ξ
      = (wronskian Φ w 0 / Φ 0) * (Φ ξ)⁻¹ := by
  intro ξ
  have hW := wronskian_deriv A0 Q0 φs w Φ hw hΦ hw2 hΦ2 hw1 hΦ1
  have hWdiff : Differentiable ℝ (wronskian Φ w) := by
    unfold wronskian
    exact (hw2.mul hΦ1).sub (hw1.mul hΦ2)
  have hquot : Differentiable ℝ (fun η => wronskian Φ w η / Φ η) :=
    hWdiff.div hΦ1 hΦne
  have hconst := wronskian_div_deriv A0 Q0 φs w Φ hW hΦ' hΦne hWdiff hΦ1
  have hsmul := wronskian_eq_smul w Φ hΦne hconst hquot
  have hne := hΦne ξ
  have hdiv : deriv (fun η => w η / Φ η) ξ = wronskian Φ w ξ / Φ ξ ^ 2 := by
    change deriv (w / Φ) ξ = wronskian Φ w ξ / Φ ξ ^ 2
    rw [deriv_div (hw1 ξ) (hΦ1 ξ) hne]
    unfold wronskian
    ring
  rw [hdiv, hsmul ξ]
  field_simp
theorem reduction_of_order (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w Φ : ℝ → ℝ)
    (hw : IsLinSolution A0 Q0 φs w) (hΦ : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hcont : Continuous (fun s => (Φ s)⁻¹))
    (ξ : ℝ) :
    w ξ = Φ ξ * (w 0 / Φ 0 + (wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ) := by
  have hderiv := reduction_of_order_deriv A0 Q0 φs w Φ hw hΦ hw2 hΦ2 hw1 hΦ1 hΦ' hΦne
  have hderiv_fun : deriv (fun η => w η / Φ η)
      = fun η => (wronskian Φ w 0 / Φ 0) * (Φ η)⁻¹ := funext hderiv
  have hquot : Differentiable ℝ (fun η => w η / Φ η) := hw1.div hΦ1 hΦne
  have hint : IntervalIntegrable (deriv (fun η => w η / Φ η)) volume 0 ξ := by
    rw [hderiv_fun]
    exact (hcont.intervalIntegrable 0 ξ).const_mul _
  have hFTC : ∫ η in (0 : ℝ)..ξ, deriv (fun y => w y / Φ y) η
      = w ξ / Φ ξ - w 0 / Φ 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hquot x) hint
  have hInt : ∫ η in (0 : ℝ)..ξ, (wronskian Φ w 0 / Φ 0) * (Φ η)⁻¹
      = (wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hmain : w ξ / Φ ξ - w 0 / Φ 0
      = (wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ := by
    rw [← hFTC, hderiv_fun, hInt]
  have hne := hΦne ξ
  have hmul : (w ξ / Φ ξ - w 0 / Φ 0) * Φ ξ
      = ((wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ) * Φ ξ := by rw [hmain]
  have h0 : Φ 0 ≠ 0 := hΦne 0
  field_simp [h0] at hmul
  field_simp [h0]
  linarith [hmul]
theorem eq_smul_of_tendsto_zero (w Φ : ℝ → ℝ) (c : ℝ)
    (hrep : ∀ ξ, w ξ
      = Φ ξ * (w 0 / Φ 0 + (wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ))
    (hw : Tendsto w atTop (𝓝 0))
    (hΦ : Tendsto Φ atTop (𝓝 0))
    (hΦI : Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atTop (𝓝 c))
    (hc : c ≠ 0) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ := by
  have hlim : Tendsto
      (fun ξ => (w 0 / Φ 0) * Φ ξ + (wronskian Φ w 0 / Φ 0) * (Φ ξ * adjointIntegral Φ ξ))
      atTop (𝓝 ((w 0 / Φ 0) * 0 + (wronskian Φ w 0 / Φ 0) * c)) :=
    ((tendsto_const_nhds.mul hΦ)).add ((tendsto_const_nhds.mul hΦI))
  have heq : (fun ξ => w ξ) =ᶠ[atTop]
      (fun ξ => (w 0 / Φ 0) * Φ ξ
        + (wronskian Φ w 0 / Φ 0) * (Φ ξ * adjointIntegral Φ ξ)) := by
    filter_upwards with ξ
    rw [hrep ξ]
    ring
  have hzero : (w 0 / Φ 0) * 0 + (wronskian Φ w 0 / Φ 0) * c = 0 :=
    tendsto_nhds_unique hlim (hw.congr' heq)
  have hk : wronskian Φ w 0 / Φ 0 = 0 := by
    have h1 : (wronskian Φ w 0 / Φ 0) * c = 0 := by simpa using hzero
    exact (mul_eq_zero.mp h1).resolve_right hc
  intro ξ
  rw [hrep ξ, hk]
  ring
theorem eq_smul_of_decay (A0 Q0 : ℝ → ℝ) (φs : ℝ) (w Φ : ℝ → ℝ) (c : ℝ)
    (hw : IsLinSolution A0 Q0 φs w) (hΦ : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hcont : Continuous (fun s => (Φ s)⁻¹))
    (hw0 : Tendsto w atTop (𝓝 0))
    (hΦ0 : Tendsto Φ atTop (𝓝 0))
    (hΦI : Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atTop (𝓝 c))
    (hc : c ≠ 0) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ :=
  eq_smul_of_tendsto_zero w Φ c
    (fun ξ => reduction_of_order A0 Q0 φs w Φ hw hΦ hw2 hΦ2 hw1 hΦ1 hΦ' hΦne hcont ξ)
    hw0 hΦ0 hΦI hc
end DiplomWronskian
namespace DiplomAsymptotic
open DiplomAsym DiplomAsymExpansion DiplomAsymOrdering DiplomWronskian
open Filter
theorem sub_le_of_deriv_le (f : ℝ → ℝ) (C x y : ℝ) (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.uIcc x y, DifferentiableAt ℝ f t)
    (hint : IntervalIntegrable (deriv f) volume x y)
    (h : ∀ t ∈ Set.Icc x y, deriv f t ≤ C) :
    f y - f x ≤ C * (y - x) := by
  have hFTC : ∫ t in x..y, deriv f t = f y - f x :=
    intervalIntegral.integral_deriv_eq_sub hF hint
  have hmono : ∫ t in x..y, deriv f t ≤ ∫ t in x..y, C :=
    intervalIntegral.integral_mono_on hxy hint intervalIntegrable_const h
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  rw [hFTC] at hmono
  nlinarith [hmono]
theorem tendsto_zero_of_eventually_deriv_le (Φ : ℝ → ℝ) (a M : ℝ) (ha : 0 < a)
    (hΦdiff : Differentiable ℝ Φ)
    (hdiffcont : Continuous (deriv Φ))
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦle : ∀ ξ, M ≤ ξ → deriv Φ ξ ≤ -a * Φ ξ) :
    Tendsto Φ atTop (𝓝 0) := by
  set v : ℝ → ℝ := fun ξ => Φ ξ * Real.exp (a * (ξ - M)) with hv
  have hexp' : ∀ ξ, HasDerivAt (fun t : ℝ => Real.exp (a * (t - M)))
      (Real.exp (a * (ξ - M)) * a) ξ := by
    intro ξ
    have hinner : HasDerivAt (fun t : ℝ => a * (t - M)) a ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const M).const_mul a
    exact hinner.exp
  have hvderiv : ∀ ξ, deriv v ξ
      = (deriv Φ ξ + a * Φ ξ) * Real.exp (a * (ξ - M)) := by
    intro ξ
    have hexpd : deriv (fun t : ℝ => Real.exp (a * (t - M))) ξ
        = Real.exp (a * (ξ - M)) * a := (hexp' ξ).deriv
    have hmul := deriv_mul (c := Φ) (d := fun t : ℝ => Real.exp (a * (t - M)))
      (hΦdiff ξ) ((hexp' ξ).differentiableAt)
    change deriv (Φ * fun t : ℝ => Real.exp (a * (t - M))) ξ
      = (deriv Φ ξ + a * Φ ξ) * Real.exp (a * (ξ - M))
    rw [hmul, hexpd]
    ring
  have hvle : ∀ ξ, M ≤ ξ → deriv v ξ ≤ 0 := by
    intro ξ hξ
    rw [hvderiv ξ]
    have h1 : deriv Φ ξ + a * Φ ξ ≤ 0 := by linarith [hΦle ξ hξ]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  have hvcont : Continuous (deriv v) := by
    have : deriv v = fun ξ => (deriv Φ ξ + a * Φ ξ) * Real.exp (a * (ξ - M)) :=
      funext hvderiv
    rw [this]
    exact (hdiffcont.add (continuous_const.mul hΦdiff.continuous)).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const))))
  have hvbound : ∀ ξ, M ≤ ξ → v ξ ≤ v M := by
    intro ξ hξ
    have h := sub_le_of_deriv_le v 0 M ξ hξ
      (fun t _ => ((hΦdiff t).mul ((hexp' t).differentiableAt)))
      (hvcont.intervalIntegrable M ξ)
      (fun t ht => hvle t ht.1)
    have : v ξ - v M ≤ 0 := by simpa using h
    linarith
  have hbound : ∀ ξ, M ≤ ξ → Φ ξ ≤ v M * Real.exp (-(a * (ξ - M))) := by
    intro ξ hξ
    have h1 : Φ ξ * Real.exp (a * (ξ - M)) ≤ v M := hvbound ξ hξ
    have hpos : 0 < Real.exp (a * (ξ - M)) := Real.exp_pos _
    have h2 : Φ ξ ≤ v M * (Real.exp (a * (ξ - M)))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hpos).mpr h1
    have h3 : (Real.exp (a * (ξ - M)))⁻¹ = Real.exp (-(a * (ξ - M))) := by
      rw [← Real.exp_neg]
    rwa [h3] at h2
  have h1 : Tendsto (fun ξ : ℝ => a * (ξ - M)) atTop atTop :=
    Tendsto.const_mul_atTop ha
      (tendsto_atTop_add_const_right atTop (-M) tendsto_id)
  have h2 : Tendsto (fun ξ : ℝ => -(a * (ξ - M))) atTop atBot :=
    tendsto_neg_atBot_iff.mpr h1
  have h3 : Tendsto (fun ξ : ℝ => Real.exp (-(a * (ξ - M)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 : Tendsto (fun ξ : ℝ => v M * Real.exp (-(a * (ξ - M)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards with ξ using hΦnn ξ
  · filter_upwards [eventually_ge_atTop M] with ξ hξ using hbound ξ hξ
theorem tendsto_of_ode_eventually_const (A g : ℝ → ℝ) (a M : ℝ) (ha : 0 < a)
    (hA : ∀ ξ, M ≤ ξ → A ξ = -a)
    (hg : ∀ ξ, HasDerivAt g (A ξ * g ξ + 1) ξ) :
    Tendsto g atTop (𝓝 (1 / a)) := by
  set z : ℝ → ℝ := fun ξ => g ξ - 1 / a with hz
  have hzderiv : ∀ ξ, M ≤ ξ → HasDerivAt z (-a * z ξ) ξ := by
    intro ξ hξ
    have h1 : HasDerivAt z (A ξ * g ξ + 1) ξ := by
      simpa [hz] using (hg ξ).sub_const (1 / a)
    have hval : A ξ * g ξ + 1 = -a * z ξ := by
      rw [hA ξ hξ]
      simp only [hz]
      field_simp
      ring
    simpa [hval] using h1
  have hexp' : ∀ ξ, HasDerivAt (fun t : ℝ => Real.exp (a * (t - M)))
      (Real.exp (a * (ξ - M)) * a) ξ := by
    intro ξ
    have hinner : HasDerivAt (fun t : ℝ => a * (t - M)) a ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const M).const_mul a
    exact hinner.exp
  have hgdiff : Differentiable ℝ g := fun ξ => (hg ξ).differentiableAt
  have hzdiff : Differentiable ℝ z := hgdiff.sub (differentiable_const (1 / a))
  have hexpdiff : Differentiable ℝ (fun t : ℝ => Real.exp (a * (t - M))) :=
    fun ξ => (hexp' ξ).differentiableAt
  have hvdiff : Differentiable ℝ (fun ξ => z ξ * Real.exp (a * (ξ - M))) :=
    hzdiff.mul hexpdiff
  have hvderiv : ∀ ξ, M ≤ ξ → deriv (fun ξ => z ξ * Real.exp (a * (ξ - M))) ξ = 0 := by
    intro ξ hξ
    have hz' := hzderiv ξ hξ
    have hmul := deriv_mul (c := z) (d := fun t : ℝ => Real.exp (a * (t - M)))
      (hzdiff ξ) (hexpdiff ξ)
    change deriv (z * fun t : ℝ => Real.exp (a * (t - M))) ξ = 0
    rw [hmul, hz'.deriv, (hexp' ξ).deriv]
    ring
  have hvconst : ∀ ξ, M ≤ ξ → z ξ * Real.exp (a * (ξ - M))
      = z M * Real.exp (a * (M - M)) := by
    intro ξ hξ
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun ξ => z ξ * Real.exp (a * (ξ - M))) (a := M) (b := ξ)
      (f' := fun _ => 0) (C := 0)
      (fun x hx => by
        have hx' : M ≤ x := hx.1
        have : HasDerivAt (fun ξ => z ξ * Real.exp (a * (ξ - M))) 0 x := by
          have h := (hvdiff x).hasDerivAt
          rwa [hvderiv x hx'] at h
        exact this.hasDerivWithinAt)
      (fun x hx => by simp)
    have hξ' := hbound ξ (Set.right_mem_Icc.mpr hξ)
    simp only [zero_mul] at hξ'
    have : ‖z ξ * Real.exp (a * (ξ - M)) - z M * Real.exp (a * (M - M))‖ = 0 :=
      le_antisymm hξ' (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hzform : ∀ ξ, M ≤ ξ → z ξ = z M * Real.exp (-(a * (ξ - M))) := by
    intro ξ hξ
    have hvE := hvconst ξ hξ
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hvE
    have hpos : 0 < Real.exp (a * (ξ - M)) := Real.exp_pos _
    have hdiv : z ξ = z M / Real.exp (a * (ξ - M)) := (eq_div_iff hpos.ne').mpr hvE
    rw [hdiv, div_eq_mul_inv, ← Real.exp_neg]
  have hzlim : Tendsto z atTop (𝓝 0) := by
    have hbase : Tendsto (fun ξ : ℝ => z M * Real.exp (-(a * (ξ - M)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℝ => a * (ξ - M)) atTop atTop :=
        Tendsto.const_mul_atTop ha
          (tendsto_atTop_add_const_right atTop (-M) tendsto_id)
      have h2 : Tendsto (fun ξ : ℝ => -(a * (ξ - M))) atTop atBot :=
        tendsto_neg_atBot_iff.mpr h1
      have h3 : Tendsto (fun ξ : ℝ => Real.exp (-(a * (ξ - M)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h2
      simpa using (tendsto_const_nhds.mul h3)
    have heq : (fun ξ : ℝ => z ξ) =ᶠ[atTop]
        (fun ξ : ℝ => z M * Real.exp (-(a * (ξ - M)))) := by
      filter_upwards [eventually_ge_atTop M] with ξ hξ using hzform ξ hξ
    exact Tendsto.congr' heq.symm hbase
  have heq2 : (fun ξ : ℝ => g ξ) =ᶠ[atTop] (fun ξ : ℝ => z ξ + 1 / a) := by
    filter_upwards with ξ
    simp only [hz]
    ring
  have hlim : Tendsto (fun ξ : ℝ => z ξ + 1 / a) atTop (𝓝 (0 + 1 / a)) :=
    hzlim.add tendsto_const_nhds
  have := Tendsto.congr' heq2.symm hlim
  simpa using this
theorem secondSolution_tendsto_of_eventually_const
    (A0 Q0 : ℝ → ℝ) (φs a M : ℝ) (Φ : ℝ → ℝ) (ha : 0 < a)
    (hAconst : ∀ ξ, M ≤ ξ → A0 (φs + Q0 ξ) = -a)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hdiffΦ : Differentiable ℝ Φ) (hdiffI : Differentiable ℝ (adjointIntegral Φ)) :
    Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atTop (𝓝 (1 / a)) := by
  have hg : ∀ ξ, HasDerivAt (fun η => Φ η * adjointIntegral Φ η)
      (A0 (φs + Q0 ξ) * (Φ ξ * adjointIntegral Φ ξ) + 1) ξ :=
    fun ξ => secondSolution_hasDerivAt Φ (fun η => A0 (φs + Q0 η)) hΦ' hI
      hdiffΦ hdiffI hΦne ξ
  exact tendsto_of_ode_eventually_const (fun ξ => A0 (φs + Q0 ξ))
    (fun ξ => Φ ξ * adjointIntegral Φ ξ) a M ha hAconst hg
theorem eq_smul_of_eventually_const
    (A0 Q0 : ℝ → ℝ) (φs a M : ℝ) (w Φ : ℝ → ℝ) (ha : 0 < a)
    (hAconst : ∀ ξ, M ≤ ξ → A0 (φs + Q0 ξ) = -a)
    (hw : IsLinSolution A0 Q0 φs w) (hΦs : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦdiffcont : Continuous (deriv Φ))
    (hcont : Continuous (fun s => (Φ s)⁻¹))
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hdiffI : Differentiable ℝ (adjointIntegral Φ))
    (hw0 : Tendsto w atTop (𝓝 0)) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ := by
  have hΦ0 : Tendsto Φ atTop (𝓝 0) :=
    tendsto_zero_of_eventually_deriv_le Φ a M ha hΦ1 hΦdiffcont hΦnn
      (fun ξ hξ => by rw [hΦ' ξ, hAconst ξ hξ])
  exact eq_smul_of_decay A0 Q0 φs w Φ (1 / a) hw hΦs hw2 hΦ2 hw1 hΦ1 hΦ' hΦne
    hcont hw0 hΦ0
    (secondSolution_tendsto_of_eventually_const A0 Q0 φs a M Φ ha hAconst hΦ' hI
      hΦne hΦ1 hdiffI)
    (by positivity)
end DiplomAsymptotic
namespace DiplomAsymptoticGeneral
open DiplomAsym DiplomAsymExpansion DiplomAsymOrdering DiplomWronskian DiplomAsymptotic
open Filter
theorem le_exp_of_deriv_le (w : ℝ → ℝ) (κ N : ℝ)
    (hwdiff : Differentiable ℝ w) (hcont : Continuous (deriv w))
    (hw : ∀ ξ, N ≤ ξ → deriv w ξ ≤ -κ * w ξ) :
    ∀ ξ, N ≤ ξ → w ξ ≤ w N * Real.exp (-(κ * (ξ - N))) := by
  intro ξ hξ
  set v : ℝ → ℝ := fun ξ => w ξ * Real.exp (κ * (ξ - N)) with hv
  have hexp' : ∀ ξ, HasDerivAt (fun t : ℝ => Real.exp (κ * (t - N)))
      (Real.exp (κ * (ξ - N)) * κ) ξ := by
    intro ξ
    have hinner : HasDerivAt (fun t : ℝ => κ * (t - N)) κ ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const N).const_mul κ
    exact hinner.exp
  have hvderiv : ∀ ξ, deriv v ξ = (deriv w ξ + κ * w ξ) * Real.exp (κ * (ξ - N)) := by
    intro ξ
    have hexpd : deriv (fun t : ℝ => Real.exp (κ * (t - N))) ξ
        = Real.exp (κ * (ξ - N)) * κ := (hexp' ξ).deriv
    have hmul := deriv_mul (c := w) (d := fun t : ℝ => Real.exp (κ * (t - N)))
      (hwdiff ξ) ((hexp' ξ).differentiableAt)
    change deriv (w * fun t : ℝ => Real.exp (κ * (t - N))) ξ
      = (deriv w ξ + κ * w ξ) * Real.exp (κ * (ξ - N))
    rw [hmul, hexpd]
    ring
  have hvle : ∀ t, N ≤ t → deriv v t ≤ 0 := by
    intro t ht
    rw [hvderiv t]
    have h1 : deriv w t + κ * w t ≤ 0 := by linarith [hw t ht]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  have hvcont : Continuous (deriv v) := by
    have : deriv v = fun ξ => (deriv w ξ + κ * w ξ) * Real.exp (κ * (ξ - N)) :=
      funext hvderiv
    rw [this]
    exact (hcont.add (continuous_const.mul hwdiff.continuous)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hbound := sub_le_of_deriv_le v 0 N ξ hξ
    (fun t _ => ((hwdiff t).mul ((hexp' t).differentiableAt)))
    (hvcont.intervalIntegrable N ξ)
    (fun t ht => hvle t ht.1)
  have hvle' : v ξ ≤ v N := by
    have : v ξ - v N ≤ 0 := by simpa using hbound
    linarith
  simp only [hv, sub_self, mul_zero, Real.exp_zero, mul_one] at hvle'
  have hpos : 0 < Real.exp (κ * (ξ - N)) := Real.exp_pos _
  have hdiv : w ξ ≤ w N / Real.exp (κ * (ξ - N)) := (le_div_iff₀ hpos).mpr hvle'
  calc w ξ ≤ w N / Real.exp (κ * (ξ - N)) := hdiv
    _ = w N * Real.exp (-(κ * (ξ - N))) := by rw [div_eq_mul_inv, ← Real.exp_neg]
theorem deriv_sq (z : ℝ → ℝ) (hzdiff : Differentiable ℝ z) (ξ : ℝ) :
    deriv (fun t => z t ^ 2) ξ = 2 * z ξ * deriv z ξ := by
  have h := ((hzdiff ξ).hasDerivAt).pow 2
  have hd : deriv (fun t => z t ^ 2) ξ = 2 * z ξ ^ (2 - 1) * deriv z ξ := h.deriv
  simpa using hd
theorem sq_deriv_le (z A c : ℝ → ℝ) (ϰ η N : ℝ) (hϰ : 0 < ϰ)
    (hzdiff : Differentiable ℝ z)
    (hz : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ)
    (hAle : ∀ ξ, N ≤ ξ → A ξ ≤ -ϰ / 2)
    (hc : ∀ ξ, N ≤ ξ → |c ξ| ≤ η) :
    ∀ ξ, N ≤ ξ → deriv (fun t => z t ^ 2) ξ ≤ -(ϰ / 2) * z ξ ^ 2 + 2 * η ^ 2 / ϰ := by
  intro ξ hξ
  rw [deriv_sq z hzdiff ξ, hz ξ]
  have hA := hAle ξ hξ
  have hc' : |c ξ| ≤ η := hc ξ hξ
  have h1 : 2 * z ξ * (A ξ * z ξ + c ξ) = 2 * A ξ * z ξ ^ 2 + 2 * z ξ * c ξ := by ring
  rw [h1]
  have h2 : 2 * A ξ * z ξ ^ 2 ≤ -ϰ * z ξ ^ 2 := by
    nlinarith [hA, sq_nonneg (z ξ)]
  have h3 : 2 * z ξ * c ξ ≤ 2 * η * |z ξ| := by
    have hzc : z ξ * c ξ ≤ |z ξ * c ξ| := le_abs_self _
    have habs : |z ξ * c ξ| = |z ξ| * |c ξ| := abs_mul _ _
    have hle : |z ξ| * |c ξ| ≤ |z ξ| * η := mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
    nlinarith [hzc, habs, hle]
  have h4 : 2 * η * |z ξ| ≤ (ϰ / 2) * z ξ ^ 2 + 2 * η ^ 2 / ϰ := by
    have hs : 0 ≤ (ϰ * |z ξ| / 2 - η) ^ 2 := sq_nonneg _
    have hsq : (ϰ * |z ξ| / 2 - η) ^ 2
        = ϰ ^ 2 * z ξ ^ 2 / 4 - ϰ * η * |z ξ| + η ^ 2 := by
      rw [sub_sq]
      have hz2 : |z ξ| ^ 2 = z ξ ^ 2 := sq_abs _
      nlinarith [hz2]
    have hϰ0 : ϰ ≠ 0 := ne_of_gt hϰ
    field_simp
    nlinarith [hs, hsq, abs_nonneg (z ξ)]
  nlinarith [h2, h3, h4]
theorem sq_le_of_ode_perturbed (z A c : ℝ → ℝ) (ϰ η N : ℝ) (hϰ : 0 < ϰ)
    (hzdiff : Differentiable ℝ z)
    (hz : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ)
    (hAle : ∀ ξ, N ≤ ξ → A ξ ≤ -ϰ / 2)
    (hc : ∀ ξ, N ≤ ξ → |c ξ| ≤ η)
    (hzc : Continuous (deriv z)) :
    ∀ ξ, N ≤ ξ → z ξ ^ 2 ≤ 4 * η ^ 2 / ϰ ^ 2 + z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))) := by
  intro ξ hξ
  set w : ℝ → ℝ := fun t => z t ^ 2 - 4 * η ^ 2 / ϰ ^ 2 with hw
  have hwdiff : Differentiable ℝ w :=
    (hzdiff.pow 2).sub (differentiable_const (4 * η ^ 2 / ϰ ^ 2))
  have hsq := sq_deriv_le z A c ϰ η N hϰ hzdiff hz hAle hc
  have hwle : ∀ t, N ≤ t → deriv w t ≤ -(ϰ / 2) * w t := by
    intro t ht
    have h := hsq t ht
    have hconst : deriv w t = deriv (fun s => z s ^ 2) t := by
      simp [hw]
    have hval : -(ϰ / 2) * w t = -(ϰ / 2) * z t ^ 2 + 2 * η ^ 2 / ϰ := by
      simp only [hw]
      have hϰ0 : ϰ ≠ 0 := ne_of_gt hϰ
      field_simp
      ring
    rw [hconst, hval]
    exact h
  have hwcont : Continuous (deriv w) := by
    have : deriv w = deriv (fun s => z s ^ 2) := by
      funext t
      exact (by simp : deriv (fun s => z s ^ 2 - 4 * η ^ 2 / ϰ ^ 2) t
        = deriv (fun s => z s ^ 2) t)
    rw [this]
    have h2 : deriv (fun s => z s ^ 2) = fun s => 2 * z s * deriv z s :=
      funext (deriv_sq z hzdiff)
    rw [h2]
    exact (continuous_const.mul hzdiff.continuous).mul hzc
  have hbound := le_exp_of_deriv_le w (ϰ / 2) N hwdiff hwcont hwle ξ hξ

  have hexpnn : 0 ≤ Real.exp (-(ϰ / 2 * (ξ - N))) := (Real.exp_pos _).le
  have : z ξ ^ 2 - 4 * η ^ 2 / ϰ ^ 2
      ≤ (z N ^ 2 - 4 * η ^ 2 / ϰ ^ 2) * Real.exp (-(ϰ / 2 * (ξ - N))) := hbound
  have hkey : (z N ^ 2 - 4 * η ^ 2 / ϰ ^ 2) * Real.exp (-(ϰ / 2 * (ξ - N)))
      ≤ z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))) := by
    have : 4 * η ^ 2 / ϰ ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))) ≥ 0 := by positivity
    nlinarith [this]
  linarith
theorem tendsto_of_ode_tendsto_neg (A g : ℝ → ℝ) (ϰ : ℝ) (hϰ : 0 < ϰ)
    (hAcont : Continuous A) (hA : Tendsto A atTop (𝓝 (-ϰ)))
    (hg : ∀ ξ, HasDerivAt g (A ξ * g ξ + 1) ξ) :
    Tendsto g atTop (𝓝 (1 / ϰ)) := by
  set z : ℝ → ℝ := fun ξ => g ξ - 1 / ϰ with hz
  have hgdiff : Differentiable ℝ g := fun ξ => (hg ξ).differentiableAt
  have hzdiff : Differentiable ℝ z := hgdiff.sub (differentiable_const (1 / ϰ))
  set c : ℝ → ℝ := fun ξ => (A ξ + ϰ) / ϰ with hcdef
  have hzderiv : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ := by
    intro ξ
    have h1 : HasDerivAt z (A ξ * g ξ + 1) ξ := by
      simpa [hz] using (hg ξ).sub_const (1 / ϰ)
    have hval : A ξ * g ξ + 1 = A ξ * z ξ + (A ξ + ϰ) / ϰ := by
      simp only [hz]
      field_simp
      ring
    rw [h1.deriv, hval]
  have hzc : Continuous (deriv z) := by
    have h : deriv z = fun ξ => A ξ * z ξ + (A ξ + ϰ) / ϰ := funext hzderiv
    rw [h]
    exact (hAcont.mul hzdiff.continuous).add ((hAcont.add continuous_const).div_const ϰ)

  have hzlim : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε * ϰ / 8 with hηdef
    have hηpos : 0 < η := by positivity
    have hη2 : 4 * η ^ 2 / ϰ ^ 2 = ε ^ 2 / 16 := by
      rw [hηdef]
      field_simp
      ring

    have hAle_ev : ∀ᶠ ξ in atTop, A ξ ≤ -ϰ / 2 :=
      hA.eventually_le_const (by linarith)

    have hc_tend : Tendsto c atTop (𝓝 0) := by
      have h1 : Tendsto (fun ξ => A ξ + ϰ) atTop (𝓝 (-ϰ + ϰ)) := hA.add_const ϰ
      have h2 : Tendsto (fun ξ => (A ξ + ϰ) / ϰ) atTop (𝓝 ((-ϰ + ϰ) / ϰ)) :=
        h1.div_const ϰ
      simpa [hcdef] using h2
    have hc_ev : ∀ᶠ ξ in atTop, |c ξ| ≤ η := by
      have h := (Metric.tendsto_nhds.mp hc_tend) η hηpos
      filter_upwards [h] with ξ hξ
      rw [Real.dist_eq, sub_zero] at hξ
      exact le_of_lt hξ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hAle_ev.and hc_ev)

    have hsq := sq_le_of_ode_perturbed z A c ϰ η N hϰ hzdiff hzderiv
      (fun ξ hξ => (hN ξ hξ).1) (fun ξ hξ => (hN ξ hξ).2) hzc

    have hexp_tend : Tendsto (fun ξ : ℝ => z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℝ => ϰ / 2 * (ξ - N)) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith : 0 < ϰ / 2)
          (tendsto_atTop_add_const_right atTop (-N) tendsto_id)
      have h2 : Tendsto (fun ξ : ℝ => -(ϰ / 2 * (ξ - N))) atTop atBot :=
        tendsto_neg_atBot_iff.mpr h1
      have h3 : Tendsto (fun ξ : ℝ => Real.exp (-(ϰ / 2 * (ξ - N)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h2
      simpa using (tendsto_const_nhds.mul h3)
    have hexp_ev : ∀ᶠ ξ in atTop, |z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N)))| ≤ ε ^ 2 / 16 := by
      have h := (Metric.tendsto_nhds.mp hexp_tend) (ε ^ 2 / 16) (by positivity)
      filter_upwards [h] with ξ hξ
      rw [Real.dist_eq, sub_zero] at hξ
      exact le_of_lt hξ
    obtain ⟨T, hT⟩ := eventually_atTop.mp hexp_ev
    refine ⟨max N T, ?_⟩
    intro ξ hξ
    have hξN : N ≤ ξ := le_trans (le_max_left N T) hξ
    have hξT : T ≤ ξ := le_trans (le_max_right N T) hξ
    have hz2 : z ξ ^ 2 ≤ 4 * η ^ 2 / ϰ ^ 2 + z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))) :=
      hsq ξ hξN
    have hexpnn : 0 ≤ z N ^ 2 * Real.exp (-(ϰ / 2 * (ξ - N))) := by positivity
    have hlt : z ξ ^ 2 < ε ^ 2 := by
      rw [hη2] at hz2
      have hT' := (abs_le.mp (hT ξ hξT)).2
      nlinarith [hz2, hT', hexpnn, hε]
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq hlt (le_of_lt hε)

  have heq : (fun ξ : ℝ => g ξ) =ᶠ[atTop] (fun ξ : ℝ => z ξ + 1 / ϰ) := by
    filter_upwards with ξ
    simp only [hz]
    ring
  have hlim : Tendsto (fun ξ : ℝ => z ξ + 1 / ϰ) atTop (𝓝 (0 + 1 / ϰ)) :=
    hzlim.add tendsto_const_nhds
  have := Tendsto.congr' heq.symm hlim
  simpa using this
theorem secondSolution_tendsto_of_tendsto_neg
    (A0 Q0 : ℝ → ℝ) (φs ϰ : ℝ) (Φ : ℝ → ℝ) (hϰ : 0 < ϰ)
    (hAcont : Continuous (fun ξ => A0 (φs + Q0 ξ)))
    (hA : Tendsto (fun ξ => A0 (φs + Q0 ξ)) atTop (𝓝 (-ϰ)))
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hdiffΦ : Differentiable ℝ Φ) (hdiffI : Differentiable ℝ (adjointIntegral Φ)) :
    Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atTop (𝓝 (1 / ϰ)) := by
  have hg : ∀ ξ, HasDerivAt (fun η => Φ η * adjointIntegral Φ η)
      (A0 (φs + Q0 ξ) * (Φ ξ * adjointIntegral Φ ξ) + 1) ξ :=
    fun ξ => secondSolution_hasDerivAt Φ (fun η => A0 (φs + Q0 η)) hΦ' hI
      hdiffΦ hdiffI hΦne ξ
  exact tendsto_of_ode_tendsto_neg (fun ξ => A0 (φs + Q0 ξ))
    (fun ξ => Φ ξ * adjointIntegral Φ ξ) ϰ hϰ hAcont hA hg
theorem eq_smul_of_decay_general
    (A0 Q0 : ℝ → ℝ) (φs ϰ : ℝ) (w Φ : ℝ → ℝ) (hϰ : 0 < ϰ)
    (hAcont : Continuous (fun ξ => A0 (φs + Q0 ξ)))
    (hA : Tendsto (fun ξ => A0 (φs + Q0 ξ)) atTop (𝓝 (-ϰ)))
    (hw : IsLinSolution A0 Q0 φs w) (hΦs : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦdiffcont : Continuous (deriv Φ))
    (hcont : Continuous (fun s => (Φ s)⁻¹))
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hdiffI : Differentiable ℝ (adjointIntegral Φ))
    (hw0 : Tendsto w atTop (𝓝 0)) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ := by
  have hAle_ev : ∀ᶠ ξ in atTop, A0 (φs + Q0 ξ) ≤ -ϰ / 2 :=
    hA.eventually_le_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hAle_ev
  have hΦ0 : Tendsto Φ atTop (𝓝 0) :=
    tendsto_zero_of_eventually_deriv_le Φ (ϰ / 2) N (by linarith) hΦ1 hΦdiffcont hΦnn
      (fun ξ hξ => by
        rw [hΦ' ξ]
        have hAξ : A0 (φs + Q0 ξ) ≤ -(ϰ / 2) := by linarith [hN ξ hξ]
        exact mul_le_mul_of_nonneg_right hAξ (hΦnn ξ))
  exact eq_smul_of_decay A0 Q0 φs w Φ (1 / ϰ) hw hΦs hw2 hΦ2 hw1 hΦ1 hΦ' hΦne
    hcont hw0 hΦ0
    (secondSolution_tendsto_of_tendsto_neg A0 Q0 φs ϰ Φ hϰ hAcont hA hΦ' hI
      hΦne hΦ1 hdiffI)
    (by positivity)
end DiplomAsymptoticGeneral
namespace DiplomAsymptoticLeft
open DiplomAsym DiplomAsymExpansion DiplomAsymOrdering DiplomWronskian
  DiplomAsymptotic DiplomAsymptoticGeneral
open Filter
theorem le_exp_of_deriv_ge (w : ℝ → ℝ) (κ N : ℝ)
    (hwdiff : Differentiable ℝ w) (hcont : Continuous (deriv w))
    (hw : ∀ ξ, ξ ≤ N → κ * w ξ ≤ deriv w ξ) :
    ∀ ξ, ξ ≤ N → w ξ ≤ w N * Real.exp (κ * (ξ - N)) := by
  intro ξ hξ
  set v : ℝ → ℝ := fun t => w t * Real.exp (-(κ * (t - N))) with hv
  have hexp' : ∀ t, HasDerivAt (fun s : ℝ => Real.exp (-(κ * (s - N))))
      (Real.exp (-(κ * (t - N))) * (-κ)) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ => -(κ * (s - N))) (-κ) t := by
      have h : HasDerivAt (fun s : ℝ => κ * (s - N)) κ t := by
        simpa using ((hasDerivAt_id t).sub_const N).const_mul κ
      exact h.neg
    exact hinner.exp
  have hvderiv : ∀ t, deriv v t
      = (deriv w t - κ * w t) * Real.exp (-(κ * (t - N))) := by
    intro t
    have hexpd : deriv (fun s : ℝ => Real.exp (-(κ * (s - N)))) t
        = Real.exp (-(κ * (t - N))) * (-κ) := (hexp' t).deriv
    have hmul := deriv_mul (c := w) (d := fun s : ℝ => Real.exp (-(κ * (s - N))))
      (hwdiff t) ((hexp' t).differentiableAt)
    change deriv (w * fun s : ℝ => Real.exp (-(κ * (s - N)))) t
      = (deriv w t - κ * w t) * Real.exp (-(κ * (t - N)))
    rw [hmul, hexpd]
    ring
  have hvge : ∀ t, t ≤ N → 0 ≤ deriv v t := by
    intro t ht
    rw [hvderiv t]
    have h1 : 0 ≤ deriv w t - κ * w t := by linarith [hw t ht]
    exact mul_nonneg h1 (Real.exp_pos _).le
  have hvcont : Continuous (deriv v) := by
    have hfun : deriv v = fun t => (deriv w t - κ * w t) * Real.exp (-(κ * (t - N))) :=
      funext hvderiv
    rw [hfun]
    exact (hcont.sub (continuous_const.mul hwdiff.continuous)).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
  have hvdiff : Differentiable ℝ v :=
    hwdiff.mul (fun t => (hexp' t).differentiableAt)
  have hderivneg : deriv (fun t => -v t) = fun t => -deriv v t := by
    funext t
    simp
  have hcontneg : Continuous (deriv (fun t => -v t)) := by
    rw [hderivneg]
    exact hvcont.neg
  have hbound := sub_le_of_deriv_le (fun t => -v t) 0 ξ N hξ
    (fun t _ => (hvdiff t).neg)
    (hcontneg.intervalIntegrable ξ N)
    (fun t ht => by
      have hd : deriv (fun s => -v s) t = -deriv v t := by simp
      rw [hd]
      linarith [hvge t ht.2])
  have hle : v ξ ≤ v N := by
    have h : -v N - (-v ξ) ≤ 0 := by simpa using hbound
    linarith
  simp only [hv, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have hpos : 0 < Real.exp (-(κ * (ξ - N))) := Real.exp_pos _
  have hdiv : w ξ ≤ w N / Real.exp (-(κ * (ξ - N))) := (le_div_iff₀ hpos).mpr hle
  calc w ξ ≤ w N / Real.exp (-(κ * (ξ - N))) := hdiv
    _ = w N * Real.exp (κ * (ξ - N)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        simp
theorem tendsto_zero_of_eventually_le_deriv (Φ : ℝ → ℝ) (a N : ℝ) (ha : 0 < a)
    (hΦdiff : Differentiable ℝ Φ) (hdiffcont : Continuous (deriv Φ))
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦge : ∀ ξ, ξ ≤ N → a * Φ ξ ≤ deriv Φ ξ) :
    Tendsto Φ atBot (𝓝 0) := by
  have hbound : ∀ ξ, ξ ≤ N → Φ ξ ≤ Φ N * Real.exp (a * (ξ - N)) :=
    le_exp_of_deriv_ge Φ a N hΦdiff hdiffcont hΦge
  have h1 : Tendsto (fun ξ : ℝ => a * (ξ - N)) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos ha).2
      (tendsto_atBot_add_const_right atBot (-N) tendsto_id)
  have h2 : Tendsto (fun ξ : ℝ => Real.exp (a * (ξ - N))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun ξ : ℝ => Φ N * Real.exp (a * (ξ - N))) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards with ξ using hΦnn ξ
  · filter_upwards [eventually_atBot.2 ⟨N, fun b hb => hb⟩] with ξ hξ using hbound ξ hξ
theorem sq_deriv_ge (z A c : ℝ → ℝ) (a η N : ℝ) (ha : 0 < a)
    (hzdiff : Differentiable ℝ z)
    (hz : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ)
    (hAge : ∀ ξ, ξ ≤ N → a / 2 ≤ A ξ)
    (hc : ∀ ξ, ξ ≤ N → |c ξ| ≤ η) :
    ∀ ξ, ξ ≤ N → (a / 2) * z ξ ^ 2 - 2 * η ^ 2 / a ≤ deriv (fun t => z t ^ 2) ξ := by
  intro ξ hξ
  rw [deriv_sq z hzdiff ξ, hz ξ]
  have hA := hAge ξ hξ
  have hc' : |c ξ| ≤ η := hc ξ hξ
  have h1 : 2 * z ξ * (A ξ * z ξ + c ξ) = 2 * A ξ * z ξ ^ 2 + 2 * z ξ * c ξ := by ring
  rw [h1]
  have h2 : a * z ξ ^ 2 ≤ 2 * A ξ * z ξ ^ 2 := by
    nlinarith [hA, sq_nonneg (z ξ)]
  have h3 : -2 * η * |z ξ| ≤ 2 * z ξ * c ξ := by
    have hzc : -|z ξ * c ξ| ≤ z ξ * c ξ := neg_abs_le _
    have habs : |z ξ * c ξ| = |z ξ| * |c ξ| := abs_mul _ _
    have hle : |z ξ| * |c ξ| ≤ |z ξ| * η := mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
    nlinarith [hzc, habs, hle]
  have h4 : 2 * η * |z ξ| ≤ (a / 2) * z ξ ^ 2 + 2 * η ^ 2 / a := by
    have hs : 0 ≤ (a * |z ξ| / 2 - η) ^ 2 := sq_nonneg _
    have hsq : (a * |z ξ| / 2 - η) ^ 2
        = a ^ 2 * z ξ ^ 2 / 4 - a * η * |z ξ| + η ^ 2 := by
      rw [sub_sq]
      have hz2 : |z ξ| ^ 2 = z ξ ^ 2 := sq_abs _
      nlinarith [hz2]
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp
    nlinarith [hs, hsq, abs_nonneg (z ξ)]
  nlinarith [h2, h3, h4]
theorem sq_le_of_ode_perturbed_left (z A c : ℝ → ℝ) (a η N : ℝ) (ha : 0 < a)
    (hzdiff : Differentiable ℝ z)
    (hz : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ)
    (hAge : ∀ ξ, ξ ≤ N → a / 2 ≤ A ξ)
    (hc : ∀ ξ, ξ ≤ N → |c ξ| ≤ η)
    (hzc : Continuous (deriv z)) :
    ∀ ξ, ξ ≤ N → z ξ ^ 2 ≤ 4 * η ^ 2 / a ^ 2 + z N ^ 2 * Real.exp (a / 2 * (ξ - N)) := by
  intro ξ hξ
  set w : ℝ → ℝ := fun t => z t ^ 2 - 4 * η ^ 2 / a ^ 2 with hw
  have hwdiff : Differentiable ℝ w :=
    (hzdiff.pow 2).sub (differentiable_const (4 * η ^ 2 / a ^ 2))
  have hsq := sq_deriv_ge z A c a η N ha hzdiff hz hAge hc
  have hwge : ∀ t, t ≤ N → a / 2 * w t ≤ deriv w t := by
    intro t ht
    have h := hsq t ht
    have hconst : deriv w t = deriv (fun s => z s ^ 2) t := by simp [hw]
    have hval : a / 2 * w t = a / 2 * z t ^ 2 - 2 * η ^ 2 / a := by
      simp only [hw]
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp
      ring
    rw [hconst, hval]
    exact h
  have hwcont : Continuous (deriv w) := by
    have h1 : deriv w = deriv (fun s => z s ^ 2) := by
      funext t
      exact (by simp : deriv (fun s => z s ^ 2 - 4 * η ^ 2 / a ^ 2) t
        = deriv (fun s => z s ^ 2) t)
    rw [h1]
    have h2 : deriv (fun s => z s ^ 2) = fun s => 2 * z s * deriv z s :=
      funext (deriv_sq z hzdiff)
    rw [h2]
    exact (continuous_const.mul hzdiff.continuous).mul hzc
  have hbound := le_exp_of_deriv_ge w (a / 2) N hwdiff hwcont hwge ξ hξ
  have hexpnn : 0 ≤ Real.exp (a / 2 * (ξ - N)) := (Real.exp_pos _).le
  have hkey : (z N ^ 2 - 4 * η ^ 2 / a ^ 2) * Real.exp (a / 2 * (ξ - N))
      ≤ z N ^ 2 * Real.exp (a / 2 * (ξ - N)) := by
    have : 4 * η ^ 2 / a ^ 2 * Real.exp (a / 2 * (ξ - N)) ≥ 0 := by positivity
    nlinarith [this]
  have hle : z ξ ^ 2 - 4 * η ^ 2 / a ^ 2
      ≤ (z N ^ 2 - 4 * η ^ 2 / a ^ 2) * Real.exp (a / 2 * (ξ - N)) := hbound
  linarith
theorem tendsto_of_ode_tendsto_pos_atBot (A g : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hAcont : Continuous A) (hA : Tendsto A atBot (𝓝 a))
    (hg : ∀ ξ, HasDerivAt g (A ξ * g ξ + 1) ξ) :
    Tendsto g atBot (𝓝 (-(1 / a))) := by
  set z : ℝ → ℝ := fun ξ => g ξ + 1 / a with hz
  have hgdiff : Differentiable ℝ g := fun ξ => (hg ξ).differentiableAt
  have hzdiff : Differentiable ℝ z := hgdiff.add (differentiable_const (1 / a))
  set c : ℝ → ℝ := fun ξ => 1 - A ξ / a with hcdef
  have hzderiv : ∀ ξ, deriv z ξ = A ξ * z ξ + c ξ := by
    intro ξ
    have h1 : HasDerivAt z (A ξ * g ξ + 1) ξ := by
      simpa [hz] using (hg ξ).add_const (1 / a)
    have hval : A ξ * g ξ + 1 = A ξ * z ξ + (1 - A ξ / a) := by
      simp only [hz]
      field_simp
      ring
    rw [h1.deriv, hval]
  have hzc : Continuous (deriv z) := by
    have h : deriv z = fun ξ => A ξ * z ξ + (1 - A ξ / a) := funext hzderiv
    rw [h]
    exact (hAcont.mul hzdiff.continuous).add
      (continuous_const.sub (hAcont.div_const a))
  have hzlim : Tendsto z atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε * a / 8 with hηdef
    have hηpos : 0 < η := by positivity
    have hη2 : 4 * η ^ 2 / a ^ 2 = ε ^ 2 / 16 := by
      rw [hηdef]
      field_simp
      ring
    have hAge_ev : ∀ᶠ ξ in atBot, a / 2 ≤ A ξ :=
      hA.eventually_const_le (by linarith)
    have hc_tend : Tendsto c atBot (𝓝 0) := by
      have h1 : Tendsto (fun ξ => A ξ / a) atBot (𝓝 (a / a)) := hA.div_const a
      have h2 : Tendsto (fun ξ => 1 - A ξ / a) atBot (𝓝 (1 - a / a)) :=
        tendsto_const_nhds.sub h1
      have h0 : 1 - a / a = 0 := by
        field_simp
        ring
      simpa [hcdef, h0] using h2
    have hc_ev : ∀ᶠ ξ in atBot, |c ξ| ≤ η := by
      have h := (Metric.tendsto_nhds.mp hc_tend) η hηpos
      filter_upwards [h] with ξ hξ
      rw [Real.dist_eq, sub_zero] at hξ
      exact le_of_lt hξ
    obtain ⟨N, hN⟩ := eventually_atBot.mp (hAge_ev.and hc_ev)
    have hsq := sq_le_of_ode_perturbed_left z A c a η N ha hzdiff hzderiv
      (fun ξ hξ => (hN ξ hξ).1) (fun ξ hξ => (hN ξ hξ).2) hzc
    have hexp_tend : Tendsto (fun ξ : ℝ => z N ^ 2 * Real.exp (a / 2 * (ξ - N)))
        atBot (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℝ => a / 2 * (ξ - N)) atBot atBot :=
        (tendsto_const_mul_atBot_of_pos (by linarith : 0 < a / 2)).2
          (tendsto_atBot_add_const_right atBot (-N) tendsto_id)
      have h2 : Tendsto (fun ξ : ℝ => Real.exp (a / 2 * (ξ - N))) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using (tendsto_const_nhds.mul h2)
    have hexp_ev : ∀ᶠ ξ in atBot, |z N ^ 2 * Real.exp (a / 2 * (ξ - N))| ≤ ε ^ 2 / 16 := by
      have h := (Metric.tendsto_nhds.mp hexp_tend) (ε ^ 2 / 16) (by positivity)
      filter_upwards [h] with ξ hξ
      rw [Real.dist_eq, sub_zero] at hξ
      exact le_of_lt hξ
    obtain ⟨T, hT⟩ := eventually_atBot.mp hexp_ev
    refine eventually_atBot.2 ⟨min N T, ?_⟩
    intro ξ hξ
    have hξN : ξ ≤ N := le_trans hξ (min_le_left N T)
    have hξT : ξ ≤ T := le_trans hξ (min_le_right N T)
    have hz2 := hsq ξ hξN
    have hexpnn : 0 ≤ z N ^ 2 * Real.exp (a / 2 * (ξ - N)) := by positivity
    have hlt : z ξ ^ 2 < ε ^ 2 := by
      rw [hη2] at hz2
      have hT' := (abs_le.mp (hT ξ hξT)).2
      nlinarith [hz2, hT', hexpnn, hε]
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq hlt (le_of_lt hε)
  have heq : (fun ξ : ℝ => g ξ) =ᶠ[atBot] (fun ξ : ℝ => z ξ - 1 / a) := by
    filter_upwards with ξ
    simp only [hz]
    ring
  have hlim : Tendsto (fun ξ : ℝ => z ξ - 1 / a) atBot (𝓝 (0 - 1 / a)) :=
    hzlim.sub tendsto_const_nhds
  have := Tendsto.congr' heq.symm hlim
  simpa using this
theorem secondSolution_tendsto_atBot
    (A0 Q0 : ℝ → ℝ) (φs a : ℝ) (Φ : ℝ → ℝ) (ha : 0 < a)
    (hAcont : Continuous (fun ξ => A0 (φs + Q0 ξ)))
    (hA : Tendsto (fun ξ => A0 (φs + Q0 ξ)) atBot (𝓝 a))
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hdiffΦ : Differentiable ℝ Φ) (hdiffI : Differentiable ℝ (adjointIntegral Φ)) :
    Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atBot (𝓝 (-(1 / a))) := by
  have hg : ∀ ξ, HasDerivAt (fun η => Φ η * adjointIntegral Φ η)
      (A0 (φs + Q0 ξ) * (Φ ξ * adjointIntegral Φ ξ) + 1) ξ :=
    fun ξ => secondSolution_hasDerivAt Φ (fun η => A0 (φs + Q0 η)) hΦ' hI
      hdiffΦ hdiffI hΦne ξ
  exact tendsto_of_ode_tendsto_pos_atBot (fun ξ => A0 (φs + Q0 ξ))
    (fun ξ => Φ ξ * adjointIntegral Φ ξ) a ha hAcont hA hg
theorem eq_smul_of_tendsto_zero_filter (l : Filter ℝ) [NeBot l] (w Φ : ℝ → ℝ) (c : ℝ)
    (hrep : ∀ ξ, w ξ
      = Φ ξ * (w 0 / Φ 0 + (wronskian Φ w 0 / Φ 0) * adjointIntegral Φ ξ))
    (hw : Tendsto w l (𝓝 0))
    (hΦ : Tendsto Φ l (𝓝 0))
    (hΦI : Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) l (𝓝 c))
    (hc : c ≠ 0) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ := by
  have hlim : Tendsto
      (fun ξ => (w 0 / Φ 0) * Φ ξ + (wronskian Φ w 0 / Φ 0) * (Φ ξ * adjointIntegral Φ ξ))
      l (𝓝 ((w 0 / Φ 0) * 0 + (wronskian Φ w 0 / Φ 0) * c)) :=
    ((tendsto_const_nhds.mul hΦ)).add ((tendsto_const_nhds.mul hΦI))
  have heq : (fun ξ => w ξ) =ᶠ[l]
      (fun ξ => (w 0 / Φ 0) * Φ ξ
        + (wronskian Φ w 0 / Φ 0) * (Φ ξ * adjointIntegral Φ ξ)) := by
    filter_upwards with ξ
    rw [hrep ξ]
    ring
  have hzero : (w 0 / Φ 0) * 0 + (wronskian Φ w 0 / Φ 0) * c = 0 :=
    tendsto_nhds_unique hlim (hw.congr' heq)
  have hk : wronskian Φ w 0 / Φ 0 = 0 := by
    have h1 : (wronskian Φ w 0 / Φ 0) * c = 0 := by simpa using hzero
    exact (mul_eq_zero.mp h1).resolve_right hc
  intro ξ
  rw [hrep ξ, hk]
  ring
theorem eq_smul_of_decay_left
    (A0 Q0 : ℝ → ℝ) (φs a : ℝ) (w Φ : ℝ → ℝ) (ha : 0 < a)
    (hAcont : Continuous (fun ξ => A0 (φs + Q0 ξ)))
    (hA : Tendsto (fun ξ => A0 (φs + Q0 ξ)) atBot (𝓝 a))
    (hw : IsLinSolution A0 Q0 φs w) (hΦs : IsLinSolution A0 Q0 φs Φ)
    (hw2 : Differentiable ℝ (deriv w)) (hΦ2 : Differentiable ℝ (deriv Φ))
    (hw1 : Differentiable ℝ w) (hΦ1 : Differentiable ℝ Φ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A0 (φs + Q0 ξ) * Φ ξ)
    (hΦne : ∀ ξ, Φ ξ ≠ 0)
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦdiffcont : Continuous (deriv Φ))
    (hcont : Continuous (fun s => (Φ s)⁻¹))
    (hI : ∀ ξ, deriv (adjointIntegral Φ) ξ = (Φ ξ)⁻¹)
    (hdiffI : Differentiable ℝ (adjointIntegral Φ))
    (hw0 : Tendsto w atBot (𝓝 0)) :
    ∀ ξ, w ξ = (w 0 / Φ 0) * Φ ξ := by
  have hAge_ev : ∀ᶠ ξ in atBot, a / 2 ≤ A0 (φs + Q0 ξ) :=
    hA.eventually_const_le (by linarith)
  obtain ⟨N, hN⟩ := eventually_atBot.mp hAge_ev
  have hΦ0 : Tendsto Φ atBot (𝓝 0) :=
    tendsto_zero_of_eventually_le_deriv Φ (a / 2) N (by linarith) hΦ1 hΦdiffcont hΦnn
      (fun ξ hξ => by
        rw [hΦ' ξ]
        have hAξ : a / 2 ≤ A0 (φs + Q0 ξ) := hN ξ hξ
        exact mul_le_mul_of_nonneg_right hAξ (hΦnn ξ))
  have hc : (-(1 / a)) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 / a := by positivity
    linarith
  exact eq_smul_of_tendsto_zero_filter atBot w Φ (-(1 / a))
    (fun ξ => reduction_of_order A0 Q0 φs w Φ hw hΦs hw2 hΦ2 hw1 hΦ1 hΦ' hΦne hcont ξ)
    hw0 hΦ0
    (secondSolution_tendsto_atBot A0 Q0 φs a Φ ha hAcont hA hΦ' hI hΦne hΦ1 hdiffI)
    hc
end DiplomAsymptoticLeft
namespace DiplomLayerDecay
open Set Filter DiplomAsym DiplomWronskian
theorem expDecay_glue (f : ℝ → ℝ) (a b C₁ C₂ K M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hK : 0 ≤ K)
    (hright : ∀ ξ, M ≤ ξ → |f ξ| ≤ C₁ * Real.exp (-(a * ξ)))
    (hleft : ∀ ξ, ξ ≤ -M → |f ξ| ≤ C₂ * Real.exp (b * ξ))
    (hmid : ∀ ξ, |ξ| ≤ M → |f ξ| ≤ K) :
    ExpDecay f := by
  set ϰ := min a b with hϰdef
  have hϰ : 0 < ϰ := lt_min ha hb
  have haϰ : ϰ ≤ a := min_le_left _ _
  have hbϰ : ϰ ≤ b := min_le_right _ _
  set C := max C₁ (max C₂ (K * Real.exp (ϰ * M))) + 1 with hCdef
  have hCpos : 0 < C := by
    have h0 : 0 ≤ max C₁ (max C₂ (K * Real.exp (ϰ * M))) :=
      le_trans hC₁.le (le_max_left _ _)
    linarith
  have hC₁C : C₁ ≤ C := by
    have h1 : C₁ ≤ max C₁ (max C₂ (K * Real.exp (ϰ * M))) := le_max_left _ _
    linarith
  have hC₂C : C₂ ≤ C := by
    have h1 : C₂ ≤ max C₁ (max C₂ (K * Real.exp (ϰ * M))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hKC : K * Real.exp (ϰ * M) ≤ C := by
    have h1 : K * Real.exp (ϰ * M) ≤ max C₁ (max C₂ (K * Real.exp (ϰ * M))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨C, ϰ, hCpos, hϰ, fun ξ => ?_⟩
  rcases le_total ξ (-M) with h | h
  ·
    have h1 : |f ξ| ≤ C₂ * Real.exp (b * ξ) := hleft ξ h
    have hbnd : Real.exp (b * ξ) ≤ Real.exp (-ϰ * |ξ|) := by
      rw [Real.exp_le_exp, abs_of_nonpos (by linarith)]
      nlinarith [hbϰ, h, hM]
    calc |f ξ| ≤ C₂ * Real.exp (b * ξ) := h1
      _ ≤ C₂ * Real.exp (-ϰ * |ξ|) := mul_le_mul_of_nonneg_left hbnd hC₂.le
      _ ≤ C * Real.exp (-ϰ * |ξ|) :=
          mul_le_mul_of_nonneg_right hC₂C (Real.exp_pos _).le
  · rcases le_total ξ M with h2 | h2
    ·
      have habs : |ξ| ≤ M := abs_le.mpr ⟨by linarith, h2⟩
      have h1 : |f ξ| ≤ K := hmid ξ habs
      have hexp : Real.exp (ϰ * M) * Real.exp (-ϰ * |ξ|) ≥ 1 := by
        rw [← Real.exp_add, ge_iff_le, Real.one_le_exp_iff]
        nlinarith [hϰ, habs, hM]
      have hkey : K ≤ K * Real.exp (ϰ * M) * Real.exp (-ϰ * |ξ|) := by
        calc K = K * 1 := by ring
          _ ≤ K * (Real.exp (ϰ * M) * Real.exp (-ϰ * |ξ|)) :=
              mul_le_mul_of_nonneg_left hexp hK
          _ = K * Real.exp (ϰ * M) * Real.exp (-ϰ * |ξ|) := by ring
      calc |f ξ| ≤ K := h1
        _ ≤ K * Real.exp (ϰ * M) * Real.exp (-ϰ * |ξ|) := hkey
        _ ≤ C * Real.exp (-ϰ * |ξ|) :=
            mul_le_mul_of_nonneg_right hKC (Real.exp_pos _).le
    ·
      have h1 : |f ξ| ≤ C₁ * Real.exp (-(a * ξ)) := hright ξ h2
      have hbnd : Real.exp (-(a * ξ)) ≤ Real.exp (-ϰ * |ξ|) := by
        rw [Real.exp_le_exp, abs_of_nonneg (by linarith)]
        nlinarith [haϰ, h2, hM]
      calc |f ξ| ≤ C₁ * Real.exp (-(a * ξ)) := h1
        _ ≤ C₁ * Real.exp (-ϰ * |ξ|) := mul_le_mul_of_nonneg_left hbnd hC₁.le
        _ ≤ C * Real.exp (-ϰ * |ξ|) :=
            mul_le_mul_of_nonneg_right hC₁C (Real.exp_pos _).le
theorem bounded_of_tails (g : ℝ → ℝ) (M K₁ K₂ : ℝ)
    (hcont : Continuous g) (_hM : 0 ≤ M)
    (hleft : ∀ ξ, ξ ≤ -M → |g ξ| ≤ K₁)
    (hright : ∀ ξ, M ≤ ξ → |g ξ| ≤ K₂) :
    ∃ K, 0 < K ∧ ∀ ξ, |g ξ| ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hcont.continuousOn
  set C := max 0 (max (max K₁ K₂) K₀) + 1 with hCdef
  have hCpos : 0 < C := by
    have h0 : 0 ≤ max 0 (max (max K₁ K₂) K₀) := le_max_left _ _
    linarith
  have hK₁C : K₁ ≤ C := by
    have h1 : K₁ ≤ max (max K₁ K₂) K₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : max (max K₁ K₂) K₀ ≤ max 0 (max (max K₁ K₂) K₀) := le_max_right _ _
    linarith
  have hK₂C : K₂ ≤ C := by
    have h1 : K₂ ≤ max (max K₁ K₂) K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max (max K₁ K₂) K₀ ≤ max 0 (max (max K₁ K₂) K₀) := le_max_right _ _
    linarith
  have hK₀C : K₀ ≤ C := by
    have h1 : K₀ ≤ max (max K₁ K₂) K₀ := le_max_right _ _
    have h2 : max (max K₁ K₂) K₀ ≤ max 0 (max (max K₁ K₂) K₀) := le_max_right _ _
    have h3 : max 0 (max (max K₁ K₂) K₀) ≤ C := by rw [hCdef]; linarith
    linarith
  refine ⟨C, hCpos, fun ξ => ?_⟩
  rcases le_total ξ (-M) with h | h
  · exact le_trans (hleft ξ h) hK₁C
  · rcases le_total ξ M with h2 | h2
    · have hb : ‖g ξ‖ ≤ K₀ := hK₀ ξ ⟨h, h2⟩
      have hb' : |g ξ| ≤ K₀ := by simpa [Real.norm_eq_abs] using hb
      exact le_trans hb' hK₀C
    · exact le_trans (hright ξ h2) hK₂C
theorem phi_expDecay_of_eventually
    (Φ A : ℝ → ℝ) (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    (hΦdiff : Differentiable ℝ Φ) (hcont : Continuous (deriv Φ))
    (hΦnn : ∀ ξ, 0 ≤ Φ ξ)
    (hΦ' : ∀ ξ, deriv Φ ξ = A ξ * Φ ξ)
    (hright : ∀ ξ, M ≤ ξ → A ξ ≤ -a)
    (hleft : ∀ ξ, ξ ≤ -M → b ≤ A ξ) :
    ExpDecay Φ := by
  have hR : ∀ ξ, M ≤ ξ → Φ ξ ≤ Φ M * Real.exp (-(a * (ξ - M))) :=
    DiplomAsymptoticGeneral.le_exp_of_deriv_le Φ a M hΦdiff hcont
      (fun ξ hξ => by
        rw [hΦ' ξ]
        exact mul_le_mul_of_nonneg_right (hright ξ hξ) (hΦnn ξ))
  have hL : ∀ ξ, ξ ≤ -M → Φ ξ ≤ Φ (-M) * Real.exp (b * (ξ - (-M))) :=
    DiplomAsymptoticLeft.le_exp_of_deriv_ge Φ b (-M) hΦdiff hcont
      (fun ξ hξ => by
        rw [hΦ' ξ]
        have h := mul_le_mul_of_nonneg_left (hleft ξ hξ) (hΦnn ξ)
        nlinarith [h])
  have hleft_b : ∀ ξ, ξ ≤ -M → |Φ ξ| ≤ Φ (-M) + 1 := by
    intro ξ hξ
    rw [abs_of_nonneg (hΦnn ξ)]
    have h1 := hL ξ hξ
    have h2 : Real.exp (b * (ξ - (-M))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hb, hξ, hM]
    have h3 : 0 ≤ Φ (-M) := hΦnn (-M)
    have h4 : Φ (-M) * Real.exp (b * (ξ - (-M))) ≤ Φ (-M) * 1 :=
      mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hright_b : ∀ ξ, M ≤ ξ → |Φ ξ| ≤ Φ M + 1 := by
    intro ξ hξ
    rw [abs_of_nonneg (hΦnn ξ)]
    have h1 := hR ξ hξ
    have h2 : Real.exp (-(a * (ξ - M))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ha, hξ, hM]
    have h3 : 0 ≤ Φ M := hΦnn M
    have h4 : Φ M * Real.exp (-(a * (ξ - M))) ≤ Φ M * 1 :=
      mul_le_mul_of_nonneg_left h2 h3
    linarith
  obtain ⟨K, hKpos, hK⟩ := bounded_of_tails Φ M (Φ (-M) + 1) (Φ M + 1)
    hΦdiff.continuous hM hleft_b hright_b
  refine expDecay_glue Φ a b ((Φ M + 1) * Real.exp (a * M)) ((Φ (-M) + 1) * Real.exp (b * M)) K M
    ha hb hM ?_ ?_ (le_of_lt hKpos) ?_ ?_ ?_
  · have h1 : 0 < Real.exp (a * M) := Real.exp_pos _
    have h2 : 0 < Φ M + 1 := by linarith [hΦnn M]
    positivity
  · have h1 : 0 < Real.exp (b * M) := Real.exp_pos _
    have h2 : 0 < Φ (-M) + 1 := by linarith [hΦnn (-M)]
    positivity
  · intro ξ hξ
    rw [abs_of_nonneg (hΦnn ξ)]
    have h1 := hR ξ hξ
    have h2 : Φ M * Real.exp (-(a * (ξ - M)))
        = Φ M * Real.exp (a * M) * Real.exp (-(a * ξ)) := by
      rw [show -(a * (ξ - M)) = a * M + -(a * ξ) by ring, Real.exp_add]
      ring
    have h3 : Φ M * Real.exp (a * M) ≤ (Φ M + 1) * Real.exp (a * M) := by
      have := Real.exp_pos (a * M)
      nlinarith [hΦnn M]
    have h4 : 0 ≤ Real.exp (-(a * ξ)) := (Real.exp_pos _).le
    calc Φ ξ ≤ Φ M * Real.exp (-(a * (ξ - M))) := h1
      _ = Φ M * Real.exp (a * M) * Real.exp (-(a * ξ)) := h2
      _ ≤ (Φ M + 1) * Real.exp (a * M) * Real.exp (-(a * ξ)) :=
          mul_le_mul_of_nonneg_right h3 h4
  · intro ξ hξ
    rw [abs_of_nonneg (hΦnn ξ)]
    have h1 := hL ξ hξ
    have h2 : Φ (-M) * Real.exp (b * (ξ - (-M)))
        = Φ (-M) * Real.exp (b * M) * Real.exp (b * ξ) := by
      rw [show b * (ξ - (-M)) = b * M + b * ξ by ring, Real.exp_add]
      ring
    have h3 : Φ (-M) * Real.exp (b * M) ≤ (Φ (-M) + 1) * Real.exp (b * M) := by
      have := Real.exp_pos (b * M)
      nlinarith [hΦnn (-M)]
    have h4 : 0 ≤ Real.exp (b * ξ) := (Real.exp_pos _).le
    calc Φ ξ ≤ Φ (-M) * Real.exp (b * (ξ - (-M))) := h1
      _ = Φ (-M) * Real.exp (b * M) * Real.exp (b * ξ) := h2
      _ ≤ (Φ (-M) + 1) * Real.exp (b * M) * Real.exp (b * ξ) :=
          mul_le_mul_of_nonneg_right h3 h4
  · intro ξ hξ
    exact hK ξ
end DiplomLayerDecay
namespace DiplomAdjointGlobal
open Set Filter DiplomAsym DiplomWronskian
theorem eventually_abs_le_of_tendsto_atTop (g : ℝ → ℝ) (L : ℝ)
    (h : Tendsto g atTop (𝓝 L)) :
    ∃ M K, 0 < K ∧ ∀ ξ, M ≤ ξ → |g ξ| ≤ K := by
  have hball : ∀ᶠ ξ in atTop, g ξ ∈ Metric.closedBall L 1 :=
    h.eventually (Metric.closedBall_mem_nhds L one_pos)
  rw [eventually_atTop] at hball
  obtain ⟨M, hM⟩ := hball
  refine ⟨M, |L| + 1, by positivity, fun ξ hξ => ?_⟩
  have hb : |g ξ - L| ≤ 1 := by
    have := hM ξ hξ
    rw [Metric.mem_closedBall, Real.dist_eq] at this
    exact this
  have hdecomp : g ξ = (g ξ - L) + L := by ring
  have habs : |g ξ| = |(g ξ - L) + L| := congrArg (fun x => |x|) hdecomp
  calc |g ξ| = |(g ξ - L) + L| := habs
    _ ≤ |g ξ - L| + |L| := abs_add_le _ _
    _ ≤ 1 + |L| := by linarith
    _ = |L| + 1 := by ring
theorem eventually_abs_le_of_tendsto_atBot (g : ℝ → ℝ) (L : ℝ)
    (h : Tendsto g atBot (𝓝 L)) :
    ∃ M K, 0 < K ∧ ∀ ξ, ξ ≤ M → |g ξ| ≤ K := by
  have hball : ∀ᶠ ξ in atBot, g ξ ∈ Metric.closedBall L 1 :=
    h.eventually (Metric.closedBall_mem_nhds L one_pos)
  rw [eventually_atBot] at hball
  obtain ⟨M, hM⟩ := hball
  refine ⟨M, |L| + 1, by positivity, fun ξ hξ => ?_⟩
  have hb : |g ξ - L| ≤ 1 := by
    have := hM ξ hξ
    rw [Metric.mem_closedBall, Real.dist_eq] at this
    exact this
  have hdecomp : g ξ = (g ξ - L) + L := by ring
  have habs : |g ξ| = |(g ξ - L) + L| := congrArg (fun x => |x|) hdecomp
  calc |g ξ| = |(g ξ - L) + L| := habs
    _ ≤ |g ξ - L| + |L| := abs_add_le _ _
    _ ≤ 1 + |L| := by linarith
    _ = |L| + 1 := by ring
theorem adjointIntegral_continuous (Φ : ℝ → ℝ)
    (hcont : Continuous (fun s => (Φ s)⁻¹)) :
    Continuous (adjointIntegral Φ) := by
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  have hd : HasDerivAt (adjointIntegral Φ) ((Φ ξ)⁻¹) ξ := by
    unfold adjointIntegral
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt
  exact hd.continuousAt
theorem adjoint_global_bound (Φ : ℝ → ℝ) (L₁ L₂ : ℝ)
    (hcontΦ : Continuous Φ)
    (hcontInv : Continuous (fun s => (Φ s)⁻¹))
    (hright : Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atTop (𝓝 L₁))
    (hleft : Tendsto (fun ξ => Φ ξ * adjointIntegral Φ ξ) atBot (𝓝 L₂)) :
    ∃ K, 0 < K ∧ ∀ ξ, |Φ ξ * adjointIntegral Φ ξ| ≤ K := by
  obtain ⟨M₁, K₁, hK₁pos, hK₁⟩ := eventually_abs_le_of_tendsto_atTop _ L₁ hright
  obtain ⟨M₂, K₂, hK₂pos, hK₂⟩ := eventually_abs_le_of_tendsto_atBot _ L₂ hleft
  set M := max 0 (max M₁ (-M₂)) with hMdef
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂ : -M ≤ M₂ := by
    have h1 : -M₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hcont : Continuous (fun ξ => Φ ξ * adjointIntegral Φ ξ) :=
    hcontΦ.mul (adjointIntegral_continuous Φ hcontInv)
  obtain ⟨K, hKpos, hK⟩ := DiplomLayerDecay.bounded_of_tails
    (fun ξ => Φ ξ * adjointIntegral Φ ξ) M K₂ K₁ hcont hM0
    (fun ξ hξ => hK₂ ξ (le_trans hξ hM₂))
    (fun ξ hξ => hK₁ ξ (le_trans hM₁ hξ))
  exact ⟨K, hKpos, hK⟩
theorem LayerProfile.adjoint_bound_of_tendsto {A0 : ℝ → ℝ} {φs p : ℝ} {Q0 : ℝ → ℝ}
    (_h : LayerProfile A0 φs p Q0) (L₁ L₂ : ℝ)
    (hcontΦ : Continuous (deriv Q0))
    (hcontInv : Continuous (fun s => (deriv Q0 s)⁻¹))
    (hright : Tendsto (fun ξ => deriv Q0 ξ * adjointIntegral (deriv Q0) ξ) atTop (𝓝 L₁))
    (hleft : Tendsto (fun ξ => deriv Q0 ξ * adjointIntegral (deriv Q0) ξ) atBot (𝓝 L₂)) :
    ∃ K, 0 < K ∧ ∀ ξ, |deriv Q0 ξ * adjointIntegral (deriv Q0) ξ| ≤ K :=
  adjoint_global_bound (deriv Q0) L₁ L₂ hcontΦ hcontInv hright hleft
end DiplomAdjointGlobal
namespace DiplomAsym
open Set Classical MeasureTheory
open scoped Topology intervalIntegral
noncomputable def layerPotential (Φ G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, G s / Φ s
noncomputable def layerGreen (Φ G : ℝ → ℝ) (c : ℝ) (ξ : ℝ) : ℝ :=
  -c * Φ ξ / Φ 0 + Φ ξ * layerPotential Φ G ξ
theorem layerGreen_boundary (Φ G : ℝ → ℝ) (c : ℝ) (hΦ0 : Φ 0 ≠ 0) :
    layerGreen Φ G c 0 = -c := by
  unfold layerGreen layerPotential
  simp only [intervalIntegral.integral_same]
  field_simp
  ring
theorem layerPotential_hasDerivAt (Φ G : ℝ → ℝ) (ξ : ℝ)
    (hint : IntervalIntegrable (fun s => G s / Φ s) volume 0 ξ)
    (hsm : StronglyMeasurableAtFilter (fun s => G s / Φ s) (𝓝 ξ) volume)
    (hcont : ContinuousAt (fun s => G s / Φ s) ξ) :
    HasDerivAt (layerPotential Φ G) (G ξ / Φ ξ) ξ := by
  unfold layerPotential
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont
theorem layerGreen_hasDerivAt (Φ G : ℝ → ℝ) (c ξ : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦξ : Φ ξ ≠ 0)
    (hΦ : HasDerivAt Φ (deriv Φ ξ) ξ)
    (hP : HasDerivAt (layerPotential Φ G) (G ξ / Φ ξ) ξ) :
    HasDerivAt (layerGreen Φ G c)
      (-c * deriv Φ ξ / Φ 0 + deriv Φ ξ * layerPotential Φ G ξ + G ξ) ξ := by
  have h1 : HasDerivAt (fun η => -c * Φ η / Φ 0) ((-c) * deriv Φ ξ / Φ 0) ξ := by
    have hc : HasDerivAt (fun η => -c * Φ η) ((-c) * deriv Φ ξ) ξ := hΦ.const_mul (-c)
    exact hc.div_const (Φ 0)
  have h2 : HasDerivAt (fun η => Φ η * layerPotential Φ G η)
      (deriv Φ ξ * layerPotential Φ G ξ + Φ ξ * (G ξ / Φ ξ)) ξ :=
    hΦ.mul hP
  have hsum := h1.add h2
  have hval : (-c) * deriv Φ ξ / Φ 0
        + (deriv Φ ξ * layerPotential Φ G ξ + Φ ξ * (G ξ / Φ ξ))
      = -c * deriv Φ ξ / Φ 0 + deriv Φ ξ * layerPotential Φ G ξ + G ξ := by
    field_simp [hΦξ]
    ring
  rw [← hval]
  unfold layerGreen
  exact hsum
theorem layerGreen_deriv (Φ G : ℝ → ℝ) (c : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦξ : ∀ η, Φ η ≠ 0)
    (hΦ : ∀ η, HasDerivAt Φ (deriv Φ η) η)
    (hP : ∀ η, HasDerivAt (layerPotential Φ G) (G η / Φ η) η) :
    deriv (layerGreen Φ G c)
      = fun η => -c * deriv Φ η / Φ 0 + deriv Φ η * layerPotential Φ G η + G η := by
  funext η
  exact (layerGreen_hasDerivAt Φ G c η hΦ0 (hΦξ η) (hΦ η) (hP η)).deriv
theorem layerGreen_solves (Φ G A A' f : ℝ → ℝ) (c ξ : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦξ : ∀ η, Φ η ≠ 0)
    (hΦ : ∀ η, HasDerivAt Φ (deriv Φ η) η)
    (hP : ∀ η, HasDerivAt (layerPotential Φ G) (G η / Φ η) η)
    (hAeq : deriv Φ ξ = A ξ * Φ ξ)
    (hA2 : HasDerivAt (deriv Φ) (A ξ * deriv Φ ξ + A' ξ * Φ ξ) ξ)
    (hG : HasDerivAt G (f ξ) ξ) :
    deriv (deriv (layerGreen Φ G c)) ξ
      = A ξ * deriv (layerGreen Φ G c) ξ + A' ξ * layerGreen Φ G c ξ + f ξ := by
  have hderiv := layerGreen_deriv Φ G c hΦ0 hΦξ hΦ hP
  have h1 : HasDerivAt (fun η => -c * deriv Φ η / Φ 0)
      ((-c) * (A ξ * deriv Φ ξ + A' ξ * Φ ξ) / Φ 0) ξ := by
    have hc : HasDerivAt (fun η => -c * deriv Φ η)
        ((-c) * (A ξ * deriv Φ ξ + A' ξ * Φ ξ)) ξ := hA2.const_mul (-c)
    exact hc.div_const (Φ 0)
  have h2 : HasDerivAt (fun η => deriv Φ η * layerPotential Φ G η)
      ((A ξ * deriv Φ ξ + A' ξ * Φ ξ) * layerPotential Φ G ξ
        + deriv Φ ξ * (G ξ / Φ ξ)) ξ :=
    hA2.mul (hP ξ)
  have hsum := (h1.add h2).add hG
  have hfun : (fun η => -c * deriv Φ η / Φ 0 + deriv Φ η * layerPotential Φ G η + G η)
      = ((fun η => -c * deriv Φ η / Φ 0) + fun η => deriv Φ η * layerPotential Φ G η) + G := by
    funext η
    simp only [Pi.add_apply]
  rw [hderiv, hfun, hsum.deriv]
  have hval : (-c) * (A ξ * deriv Φ ξ + A' ξ * Φ ξ) / Φ 0
        + ((A ξ * deriv Φ ξ + A' ξ * Φ ξ) * layerPotential Φ G ξ
            + deriv Φ ξ * (G ξ / Φ ξ)) + f ξ
      = A ξ * (-c * deriv Φ ξ / Φ 0 + deriv Φ ξ * layerPotential Φ G ξ + G ξ)
        + A' ξ * (-c * Φ ξ / Φ 0 + Φ ξ * layerPotential Φ G ξ) + f ξ := by
    rw [hAeq]
    field_simp [hΦξ ξ]
    ring
  rw [hval]
  simp only [layerGreen, Pi.add_apply]
end DiplomAsym
namespace DiplomAsym
open Set Classical MeasureTheory Filter
open scoped Topology intervalIntegral
theorem expDecay_tendsto_atTop {f : ℝ → ℝ} (h : ExpDecay f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
  have hCnn : 0 ≤ C := hC.le
  have hexp0 : Tendsto (fun ξ : ℝ => Real.exp (-(ϰ * ξ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hϰ).mpr tendsto_id)
  have hexp : Tendsto (fun ξ : ℝ => Real.exp (-ϰ * |ξ|)) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ hexp0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
    rw [abs_of_nonneg hξ]
    congr 1
    ring
  have hmain : Tendsto (fun ξ : ℝ => C * Real.exp (-ϰ * |ξ|)) atTop (𝓝 0) := by
    have := hexp.const_mul C
    simpa using this
  have habs : Tendsto (fun ξ : ℝ => |f ξ|) atTop (𝓝 0) :=
    squeeze_zero (fun ξ => abs_nonneg _) (fun ξ => hb ξ) hmain
  exact (tendsto_zero_iff_abs_tendsto_zero f).mpr habs
theorem expDecay_tendsto_atBot {f : ℝ → ℝ} (h : ExpDecay f) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨C, ϰ, hC, hϰ, hb⟩ := h
  have hCnn : 0 ≤ C := hC.le
  have hcomp : Tendsto (fun ξ : ℝ => Real.exp (ϰ * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hϰ).mpr tendsto_id)
  have hexp : Tendsto (fun ξ : ℝ => Real.exp (-ϰ * |ξ|)) atBot (𝓝 0) := by
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    rw [abs_of_nonpos hξ]
    congr 1
    ring
  have hmain : Tendsto (fun ξ : ℝ => C * Real.exp (-ϰ * |ξ|)) atBot (𝓝 0) := by
    have := hexp.const_mul C
    simpa using this
  have habs : Tendsto (fun ξ : ℝ => |f ξ|) atBot (𝓝 0) :=
    squeeze_zero (fun ξ => abs_nonneg _) (fun ξ => hb ξ) hmain
  exact (tendsto_zero_iff_abs_tendsto_zero f).mpr habs
theorem layerGreen_tendsto_zero_atTop (Φ G : ℝ → ℝ) (c K : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦnn : ∀ ξ, 0 ≤ Φ ξ) (_hK : 0 ≤ K)
    (hPb : ∀ ξ, |layerPotential Φ G ξ| ≤ K)
    (hΦ : Tendsto Φ atTop (𝓝 0)) :
    Tendsto (layerGreen Φ G c) atTop (𝓝 0) := by
  have hΦP : Tendsto (fun ξ => Φ ξ * layerPotential Φ G ξ) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero (fun ξ => Φ ξ * layerPotential Φ G ξ)).mpr ?_
    have hKΦ : Tendsto (fun ξ => Φ ξ * K) atTop (𝓝 0) := by
      have := hΦ.const_mul K
      simpa [mul_comm] using this
    exact squeeze_zero (f := fun ξ => |Φ ξ * layerPotential Φ G ξ|)
      (g := fun ξ => Φ ξ * K) (fun ξ => abs_nonneg _) (fun ξ => by
        rw [abs_mul, abs_of_nonneg (hΦnn ξ)]
        exact mul_le_mul_of_nonneg_left (hPb ξ) (hΦnn ξ)) hKΦ
  have h1 : Tendsto (fun ξ => (-c / Φ 0) * Φ ξ) atTop (𝓝 0) := by
    have := hΦ.const_mul (-c / Φ 0)
    simpa using this
  have hsum : Tendsto (fun ξ => (-c / Φ 0) * Φ ξ + Φ ξ * layerPotential Φ G ξ)
      atTop (𝓝 0) := by
    have := h1.add hΦP
    simpa using this
  refine Tendsto.congr' (Filter.Eventually.of_forall (fun ξ => ?_)) hsum
  unfold layerGreen
  field_simp
theorem layerGreen_tendsto_zero_atBot (Φ G : ℝ → ℝ) (c K : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦnn : ∀ ξ, 0 ≤ Φ ξ) (_hK : 0 ≤ K)
    (hPb : ∀ ξ, |layerPotential Φ G ξ| ≤ K)
    (hΦ : Tendsto Φ atBot (𝓝 0)) :
    Tendsto (layerGreen Φ G c) atBot (𝓝 0) := by
  have hΦP : Tendsto (fun ξ => Φ ξ * layerPotential Φ G ξ) atBot (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero (fun ξ => Φ ξ * layerPotential Φ G ξ)).mpr ?_
    have hKΦ : Tendsto (fun ξ => Φ ξ * K) atBot (𝓝 0) := by
      have := hΦ.const_mul K
      simpa [mul_comm] using this
    exact squeeze_zero (f := fun ξ => |Φ ξ * layerPotential Φ G ξ|)
      (g := fun ξ => Φ ξ * K) (fun ξ => abs_nonneg _) (fun ξ => by
        rw [abs_mul, abs_of_nonneg (hΦnn ξ)]
        exact mul_le_mul_of_nonneg_left (hPb ξ) (hΦnn ξ)) hKΦ
  have h1 : Tendsto (fun ξ => (-c / Φ 0) * Φ ξ) atBot (𝓝 0) := by
    have := hΦ.const_mul (-c / Φ 0)
    simpa using this
  have hsum : Tendsto (fun ξ => (-c / Φ 0) * Φ ξ + Φ ξ * layerPotential Φ G ξ)
      atBot (𝓝 0) := by
    have := h1.add hΦP
    simpa using this
  refine Tendsto.congr' (Filter.Eventually.of_forall (fun ξ => ?_)) hsum
  unfold layerGreen
  field_simp
theorem layerGreen_decay (Φ G : ℝ → ℝ) (c K : ℝ)
    (hΦ0 : Φ 0 ≠ 0) (hΦnn : ∀ ξ, 0 ≤ Φ ξ) (hK : 0 ≤ K)
    (hPb : ∀ ξ, |layerPotential Φ G ξ| ≤ K) (hΦ : ExpDecay Φ) :
    Tendsto (layerGreen Φ G c) atTop (𝓝 0) ∧
    Tendsto (layerGreen Φ G c) atBot (𝓝 0) :=
  ⟨layerGreen_tendsto_zero_atTop Φ G c K hΦ0 hΦnn hK hPb
    (expDecay_tendsto_atTop hΦ),
   layerGreen_tendsto_zero_atBot Φ G c K hΦ0 hΦnn hK hPb
    (expDecay_tendsto_atBot hΦ)⟩
end DiplomAsym
