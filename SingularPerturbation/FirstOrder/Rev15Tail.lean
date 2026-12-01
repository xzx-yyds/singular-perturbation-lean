import SingularPerturbation.FirstOrder.Rev15Periodic

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
structure UniformExpTail (Qm Qp : ℝ → ℝ → ℝ) : Prop where
  left : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ t, ∀ ξ : ℝ, ξ ≤ 0 → |Qm ξ t| ≤ C * Real.exp (κ * ξ)
  right : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ t, ∀ ξ : ℝ, 0 ≤ ξ → |Qp ξ t| ≤ C * Real.exp (-κ * ξ)
theorem Q0_tail_uniform (h : UniformExpTail Qm Qp) {η : ℝ} (hη : 0 < η) :
    ∃ M > 0, (∀ t, ∀ ξ : ℝ, ξ ≤ -M → |Qm ξ t| ≤ η) ∧
      (∀ t, ∀ ξ : ℝ, M ≤ ξ → |Qp ξ t| ≤ η) := by
  obtain ⟨Cm, κm, hCm, hκm, hbm⟩ := h.left
  obtain ⟨Cp, κp, hCp, hκp, hbp⟩ := h.right

  have hleft : Tendsto (fun ξ : ℝ => Cm * Real.exp (κm * ξ)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun ξ : ℝ => Real.exp (κm * ξ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hκm).mpr tendsto_id)
    simpa only [mul_zero] using h1.const_mul Cm

  have hright : Tendsto (fun ξ : ℝ => Cp * Real.exp (-κp * ξ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ξ : ℝ => Real.exp (-κp * ξ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).mpr tendsto_id)
    simpa only [mul_zero] using h1.const_mul Cp
  obtain ⟨aM, haM⟩ := eventually_atBot.mp (hleft.eventually (Iic_mem_nhds hη))
  obtain ⟨ap, hap⟩ := eventually_atTop.mp (hright.eventually (Iic_mem_nhds hη))
  refine ⟨max 1 (max (-aM) ap), lt_of_lt_of_le one_pos (le_max_left _ _), ?_, ?_⟩
  · intro t ξ hξ
    have hM : -aM ≤ max 1 (max (-aM) ap) :=
      le_trans (le_max_left (-aM) ap) (le_max_right 1 (max (-aM) ap))
    have hMpos : (0:ℝ) < max 1 (max (-aM) ap) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : ξ ≤ aM := by linarith [hξ, hMpos]
    exact (hbm t ξ (by linarith [hξ, hMpos])).trans (haM ξ h1)
  · intro t ξ hξ
    have hM : ap ≤ max 1 (max (-aM) ap) :=
      le_trans (le_max_right (-aM) ap) (le_max_right 1 (max (-aM) ap))
    have hMpos : (0:ℝ) < max 1 (max (-aM) ap) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : ap ≤ ξ := by linarith [hξ, hMpos]
    exact (hbp t ξ (by linarith [hξ, hMpos])).trans (hap ξ h1)
end DiplomPhysical.Pullback.Rev15
