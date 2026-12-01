import SingularPerturbation.FirstOrder.R67RegValue

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR66
open DiplomPhysical.Pullback.ProtoR67
open DiplomPhysical.Pullback.ProtoR64
open DiplomPhysical.Pullback.ProtoR65Scratch
namespace DiplomPhysical.Pullback.ProtoR68
variable {Qm Qp : ℝ → ℝ → ℝ}
noncomputable def xiHalf (ε : ℝ) : ℝ := Diplom.xi d425.x0 (-1 / 2) 0 ε
theorem xiHalf_eq {ε : ℝ} (hε : 0 < ε) : xiHalf ε = -1 / (2 * ε) := by
  have h : d425.x0 0 = 0 := rfl
  simp [xiHalf, Diplom.xi, h]
  field_simp
theorem xiHalf_nonpos {ε : ℝ} (hε : 0 < ε) : xiHalf ε ≤ 0 := by
  rw [xiHalf_eq hε]
  have : 0 < 2 * ε := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
theorem Un2_half_eq (_q : Fixed d425 phiM phiP p0 Qm Qp) {ε : ℝ} (_hε : 0 < ε) :
    Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
        (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0
      = Qm (xiHalf ε) 0
        + ε * (regM d425 phiM 1 (-1 / 2) 0
          + leftY (layerA d425.Am d425.x0 phiM Qm) (Hm d425 1 phiM Qm)
              (dMinus d425 phiM phiP Qm Qp 1) (xiHalf ε) 0) := by
  have hx : (-1 / 2 : ℝ) < d425.x0 0 := by
    have h : d425.x0 0 = 0 := rfl
    rw [h]; norm_num
  have hb : Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
      (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0
      = Diplom.PaperUint (ubarM d425 phiM 1) (QlayM d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0 := by
    simp only [Diplom.Un2, hx, ite_true]
  rw [hb, PaperUint_one_zero]
  simp only [ubarM, QlayM, xiHalf, phiM]
  ring
theorem Q0_tail (q : Fixed d425 phiM phiP p0 Qm Qp) :
    ∃ C > 0, ∃ κ > 0, ∀ ξ ≤ 0, |Qm ξ 0| ≤ C * Real.exp (κ * ξ) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := (q.L 0).exp_bound
  exact ⟨C, hC, κ, hκ, hb⟩
theorem Q1_tail (q : Fixed d425 phiM phiP p0 Qm Qp) :
    ∃ C > 0, ∃ k > 0, ∀ ξ ≤ 0,
      |leftY (layerA d425.Am d425.x0 phiM Qm) (Hm d425 1 phiM Qm)
        (dMinus d425 phiM phiP Qm Qp 1) ξ 0| ≤ C * Real.exp (-k * |ξ|) := by
  have hm := physical_first_order_of_fixed (P := d425) (φm := phiM) (φp := phiP) (p₀ := p0)
    (Qm := Qm) (Qp := Qp) (E := 1) inputs425 q
  obtain ⟨C, hC, k, hk, hb⟩ := hm.decay
  refine ⟨C, hC, k, hk, fun ξ hξ => ?_⟩
  have hdm : dMinus d425 phiM phiP Qm Qp 1
      = fun t => physicalLevel d425 1 phiM phiP Qm Qp t - Vm d425 1 phiM t := rfl
  rw [hdm]
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) ((hb 0 ξ).1 hξ)
theorem exp_small (c Cc : ℝ) (hc : 0 < c) (hC : 0 < Cc) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Cc * Real.exp (-(c / (2 * ε))) ≤ ε / 8 := by
  refine ⟨min 1 (c ^ 2 / (64 * Cc + 1)), lt_min zero_lt_one (by positivity),
    min_le_left _ _, fun ε hε hε0 => ?_⟩
  have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε0 (min_le_left _ _))
  have hε2 : ε < c ^ 2 / (64 * Cc + 1) := lt_of_lt_of_le hε0 (min_le_right _ _)
  have hden : 0 < 64 * Cc + 1 := by linarith
  have hbound : Real.exp (-(c / (2 * ε))) ≤ 2 * (2 * ε / c) ^ 2 := by
    have hsc : 0 < 2 * ε / c := by positivity
    have hkey : -(c / (2 * ε)) = -(1 / (2 * ε / c)) := by
      field_simp
    rw [hkey]
    have := DiplomP6x.exp_neg_inv_le_factorial_mul 2 (2 * ε / c) hsc
    simpa [Nat.factorial] using this
  have hmul : Cc * (2 * (2 * ε / c) ^ 2) ≤ ε / 8 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have h1 : ε * (64 * Cc + 1) < c ^ 2 := (lt_div_iff₀ hden).mp hε2
    have : Cc * (2 * (2 * ε / c) ^ 2) = 8 * Cc * ε ^ 2 / c ^ 2 := by
      field_simp; ring
    rw [this]
    have hmain : 8 * Cc * ε ^ 2 / c ^ 2 ≤ ε / 8 := by
      rw [div_le_iff₀ hc2]
      have h64 : (64 : ℝ) * Cc * ε < c ^ 2 := by
        have h64le : (64 : ℝ) * Cc * ε ≤ ε * (64 * Cc + 1) := by nlinarith [hε.le]
        linarith [h64le, h1]
      have hm := mul_lt_mul_of_pos_right h64 hε
      nlinarith [hm, hε.le, hC.le]
    exact hmain
  calc Cc * Real.exp (-(c / (2 * ε))) ≤ Cc * (2 * (2 * ε / c) ^ 2) :=
        mul_le_mul_of_nonneg_left hbound hC.le
    _ ≤ ε / 8 := hmul
theorem Un2_half_neg (q : Fixed d425 phiM phiP p0 Qm Qp) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
          (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0 < d425.stateLo := by
  obtain ⟨C₀, hC₀, κ, hκ, hQ0⟩ := Q0_tail q
  obtain ⟨C₁, hC₁, k, hk, hQ1⟩ := Q1_tail q
  obtain ⟨δ₁, hδ₁, hδ₁le, hb₁⟩ := exp_small κ C₀ hκ hC₀
  obtain ⟨δ₂, hδ₂, hδ₂le, hb₂⟩ := exp_small k C₁ hk hC₁
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left δ₁ δ₂).trans hδ₁le, fun ε hε hεδ => ?_⟩
  have hε₁ : ε < δ₁ := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε₂ : ε < δ₂ := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hεle1 : ε ≤ 1 := (le_of_lt hεδ).trans ((min_le_left _ _).trans hδ₁le)
  have hξ : xiHalf ε ≤ 0 := xiHalf_nonpos hε
  have hξeq : xiHalf ε = -1 / (2 * ε) := xiHalf_eq hε
  have hκξ : κ * xiHalf ε = -(κ / (2 * ε)) := by rw [hξeq]; ring
  have hξneg : xiHalf ε < 0 := by
    rw [hξeq]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hkξ : k * |xiHalf ε| = k / (2 * ε) := by
    rw [abs_of_neg hξneg, hξeq]
    ring
  have hkabs : -k * |xiHalf ε| = -(k / (2 * ε)) := by
    rw [← hkξ]; ring
  have hQm : Qm (xiHalf ε) 0 ≤ C₀ * Real.exp (-(κ / (2 * ε))) := by
    have h := (abs_le.mp (hQ0 (xiHalf ε) hξ)).2
    rwa [hκξ] at h
  have hY : leftY (layerA d425.Am d425.x0 phiM Qm) (Hm d425 1 phiM Qm)
      (dMinus d425 phiM phiP Qm Qp 1) (xiHalf ε) 0
      ≤ C₁ * Real.exp (-(k / (2 * ε))) := by
    have h := (abs_le.mp (hQ1 (xiHalf ε) hξ)).2
    rwa [hkabs] at h
  have hmulY : ε * leftY (layerA d425.Am d425.x0 phiM Qm) (Hm d425 1 phiM Qm)
      (dMinus d425 phiM phiP Qm Qp 1) (xiHalf ε) 0
      ≤ ε * (C₁ * Real.exp (-(k / (2 * ε)))) :=
    mul_le_mul_of_nonneg_left hY hε.le
  have hb1' := hb₁ ε hε hε₁
  have hb2' := hb₂ ε hε hε₂
  have hst : d425.stateLo = 0 := rfl
  rw [Un2_half_eq q hε, hst, regM_half]
  have hε2le : ε ^ 2 ≤ ε := by nlinarith [hε.le, hεle1]
  nlinarith [hQm, hmulY, hb1', hb2', hε.le, hε2le]
theorem hseg_fails_point (q : Fixed d425 phiM phiP p0 Qm Qp) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ¬ (Set.uIcc
          (Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
              (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0)
          (Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
              (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0
            + ProtoR33.corrTerm d425 phiM phiP Qm Qp 1 ε (-1 / 2) 0)
        ⊆ Set.Icc d425.stateLo d425.stateHi) := by
  obtain ⟨δ, hδ, hδle, hneg⟩ := Un2_half_neg q
  refine ⟨δ, hδ, hδle, fun ε hε hεδ hsub => ?_⟩
  have hcorr : ProtoR33.corrTerm d425 phiM phiP Qm Qp 1 ε (-1 / 2) 0 = 0 := by
    have hgt : ¬ (d425.x0 0 ≤ (-1 / 2 : ℝ)) := by
      have h : d425.x0 0 = 0 := rfl
      rw [h]; norm_num
    rw [ProtoR33.corrTerm]
    simp only [hgt, ite_false]
  have hmem := (hseg_iff_mem d425.stateLo d425.stateHi _ _).mp hsub
  have hgt := hneg ε hε hεδ
  have hst : d425.stateLo = 0 := rfl
  rw [hcorr, add_zero, hst] at hmem
  linarith [hmem.1.1]
theorem no_common_window (q : Fixed d425 phiM phiP p0 Qm Qp) :
    ∀ δ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ¬ (Set.uIcc
          (Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
              (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0)
          (Diplom.Un2 (ubarM d425 phiM 1) (ubarP d425 phiP 1) (QlayM d425 phiM phiP Qm Qp 1)
              (QlayP d425 phiM phiP Qm Qp 1) 1 d425.x0 ε (-1 / 2) 0
            + ProtoR33.corrTerm d425 phiM phiP Qm Qp 1 ε (-1 / 2) 0)
        ⊆ Set.Icc d425.stateLo d425.stateHi) := by
  obtain ⟨δ₀, hδ₀, hδ₀le, hfail⟩ := hseg_fails_point q
  intro δ hδ
  refine ⟨min (δ / 2) (δ₀ / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · refine hfail _ (lt_min (by linarith) (by linarith)) ?_
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
end DiplomPhysical.Pullback.ProtoR68
