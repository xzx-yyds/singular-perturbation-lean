import SingularPerturbation.FirstOrder.R68Sign

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR64
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstJet
namespace DiplomPhysical.Pullback.A1Loc
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem k1V0_mem_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ)
    {ξ : ℝ} (hξ : ξ < 0) :
    P.stateLo < φm (P.x0 t) t + Qm ξ t ∧ φm (P.x0 t) t + Qm ξ t < P.stateHi := by
  obtain ⟨hQpos, hQle⟩ := (q.L t).amplitude ξ hξ.le
  have hm : ((P.x0 t), t) ∈ leftClosed P.x0 :=
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  obtain ⟨hlo, -⟩ := i.h.range_m ((P.x0 t), t) hm
  obtain ⟨-, hp0⟩ := p0_mem_state_strict (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  exact ⟨by linarith, by linarith⟩
theorem left_side_mem (i : Inputs P φm φp p₀ E) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ∀ s ∈ Icc (0 : ℝ) δ, P.x0 t + s * ξ ∈ Icc (-1) (P.x0 t) := by
  have hm : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
  set c : ℝ := (P.x0 t + 1) / (2 * (-ξ)) with hc
  have hneg : 0 < -ξ := by linarith
  have hpos : 0 < P.x0 t + 1 := by linarith
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨min E c, lt_min hE hcpos, min_le_left _ _, fun s hs => ⟨?_, ?_⟩⟩
  ·
    have hsle : s ≤ c := hs.2.trans (min_le_right _ _)
    have : s * ξ ≥ c * ξ := by nlinarith [hs.1, hsle, hξ]
    have hcval : c * ξ = -(P.x0 t + 1) / 2 := by
      rw [hc]
      field_simp [hξ.ne]
    linarith [this, hcval]
  ·
    have hsnn : 0 ≤ s := hs.1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hsnn hξ.le]
theorem UintFun_zero_val (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp) (t : ℝ)
    (ξ : ℝ) :
    UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = φm (P.x0 t) t + Qm ξ t := by
  rw [UintFun_zero, ubarM, QlayM]
theorem left_interface_slope (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivWithinAt (fun x => φm x t) (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
      (Icc (-1) (P.x0 t)) (P.x0 t) := by
  have hAm1 : ContDiffOn ℝ 1 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)) :=
    i.hAm.of_le (by norm_num)
  have hfm1 : ContDiffOn ℝ 1 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0)) :=
    i.hfm.of_le (by norm_num)
  refine left_trace_slope (P := P) (φm := φm) (φp := φp) i.h ?_ ?_ t
  · exact sliceC1_of_data i.hE.le hAm1
  · exact sliceC1_of_data i.hE.le hfm1
end DiplomPhysical.Pullback.A1Loc
