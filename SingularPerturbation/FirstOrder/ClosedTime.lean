import SingularPerturbation.FirstOrder.A1Fterm2
import SingularPerturbation.FirstOrder.P2

open Set Filter Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.LayerSourceJet
namespace DiplomPhysical.Pullback.Ut2Probe
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem sqUt2_left_zero (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E ξ t : ℝ) :
    (0:ℝ)^2 * Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0 = 0 := by simp
theorem sqUt2_left_closed (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) (δ : ℝ) :
    HasDerivWithinAt (fun s : ℝ => s^2 * Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      0 (Icc 0 δ) 0 := by
  let T := Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t
  have h : ContinuousWithinAt (fun s : ℝ => s*T s) (Ioi 0) 0 := by
    change Tendsto _ (𝓝[>] 0) (𝓝 (0*T 0))
    rw [zero_mul]
    exact sUt2_left_tendsto_zero i q t hξ
  have hc : ContinuousWithinAt (fun s : ℝ => s*T s) (Icc 0 δ) 0 := h.insert.mono (by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with he | hlt
    · exact Or.inl he.symm
    · exact Or.inr hlt)
  simpa only [pow_two, mul_assoc, zero_mul, T] using A1Fterm2.hasDerivWithinAt_mul_of_continuousWithinAt hc
theorem common_window_sqUt2_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0:ℝ) δ, (P.x0 t+s*ξ,t) ∈ leftClosed P.x0 ∧
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt (fun s => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t + QlayM P φm φp Qm Qp E 1 ξ t) (Icc 0 δ) 0 ∧
      (0:ℝ)^2 * Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0 = 0 ∧
      HasDerivWithinAt (fun s : ℝ => s^2 * Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        0 (Icc 0 δ) 0 := by
  obtain ⟨δ, hδ, hE, hrange, hjet⟩ := A1Combined.window_jet_and_range i q i.hE t hξ
  exact ⟨δ, hδ, hE, hrange, hjet, sqUt2_left_zero .., sqUt2_left_closed i q t hξ δ⟩
end DiplomPhysical.Pullback.Ut2Probe
