import SingularPerturbation.FirstOrder.R68Sign

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR64
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ProtoR25
namespace DiplomPhysical.Pullback.A1P1
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem path_tendsto_left (_i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝[<] (P.x0 t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hlin : Tendsto (fun s : ℝ => s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ξ)) :=
      (tendsto_id.mul_const ξ).mono_left nhdsWithin_le_nhds
    have := hlin.const_add (P.x0 t)
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    have hneg : s * ξ < 0 := mul_neg_of_pos_of_neg hs0 hξ
    exact show P.x0 t + s * ξ < P.x0 t from by linarith
theorem regM_path_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => regM P φm E (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (Vm P E φm t)) :=
  (ProtoR25.regM_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ)
theorem phiM_path_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => φm (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ)) (𝓝 (φm (P.x0 t) t)) :=
  (ProtoR25.phiM_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ)
theorem UintFun_one_expand (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t s : ℝ) :
    UintFun ubar Q 1 x0 ξ t s
      = (ubar 0 (x0 t + s * ξ) t + Q 0 ξ t) + s * (ubar 1 (x0 t + s * ξ) t + Q 1 ξ t) := by
  unfold UintFun
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
end DiplomPhysical.Pullback.A1P1
