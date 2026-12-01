import SingularPerturbation.FirstOrder.A1RightG2
import SingularPerturbation.FirstOrder.A1UxixiG2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1UxiZero
open DiplomPhysical.Pullback.A1UxixiLimit
open DiplomPhysical.Pullback.A1UxixiG2
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1RightUxi
open DiplomPhysical.Pullback.A1RightUxixi
open DiplomPhysical.Pullback.A1RightG2
namespace DiplomPhysical.Pullback.A1G2Zero
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem nhdsWithin_Ioi_eq_Ioc {δ : ℝ} (hδ : 0 < δ) :
    𝓝[Ioc (0 : ℝ) δ] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
  have h0 : Iic δ ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds hδ
  have h1 : Iic δ ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := nhdsWithin_le_nhds h0
  have h := nhdsWithin_inter_of_mem (a := (0 : ℝ)) (s := Iic δ) (t := Ioi (0 : ℝ)) h1
  rw [show Ioc (0 : ℝ) δ = Iic δ ∩ Ioi (0 : ℝ) from by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩]
  exact h
theorem Icc_diff_singleton_eq_Ioc (δ : ℝ) :
    Icc (0 : ℝ) δ \ {0} = Ioc (0 : ℝ) δ := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨lt_of_le_of_ne h1 (Ne.symm h3), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2⟩, ne_of_gt h1⟩
theorem G2_zero_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0 = 0 := by
  have hQ2 := (Qm_second_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ).deriv
  unfold G2
  rw [DiplomPhysical.Pullback.A1UxiZero.Uxixi_zero (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) t ξ,
    DiplomPhysical.Pullback.A1UxiZero.Uxi_zero (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) t ξ,
    UintFun_zero_val (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ,
    hQ2]
  ring_nf
theorem G2_zero_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0 = 0 := by
  have hQ2 := (Qp_second_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ).deriv
  unfold G2
  rw [DiplomPhysical.Pullback.A1RightUxixi.UxixiR_zero (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) t ξ,
    DiplomPhysical.Pullback.A1RightUxi.UxiR_zero (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) t ξ,
    UintFun_zero_val_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E)
      i q t ξ,
    hQ2]
  ring_nf
theorem G2_div_tendsto_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun ε : ℝ => G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨δ, hδ, -, hderiv⟩ := left_G2_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).mp hderiv
  rw [Icc_diff_singleton_eq_Ioc δ, nhdsWithin_Ioi_eq_Ioc hδ] at hslope
  refine hslope.congr' ?_
  filter_upwards with ε
  show _root_.slope (G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t) 0 ε
    = G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε / ε
  simp only [_root_.slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul,
    G2_zero_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ]
theorem G2_div_tendsto_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun ε : ℝ => G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨δ, hδ, -, hderiv⟩ := right_G2_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).mp hderiv
  rw [Icc_diff_singleton_eq_Ioc δ, nhdsWithin_Ioi_eq_Ioc hδ] at hslope
  refine hslope.congr' ?_
  filter_upwards with ε
  show _root_.slope (G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t) 0 ε
    = G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε / ε
  simp only [_root_.slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul,
    G2_zero_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ]
theorem G2_div_tendsto_left_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      Tendsto (fun ε : ℝ => G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1
        P.x0 ξ t ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨δ, hδ, hδE, hrange, -⟩ := left_G2_window_with_range (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  exact ⟨δ, hδ, hδE, hrange, G2_div_tendsto_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ⟩
theorem G2_div_tendsto_right_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      Tendsto (fun ε : ℝ => G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1
        P.x0 ξ t ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨δg, hδg, hδgE, -⟩ := right_G2_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := right_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨min δg δr, lt_min hδg hδr, (min_le_left _ _).trans hδgE, ?_,
    G2_div_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q t hξ⟩
  intro s hs
  exact hrange s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
end DiplomPhysical.Pullback.A1G2Zero
