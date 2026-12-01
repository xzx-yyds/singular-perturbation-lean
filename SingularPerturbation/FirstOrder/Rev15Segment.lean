import SingularPerturbation.FirstOrder.Rev15AllT

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem segment_mem_left (i : Inputs P φm φp p₀ E) {t ε ξ s : ℝ} (hε : 0 < ε)
    (hs : 0 ≤ s) (hse : s ≤ ε) (hx : P.x0 t + ε * ξ ∈ Ioo (-1 : ℝ) (P.x0 t)) :
    P.x0 t + s * ξ ≤ P.x0 t ∧ -1 < P.x0 t + s * ξ := by
  have hξ : ξ < 0 := by
    have := hx.2; nlinarith
  have hkey : P.x0 t + s * ξ
      = (1 - s / ε) * P.x0 t + (s / ε) * (P.x0 t + ε * ξ) := by
    field_simp
    ring
  have h1 : 0 ≤ s / ε := div_nonneg hs hε.le
  have h2 : s / ε ≤ 1 := by
    rw [div_le_one hε]; exact hse
  have hge := (i.h.geometry.interface_inside t).1
  constructor
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hξ.le]
  · nlinarith [hkey, h1, h2, hx.1, hge]
theorem segment_mem_right (i : Inputs P φm φp p₀ E) {t ε ξ s : ℝ} (hε : 0 < ε)
    (hs : 0 ≤ s) (hse : s ≤ ε) (hx : P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1) :
    P.x0 t ≤ P.x0 t + s * ξ ∧ P.x0 t + s * ξ < 1 := by
  have hξ : 0 < ξ := by
    have := hx.1; nlinarith
  have hkey : P.x0 t + s * ξ
      = (1 - s / ε) * P.x0 t + (s / ε) * (P.x0 t + ε * ξ) := by
    field_simp
    ring
  have h1 : 0 ≤ s / ε := div_nonneg hs hε.le
  have h2 : s / ε ≤ 1 := by
    rw [div_le_one hε]; exact hse
  have hle := (i.h.geometry.interface_inside t).2
  constructor
  · nlinarith [mul_nonneg hs hξ.le]
  · nlinarith [hkey, h1, h2, hx.2, hle]
theorem segment_window_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ ξ : ℝ, P.x0 t + ε * ξ ∈ Ioo (-1 : ℝ) (P.x0 t) →
      ∀ s : ℝ, 0 < s → s ≤ ε →
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s
            (P.x0 t + s * ξ) t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ) t ≤ P.stateHi - ρ := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, hwin⟩ := un2_window_all_t_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, ρ, hρ, hε₀E, ?_⟩
  intro t ε hε hεε ξ hx s hs hse
  have hmem := segment_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i hε hs.le hse hx
  have hstrict : P.x0 t + s * ξ < P.x0 t := by
    have hξ : ξ < 0 := by have := hx.2; nlinarith
    nlinarith [mul_neg_of_pos_of_neg hs hξ]
  exact hwin s hs (hse.trans hεε) t (P.x0 t + s * ξ) (Set.mem_Ioo.mpr ⟨hmem.2, hstrict⟩)
theorem segment_window_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ ξ : ℝ, P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1 →
      ∀ s : ℝ, 0 < s → s ≤ ε →
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s
            (P.x0 t + s * ξ) t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ) t ≤ P.stateHi - ρ := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, hwin⟩ := un2_window_all_t_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, ρ, hρ, hε₀E, ?_⟩
  intro t ε hε hεε ξ hx s hs hse
  have hmem := segment_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i hε hs.le hse hx
  have hstrict : P.x0 t < P.x0 t + s * ξ := by
    have hξ : 0 < ξ := by have := hx.1; nlinarith
    nlinarith [mul_pos hs hξ]
  exact hwin s hs (hse.trans hεε) t (P.x0 t + s * ξ)
    (Set.mem_Ioo.mpr ⟨hstrict, hmem.2⟩)
end DiplomPhysical.Pullback.Rev15
