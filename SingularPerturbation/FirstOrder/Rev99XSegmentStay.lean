import SingularPerturbation.FirstOrder.Rev15AllT
import SingularPerturbation.FirstOrder.Rev15Assemble
import SingularPerturbation.FirstOrder.Rev98JcCompare

set_option autoImplicit false
open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23 DiplomPhysical.Pullback.LayerSourceJet
namespace DiplomPhysical.Pullback.Rev99XSegmentStay
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem XSegmentStay_true (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 < s → s ≤ ε → s ≤ ε₀ →
      (∀ r ∈ Icc (Qp ξ t) 0, φp (P.x0 t + s * ξ) t + r ∈ Icc P.stateLo P.stateHi) ∧
      (∀ r ∈ Icc (Qp ξ t) 0, φp (P.x0 t) t + r ∈ Icc P.stateLo P.stateHi) := by
  obtain ⟨M, hM, δ, hδ, ρ, hρ, hfn⟩ := DiplomPhysical.Pullback.Rev15.far_near_all_t_right
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨min E (δ / M), lt_min i.hE (div_pos hδ hM), min_le_left _ _,
    fun t ε ξ s hε hξ hX hs hse hs0 => ?_⟩
  have hsM : s * M ≤ δ := by
    have hsδ : s ≤ δ / M := hs0.trans (min_le_right _ _)
    rw [le_div_iff₀ hM] at hsδ
    linarith
  have hXmem : P.x0 t + s * ξ ∈ Icc (P.x0 t) 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    constructor <;> [nlinarith [mul_pos hs hξ]; linarith]
  have hcov : M ≤ ξ ∨ |(P.x0 t + s * ξ) - P.x0 t| ≤ δ :=
    DiplomPhysical.Pullback.Rev15.coverage_right P t (s := s) (ε := s) hM hs le_rfl hsM hξ.le
  have hXmargin := hfn t (P.x0 t + s * ξ) hXmem ξ hξ.le hcov
  have hamargin := hfn t (P.x0 t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩ ξ hξ.le
    (Or.inr (by simp only [sub_self, abs_zero]; exact hδ.le))
  have hQneg : Qp ξ t < 0 := ((q.R t).amplitude ξ hξ.le).2
  have hp : φp (P.x0 t + s * ξ) t ∈ Icc P.stateLo P.stateHi := i.h.range_p (P.x0 t + s * ξ, t) hXmem
  have he : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  constructor
  · intro r hr
    have hθ0 : 0 ≤ r / Qp ξ t := div_nonneg_of_nonpos hr.2 hQneg.le
    have hθ1 : r / Qp ξ t ≤ 1 := by
      rw [div_le_iff_of_neg hQneg]
      linarith [hr.1]
    let θ : ℝ := r / Qp ξ t
    have ht : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
    have hconv : Convex ℝ (Icc P.stateLo P.stateHi) := convex_Icc P.stateLo P.stateHi
    have hpq : φp (P.x0 t + s * ξ) t + Qp ξ t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hXmargin.1], by linarith [hXmargin.2]⟩
    have hmem := hconv.add_smul_mem hp hpq ht
    convert hmem using 2
    simp only [θ, smul_eq_mul]
    rw [div_mul_cancel₀ r hQneg.ne]
  · intro r hr
    have hθ0 : 0 ≤ r / Qp ξ t := div_nonneg_of_nonpos hr.2 hQneg.le
    have hθ1 : r / Qp ξ t ≤ 1 := by
      rw [div_le_iff_of_neg hQneg]
      linarith [hr.1]
    let θ : ℝ := r / Qp ξ t
    have ht : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
    have hconv : Convex ℝ (Icc P.stateLo P.stateHi) := convex_Icc P.stateLo P.stateHi
    have hpq : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hamargin.1], by linarith [hamargin.2]⟩
    have hmem := hconv.add_smul_mem he hpq ht
    convert hmem using 2
    simp only [θ, smul_eq_mul]
    rw [div_mul_cancel₀ r hQneg.ne]
end DiplomPhysical.Pullback.Rev99XSegmentStay
namespace DiplomPhysical.Pullback.Rev99XSegmentStay
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem fixed_t_slice_membership {t X a r θ : ℝ} (hXmem : X ∈ Icc (P.x0 t) 1) (ha : a = P.x0 t)
    (hp : φp X t + r ∈ Icc P.stateLo P.stateHi)
    (he : φp a t + r ∈ Icc P.stateLo P.stateHi)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E) :
    (((1 - θ) * (φp X t + r) + θ * (φp a t + r), (1 - θ) * X + θ * a, t), 0)
      ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
  have hXa : a ≤ X := by rw [ha]; exact hXmem.1
  have hX1 : X ≤ 1 := hXmem.2
  have hstate : P.stateLo ≤ (1 - θ) * (φp X t + r) + θ * (φp a t + r) ∧
      (1 - θ) * (φp X t + r) + θ * (φp a t + r) ≤ P.stateHi := by
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have h2 : 0 ≤ θ := hθ.1
    constructor
    · have := mul_le_mul_of_nonneg_left hp.1 h1
      have := mul_le_mul_of_nonneg_left he.1 h2
      nlinarith
    · have := mul_le_mul_of_nonneg_left hp.2 h1
      have := mul_le_mul_of_nonneg_left he.2 h2
      nlinarith
  have hx : P.x0 t ≤ (1 - θ) * X + θ * a ∧ (1 - θ) * X + θ * a ≤ 1 := by
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have h2 : 0 ≤ θ := hθ.1
    constructor
    · rw [← ha]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr hXa), hθ.1, hXa]
    · have : (1 - θ) * X + θ * a ≤ (1 - θ) * 1 + θ * 1 := by
        have hXle : X ≤ 1 := hX1
        have hale : a ≤ 1 := le_trans hXa hX1
        nlinarith [mul_le_mul_of_nonneg_left hXle h1, mul_le_mul_of_nonneg_left hale h2]
      nlinarith
  exact ⟨⟨hstate, hx⟩, ⟨le_rfl, hE⟩⟩
end DiplomPhysical.Pullback.Rev99XSegmentStay
