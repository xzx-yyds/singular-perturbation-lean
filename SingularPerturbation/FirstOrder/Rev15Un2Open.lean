import SingularPerturbation.FirstOrder.Rev15Window

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem add_of_abs_le {U c lo hi ρ : ℝ} (hlo : lo ≤ U) (hhi : U ≤ hi) (hc : |c| ≤ ρ) :
    lo - ρ ≤ U + c ∧ U + c ≤ hi + ρ := by
  have h := abs_le.mp hc
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem un2_window_open_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ r : ℝ, 0 < r → r ≤ ε₀ →
      ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x ∈ Ioo (-1 : ℝ) (P.x0 t),
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, δ, hδ, ρ₀, hρ₀, hboth⟩ := combined_constants (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨R, hR0, hRb⟩ := regM_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  obtain ⟨C, hC, hCb⟩ := Q1_uniform_bound_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  set K : ℝ := R + C with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hpos2 : (0:ℝ) < 2 * (K + 1) := by linarith
  have hεpos : 0 < min E (min (δ / M) (ρ₀ / (2 * (K + 1)))) :=
    lt_min i.hE (lt_min (div_pos hδ hM) (div_pos hρ₀ hpos2))
  refine ⟨min E (min (δ / M) (ρ₀ / (2 * (K + 1)))), hεpos, ρ₀ / 2, by linarith,
    min_le_left _ _, ?_⟩
  intro r hr hr0 t ht x hxopen
  have hr1 : r ≤ δ / M := hr0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2 : r ≤ ρ₀ / (2 * (K + 1)) := hr0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrM : r * M ≤ δ := by rw [le_div_iff₀ hM] at hr1; linarith
  have hrK : r * K ≤ ρ₀ / 2 := by
    have hpos : (0:ℝ) < 2 * (K + 1) := by positivity
    rw [le_div_iff₀ hpos] at hr2
    nlinarith [hr2, hK0]
  have hxlt : x < P.x0 t := hxopen.2
  have hξl : (x - P.x0 t) / r ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hr.le
    linarith

  have hcov_raw := coverage_left (P := P) t hM hr le_rfl hrM hξl
  have hnorm : P.x0 t + r * ((x - P.x0 t) / r) - P.x0 t = x - P.x0 t := by
    rw [mul_div_cancel₀ _ hr.ne']; ring
  have hcov : (x - P.x0 t) / r ≤ -M ∨ |x - P.x0 t| ≤ δ := by
    rcases hcov_raw with h | h
    · exact Or.inl h
    · right
      rwa [hnorm] at h

  have hmem := (hboth t ht).1 x ⟨hxopen.1.le, hxlt.le⟩ ((x - P.x0 t) / r) hξl hcov

  have hexp := Un2_eq_branch_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (E := E) hr (x := x) (t := t) hxlt
  rw [hexp]

  have hR' := hRb t x ⟨hxopen.1, hxlt⟩
  have hC' : |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
      ((x - P.x0 t) / r) t| ≤ C := hCb t ((x - P.x0 t) / r) hξl
  have hcorr : |r * (regM P φm E x t + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / r) t)| ≤ ρ₀ / 2 := by
    rw [abs_mul, abs_of_pos hr]
    have h1 : |regM P φm E x t + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / r) t| ≤ K := by
      have hab := abs_add_le (regM P φm E x t) (leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / r) t)
      rw [hK]; linarith
    calc r * |regM P φm E x t + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / r) t| ≤ r * K :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ ρ₀ / 2 := hrK

  set U0 : ℝ := φm x t + Qm ((x - P.x0 t) / r) t with hU0
  set c : ℝ := r * (regM P φm E x t + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
    (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / r) t) with hc
  have hlo : P.stateLo + ρ₀ ≤ U0 := by rw [hU0]; exact hmem.1
  have hhi : U0 ≤ P.stateHi - ρ₀ := by rw [hU0]; exact hmem.2
  have hcc : |c| ≤ ρ₀ / 2 := by rw [hc]; exact hcorr
  have h2 := add_of_abs_le hlo hhi hcc
  constructor
  · linarith [h2.1]
  · linarith [h2.2]
end DiplomPhysical.Pullback.Rev15
