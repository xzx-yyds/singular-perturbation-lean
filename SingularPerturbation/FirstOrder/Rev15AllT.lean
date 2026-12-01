import SingularPerturbation.FirstOrder.Rev15AllPhaseRight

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
theorem near_zeroth_all_t_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ δ > 0, ∃ ρ > 0, ∀ t : ℝ, ∀ x : ℝ,
      x ∈ Icc (-1 : ℝ) (P.x0 t) → |x - P.x0 t| ≤ δ → ∀ ξ : ℝ, ξ ≤ 0 →
      P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, hleft, -⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  obtain ⟨δ, hδ, hmod⟩ := phi_variation_all_t_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (η := min η ηp / 2) (by positivity)
  refine ⟨δ, hδ, min η ηp / 2, by positivity, ?_⟩
  intro t x hx hxd ξ hξ
  have hφ := abs_le.mp (hmod t x hx hxd)
  obtain ⟨hQpos, hQle⟩ := (q.L t).amplitude ξ hξ
  have hp := hp0 t
  have hl := hleft t x hx
  have hη'min : min η ηp / 2 ≤ η / 2 := by
    have := min_le_left η ηp; linarith
  have hη'minp : min η ηp / 2 ≤ ηp / 2 := by
    have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hφ.1, hQpos, hl.1, hη'min]
  · nlinarith [hφ.2, hQle, hp.2, hη'minp]
theorem near_zeroth_all_t_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ δ > 0, ∃ ρ > 0, ∀ t : ℝ, ∀ x : ℝ,
      x ∈ Icc (P.x0 t) 1 → |x - P.x0 t| ≤ δ → ∀ ξ : ℝ, 0 ≤ ξ →
      P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ := by
  obtain ⟨η, hη, -, hright⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  obtain ⟨ηp, hηp, hp0⟩ := p0_uniform_margin (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  obtain ⟨δ, hδ, hmod⟩ := phi_variation_all_t_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i (η := min η ηp / 2) (by positivity)
  refine ⟨δ, hδ, min η ηp / 2, by positivity, ?_⟩
  intro t x hx hxd ξ hξ
  have hφ := abs_le.mp (hmod t x hx hxd)
  obtain ⟨hQle, hQneg⟩ := (q.R t).amplitude ξ hξ
  have hp := hp0 t
  have hr := hright t x hx
  have hη'min : min η ηp / 2 ≤ η / 2 := by
    have := min_le_left η ηp; linarith
  have hη'minp : min η ηp / 2 ≤ ηp / 2 := by
    have := min_le_right η ηp; linarith
  constructor
  · nlinarith [hφ.1, hQle, hp.1, hη'minp]
  · nlinarith [hφ.2, hQneg, hr.2, hη'minp]
theorem far_near_all_t_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t : ℝ, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t),
      ∀ ξ : ℝ, ξ ≤ 0 → (ξ ≤ -M ∨ |x - P.x0 t| ≤ δ) →
      P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, ρ₁, hρ₁, hfar⟩ := far_zeroth_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨δ, hδ, ρ₂, hρ₂, hnear⟩ := near_zeroth_all_t_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨M, hM, δ, hδ, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro t x hx ξ hξ hcase
  have hmin1 := min_le_left ρ₁ ρ₂
  have hmin2 := min_le_right ρ₁ ρ₂
  rcases hcase with h | h
  · have := hfar t x hx ξ h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hnear t x hx h ξ hξ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
theorem far_near_all_t_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t : ℝ, ∀ x ∈ Icc (P.x0 t) 1,
      ∀ ξ : ℝ, 0 ≤ ξ → (M ≤ ξ ∨ |x - P.x0 t| ≤ δ) →
      P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, ρ₁, hρ₁, hfar⟩ := far_zeroth_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨δ, hδ, ρ₂, hρ₂, hnear⟩ := near_zeroth_all_t_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨M, hM, δ, hδ, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro t x hx ξ hξ hcase
  have hmin1 := min_le_left ρ₁ ρ₂
  have hmin2 := min_le_right ρ₁ ρ₂
  rcases hcase with h | h
  · have := hfar t x hx ξ h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hnear t x hx h ξ hξ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
theorem combined_constants_all_t (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ M > 0, ∃ δ > 0, ∃ ρ > 0, ∀ t : ℝ,
      (∀ x ∈ Icc (-1 : ℝ) (P.x0 t), ∀ ξ : ℝ, ξ ≤ 0 →
        (ξ ≤ -M ∨ |x - P.x0 t| ≤ δ) →
        P.stateLo + ρ ≤ φm x t + Qm ξ t ∧ φm x t + Qm ξ t ≤ P.stateHi - ρ) ∧
      (∀ x ∈ Icc (P.x0 t) 1, ∀ ξ : ℝ, 0 ≤ ξ →
        (M ≤ ξ ∨ |x - P.x0 t| ≤ δ) →
        P.stateLo + ρ ≤ φp x t + Qp ξ t ∧ φp x t + Qp ξ t ≤ P.stateHi - ρ) := by
  obtain ⟨Ml, hMl, δl, hδl, ρl, hρl, hl⟩ := far_near_all_t_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨Mr, hMr, δr, hδr, ρr, hρr, hr⟩ := far_near_all_t_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨max Ml Mr, lt_of_lt_of_le hMl (le_max_left _ _), min δl δr,
    lt_min hδl hδr, min ρl ρr, lt_min hρl hρr, ?_⟩
  intro t
  constructor
  · intro x hx ξ hξ hcase
    have hδle : min δl δr ≤ δl := min_le_left _ _
    have hMle : Ml ≤ max Ml Mr := le_max_left _ _
    have hcase' : ξ ≤ -Ml ∨ |x - P.x0 t| ≤ δl := by
      rcases hcase with h | h
      · left; linarith [h]
      · right; linarith [h, hδle]
    have h1 := hl t x hx ξ hξ hcase'
    exact ⟨by linarith [h1.1, min_le_left ρl ρr],
      by linarith [h1.2, min_le_left ρl ρr]⟩
  · intro x hx ξ hξ hcase
    have hδle : min δl δr ≤ δr := min_le_right _ _
    have hMre : Mr ≤ max Ml Mr := le_max_right _ _
    have hcase' : Mr ≤ ξ ∨ |x - P.x0 t| ≤ δr := by
      rcases hcase with h | h
      · left; linarith [h]
      · right; linarith [h, hδle]
    have h1 := hr t x hx ξ hξ hcase'
    exact ⟨by linarith [h1.1, min_le_right ρl ρr],
      by linarith [h1.2, min_le_right ρl ρr]⟩
theorem un2_window_all_t_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ r : ℝ, 0 < r → r ≤ ε₀ →
      ∀ t : ℝ, ∀ x ∈ Ioo (-1 : ℝ) (P.x0 t),
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, δ, hδ, ρ₀, hρ₀, hboth⟩ := combined_constants_all_t (P := P) (φm := φm) (φp := φp)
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
  intro r hr hr0 t x hxopen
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

  have hmem := (hboth t).1 x ⟨hxopen.1.le, hxlt.le⟩ ((x - P.x0 t) / r) hξl hcov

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
theorem un2_window_all_t_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ r : ℝ, 0 < r → r ≤ ε₀ →
      ∀ t : ℝ, ∀ x ∈ Ioo (P.x0 t) 1,
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ≤ P.stateHi - ρ := by
  obtain ⟨M, hM, δ, hδ, ρ₀, hρ₀, hboth⟩ := combined_constants_all_t (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨R, hR0, hRb⟩ := regP_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  obtain ⟨C, hC, hCb⟩ := Q1_uniform_bound_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  set K : ℝ := R + C with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hpos2 : (0:ℝ) < 2 * (K + 1) := by linarith
  have hεpos : 0 < min E (min (δ / M) (ρ₀ / (2 * (K + 1)))) :=
    lt_min i.hE (lt_min (div_pos hδ hM) (div_pos hρ₀ hpos2))
  refine ⟨min E (min (δ / M) (ρ₀ / (2 * (K + 1)))), hεpos, ρ₀ / 2, by linarith,
    min_le_left _ _, ?_⟩
  intro r hr hr0 t x hxopen
  have hr1 : r ≤ δ / M := hr0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2 : r ≤ ρ₀ / (2 * (K + 1)) := hr0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrM : r * M ≤ δ := by rw [le_div_iff₀ hM] at hr1; linarith
  have hrK : r * K ≤ ρ₀ / 2 := by
    have hpos : (0:ℝ) < 2 * (K + 1) := by positivity
    rw [le_div_iff₀ hpos] at hr2
    nlinarith [hr2, hK0]
  have hxgt : P.x0 t < x := hxopen.1
  have hξr : (0:ℝ) ≤ (x - P.x0 t) / r := by
    apply div_nonneg _ hr.le
    linarith

  have hcov_raw := coverage_right (P := P) t hM hr le_rfl hrM hξr
  have hnorm : P.x0 t + r * ((x - P.x0 t) / r) - P.x0 t = x - P.x0 t := by
    rw [mul_div_cancel₀ _ hr.ne']; ring
  have hcov : M ≤ (x - P.x0 t) / r ∨ |x - P.x0 t| ≤ δ := by
    rcases hcov_raw with h | h
    · exact Or.inl h
    · right
      rwa [hnorm] at h

  have hmem := (hboth t).2 x ⟨hxgt.le, hxopen.2.le⟩ ((x - P.x0 t) / r) hξr hcov

  have hexp := Un2_eq_branch_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (E := E) hr (x := x) (t := t) hxgt
  rw [hexp]

  have hR' := hRb t x hxopen
  have hC' : |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
      ((x - P.x0 t) / r) t| ≤ C := hCb t ((x - P.x0 t) / r) hξr
  have hcorr : |r * (regP P φp E x t + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / r) t)| ≤ ρ₀ / 2 := by
    rw [abs_mul, abs_of_pos hr]
    have h1 : |regP P φp E x t + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / r) t| ≤ K := by
      have hab := abs_add_le (regP P φp E x t) (outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / r) t)
      rw [hK]; linarith
    calc r * |regP P φp E x t + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / r) t| ≤ r * K :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ ρ₀ / 2 := hrK

  set U0 : ℝ := φp x t + Qp ((x - P.x0 t) / r) t with hU0
  set c : ℝ := r * (regP P φp E x t + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
    (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / r) t) with hc
  have hlo : P.stateLo + ρ₀ ≤ U0 := by rw [hU0]; exact hmem.1
  have hhi : U0 ≤ P.stateHi - ρ₀ := by rw [hU0]; exact hmem.2
  have hcc : |c| ≤ ρ₀ / 2 := by rw [hc]; exact hcorr
  have h2 := add_of_abs_le hlo hhi hcc
  constructor
  · linarith [h2.1]
  · linarith [h2.2]
theorem un2_window_all_t_both (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ∃ ρ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ r : ℝ, 0 < r → r ≤ ε₀ →
      ∀ x : ℝ, (x ∈ Ioo (-1 : ℝ) (P.x0 t) ∨ x ∈ Ioo (P.x0 t) 1) →
        P.stateLo + ρ ≤ Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ∧
          Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 r x t ≤ P.stateHi - ρ := by
  obtain ⟨εl, hεl, ρl, hρl, hεlE, hl⟩ := un2_window_all_t_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εr, hεr, ρr, hρr, hεrE, hr⟩ := un2_window_all_t_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨min εl εr, lt_min hεl hεr, min ρl ρr, lt_min hρl hρr,
    (min_le_left _ _).trans hεlE, ?_⟩
  intro t r hr0 hr0le x hx
  rcases hx with h | h
  · have h1 := hl r hr0 (hr0le.trans (min_le_left _ _)) t x h
    exact ⟨by linarith [h1.1, min_le_left ρl ρr], by linarith [h1.2, min_le_left ρl ρr]⟩
  · have h1 := hr r hr0 (hr0le.trans (min_le_right _ _)) t x h
    exact ⟨by linarith [h1.1, min_le_right ρl ρr], by linarith [h1.2, min_le_right ρl ρr]⟩
end DiplomPhysical.Pullback.Rev15
