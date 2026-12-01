import SingularPerturbation.FirstOrder.NextBlockTarget
import SingularPerturbation.FirstOrder.R63BoundFinal
import SingularPerturbation.FirstOrder.R64SegEndpoints
import SingularPerturbation.FirstOrder.Rev125BothSidesResidual

set_option autoImplicit false
open Set Diplom
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
namespace DiplomPhysical.Pullback.Rev126CorrCenter
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable abbrev Un2Pkg (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (ε x t : ℝ) : ℝ :=
  Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
set_option maxHeartbeats 4000000 in
theorem Un2Pkg_closed_margin (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ εm > 0, ∃ ρm > 0, εm ≤ E ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εm → ∀ t : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1,
        P.stateLo + ρm ≤ Un2Pkg P φm φp Qm Qp E ε x t ∧
        Un2Pkg P φm φp Qm Qp E ε x t ≤ P.stateHi - ρm := by
  obtain ⟨η, hη, hL, hR⟩ := DiplomPhysical.Pullback.Rev15.uniform_margin_traces
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hsm
  obtain ⟨εA, hεA, ρA, hρA, hεAE, hAllT⟩ := DiplomPhysical.Pullback.Rev15.un2_window_all_t_both
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨ε24, hε24, C24, hC24, h24⟩ := ProtoR24.Un2_end_tails
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Pp, hPp, hPpB⟩ := ProtoR18.physLevel_abs_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q

  have hposC : (0:ℝ) < 2 * (C24 + 1) := by positivity
  have hposP : (0:ℝ) < 2 * (Pp + 1) := by positivity
  set εm : ℝ := min (min (1:ℝ) (min (ε24 / 2) εA)) (min (η / (2 * (C24 + 1))) (η / (2 * (Pp + 1))))
    with hεm
  have hεm_pos : 0 < εm := by
    rw [hεm]
    refine lt_min (lt_min zero_lt_one (lt_min (by linarith) hεA)) (lt_min ?_ ?_)
    · exact div_pos hη hposC
    · exact div_pos hη hposP
  have hεm_le_E : εm ≤ E :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hεAE)))
  refine ⟨εm, hεm_pos, min ρA (η / 2), lt_min hρA (by linarith), hεm_le_E, ?_⟩
  intro ε hε hεε t x hx

  have hε_le_1 : ε ≤ 1 := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_ε24 : ε ≤ ε24 / 2 :=
    hεε.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_lt_ε24 : ε < ε24 := by linarith [hε24]
  have hε_le_εA : ε ≤ εA :=
    hεε.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεC : ε ≤ η / (2 * (C24 + 1)) :=
    hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεP : ε ≤ η / (2 * (Pp + 1)) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))

  have htail : C24 * ε ^ 2 ≤ η / 2 := by
    have h1 : ε * (2 * (C24 + 1)) ≤ η := (le_div_iff₀ hposC).mp hεC
    have h2 : C24 * ε ≤ η / 2 := by nlinarith
    nlinarith [sq_nonneg ε, hε.le, h2, mul_nonneg hC24.le hε.le]
  have hlev : ε * |physicalLevel P E φm φp Qm Qp t| ≤ η / 2 := by
    have h1 : ε * (2 * (Pp + 1)) ≤ η := (le_div_iff₀ hposP).mp hεP
    have h2 : ε * Pp ≤ η / 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hPpB t) hε.le).trans h2

  have hp0_lo : P.stateLo + η ≤ p₀ t := by
    have hmem : P.x0 t ∈ Icc (-1 : ℝ) (P.x0 t) :=
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    have h1 := (hL t (P.x0 t) hmem).1
    have h2 := (i.tr.in_interval t).1
    linarith
  have hp0_hi : p₀ t ≤ P.stateHi - η := by
    have hmem : P.x0 t ∈ Icc (P.x0 t) (1 : ℝ) :=
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    have h1 := (hR t (P.x0 t) hmem).2
    have h2 := (i.tr.in_interval t).2
    linarith

  have hend_left : P.stateLo + η / 2 ≤ Un2Pkg P φm φp Qm Qp E ε (-1) t ∧
      Un2Pkg P φm φp Qm Qp E ε (-1) t ≤ P.stateHi - η / 2 := by
    obtain ⟨h1, h2⟩ := (h24 ε hε hε_lt_ε24 t)
    have hum : φm (-1) t = P.um t := i.h.boundary_m t
    have hmem : (-1 : ℝ) ∈ Icc (-1 : ℝ) (P.x0 t) :=
      ⟨le_rfl, (i.h.geometry.interface_inside t).1.le⟩
    obtain ⟨hlo, hhi⟩ := hL t (-1) hmem
    rw [hum] at hlo hhi
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    constructor <;> linarith
  have hend_right : P.stateLo + η / 2 ≤ Un2Pkg P φm φp Qm Qp E ε 1 t ∧
      Un2Pkg P φm φp Qm Qp E ε 1 t ≤ P.stateHi - η / 2 := by
    obtain ⟨h1, h2⟩ := (h24 ε hε hε_lt_ε24 t)
    have hup : φp 1 t = P.up t := i.h.boundary_p t
    have hmem : (1 : ℝ) ∈ Icc (P.x0 t) (1 : ℝ) :=
      ⟨(i.h.geometry.interface_inside t).2.le, le_rfl⟩
    obtain ⟨hlo, hhi⟩ := hR t 1 hmem
    rw [hup] at hlo hhi
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    constructor <;> linarith
  have hiface : P.stateLo + η / 2 ≤ Un2Pkg P φm φp Qm Qp E ε (P.x0 t) t ∧
      Un2Pkg P φm φp Qm Qp E ε (P.x0 t) t ≤ P.stateHi - η / 2 := by
    have h : Un2Pkg P φm φp Qm Qp E ε (P.x0 t) t
        = p₀ t + ε * physicalLevel P E φm φp Qm Qp t :=
      ProtoR23.Un2_interface (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q ε t
    have hcorr : |ε * physicalLevel P E φm φp Qm Qp t| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos hε]
      exact hlev
    have hb := abs_le.mp hcorr
    rw [h]
    constructor <;> linarith [hb.1, hb.2]

  rcases eq_or_ne x (-1) with hxm | hxm
  · subst hxm
    have := hend_left
    exact ⟨by linarith [min_le_right ρA (η / 2), this.1],
      by linarith [min_le_right ρA (η / 2), this.2]⟩
  · rcases eq_or_ne x 1 with hxp | hxp
    · subst hxp
      have := hend_right
      exact ⟨by linarith [min_le_right ρA (η / 2), this.1],
        by linarith [min_le_right ρA (η / 2), this.2]⟩
    · rcases eq_or_ne x (P.x0 t) with hxi | hxi
      · subst hxi
        have := hiface
        exact ⟨by linarith [min_le_right ρA (η / 2), this.1],
          by linarith [min_le_right ρA (η / 2), this.2]⟩
      ·
        have hmem : x ∈ Ioo (-1 : ℝ) (P.x0 t) ∨ x ∈ Ioo (P.x0 t) (1 : ℝ) := by
          rcases lt_or_gt_of_ne hxi with hlt | hgt
          · exact Or.inl ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm), hlt⟩
          · exact Or.inr ⟨hgt, lt_of_le_of_ne hx.2 hxp⟩
        have h := hAllT t ε hε hε_le_εA x hmem
        exact ⟨by linarith [min_le_left ρA (η / 2), h.1],
          by linarith [min_le_left ρA (η / 2), h.2]⟩
set_option maxHeartbeats 16000000 in
theorem corrected_center_uniform_package
    {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    Rev125ReviewPlan.CorrectedCenterTarget P φm φp p₀ Qm Qp E := by
  obtain ⟨εm, hεm, ρm, hρm, hεmE, hmargin⟩ := Un2Pkg_closed_margin (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨B, hB, hBsub⟩ := ProtoR31.Un2corr_sub_le (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨εs31, hεs31, C31, hC31, h31⟩ := ProtoR31.Un2corr_end_tails (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C63, hC63, h63⟩ := ProtoR63.res_bound_final (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨ε125, hε125, -, C125, hC125, h125⟩ :=
    Rev125BothSidesResidual.both_sides_residual_uniform_bound (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  have hposB : (0:ℝ) < 2 * (B + 1) := by positivity

  set ε₁ : ℝ := min (min εm (min (εs31 / 2) ε125)) (min 1 (ρm / (2 * (B + 1)))) with hε₁def
  have hε₁pos : 0 < ε₁ := by
    rw [hε₁def]
    refine lt_min (lt_min hεm (lt_min (by linarith) hε125)) (lt_min zero_lt_one ?_)
    exact div_pos hρm hposB
  set ε₀ : ℝ := min ε₁ (min 1 E / 2) with hε₀def
  have hminE : 0 < min (1:ℝ) E := lt_min zero_lt_one i.hE
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀def]; exact lt_min hε₁pos (by linarith)
  have hε₀lt : ε₀ < min (1:ℝ) E := by
    have : ε₀ ≤ min (1:ℝ) E / 2 := by rw [hε₀def]; exact min_le_right _ _
    linarith
  unfold Rev125ReviewPlan.CorrectedCenterTarget
  dsimp only
  refine ⟨ε₀, hε₀pos, hε₀lt, ρm / 2, by linarith, B, hB, C31 + C63 + C125, by positivity, ?_⟩
  intro ε hε hεε

  have hεε' : ε ≤ min ε₁ (min (1:ℝ) E / 2) := by rw [hε₀def] at hεε; exact hεε
  have hε_le_ε₁ : ε ≤ ε₁ := hεε'.trans (min_le_left _ _)
  have hε_le_minE : ε ≤ min (1:ℝ) E / 2 := hεε'.trans (min_le_right _ _)

  have hε₁a : ε₁ ≤ min εm (min (εs31 / 2) ε125) := by
    rw [hε₁def]; exact min_le_left _ _
  have hε₁b : ε₁ ≤ min 1 (ρm / (2 * (B + 1))) := by
    rw [hε₁def]; exact min_le_right _ _
  have hε₁a1 : min εm (min (εs31 / 2) ε125) ≤ εm := min_le_left _ _
  have hε₁a2 : min εm (min (εs31 / 2) ε125) ≤ min (εs31 / 2) ε125 := min_le_right _ _
  have hε₁a21 : min (εs31 / 2) ε125 ≤ εs31 / 2 := min_le_left _ _
  have hε₁a22 : min (εs31 / 2) ε125 ≤ ε125 := min_le_right _ _
  have hε₁b1 : min 1 (ρm / (2 * (B + 1))) ≤ 1 := min_le_left _ _
  have hε₁b2 : min 1 (ρm / (2 * (B + 1))) ≤ ρm / (2 * (B + 1)) := min_le_right _ _
  have hε_le_εm : ε ≤ εm := hε_le_ε₁.trans (hε₁a.trans hε₁a1)
  have hε_le_εs31half : ε ≤ εs31 / 2 := hε_le_ε₁.trans (hε₁a.trans (hε₁a2.trans hε₁a21))
  have hε_lt_εs31 : ε < εs31 := by linarith
  have hε_le_ε125 : ε ≤ ε125 := hε_le_ε₁.trans (hε₁a.trans (hε₁a2.trans hε₁a22))
  have hε_le_Bwin : ε ≤ ρm / (2 * (B + 1)) := hε_le_ε₁.trans (hε₁b.trans hε₁b2)
  have hmin_le_one : min (1:ℝ) E ≤ 1 := min_le_left _ _
  have hε_le_1 : ε ≤ 1 := by linarith [hminE, hmin_le_one, hε_le_minE]
  have hε_lt_1 : ε < 1 := by linarith [hminE, hmin_le_one, hε_le_minE]
  have hε_lt_E : ε < E := by linarith [min_le_right (1:ℝ) E, hε_le_minE, i.hE]
  have hεB : B * ε ^ 2 ≤ ρm / 2 := by
    have h1 : ε * (2 * (B + 1)) ≤ ρm := (le_div_iff₀ hposB).mp hε_le_Bwin
    have h2 : B * ε ≤ ρm / 2 := by nlinarith
    have h3 : B * ε ^ 2 ≤ B * ε := by
      nlinarith [hB.le, hε.le, hε_le_1, mul_nonneg (mul_nonneg hB.le hε.le)
        (sub_nonneg.mpr hε_le_1)]
    linarith

  have hmarg : ∀ x t : ℝ, x ∈ Icc (-1:ℝ) 1 →
      P.stateLo + ρm ≤ Un2Pkg P φm φp Qm Qp E ε x t ∧
      Un2Pkg P φm φp Qm Qp E ε x t ≤ P.stateHi - ρm :=
    fun x t hx => hmargin ε hε hε_le_εm t x hx
  have hgap : ∀ x t : ℝ,
      |ProtoR30.Un2corr P φm φp Qm Qp E ε x t - Un2Pkg P φm φp Qm Qp E ε x t|
        ≤ B * ε ^ 2 := fun x t => hBsub ε hε x t
  have hVlo : ∀ x t : ℝ, x ∈ Icc (-1:ℝ) 1 →
      P.stateLo + ρm / 2 ≤ ProtoR30.Un2corr P φm φp Qm Qp E ε x t := by
    intro x t hx
    have h1 := (hmarg x t hx).1
    have h2 := (abs_le.mp (hgap x t)).1
    linarith
  have hVhi : ∀ x t : ℝ, x ∈ Icc (-1:ℝ) 1 →
      ProtoR30.Un2corr P φm φp Qm Qp E ε x t ≤ P.stateHi - ρm / 2 := by
    intro x t hx
    have h1 := (hmarg x t hx).2
    have h2 := (abs_le.mp (hgap x t)).2
    linarith
  have hsegp : ∀ x t : ℝ, x ∈ Icc (-1:ℝ) 1 →
      Set.uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
        (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + ProtoR33.corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi := by
    intro x t hx
    rw [ProtoR64.hseg_iff_mem]
    have h1 := hmarg x t hx
    have h2 : Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + ProtoR33.corrTerm P φm φp Qm Qp E ε x t
        = ProtoR30.Un2corr P φm φp Qm Qp E ε x t :=
      (ProtoR33.Un2corr_eq (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (E := E) ε x t).symm
    rw [h2]
    exact ⟨⟨by linarith [h1.1, hρm], by linarith [h1.2, hρm]⟩,
      ⟨by linarith [hVlo x t hx], by linarith [hVhi x t hx]⟩⟩
  refine ⟨?_, ?_, ?_⟩
  ·
    intro t x hx
    refine ⟨?_, hgap x t⟩
    have h1 := hmarg x t hx
    refine Set.uIcc_subset_Icc ⟨by linarith [h1.1], by linarith [h1.2]⟩
      ⟨by linarith [hVlo x t hx], by linarith [hVhi x t hx]⟩
  ·
    intro t
    constructor
    · intro x hx
      have hxI : x ∈ Icc (-1:ℝ) 1 :=
        ⟨hx.1.le, hx.2.le.trans (i.h.geometry.interface_inside t).2.le⟩
      have hdiff := (h63 ε hε hε_lt_1 hε_lt_E t).1 x hx (hsegp x t hxI)
      have hU125 := (h125 ε hε hε_le_ε125 t).1 x hx
      have hsplit : Diplom.ResidualSide P.Am P.fm
            (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
          = (Diplom.ResidualSide P.Am P.fm
              (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
            - Diplom.ResidualSide P.Am P.fm
              (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t)
          + Diplom.ResidualSide P.Am P.fm
              (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t := by ring
      rw [hsplit]
      calc |(Diplom.ResidualSide P.Am P.fm
                (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
              - Diplom.ResidualSide P.Am P.fm
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t)
            + Diplom.ResidualSide P.Am P.fm
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t|
          ≤ |Diplom.ResidualSide P.Am P.fm
                (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
              - Diplom.ResidualSide P.Am P.fm
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t|
            + |Diplom.ResidualSide P.Am P.fm
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t| := abs_add_le _ _
        _ ≤ C63 * ε + C125 * ε := add_le_add hdiff hU125
        _ ≤ (C31 + C63 + C125) * ε := by nlinarith [hε.le]
    · intro x hx
      have hxI : x ∈ Icc (-1:ℝ) 1 :=
        ⟨(i.h.geometry.interface_inside t).1.le.trans hx.1.le, hx.2.le⟩
      have hdiff := (h63 ε hε hε_lt_1 hε_lt_E t).2 x hx (hsegp x t hxI)
      have hU125 := (h125 ε hε hε_le_ε125 t).2 x hx
      have hsplit : Diplom.ResidualSide P.Ap P.fp
            (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
          = (Diplom.ResidualSide P.Ap P.fp
              (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
            - Diplom.ResidualSide P.Ap P.fp
              (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t)
          + Diplom.ResidualSide P.Ap P.fp
              (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t := by ring
      rw [hsplit]
      calc |(Diplom.ResidualSide P.Ap P.fp
                (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
              - Diplom.ResidualSide P.Ap P.fp
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t)
            + Diplom.ResidualSide P.Ap P.fp
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t|
          ≤ |Diplom.ResidualSide P.Ap P.fp
                (fun x t e => ProtoR30.Un2corr P φm φp Qm Qp E e x t) ε x t
              - Diplom.ResidualSide P.Ap P.fp
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t|
            + |Diplom.ResidualSide P.Ap P.fp
                (fun x t e => Un2Pkg P φm φp Qm Qp E e x t) ε x t| := abs_add_le _ _
        _ ≤ C63 * ε + C125 * ε := add_le_add hdiff hU125
        _ ≤ (C31 + C63 + C125) * ε := by nlinarith [hε.le]
  ·
    intro t
    obtain ⟨hendm, hendp⟩ := h31 ε hε hε_lt_εs31 t
    have hendm' : |ProtoR30.Un2corr P φm φp Qm Qp E ε (-1) t - P.um t|
        ≤ (C31 + C63 + C125) * ε ^ 2 :=
      hendm.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε))
    have hendp' : |ProtoR30.Un2corr P φm φp Qm Qp E ε 1 t - P.up t|
        ≤ (C31 + C63 + C125) * ε ^ 2 :=
      hendp.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε))
    exact ⟨hendm', hendp',
      ProtoR30.Un2corr_interface (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q hε t,
      ProtoR30.Un2corr_hasDerivWithinAt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q hε t,
      ProtoR30.Un2corr_hasDerivWithinAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q hε t⟩
end DiplomPhysical.Pullback.Rev126CorrCenter
