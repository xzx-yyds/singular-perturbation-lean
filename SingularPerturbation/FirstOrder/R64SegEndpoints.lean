import SingularPerturbation.FirstOrder.R63BoundFinal

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
namespace DiplomPhysical.Pullback.ProtoR64
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hseg_iff_mem (lo hi a b : ℝ) :
    Set.uIcc a b ⊆ Set.Icc lo hi ↔ a ∈ Set.Icc lo hi ∧ b ∈ Set.Icc lo hi :=
  ⟨fun h => ⟨h Set.left_mem_uIcc, h Set.right_mem_uIcc⟩, fun h => Set.uIcc_subset_Icc h.1 h.2⟩
theorem hseg_of_margin {lo hi δ a b : ℝ} (ha : a ∈ Set.Icc (lo + δ) (hi - δ))
    (hb : |b - a| ≤ δ) : Set.uIcc a b ⊆ Set.Icc lo hi := by
  have h := abs_le.mp hb
  refine Set.uIcc_subset_Icc ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [ha.1, h.1], by linarith [ha.2, h.2]⟩
theorem hseg_corrected_of_buffer (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε →
      (∀ x t : ℝ, Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        ∈ Set.Icc (P.stateLo + B * ε ^ 2) (P.stateHi - B * ε ^ 2)) →
      ∀ x t : ℝ,
        Set.uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) ⊆ Set.Icc P.stateLo P.stateHi := by
  obtain ⟨B, hB, hb⟩ := Un2corr_sub_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨B, hB, fun ε hε hbuf x t => ?_⟩
  have heq := Un2corr_eq (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) ε x t
  rw [← heq]
  exact hseg_of_margin (hbuf x t) (hb ε hε x t)
theorem um_mem_state (i : Inputs P φm φp p₀ E) (t : ℝ) :
    P.um t ∈ Set.Icc P.stateLo P.stateHi := by
  have hm : ((-1 : ℝ), t) ∈ leftClosed P.x0 :=
    ⟨le_rfl, by linarith [(i.h.geometry.interface_inside t).1]⟩
  have h := i.h.range_m ((-1 : ℝ), t) hm
  simpa only [i.h.boundary_m t] using h
theorem up_mem_state (i : Inputs P φm φp p₀ E) (t : ℝ) :
    P.up t ∈ Set.Icc P.stateLo P.stateHi := by
  have hp : ((1 : ℝ), t) ∈ rightClosed P.x0 :=
    ⟨by linarith [(i.h.geometry.interface_inside t).2], le_rfl⟩
  have h := i.h.range_p ((1 : ℝ), t) hp
  simpa only [i.h.boundary_p t] using h
theorem p0_mem_state_strict (i : Inputs P φm φp p₀ E) (t : ℝ) :
    P.stateLo < p₀ t ∧ p₀ t < P.stateHi := by
  have hi := i.tr.in_interval t
  have hm : ((P.x0 t), t) ∈ leftClosed P.x0 :=
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hp : ((P.x0 t), t) ∈ rightClosed P.x0 :=
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  exact ⟨lt_of_le_of_lt (i.h.range_m ((P.x0 t), t) hm).1 hi.1,
    lt_of_lt_of_le hi.2 (i.h.range_p ((P.x0 t), t) hp).2⟩
theorem Un2corr_end_mem_slack (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ εs > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < εs → ∀ t : ℝ,
      Un2corr P φm φp Qm Qp E ε (-1) t
        ∈ Set.Icc (P.stateLo - C * ε ^ 2) (P.stateHi + C * ε ^ 2) ∧
      Un2corr P φm φp Qm Qp E ε 1 t
        ∈ Set.Icc (P.stateLo - C * ε ^ 2) (P.stateHi + C * ε ^ 2) := by
  obtain ⟨εs, hεs, C, hC, hend⟩ := Un2corr_end_tails (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨εs, hεs, C, hC, fun ε hε hεs t => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, _⟩ := hend ε hε hεs t
    obtain ⟨hlo, hhi⟩ := um_mem_state (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i t
    have hle := abs_le.mp h1
    have hs : 0 ≤ C * ε ^ 2 := by positivity
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  · obtain ⟨_, h2⟩ := hend ε hε hεs t
    obtain ⟨hlo, hhi⟩ := up_mem_state (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i t
    have hle := abs_le.mp h2
    have hs : 0 ≤ C * ε ^ 2 := by positivity
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
theorem corrTerm_left_end (i : Inputs P φm φp p₀ E) (ε t : ℝ) :
    corrTerm P φm φp Qm Qp E ε (-1) t = 0 := by
  have hgt : ¬ (P.x0 t ≤ -1) := by linarith [(i.h.geometry.interface_inside t).1]
  rw [corrTerm]
  simp only [hgt, ite_false]
theorem corrTerm_interface {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {E : ℝ}
    (ε t : ℝ) : corrTerm P φm φp Qm Qp E ε (P.x0 t) t = 0 := by
  rw [corrTerm]
  simp only [le_refl, ite_true, sub_self, zero_div]
  rw [jumpKiller_zero, mul_zero, neg_zero]
theorem hseg_left_end_iff (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    (ε t : ℝ) :
    (Set.uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t)
        (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t
          + corrTerm P φm φp Qm Qp E ε (-1) t) ⊆ Set.Icc P.stateLo P.stateHi)
      ↔ (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t ∈ Set.Icc P.stateLo P.stateHi) := by
  rw [corrTerm_left_end (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i ε t, add_zero, hseg_iff_mem]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
theorem hseg_interface_iff (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    (Set.uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t)
        (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
          + corrTerm P φm φp Qm Qp E ε (P.x0 t) t) ⊆ Set.Icc P.stateLo P.stateHi)
      ↔ (p₀ t + ε * physicalLevel P E φm φp Qm Qp t ∈ Set.Icc P.stateLo P.stateHi) := by
  have hval : Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t :=
    Un2_interface (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q ε t
  rw [corrTerm_interface (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) ε t, add_zero, hseg_iff_mem, hval]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
theorem not_hseg_of_upper_touch {lo hi b : ℝ} (hb : hi < b) :
    ¬ (Set.uIcc hi b ⊆ Set.Icc lo hi) := by
  intro h
  have hm := (hseg_iff_mem lo hi hi b).mp h
  linarith [hm.2.2]
theorem not_hseg_of_lower_touch {lo hi b : ℝ} (hb : b < lo) :
    ¬ (Set.uIcc lo b ⊆ Set.Icc lo hi) := by
  intro h
  have hm := (hseg_iff_mem lo hi lo b).mp h
  linarith [hm.2.1]
theorem closed_mem_not_imp_hseg :
    ¬ ∀ (lo hi a b : ℝ), a ∈ Set.Icc lo hi → Set.uIcc a b ⊆ Set.Icc lo hi := by
  intro H
  have h := H 0 1 1 2 (by norm_num)
  have h2 : (2 : ℝ) ∈ Set.uIcc (1 : ℝ) 2 := Set.right_mem_uIcc
  have := h h2
  norm_num at this
theorem touch_any_small_perturbation {lo hi δ : ℝ} (hδ : 0 < δ) :
    ¬ (Set.uIcc hi (hi + δ) ⊆ Set.Icc lo hi) :=
  not_hseg_of_upper_touch (by linarith)
end DiplomPhysical.Pullback.ProtoR64
