import SingularPerturbation.FirstOrder.R30JumpKiller

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
namespace DiplomPhysical.Pullback.ProtoR31
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 8000000 in
theorem Un2corr_sub_le (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε → ∀ x t,
      |Un2corr P φm φp Qm Qp E ε x t
        - Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t| ≤ B * ε ^ 2 := by
  obtain ⟨B, hB, hb⟩ := corr_uniform (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨B, hB, fun ε hε x t => ?_⟩
  have h : Un2corr P φm φp Qm Qp E ε x t
      - Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
      = (if P.x0 t ≤ x then
          -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0) := by
    simp only [Un2corr]
    ring
  rw [h]
  exact hb ε hε x t
set_option maxHeartbeats 8000000 in
theorem Un2corr_end_tails (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ εs > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < εs → ∀ t,
      |Un2corr P φm φp Qm Qp E ε (-1) t - P.um t| ≤ C * ε ^ 2 ∧
      |Un2corr P φm φp Qm Qp E ε 1 t - P.up t| ≤ C * ε ^ 2 := by
  obtain ⟨εs, hεs, C24, hC24, h24⟩ := ProtoR24.Un2_end_tails (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨B, hB, hb⟩ := corr_uniform (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨εs, hεs, C24 + B, by positivity, fun ε hε hεs t => ?_⟩
  have h24' := h24 ε hε hεs t
  have hle1 : P.x0 t ≤ 1 := (i.h.geometry.interface_inside t).2.le
  have hgtm : ¬ (P.x0 t ≤ -1) := by linarith [(i.h.geometry.interface_inside t).1]
  constructor
  ·
    have hleft : Un2corr P φm φp Qm Qp E ε (-1) t
        = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t := by
      simp only [Un2corr, hgtm, ite_false, add_zero]
    rw [hleft]
    calc |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (-1) t - P.um t|
        ≤ C24 * ε ^ 2 := h24'.1
      _ ≤ (C24 + B) * ε ^ 2 := by nlinarith [sq_nonneg ε, hB.le]
  ·
    have hright : Un2corr P φm φp Qm Qp E ε 1 t
        = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t
          + (-(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((1 - P.x0 t) / ε))) := by
      simp only [Un2corr, hle1, ite_true]
    have hb' : |(if P.x0 t ≤ 1 then
          -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((1 - P.x0 t) / ε)) else 0)|
        ≤ B * ε ^ 2 := hb ε hε 1 t
    rw [hright]
    calc |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t
          + (-(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((1 - P.x0 t) / ε))) - P.up t|
        = |(Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t - P.up t)
            + (-(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((1 - P.x0 t) / ε)))| := by
          ring_nf
      _ ≤ |Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε 1 t - P.up t|
            + |-(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((1 - P.x0 t) / ε))| :=
          abs_add_le _ _
      _ ≤ C24 * ε ^ 2 + B * ε ^ 2 := by
          refine add_le_add h24'.2 ?_
          simpa only [abs_neg, hle1, ite_true] using hb'
      _ = (C24 + B) * ε ^ 2 := by ring
end DiplomPhysical.Pullback.ProtoR31
