import SingularPerturbation.FirstOrder.Rev15UniformMargin

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR52
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.Rev15
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem p0_uniform_margin (i : Inputs P φm φp p₀ E) (hsm : StrictSideMargin P φm φp) :
    ∃ η > 0, ∀ t, P.stateLo + η ≤ p₀ t ∧ p₀ t ≤ P.stateHi - η := by
  obtain ⟨η, hη, hleft, hright⟩ := uniform_margin_traces (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hsm
  refine ⟨η, hη, ?_⟩
  intro t
  have hx0L : P.x0 t ∈ Icc (-1 : ℝ) (P.x0 t) :=
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hx0R : P.x0 t ∈ Icc (P.x0 t) 1 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have h1 := hleft t (P.x0 t) hx0L
  have h2 := hright t (P.x0 t) hx0R
  have hp := i.tr.in_interval t
  constructor <;> linarith [h1.1, h2.2, hp.1, hp.2]
theorem regSolM_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ C ≥ 0, ∀ s ∈ spatialInterval, ∀ t, |regSolM P φm E s t| ≤ C := by
  have hab := ProtoR7Phys.left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  have hcont : ContinuousOn (Function.uncurry (fun s t => regSolM P φm E s t)) strip := by
    have h := (ProtoR7.variation_c1 (α := ProtoR7Phys.alphaL P E φm)
      (β := ProtoR7Phys.betaL P E φm) 0 hab.1 hab.2).continuousOn
    refine h.congr ?_
    intro p _
    exact regSolM_eq_variation P φm E p.1 p.2
  exact phase_bound (F := fun s t => regSolM P φm E s t) i.h.geometry.period_pos hcont
    (fun s hs => regSolM_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i s hs)
theorem regM_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ R ≥ 0, ∀ t, ∀ x ∈ Ioo (-1 : ℝ) (P.x0 t), |regM P φm E x t| ≤ R := by
  obtain ⟨C, hC, hb⟩ := regSolM_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  refine ⟨C, hC, ?_⟩
  intro t x hx
  have hd : (0:ℝ) < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hs : (x - (-1)) / (P.x0 t - (-1)) ∈ spatialInterval := by
    refine ⟨div_nonneg (by linarith [hx.1]) hd.le, ?_⟩
    rw [div_le_one hd]; linarith [hx.2]
  rw [regM_eq_regSolM]
  exact hb _ hs t
theorem regSolP_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ C ≥ 0, ∀ s ∈ spatialInterval, ∀ t, |regSolP P φp E s t| ≤ C := by
  have hab := ProtoR7Phys.right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  have hcont : ContinuousOn (Function.uncurry (fun s t => regSolP P φp E s t)) strip := by
    have h := (ProtoR7.variation_c1 (α := ProtoR7Phys.alphaR P E φp)
      (β := ProtoR7Phys.betaR P E φp) 0 hab.1 hab.2).continuousOn
    refine h.congr ?_
    intro p _
    exact regSolP_eq_variation P φp E p.1 p.2
  exact phase_bound (F := fun s t => regSolP P φp E s t) i.h.geometry.period_pos hcont
    (fun s hs => ProtoR39.regSolP_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i s hs)
theorem regP_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ R ≥ 0, ∀ t, ∀ x ∈ Ioo (P.x0 t) 1, |regP P φp E x t| ≤ R := by
  obtain ⟨C, hC, hb⟩ := regSolP_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  refine ⟨C, hC, ?_⟩
  intro t x hx
  have hd : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  have hs : (x - 1) / (P.x0 t - 1) ∈ spatialInterval := by
    refine ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hd.le, ?_⟩
    rw [div_le_one_of_neg hd]; linarith [hx.1]
  rw [regP_eq_regSolP]
  exact hb _ hs t
theorem Q1_uniform_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t, ∀ ξ : ℝ, ξ ≤ 0 → |QlayM P φm φp Qm Qp E 1 ξ t| ≤ C := by
  obtain ⟨C, hC, k, hk, hdec⟩ :=
    (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q).decay
  refine ⟨C, hC, fun t ξ hξ => ?_⟩
  have h := (hdec t ξ).1 hξ
  have h3 : C * Real.exp (-k * |ξ|) ≤ C := by
    have hexp : Real.exp (-k * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [abs_nonneg ξ, hk]
    calc C * Real.exp (-k * |ξ|) ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC.le
      _ = C := mul_one C
  have h1 : |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
      ≤ |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
        + |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t| :=
    le_add_of_nonneg_right (abs_nonneg _)
  exact le_trans h1 (le_trans h h3)
theorem Q1_uniform_bound_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t, ∀ ξ : ℝ, 0 ≤ ξ → |QlayP P φm φp Qm Qp E 1 ξ t| ≤ C := by
  obtain ⟨C, hC, k, hk, hdec⟩ :=
    (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q).decay
  refine ⟨C, hC, fun t ξ hξ => ?_⟩
  have h := (hdec t ξ).2 hξ
  have h3 : C * Real.exp (-k * |ξ|) ≤ C := by
    have hexp : Real.exp (-k * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [abs_nonneg ξ, hk]
    calc C * Real.exp (-k * |ξ|) ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC.le
      _ = C := mul_one C
  have h1 : |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
      ≤ |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
        + |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t| :=
    le_add_of_nonneg_right (abs_nonneg _)
  exact le_trans h1 (le_trans h h3)
end DiplomPhysical.Pullback.Rev15
