import SingularPerturbation.FirstOrder.A1RightSlope
import SingularPerturbation.FirstOrder.R37FullUn2

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1RightSlope
open DiplomPhysical.Pullback.A1UxiLimit
open DiplomPhysical.Pullback.A1UxixiLimit
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.A1RightUxi
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_eq_Un2_comp_right {s ξ' t : ℝ} (hs : 0 < s) (hξ' : 0 < ξ') :
    UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ' t s
      = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ') t := by
  have hlt : ¬ (P.x0 t + s * ξ' < P.x0 t) := by
    have : 0 < s * ξ' := mul_pos hs hξ'
    linarith
  have harg : (P.x0 t + s * ξ' - P.x0 t) / s = ξ' := by
    rw [add_sub_cancel_left]
    field_simp
  simp only [Diplom.Un2, hlt, ite_false]
  rw [Diplom.PaperUint_apply _ _ _ _ (ne_of_gt hs), harg]
theorem UxiR_eq_smul_deriv_Un2 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : 0 < ξ)
    (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = s * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t)
          (P.x0 t + s * ξ) := by
  unfold Uxi
  have heq : (fun ξ' => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ' t s)
      =ᶠ[𝓝 ξ] (fun ξ' => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s (P.x0 t + s * ξ') t) := by
    filter_upwards [Ioi_mem_nhds hξ] with ξ' hξ'
    exact UintFun_eq_Un2_comp_right (P := P) (φm := φm) (φp := φp) (Qm := Qm)
      (Qp := Qp) (E := E) (s := s) (ξ' := ξ') (t := t) hs hξ'
  rw [heq.deriv_eq]
  have hG : DifferentiableAt ℝ (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t) (P.x0 t + s * ξ) :=
    (Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hs hx).differentiableAt
  have hinner' : HasDerivAt (fun ξ' : ℝ => P.x0 t + s * ξ') s ξ :=
    path_hasDerivAt P t s ξ
  have hchain := hG.hasDerivAt.comp ξ hinner'
  change deriv ((fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t)
        ∘ (fun ξ' : ℝ => P.x0 t + s * ξ')) ξ
      = s * deriv (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 s x t) (P.x0 t + s * ξ)
  rw [hchain.deriv]
  ring
theorem UxiR_zero (t ξ : ℝ) :
    Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = deriv (fun z => Qp z t) ξ := by
  unfold Uxi
  have h : (fun ξ' => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ' t 0)
      = fun ξ' => φp (P.x0 t) t + Qp ξ' t := by
    funext ξ'
    rw [UintFun_zero]
    rfl
  rw [h, deriv_const_add]
theorem midRatioR_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ M ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(RegularData.source P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (P.x0 t + s * ξ, t)
          - RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (P.x0 t + s * ξ, t)
              * regP P φp E (P.x0 t + s * ξ) t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := GR_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, ?_⟩
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨-, hx⟩ := hs
  have hmem : (P.x0 t + s * ξ - 1) / (P.x0 t - 1) ∈ spatialInterval :=
    (chartR_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hbound := hM ((P.x0 t + s * ξ - 1) / (P.x0 t - 1)) hmem t
  have hchart := chartR_regRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx
  rw [hchart]
  linarith [abs_nonneg (-(FR P φp ((P.x0 t + s * ξ - 1) / (P.x0 t - 1)) t
    / AR P φp ((P.x0 t + s * ξ - 1) / (P.x0 t - 1)) t))]
theorem midTermR_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => s * ((RegularData.source P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (P.x0 t + s * ξ, t)
        - RegularData.weightW P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (P.x0 t + s * ξ, t)
            * regP P φp E (P.x0 t + s * ξ) t)
        / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := midRatioR_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ
  exact tendsto_smul_of_abs_le hM
@[reducible] noncomputable def pathB_R (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ)
    (t : ℝ) (s : ℝ) : ℝ → ℝ :=
  fun ξ' => s * ((RegularData.source P.Ap P.fp
        (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (P.x0 t + s * ξ', t)
      - RegularData.weightW P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (P.x0 t + s * ξ', t) * regP P φp E (P.x0 t + s * ξ') t)
      / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ', t))
@[reducible] noncomputable def pathL_R (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ)
    (E : ℝ) (t : ℝ) : ℝ → ℝ :=
  fun ξ' => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ' t
@[reducible] noncomputable def pathA_R (P : EquationData) (φp : ℝ → ℝ → ℝ)
    (t : ℝ) (s : ℝ) : ℝ → ℝ :=
  fun ξ' => -P.fp (φp (P.x0 t + s * ξ') t) (P.x0 t + s * ξ') t 0
    / P.Ap (φp (P.x0 t + s * ξ') t) (P.x0 t + s * ξ') t 0
theorem UxiR_diff_quot_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ s : ℝ} (hs : 0 < s) (hξ : 0 < ξ)
    (hx : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s
      = -P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        + s * ((RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (P.x0 t + s * ξ, t)
            - RegularData.weightW P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (P.x0 t + s * ξ, t) * regP P φp E (P.x0 t + s * ξ) t)
            / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t))
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t := by
  have h1 := UxiR_eq_smul_deriv_Un2 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hs hξ hx
  rw [h1]
  have hR := (Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := s) hs (x := P.x0 t + s * ξ) (t := t) hx).deriv
  rw [hR]
  rw [UxiR_zero (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξ]
  have hξeq : (P.x0 t + s * ξ - P.x0 t) / s = ξ := by
    rw [show P.x0 t + s * ξ - P.x0 t = s * ξ from by ring]
    field_simp
  rw [hξeq]
  set F : ℝ := P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
    / P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 with hF
  set R : ℝ := (RegularData.source P.Ap P.fp
        (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp) (P.x0 t + s * ξ, t)
      - RegularData.weightW P.Ap P.fp
          (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) (P.x0 t + s * ξ, t) * regP P φp E (P.x0 t + s * ξ) t)
      / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t) with hRdef
  set L : ℝ := outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
    ξ t with hL
  field_simp
  ring
theorem UxiR_diff_quot_tendsto (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
            (dPlus P φm φp Qm Qp E) ξ t)) := by
  have hfirst := firstTermRight_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hmid := midTermR_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hsum : Tendsto (fun s : ℝ =>
        -P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        + s * ((RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (P.x0 t + s * ξ, t)
            - RegularData.weightW P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (P.x0 t + s * ξ, t) * regP P φp E (P.x0 t + s * ξ) t)
            / RegularData.weightA P.Ap (Function.uncurry φp) (P.x0 t + s * ξ, t))
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t)) := by
    simpa using (hfirst.add hmid).add
      (tendsto_const_nhds : Tendsto
        (fun _ : ℝ => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (dPlus P φm φp Qm Qp E) ξ t) (𝓝[>] (0 : ℝ)) (𝓝 (outwardV
            (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t)))
  refine hsum.congr' ?_
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  exact (UxiR_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q t hs0 hξ hx).symm
theorem UxiR_hasDerivWithinAt_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ ∀ δ' : ℝ, δ' ≤ δ →
      HasDerivWithinAt
        (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ') 0 := by
  have hj := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t
  have hYV : deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ
      = outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (dPlus P φm φp Qm Qp E) ξ t :=
    ((hj ξ (Set.mem_Ici.mpr hξ.le)).1.hasDerivAt (Ici_mem_nhds hξ)).deriv
  have hlim := UxiR_diff_quot_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hlim' : Tendsto (fun s : ℝ =>
        (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ)) := by
    rw [hYV]
    exact hlim
  refine ⟨min E 1, lt_min i.hE one_pos, min_le_left _ _, ?_⟩
  intro δ' hδ'
  exact hasDerivWithinAt_Icc_zero_of_tendsto hlim'
theorem window_UxiR_jet_and_range (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δu, hδu, hδuE, hjet⟩ := UxiR_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := right_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  set δ : ℝ := min (δu / 2) δr with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) hδr
  have hδle_half : δ ≤ δu / 2 := min_le_left _ _
  have hδlt : δ < δu := lt_of_le_of_lt hδle_half (by linarith)
  have hδler : δ ≤ δr := min_le_right _ _
  have hδE : δ ≤ E := hδler.trans hδrE
  refine ⟨δ, hδpos, hδE, fun s hs => hrange s ⟨hs.1, hs.2.trans hδler⟩, ?_⟩
  exact hjet δ hδlt.le
end DiplomPhysical.Pullback.A1RightUxi
