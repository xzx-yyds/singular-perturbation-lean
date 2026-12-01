import SingularPerturbation.FirstOrder.Rev94CoeffTaylor

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev95G2Residual
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def V (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ξ t s : ℝ) : ℝ :=
  Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
noncomputable def A0 (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
noncomputable def coeffRem (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (t ξ s : ℝ) : ℝ :=
  P.Ap (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s
    - A0 P φp Qp t ξ - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
noncomputable def G2Rest (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (t ξ s : ℝ) : ℝ :=
  (Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - A0 P φp Qp t ξ * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - coeffRem P φm φp Qm Qp E t ξ s
          * (Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
              - deriv (fun z => Qp z t) ξ))
    - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
        * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    + s * deriv P.x0 t * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    - s ^ 2 * Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
    - s * P.fp (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s
theorem G2_eq_split (t ξ s : ℝ) :
    Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = (Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - A0 P φp Qp t ξ * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        - coeffRem P φm φp Qm Qp E t ξ s
            * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
            * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        + s * deriv P.x0 t * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s ^ 2 * Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * P.fp (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s := by
  unfold Diplom.G2 coeffRem A0 V
  ring
theorem G2_eq_leading (t ξ s : ℝ) :
    Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = - coeffRem P φm φp Qm Qp E t ξ s * deriv (fun z => Qp z t) ξ
        + G2Rest P φm φp Qm Qp E t ξ s := by
  rw [G2_eq_split]
  unfold G2Rest
  ring
theorem Qp_layer (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun z => deriv (fun w => Qp w t) z) ξ
      - A0 P φp Qp t ξ * deriv (fun w => Qp w t) ξ = 0 := by
  have h := (DiplomPhysical.Pullback.A1RightUxixi.Qp_second_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ).deriv
  rw [h]
  unfold A0
  ring
end DiplomPhysical.Pullback.Rev95G2Residual
namespace DiplomPhysical.Pullback.Rev95G2Residual
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable abbrev Yp (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.HalfLineResponse.outwardY
    (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
noncomputable abbrev Vp (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.HalfLineResponse.outwardV
    (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
theorem G2Rest_eq_fluctuation (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (s : ℝ) :
    G2Rest P φm φp Qm Qp E t ξ s
      = (Diplom.Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - deriv (fun z => deriv (fun w => Qp w t) z) ξ
          - A0 P φp Qp t ξ
              * (Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
                  - deriv (fun z => Qp z t) ξ))
        - coeffRem P φm φp Qm Qp E t ξ s
            * (Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
                - deriv (fun z => Qp z t) ξ)
        - s * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
            * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        + s * deriv P.x0 t * Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s ^ 2 * Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - s * P.fp (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s := by
  have h := Qp_layer (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q t hξ
  unfold G2Rest
  linarith [h]
theorem Q1_hasDeriv (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivWithinAt (fun z => Yp P φm φp Qm Qp E z t) (Vp P φm φp Qm Qp E ξ t)
      (Ici 0) ξ := by
  have m := physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  exact (m.plus.spatial t ξ hξ.le).1
theorem Q1_layer (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivWithinAt (fun z => Vp P φm φp Qm Qp E z t)
      (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t * Yp P φm φp Qm Qp E ξ t
        + layerA P.Ap P.x0 φp Qp ξ t * Vp P φm φp Qm Qp E ξ t
        + Hp P E φp Qp ξ t) (Ici 0) ξ := by
  have m := physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  exact (m.plus.spatial t ξ hξ.le).2
theorem coeffRem_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        |coeffRem P φm φp Qm Qp E t ξ s| ≤ C * (s * (1 + ξ)) ^ 2 := by
  obtain ⟨C, hC, ε₀, hε₀, hε₀E, hb⟩ := DiplomPhysical.Pullback.Rev94CoeffTaylor.coeff_taylor_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨C, hC, ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have h := hb t ε ξ s hε hεε hξ hX hs hse
  simpa only [coeffRem, A0, V] using h
end DiplomPhysical.Pullback.Rev95G2Residual
namespace DiplomPhysical.Pullback.Rev95G2Residual
open DiplomPhysical.Pullback.Rev93
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
structure G2RemainingBounds (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) : Prop where
  coeff_tail : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |coeffRem P φm φp Qm Qp E t ξ s
        * (Diplom.Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
            - deriv (fun z => Qp z t) ξ)| ≤ C * (s * (1 + ξ)) ^ 2
  outer_hessian : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)| ≤ C
  outer_slope : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |deriv (fun x => φp x t) (P.x0 t + s * ξ)| ≤ C
  reaction : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |P.fp (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s| ≤ C
  spatial_correction : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |s ^ 2 * deriv (fun x => deriv (fun y => regP P φp E y t) x) (P.x0 t + s * ξ)|
      ≤ C * s ^ 2
  time : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |s ^ 2 * Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s|
      ≤ C * s ^ 2
set_option maxHeartbeats 4000000 in
theorem reaction_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        |P.fp (V P φm φp Qm Qp E ξ t s) (P.x0 t + s * ξ) t s| ≤ C := by
  obtain ⟨C, hC, bC⟩ := ProtoR42.coeff_bound (A := P.fp) (l := P.stateLo) (r := P.stateHi)
    (E := E) (T := P.T) (D := rightClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.rightClosed_isClosed i) (ProtoR42.rightClosed_shift i)
    (ProtoR42.rightClosed_sub_box i) (i.hfp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pfp
  obtain ⟨ε₀, hε₀, hε₀E, hseg⟩ := segment_in_box (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨C, hC, ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have hεE : ε ≤ E := hεε.trans hε₀E
  have hz : Zs P φm φp Qm Qp E t ξ s ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    have := hseg t ε ξ s hε hεε hξ hX hs hse (1 : ℝ) ⟨by norm_num, le_rfl⟩
    simpa only [Zs_eq_add, one_smul] using this
  obtain ⟨⟨hy, hxD⟩, hsI⟩ := hz
  have h := bC (P.x0 t + s * ξ) t hxD (V P φm φp Qm Qp E ξ t s) hy s hsI
  simpa only [V, full, Zs] using h
end DiplomPhysical.Pullback.Rev95G2Residual
