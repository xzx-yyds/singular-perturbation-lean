import SingularPerturbation.FirstOrder.Rev15Joint
import SingularPerturbation.FirstOrder.Rev92V1Bound

set_option autoImplicit false
open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev93
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Z0 (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (t ξ : ℝ) : BoxPoint :=
  ((φp (P.x0 t) t + Qp ξ t, P.x0 t, t), 0)
noncomputable def Zs (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t ξ s : ℝ) : BoxPoint :=
  ((Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s,
      P.x0 t + s * ξ, t), s)
noncomputable def dZ (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t ξ s : ℝ) : BoxPoint :=
  ((Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φp (P.x0 t) t + Qp ξ t), s * ξ, 0), s)
theorem Zs_eq_add (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t ξ s : ℝ) :
    Zs P φm φp Qm Qp E t ξ s = Z0 P φp Qp t ξ + dZ P φm φp Qm Qp E t ξ s := by
  ext <;> simp [Zs, Z0, dZ]
theorem direction_decomp (f : BoxPoint → ℝ) (K : Set BoxPoint) (p v : BoxPoint) :
    direction K f v p
      = v.1.1 * direction K f (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) p
      + v.1.2.1 * direction K f (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) p
      + v.1.2.2 * direction K f (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) p
      + v.2 * direction K f (0, 1) p := by
  unfold direction
  have hv : v = v.1.1 • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
      + v.1.2.1 • (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
      + v.1.2.2 • (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
      + v.2 • ((0, 1) : BoxPoint) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
theorem norm_box_le {a b c d C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C)
    (hd : |d| ≤ C) : ‖(((a, b, c), d) : BoxPoint)‖ ≤ C := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (max_le ha (max_le hb hc)) hd
theorem u_increment_and_deltaZ (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B, 1 ≤ B ∧ ∀ t : ℝ, ∀ ξ : ℝ, ∀ ε : ℝ, ∀ s : ℝ,
      0 < ξ → 0 ≤ s → s ≤ ε → ε ≤ E → P.x0 t + ε * ξ < 1 →
      |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)| ≤ B * (s * (1 + ξ)) ∧
      ‖Zs P φm φp Qm Qp E t ξ s - Z0 P φp Qp t ξ‖ ≤ B * (s * (1 + ξ)) := by
  obtain ⟨L, hL0, hLb⟩ := DiplomPhysical.Pullback.Rev89.u_sub_u0_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C₁, hC₁0, hC₁b⟩ := DiplomPhysical.Pullback.Rev92.v1_uniform_bound (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨max (L * (E + 2) + C₁) 1, le_max_right _ _, fun t ξ ε s hξ hs hse hεE hX => ?_⟩
  have hBge : L * (E + 2) + C₁ ≤ max (L * (E + 2) + C₁) 1 := le_max_left _ _
  have hB1 : (1 : ℝ) ≤ max (L * (E + 2) + C₁) 1 := le_max_right _ _

  have hx0 : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
  have hsE : s ≤ E := hse.trans hεE
  have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
  have heξ : ε * ξ < 2 := by linarith [hX, hx0]
  have hw0 : 0 ≤ s * (1 + ξ) := by positivity
  have hwle : s * (1 + ξ) ≤ E + 2 := by nlinarith [hsE, hsξ, heξ]
  have hsq : (s * (1 + ξ)) ^ 2 ≤ (E + 2) * (s * (1 + ξ)) := by
    nlinarith [hw0, hwle]

  have hu := hLb t ξ ε s hξ hs hse hX
  have hv := hC₁b t ξ hξ

  have hinc : |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φp (P.x0 t) t + Qp ξ t)| ≤ (L * (E + 2) + C₁) * (s * (1 + ξ)) := by
    have h2 : s * |DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t|
        ≤ s * (C₁ * (1 + ξ)) := mul_le_mul_of_nonneg_left hv hs
    have h4 : L * (s * (1 + ξ)) ^ 2 ≤ L * ((E + 2) * (s * (1 + ξ))) :=
      mul_le_mul_of_nonneg_left hsq hL0
    calc |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)|
        ≤ L * s ^ 2 * (1 + ξ) ^ 2
            + s * |DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t| := hu
      _ ≤ L * (s * (1 + ξ)) ^ 2 + s * (C₁ * (1 + ξ)) := by
          have h3 : L * s ^ 2 * (1 + ξ) ^ 2 = L * (s * (1 + ξ)) ^ 2 := by ring
          linarith [h2, h3]
      _ = L * (s * (1 + ξ)) ^ 2 + C₁ * (s * (1 + ξ)) := by ring
      _ ≤ L * ((E + 2) * (s * (1 + ξ))) + C₁ * (s * (1 + ξ)) := by linarith [h4]
      _ = (L * (E + 2) + C₁) * (s * (1 + ξ)) := by ring
  have hincB : |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φp (P.x0 t) t + Qp ξ t)| ≤ max (L * (E + 2) + C₁) 1 * (s * (1 + ξ)) :=
    hinc.trans (mul_le_mul_of_nonneg_right hBge hw0)
  refine ⟨hincB, ?_⟩

  have hdiff : Zs P φm φp Qm Qp E t ξ s - Z0 P φp Qp t ξ
      = dZ P φm φp Qm Qp E t ξ s := by
    rw [Zs_eq_add, add_sub_cancel_left]
  have hwB : s * (1 + ξ) ≤ max (L * (E + 2) + C₁) 1 * (s * (1 + ξ)) := by
    nlinarith [hw0, hB1]
  have hs_le : s ≤ max (L * (E + 2) + C₁) 1 * (s * (1 + ξ)) := by
    nlinarith [hs, hξ.le, hwB]
  have hsξ_le : s * ξ ≤ max (L * (E + 2) + C₁) 1 * (s * (1 + ξ)) := by
    nlinarith [hs, hξ.le, hwB]
  rw [hdiff]
  refine norm_box_le hincB ?_ ?_ ?_
  · rwa [abs_of_nonneg (mul_nonneg hs hξ.le)]
  · rw [abs_zero]
    exact mul_nonneg (by linarith) hw0
  · rwa [abs_of_nonneg hs]
theorem segment_in_box (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        ∀ θ ∈ Icc (0 : ℝ) 1,
          Z0 P φp Qp t ξ + θ • dZ P φm φp Qm Qp E t ξ s
            ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, -, hR⟩ := DiplomPhysical.Pullback.Rev15.main_sampling_both
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse θ hθ => ?_⟩
  have hst0 := hR t ε hε hεε ξ hξ hX 0 le_rfl (by linarith)
  rw [DiplomPhysical.Pullback.A1RightBase.UintFun_zero_val_right (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ] at hst0
  have hsts := hR t ε hε hεε ξ hξ hX s hs hse

  have hstate_lo : P.stateLo ≤ φp (P.x0 t) t + Qp ξ t
      + θ * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)) := by
    have h1 : (0 : ℝ) ≤ 1 - θ := by linarith [hθ.2]
    have ha := mul_le_mul_of_nonneg_left hst0.2.1 h1
    have hb := mul_le_mul_of_nonneg_left hsts.2.1 hθ.1
    nlinarith [ha, hb]
  have hstate_hi : φp (P.x0 t) t + Qp ξ t
      + θ * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)) ≤ P.stateHi := by
    have h1 : (0 : ℝ) ≤ 1 - θ := by linarith [hθ.2]
    have ha := mul_le_mul_of_nonneg_left hst0.2.2 h1
    have hb := mul_le_mul_of_nonneg_left hsts.2.2 hθ.1
    nlinarith [ha, hb]

  have hsξ0 : 0 ≤ s * ξ := mul_nonneg hs hξ.le
  have hx_lo : P.x0 t ≤ P.x0 t + θ * (s * ξ) := by
    have := mul_nonneg hθ.1 hsξ0
    linarith
  have hx_hi : P.x0 t + θ * (s * ξ) ≤ 1 := by
    have hstep : θ * (s * ξ) ≤ s * ξ := by
      calc θ * (s * ξ) ≤ 1 * (s * ξ) := mul_le_mul_of_nonneg_right hθ.2 hsξ0
        _ = s * ξ := one_mul _
    linarith [hsts.1.2, hstep]

  have he_lo : (0 : ℝ) ≤ θ * s := mul_nonneg hθ.1 hs
  have he_hi : θ * s ≤ E := by
    have h1 : θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hθ.2 hs
    have h2 : s ≤ E := hse.trans hεε |>.trans hε₀E
    linarith

  have hpt : Z0 P φp Qp t ξ + θ • dZ P φm φp Qm Qp E t ξ s
      = (((φp (P.x0 t) t + Qp ξ t
            + θ * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
                - (φp (P.x0 t) t + Qp ξ t)),
          P.x0 t + θ * (s * ξ), t), θ * s) : BoxPoint) := by
    ext <;> simp [Z0, dZ]
  rw [hpt]
  exact ⟨⟨⟨hstate_lo, hstate_hi⟩, ⟨hx_lo, hx_hi⟩⟩, he_lo, he_hi⟩
noncomputable def au (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
    (φp (P.x0 t) t + Qp ξ t)
noncomputable def ax (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
    (Icc (P.x0 t) 1) (P.x0 t)
noncomputable def ae (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (E t ξ : ℝ) : ℝ :=
  derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0
noncomputable def a1 (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t ξ : ℝ) : ℝ :=
  au P φp Qp t ξ * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t
    + ax P φp Qp t ξ * ξ + ae P φp Qp E t ξ
theorem a1_eq_path_deriv (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t ξ : ℝ) :
    a1 P φm φp Qm Qp E t ξ
      = au P φp Qp t ξ
          * (ξ * LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
              + Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t)
        + ax P φp Qp t ξ * ξ + ae P φp Qp E t ξ := by
  simp only [a1, au, ax, ae, DiplomPhysical.Pullback.Rev89.v1]
  rw [show DiplomPhysical.Pullback.ProtoR23.regP P φp E (P.x0 t) t
      = DiplomPhysical.Pullback.FirstMatch.Vp P E φp t from rfl]
theorem deltaZ_deriv_alignment (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
            (dZ P φm φp Qm Qp E t ξ s) (Z0 P φp Qp t ξ)
          - s * a1 P φm φp Qm Qp E t ξ
          = au P φp Qp t ξ
              * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
                  - (φp (P.x0 t) t + Qp ξ t)
                  - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t) := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, -, hR⟩ := DiplomPhysical.Pullback.Rev15.main_sampling_both
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have hst0 := hR t ε hε hεε ξ hξ hX 0 le_rfl (by linarith)
  rw [DiplomPhysical.Pullback.A1RightBase.UintFun_zero_val_right (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ] at hst0
  have hy : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi :=
    ⟨by linarith [hst0.2.1], by linarith [hst0.2.2]⟩
  have hA : ContDiffOn ℝ 1 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)) :=
    i.hAp.of_le (by norm_num)
  have hx : P.x0 t ∈ Icc (P.x0 t) 1 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (P.x0 t) 1) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t) hx
  have hm : ∀ z ∈ Icc (P.x0 t) 1, (z, t) ∈ rightClosed P.x0 := fun z hz => ⟨hz.1, hz.2⟩
  obtain ⟨hs1, hs2, hs3⟩ := InterfaceJets.actual_slices (A := P.Ap) hA
    (state_interval_nondegenerate i.h) i.hE hy hx hu hm
  rw [direction_decomp]
  simp only [Z0, dZ]
  rw [← hs1, ← hs2, ← hs3]
  simp only [a1, au, ax, ae]
  ring
end DiplomPhysical.Pullback.Rev93
