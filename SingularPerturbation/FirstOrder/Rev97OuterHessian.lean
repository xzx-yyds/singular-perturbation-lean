import SingularPerturbation.FirstOrder.Rev84T1a
import SingularPerturbation.FirstOrder.Rev96G2SecondOrder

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
namespace DiplomPhysical.Pullback.Rev97OuterHessian
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outer_hessian_bound_strict (i : Inputs P φm φp p₀ E) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 < s → s ≤ ε →
      |deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)| ≤ C := by
  obtain ⟨K, hK, hb⟩ := DiplomPhysical.Pullback.Rev80.h_deriv_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K, hK, fun t ε ξ s hε hξ hX hs hse => ?_⟩
  let X : ℝ := P.x0 t + s * ξ
  have haX : P.x0 t < X := by
    dsimp only [X]; nlinarith [mul_pos hs hξ]
  have hX1 : X < 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    dsimp only [X]; linarith
  have hXmem : X ∈ Ioo (P.x0 t) 1 := ⟨haX, hX1⟩
  have heq : deriv (fun y => deriv (fun x => φp x t) y) X
      = deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) X := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds haX hX1] with y hy
    exact (i.h.ode_p (y, t) hy).deriv
  rw [heq]
  exact hb t X hXmem
theorem outer_slope_gap (i : Inputs P φm φp p₀ E) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 < s → s ≤ ε →
      |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        - deriv (fun x => φp x t) (P.x0 t + s * ξ)|
        ≤ K * (s * ξ) := by
  obtain ⟨K, hK, hT1a⟩ := DiplomPhysical.Pullback.Rev84.T1a (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  refine ⟨K, hK, fun t ε ξ s hε hξ hX hs hse => ?_⟩
  let X : ℝ := P.x0 t + s * ξ
  have haX : P.x0 t ≤ X := by dsimp only [X]; nlinarith [mul_nonneg hs.le hξ.le]
  have hX1 : X < 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    dsimp only [X]; linarith
  have hXopen : X ∈ Ioo (P.x0 t) 1 := by
    refine ⟨?_, hX1⟩
    dsimp only [X]; nlinarith [mul_pos hs hξ]
  have hder : deriv (fun x => φp x t) X = DiplomPhysical.Pullback.Rev80.hphys P φp X t :=
    (i.h.ode_p (X, t) hXopen).deriv
  rw [hder]
  have h := hT1a t X haX hX1
  rw [show X - P.x0 t = s * ξ by dsimp only [X]; ring, abs_of_nonneg (mul_nonneg hs.le hξ.le)] at h
  rwa [abs_sub_comm]
end DiplomPhysical.Pullback.Rev97OuterHessian
namespace DiplomPhysical.Pullback.Rev97OuterHessian
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Aphi (P : EquationData) (φp : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  P.Ap (φp (P.x0 t) t) (P.x0 t) t 0
noncomputable def fphi (P : EquationData) (φp : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  P.fp (φp (P.x0 t) t) (P.x0 t) t 0
set_option maxHeartbeats 4000000 in
theorem layer_coeff_gap (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C κ, 0 ≤ C ∧ 0 < κ ∧ ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ →
      |DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ - Aphi P φp t| ≤ C * Real.exp (-κ * ξ) ∧
      |P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 - fphi P φp t| ≤ C * Real.exp (-κ * ξ) := by
  obtain ⟨C1, hC1, L1, hL1, hAlip⟩ := ProtoR42.coeff_lip (A := P.Ap)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T) (D := rightClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.rightClosed_isClosed i) (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.rightClosed_shift i) (ProtoR42.rightClosed_sub_box i)
    (i.hAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAp
  obtain ⟨C2, hC2, L2, hL2, hFlip⟩ := ProtoR42.coeff_lip (A := P.fp)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T) (D := rightClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.rightClosed_isClosed i) (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.rightClosed_shift i) (ProtoR42.rightClosed_sub_box i)
    (i.hfp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pfp
  obtain ⟨κ, hκ, dec⟩ := DiplomPhysical.Pullback.HalfDecay.physical_profile_decay (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  let C : ℝ := max L1 L2 * (P.stateHi - P.stateLo)
  have hC0 : 0 ≤ C := by
    have hL : 0 ≤ max L1 L2 := le_trans hL1 (le_max_left _ _)
    have hH : 0 ≤ P.stateHi - P.stateLo := by linarith [(state_interval_nondegenerate i.h)]
    exact mul_nonneg hL hH
  refine ⟨C, κ, hC0, hκ, fun t ξ hξ => ?_⟩
  have hxmem : (P.x0 t, t) ∈ rightClosed P.x0 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hy1 : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi := i.h.range_p (P.x0 t, t) hxmem
  have hk := DiplomPhysical.Pullback.A1RightBase.k1V0_mem_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hy2 : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := ⟨hk.1.le, hk.2.le⟩
  have hQdec : |Qp ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * ξ) :=
    (dec t (fun ξ => Qm ξ t) (fun ξ => Qp ξ t) (q.L t) (q.R t)).2 ξ hξ.le
  have hH0 : 0 ≤ P.stateHi - P.stateLo := by linarith [(state_interval_nondegenerate i.h)]
  have hA : |DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ - Aphi P φp t| ≤ L1 * |Qp ξ t| := by
    have h := hAlip.2 (P.x0 t) t hxmem 0 ⟨le_rfl, i.hE.le⟩
      (φp (P.x0 t) t) hy1 (φp (P.x0 t) t + Qp ξ t) hy2
    simpa only [DiplomPhysical.Pullback.Rev95G2Residual.A0, Aphi, full, add_sub_cancel_left] using h
  have hf : |P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 - fphi P φp t| ≤ L2 * |Qp ξ t| := by
    have h := hFlip.2 (P.x0 t) t hxmem 0 ⟨le_rfl, i.hE.le⟩
      (φp (P.x0 t) t) hy1 (φp (P.x0 t) t + Qp ξ t) hy2
    simpa only [fphi, full, add_sub_cancel_left] using h
  constructor
  · calc |DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ - Aphi P φp t| ≤ L1 * |Qp ξ t| := hA
      _ ≤ L1 * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ)) :=
          mul_le_mul_of_nonneg_left hQdec hL1
      _ ≤ C * Real.exp (-κ * ξ) := by
          have hL : L1 ≤ max L1 L2 := le_max_left _ _
          have he : 0 ≤ Real.exp (-κ * ξ) := (Real.exp_pos _).le
          calc L1 * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ))
              = (L1 * (P.stateHi - P.stateLo)) * Real.exp (-κ * ξ) := by ring
            _ ≤ ((max L1 L2) * (P.stateHi - P.stateLo)) * Real.exp (-κ * ξ) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hH0) he
            _ = C * Real.exp (-κ * ξ) := by simp only [C]
  · calc |P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 - fphi P φp t| ≤ L2 * |Qp ξ t| := hf
      _ ≤ L2 * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ)) :=
          mul_le_mul_of_nonneg_left hQdec hL2
      _ ≤ C * Real.exp (-κ * ξ) := by
          have hL : L2 ≤ max L1 L2 := le_max_right _ _
          have he : 0 ≤ Real.exp (-κ * ξ) := (Real.exp_pos _).le
          calc L2 * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ))
              = (L2 * (P.stateHi - P.stateLo)) * Real.exp (-κ * ξ) := by ring
            _ ≤ ((max L1 L2) * (P.stateHi - P.stateLo)) * Real.exp (-κ * ξ) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hH0) he
            _ = C * Real.exp (-κ * ξ) := by simp only [C]
end DiplomPhysical.Pullback.Rev97OuterHessian
namespace DiplomPhysical.Pullback.Rev97OuterHessian
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem outer_background_pair_identity (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hξ : 0 < ξ) (hs : 0 < s) (hX : P.x0 t + s * ξ < 1) :
    DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
        * (DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
            - deriv (fun x => φp x t) (P.x0 t + s * ξ))
      = (P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 - fphi P φp t)
        + (P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 - Aphi P φp t)
            * deriv (fun x => φp x t) (P.x0 t + s * ξ)
        + (DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ - Aphi P φp t)
            * (DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
                - deriv (fun x => φp x t) (P.x0 t + s * ξ)) := by
  let X : ℝ := P.x0 t + s * ξ
  let d : ℝ := DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
  let p : ℝ := deriv (fun x => φp x t) X
  let AX : ℝ := P.Ap (φp X t) X t 0
  let fX : ℝ := P.fp (φp X t) X t 0
  have haX : P.x0 t < X := by dsimp only [X]; nlinarith [mul_pos hs hξ]
  have hX1 : X < 1 := by dsimp only [X]; exact hX
  have hmem0 : (P.x0 t, t) ∈ rightClosed P.x0 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hA0ne : P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 ≠ 0 := (i.h.sign_p (P.x0 t, t) hmem0).ne
  have hd0 : Aphi P φp t * d + fphi P φp t = 0 := by
    dsimp only [Aphi, fphi, d]
    unfold DiplomPhysical.Pullback.LayerSourceJet.slope
    field_simp
    ring
  have hmemX : (X, t) ∈ rightClosed P.x0 := ⟨haX.le, hX1.le⟩
  have hAXne : AX ≠ 0 := by dsimp only [AX]; exact (i.h.sign_p (X, t) hmemX).ne
  have hder : deriv (fun x => φp x t) X = -fX / AX := by
    have h := (i.h.ode_p (X, t) ⟨haX, hX1⟩).deriv
    simpa only [AX, fX] using h
  have hdX : AX * p + fX = 0 := by
    dsimp only [p]
    rw [hder]
    field_simp
    ring
  dsimp only [DiplomPhysical.Pullback.Rev95G2Residual.A0, Aphi, fphi, d, p, AX, fX] at *
  linarith [hd0, hdX]
end DiplomPhysical.Pullback.Rev97OuterHessian
