import SingularPerturbation.FirstOrder.Rev95G2Residual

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
namespace DiplomPhysical.Pullback.Rev96G2SecondOrder
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
lemma poly_exp_bound {k : ℝ} (hk : 0 < k) :
    ∃ B, 0 ≤ B ∧ ∀ ξ : ℝ, 0 ≤ ξ → (1 + ξ) * Real.exp (-k * ξ) ≤ B := by
  set B : ℝ := max 1 (2 / k) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBk : 2 / k ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB1
  refine ⟨B, le_of_lt hBpos, fun ξ hξ => ?_⟩
  set y : ℝ := k * ξ / 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hky : k * ξ = 2 * y := by rw [hy]; ring
  have hξy : ξ = (2 / k) * y := by rw [hy]; field_simp
  have hA : 1 + ξ ≤ B * (1 + y) := by
    have hmul : (2 / k) * y ≤ B * y := mul_le_mul_of_nonneg_right hBk hy0
    have hone : (1 : ℝ) ≤ B * 1 := by linarith
    nlinarith [hmul, hone]
  have hE : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : 1 + ξ ≤ B * Real.exp y := by
    have hBnn : 0 ≤ B := le_of_lt hBpos
    have hstep : B * (1 + y) ≤ B * Real.exp y := mul_le_mul_of_nonneg_left hE hBnn
    linarith
  have hexp : Real.exp (-k * ξ) = Real.exp (-y) * Real.exp (-y) := by
    rw [show (-k) * ξ = -y + -y by nlinarith [hky], Real.exp_add]
  calc (1 + ξ) * Real.exp (-k * ξ)
      ≤ (B * Real.exp y) * Real.exp (-k * ξ) := by
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = B * (Real.exp y * (Real.exp (-y) * Real.exp (-y))) := by rw [hexp]; ring
    _ = B * Real.exp (-y) := by
        rw [show Real.exp y * (Real.exp (-y) * Real.exp (-y))
            = (Real.exp y * Real.exp (-y)) * Real.exp (-y) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ B * 1 := by
        have hyneg : Real.exp (-y) ≤ 1 := by
          rw [show (1 : ℝ) = Real.exp 0 by rw [Real.exp_zero]]
          exact Real.exp_le_exp.mpr (by linarith)
        exact mul_le_mul_of_nonneg_left hyneg (le_of_lt hBpos)
    _ = B := mul_one B
end DiplomPhysical.Pullback.Rev96G2SecondOrder
namespace DiplomPhysical.Pullback.Rev96G2SecondOrder
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable abbrev Q1 (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.HalfLineResponse.outwardY
    (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
noncomputable abbrev Q1x (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.HalfLineResponse.outwardV
    (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
set_option maxHeartbeats 4000000 in
theorem a1_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ξ : ℝ, 0 < ξ →
      |DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ| ≤ C * (1 + ξ) := by
  obtain ⟨C1, hC10, hv1⟩ := DiplomPhysical.Pullback.Rev92.v1_uniform_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Cs, hCs, hsb⟩ := InterfaceJets.slice_bounds (A := P.Ap) (l := P.stateLo) (r := P.stateHi)
    (E := E) (T := P.T) (D := rightClosed P.x0) (S := fun t => Icc (P.x0 t) 1) (x₀ := P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos i.h.geometry.interface_continuous
    i.h.geometry.interface_periodic
    (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t)
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t z hz => ⟨hz.1, hz.2⟩) (ProtoR42.rightClosed_shift i)
    (i.hAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAp
  refine ⟨Cs * (C1 + 1), by positivity, fun t ξ hξ => ?_⟩
  have hk1 := DiplomPhysical.Pullback.A1RightBase.k1V0_mem_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hy : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := ⟨hk1.1.le, hk1.2.le⟩
  obtain ⟨hsu, hsx, hse, -⟩ := hsb t (φp (P.x0 t) t + Qp ξ t) hy
  have hv := hv1 t ξ hξ
  unfold DiplomPhysical.Pullback.Rev93.a1 DiplomPhysical.Pullback.Rev93.au
    DiplomPhysical.Pullback.Rev93.ax DiplomPhysical.Pullback.Rev93.ae
  have h1 : |derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
      (φp (P.x0 t) t + Qp ξ t)
      * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t|
      ≤ Cs * (C1 * (1 + ξ)) := by
    rw [abs_mul]
    exact mul_le_mul hsu hv (abs_nonneg _) hCs
  have h2 : |derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
      (Icc (P.x0 t) 1) (P.x0 t) * ξ| ≤ Cs * ξ := by
    rw [abs_mul, abs_of_nonneg hξ.le]
    exact mul_le_mul_of_nonneg_right hsx hξ.le
  have h3 : |derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e)
      (Icc 0 E) 0| ≤ Cs := hse
  have htri : |derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φp (P.x0 t) t + Qp ξ t)
          * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t
        + derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
            (Icc (P.x0 t) 1) (P.x0 t) * ξ
        + derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0|
      ≤ Cs * (C1 * (1 + ξ)) + (Cs * ξ + Cs) := by
    calc |(derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (φp (P.x0 t) t + Qp ξ t)
              * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t
            + derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
                (Icc (P.x0 t) 1) (P.x0 t) * ξ)
          + derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0|
        ≤ |derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (φp (P.x0 t) t + Qp ξ t)
              * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t
            + derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
                (Icc (P.x0 t) 1) (P.x0 t) * ξ|
          + |derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0| :=
          abs_add_le _ _
      _ ≤ (|derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (φp (P.x0 t) t + Qp ξ t)
              * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t|
            + |derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
                (Icc (P.x0 t) 1) (P.x0 t) * ξ|)
          + |derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0| :=
          add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ Cs * (C1 * (1 + ξ)) + (Cs * ξ + Cs) := by
          linarith [h1, h2, h3]
  exact htri.trans (by nlinarith [hCs, hC10, hξ.le])
set_option maxHeartbeats 4000000 in
theorem mixed_term_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ξ : ℝ, ∀ s : ℝ, 0 < ξ →
      |s ^ 2 * DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
        * Q1x P φm φp Qm Qp E ξ t| ≤ C * s ^ 2 := by
  obtain ⟨Ca, hCa, ha⟩ := a1_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Cd, hCd, kd, hkd, hdec⟩ := (physical_first_order_of_fixed (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).decay
  obtain ⟨B, hB0, hB⟩ := poly_exp_bound hkd
  refine ⟨Ca * Cd * B, by positivity, fun t ξ s hξ => ?_⟩
  have hV : |Q1x P φm φp Qm Qp E ξ t| ≤ Cd * Real.exp (-kd * ξ) := by
    have h := (hdec t ξ).2 hξ.le
    have hnon : |Q1x P φm φp Qm Qp E ξ t| ≤ |Q1 P φm φp Qm Qp E ξ t| + |Q1x P φm φp Qm Qp E ξ t| :=
      le_add_of_nonneg_left (abs_nonneg _)
    calc |Q1x P φm φp Qm Qp E ξ t| ≤ |Q1 P φm φp Qm Qp E ξ t| + |Q1x P φm φp Qm Qp E ξ t| := hnon
      _ ≤ Cd * Real.exp (-kd * |ξ|) := h
      _ = Cd * Real.exp (-kd * ξ) := by rw [abs_of_nonneg hξ.le]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc s ^ 2 * |DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ|
        * |Q1x P φm φp Qm Qp E ξ t|
      ≤ s ^ 2 * (Ca * (1 + ξ)) * (Cd * Real.exp (-kd * ξ)) := by
        have h1 : s ^ 2 * |DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ|
            ≤ s ^ 2 * (Ca * (1 + ξ)) := mul_le_mul_of_nonneg_left (ha t ξ hξ) hs2
        exact mul_le_mul h1 hV (abs_nonneg _) (mul_nonneg hs2 (by positivity))
    _ = Ca * Cd * ((1 + ξ) * Real.exp (-kd * ξ)) * s ^ 2 := by ring
    _ ≤ Ca * Cd * B * s ^ 2 := by
        have hb := hB ξ hξ.le
        nlinarith [mul_nonneg (mul_nonneg hCa (le_of_lt hCd)) (sub_nonneg.mpr hb), hs2]
end DiplomPhysical.Pullback.Rev96G2SecondOrder
namespace DiplomPhysical.Pullback.Rev96G2SecondOrder
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outer_trace_pair (i : Inputs P φm φp p₀ E) (t : ℝ) :
    slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
      = derivWithin (fun x => φp x t) (Icc (P.x0 t) 1) (P.x0 t) := by
  have h := DiplomPhysical.Pullback.LayerSourceJet.right_trace_slope (P := P) (φm := φm)
    (φp := φp) i.h (i.sAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
    (i.sfp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)) t
  have hu : UniqueDiffWithinAt ℝ (Icc (P.x0 t) 1) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t)
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  exact (h.derivWithin hu).symm
def OuterHessianBound (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
    0 < ε → 0 < ξ → P.x0 t + ε * ξ < 1 → 0 ≤ s → s ≤ ε →
    |deriv (fun x => deriv (fun y => φp y t) x) (P.x0 t + s * ξ)| ≤ C
end DiplomPhysical.Pullback.Rev96G2SecondOrder
namespace DiplomPhysical.Pullback.Rev96G2SecondOrder
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem G2_linear_cancel (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (Diplom.G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
      0 (Icc (0 : ℝ) δ) 0 :=
  DiplomPhysical.Pullback.A1RightG2.right_G2_hasDerivWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
end DiplomPhysical.Pullback.Rev96G2SecondOrder
