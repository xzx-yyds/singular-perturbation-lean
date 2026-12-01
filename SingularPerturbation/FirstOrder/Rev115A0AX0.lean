import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev113DeltaCoeff
import SingularPerturbation.FirstOrder.Rev114BUniform
import SingularPerturbation.FirstOrder.Rev97OuterHessian
import SingularPerturbation.FirstOrder.Rev99XSegmentStay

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
namespace DiplomPhysical.Pullback.Rev115A0AX0
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem A0_AX0_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t ε ξ s, 0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε →
        |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
          - P.Ap (φp (P.x0 t + s * ξ) t + Qp ξ t) (P.x0 t + s * ξ) t 0|
          ≤ C * (s * ξ) := by
  obtain ⟨Cfd, hCfd0, hCfd⟩ := Rev112BGroup.fderiv_uniform_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i P.Ap i.hAp i.pAp
  obtain ⟨M, hM0, hgap⟩ := Rev100CUDiff.phi_value_gap (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨εx, hεx, hεxE, hstay⟩ := Rev99XSegmentStay.XSegmentStay_true (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨Cfd * (M + 1), by positivity, εx, hεx, hεxE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  let a : ℝ := P.x0 t
  let X : ℝ := a + s * ξ
  let e : ℝ := φp a t
  let p : ℝ := φp X t
  let qq : ℝ := Qp ξ t
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let Δ : BoxPoint := ((p - e, X - a, 0), 0)
  have haX : a < X := by dsimp only [a, X]; nlinarith [mul_pos hs hξ]
  have hX1 : X < 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    dsimp only [a, X]; linarith
  have hXmem : X ∈ Ioo a 1 := ⟨haX, hX1⟩
  have hXrc : (X, t) ∈ rightClosed P.x0 := ⟨haX.le, hX1.le⟩
  have hQmem : qq ∈ Icc (Qp ξ t) 0 := ⟨le_rfl, ((q.R t).amplitude ξ hξ.le).2.le⟩
  have hsεx : s ≤ εx := hse.trans hεε
  have hstay' := hstay t ε ξ s hε hξ (by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    linarith) hs hse hsεx
  have heq : e + qq ∈ Icc P.stateLo P.stateHi := by
    simpa only [e, qq, a] using hstay'.2 (Qp ξ t) hQmem
  have hpq : p + qq ∈ Icc P.stateLo P.stateHi := by
    simpa only [p, qq, X] using hstay'.1 (Qp ξ t) hQmem
  have hΔnorm : ‖Δ‖ ≤ (M + 1) * (s * ξ) := by
    have hpe : |p - e| ≤ M * (s * ξ) := by
      have h := hgap t X haX.le hX1
      have hXa : X - a = s * ξ := by dsimp only [X]; ring
      simpa only [a, e, p, hXa, abs_of_nonneg (mul_nonneg hs.le hξ.le)] using h
    have hXa : |X - a| = s * ξ := by
      dsimp only [X]; rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hs.le hξ.le)]
    have hsξ0 : 0 ≤ s * ξ := mul_nonneg hs.le hξ.le
    have hmax : max |p - e| |X - a| ≤ (M + 1) * (s * ξ) := by
      rw [hXa]
      exact max_le (by nlinarith [hM0, hsξ0]) (by nlinarith)
    dsimp only [Δ]
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_zero]
    rw [max_eq_left (abs_nonneg (X - a))]
    change max (max |p - e| |X - a|) (0 : ℝ) ≤ (M + 1) * (s * ξ)
    rw [max_eq_left (le_trans (abs_nonneg _) (le_max_left _ _))]
    simpa only [mul_assoc] using hmax
  have hpath : ∀ θ ∈ Icc (0 : ℝ) 1, ((e + qq, a, t), 0) + θ • Δ ∈ K := by
    intro θ hθ
    have hstate : e + qq + θ * (p - e) ∈ Icc P.stateLo P.stateHi := by
      have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
      have ha1 := mul_le_mul_of_nonneg_left heq.1 h1
      have hb1 := mul_le_mul_of_nonneg_left hpq.1 hθ.1
      have ha2 := mul_le_mul_of_nonneg_left heq.2 h1
      have hb2 := mul_le_mul_of_nonneg_left hpq.2 hθ.1
      constructor <;> nlinarith
    have hx : (a + θ * (X - a), t) ∈ rightClosed P.x0 := by
      have hXa0 : 0 ≤ X - a := le_of_lt (sub_pos.mpr haX)
      have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
      refine ⟨by nlinarith [mul_nonneg hθ.1 hXa0], ?_⟩
      have hprod : 0 ≤ (1 - θ) * (X - a) := mul_nonneg h1 hXa0
      nlinarith
    have hx' : (((e + qq, a, t), 0) + θ • Δ).1.2 ∈ rightClosed P.x0 := by
      simpa [Δ] using hx
    have he' : (((e + qq, a, t), 0) + θ • Δ).2 ∈ Icc 0 E := by
      simpa [Δ] using (show (0 : ℝ) ∈ Icc 0 E from ⟨le_rfl, i.hE.le⟩)
    exact ⟨⟨hstate, hx'⟩, he'⟩
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => full P.Ap (((e + qq, a, t), 0) + θ • Δ))
        (direction K (full P.Ap) Δ (((e + qq, a, t), 0) + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => ((e + qq, a, t), 0) + θ • Δ) Δ (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by simpa only [one_smul] using hid.smul_const Δ
      simpa only using h.const_add ((e + qq, a, t), 0) |>.hasDerivWithinAt
    have hpat : ((e + qq, a, t), 0) + θ • Δ ∈ K := hpath θ hθ
    have hF : HasFDerivWithinAt (full P.Ap) (fderivWithin ℝ (full P.Ap) K (((e + qq, a, t), 0) + θ • Δ)) K
        (((e + qq, a, t), 0) + θ • Δ) :=
      (i.hAp.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) _ hpat).hasFDerivWithinAt
    have hcomp := hF.comp_hasDerivWithinAt (x := θ) hγ hpath
    simpa only [direction, full, Function.comp_def] using hcomp
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖direction K (full P.Ap) Δ (((e + qq, a, t), 0) + θ • Δ)‖ ≤ Cfd * ‖Δ‖ := by
    intro θ hθ
    have hpat : ((e + qq, a, t), 0) + θ • Δ ∈ K := hpath θ hθ
    have h := hCfd _ hpat
    calc |direction K (full P.Ap) Δ (((e + qq, a, t), 0) + θ • Δ)|
        = |fderivWithin ℝ (full P.Ap) K (((e + qq, a, t), 0) + θ • Δ) Δ| := rfl
      _ ≤ ‖fderivWithin ℝ (full P.Ap) K (((e + qq, a, t), 0) + θ • Δ)‖ * ‖Δ‖ := by
          simpa only [Real.norm_eq_abs] using
            (ContinuousLinearMap.le_opNorm (fderivWithin ℝ (full P.Ap) K (((e + qq, a, t), 0) + θ • Δ)) Δ)
      _ ≤ Cfd * ‖Δ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hval : ((e + qq, a, t), 0) + (1 : ℝ) • Δ = ((p + qq, X, t), 0) := by
    apply Prod.ext
    · apply Prod.ext
      · simp [Δ]; ring
      · apply Prod.ext <;> simp [Δ]
    · simp [Δ]
  have hval0 : ((e + qq, a, t), 0) + (0 : ℝ) • Δ = ((e + qq, a, t), 0) := by simp
  rw [Real.norm_eq_abs] at hMVT
  have hMVT' : |P.Ap (p + qq) X t 0 - P.Ap (e + qq) a t 0|
      ≤ Cfd * ‖Δ‖ := by
    simpa only [hval, hval0, RegularData.full, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hMVT
  calc |P.Ap (e + qq) a t 0 - P.Ap (p + qq) X t 0|
      = |P.Ap (p + qq) X t 0 - P.Ap (e + qq) a t 0| := abs_sub_comm _ _
    _ ≤ Cfd * ‖Δ‖ := hMVT'
    _ ≤ Cfd * ((M + 1) * (s * ξ)) := mul_le_mul_of_nonneg_left hΔnorm hCfd0
    _ = (Cfd * (M + 1)) * (s * ξ) := by ring
end DiplomPhysical.Pullback.Rev115A0AX0
