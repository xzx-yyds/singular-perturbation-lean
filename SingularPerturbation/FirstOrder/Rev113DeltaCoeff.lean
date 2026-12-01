import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev112BGroup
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
open DiplomPhysical.Pullback.Rev98JcCompare
namespace DiplomPhysical.Pullback.Rev113DeltaCoeff
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_sub (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) :
    Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (φp (P.x0 t + s * ξ) t + Qp ξ t)
      = s * (regP P φp E (P.x0 t + s * ξ) t
          + QlayP P φm φp Qm Qp E 1 ξ t) := by
  rw [A1RightBase.UintFun_actual_expand_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t s]
  ring
theorem delta_coeff_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0)) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε →
        |full A ((Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s,
              P.x0 t + s * ξ, t), s)
          - full A ((φp (P.x0 t + s * ξ) t + Qp ξ t,
              P.x0 t + s * ξ, t), 0)| ≤ C * s := by
  obtain ⟨Cfd, hCfd0, hCfd⟩ := Rev112BGroup.fderiv_uniform_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i A hA pa
  obtain ⟨R, hR, hRb⟩ := Rev15.regP_uniform_bound (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨Q, hQ, hQb⟩ := Rev15.Q1_uniform_bound_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨εs, hεs, hεsE, hseg⟩ := Rev93.segment_in_box (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εx, hεx, hεxE, hstay⟩ := Rev99XSegmentStay.XSegmentStay_true (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨Cfd * (R + Q + 1), by positivity, min εs εx, lt_min hεs hεx,
    (min_le_left _ _).trans hεsE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hsεs : s ≤ εs := hse.trans (hεε.trans (min_le_left _ _))
  have hsεx : s ≤ εx := hse.trans (hεε.trans (min_le_right _ _))
  let X : ℝ := P.x0 t + s * ξ
  let pqq : ℝ := φp X t + Qp ξ t
  let u : ℝ := Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
  let d : ℝ := u - pqq
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let Δ : BoxPoint := ((d, 0, 0), s)
  have haX : P.x0 t < X := by dsimp only [X]; nlinarith [mul_pos hs hξ]
  have hX1 : X < 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    dsimp only [X]; linarith
  have hXmem : X ∈ Ioo (P.x0 t) 1 := ⟨haX, hX1⟩
  have hXrc : (X, t) ∈ rightClosed P.x0 := ⟨haX.le, hX1.le⟩
  have hQneg : Qp ξ t ≤ 0 := ((q.R t).amplitude ξ hξ.le).2.le
  have hQmem : Qp ξ t ∈ Icc (Qp ξ t) 0 := ⟨le_rfl, hQneg⟩
  have hstate0 : pqq ∈ Icc P.stateLo P.stateHi := by
    simpa only [pqq, X] using (hstay t ε ξ s hε hξ (by
      have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
      linarith) hs hse hsεx).1 (Qp ξ t) hQmem
  have hZs : Rev93.Zs P φm φp Qm Qp E t ξ s ∈ K := by
    have := hseg t ε ξ s hε (hεε.trans (min_le_left _ _)) hξ hX hs.le hse (1 : ℝ) ⟨by norm_num, le_rfl⟩
    simpa only [Rev93.Zs_eq_add, one_smul, K] using this
  obtain ⟨⟨hstateU, hXrcU⟩, hsI⟩ := hZs
  have hstateU' : u ∈ Icc P.stateLo P.stateHi := by
    simpa only [u, X, Rev93.Zs] using hstateU
  have hreg : |regP P φp E X t| ≤ R := hRb t X (by simpa only [X] using hXmem)
  have hY : |QlayP P φm φp Qm Qp E 1 ξ t| ≤ Q := hQb t ξ hξ.le
  have hd_eq : d = s * (regP P φp E X t + QlayP P φm φp Qm Qp E 1 ξ t) := by
    simpa only [d, u, pqq, X] using UintFun_sub (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q t ξ s
  have hd_abs : |d| ≤ s * (R + Q) := by
    rw [hd_eq, abs_mul, abs_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hreg hY)) hs.le
  have hΔnorm : ‖Δ‖ ≤ s * (R + Q + 1) := by
    dsimp only [Δ]
    have hinner : ‖(d, (0 : ℝ), (0 : ℝ))‖ = |d| := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs, abs_zero]
      rw [max_self, max_eq_left (abs_nonneg d)]
    rw [Prod.norm_def, hinner, Real.norm_eq_abs, abs_of_nonneg hs.le]
    calc max |d| s ≤ s * (R + Q) + s := by
          exact max_le (hd_abs.trans (by nlinarith [mul_nonneg hs.le (by positivity : 0 ≤ R + Q)]))
            (by nlinarith [mul_nonneg hs.le (by positivity : 0 ≤ R + Q)])
      _ = s * (R + Q + 1) := by ring
  change |full A ((u, X, t), s) - full A ((pqq, X, t), 0)| ≤ Cfd * (R + Q + 1) * s
  have hpath : ∀ θ ∈ Icc (0 : ℝ) 1, ((pqq, X, t), 0) + θ • Δ ∈ K := by
    intro θ hθ
    have hstateθ : pqq + θ * d ∈ Icc P.stateLo P.stateHi := by
      have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
      have ha := mul_le_mul_of_nonneg_left hstate0.1 h1
      have hb := mul_le_mul_of_nonneg_left hstateU'.1 hθ.1
      have ha2 := mul_le_mul_of_nonneg_left hstate0.2 h1
      have hb2 := mul_le_mul_of_nonneg_left hstateU'.2 hθ.1
      constructor <;> nlinarith
    have hεθ : θ * s ∈ Icc 0 E := by
      constructor
      · exact mul_nonneg hθ.1 hs.le
      · calc θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hθ.2 hs.le
          _ = s := one_mul _
          _ ≤ E := hsI.2
    refine ⟨⟨hstateθ, by simpa [Δ] using hXrc⟩, by simpa [Δ] using hεθ⟩
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => full A (((pqq, X, t), 0) + θ • Δ))
        (direction K (full A) Δ (((pqq, X, t), 0) + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => ((pqq, X, t), 0) + θ • Δ) Δ (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by
        simpa only [one_smul] using hid.smul_const Δ
      simpa only using h.const_add ((pqq, X, t), 0) |>.hasDerivWithinAt
    have hpat : ((pqq, X, t), 0) + θ • Δ ∈ K := hpath θ hθ
    have hF : HasFDerivWithinAt (full A) (fderivWithin ℝ (full A) K (((pqq, X, t), 0) + θ • Δ)) K
        (((pqq, X, t), 0) + θ • Δ) :=
      (hA.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) _ hpat).hasFDerivWithinAt
    have hcomp := hF.comp_hasDerivWithinAt (x := θ) hγ hpath
    simpa only [direction, full, Function.comp_def] using hcomp
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖direction K (full A) Δ (((pqq, X, t), 0) + θ • Δ)‖ ≤ Cfd * ‖Δ‖ := by
    intro θ hθ
    have hpat : ((pqq, X, t), 0) + θ • Δ ∈ K := hpath θ hθ
    have h := hCfd _ hpat
    calc |direction K (full A) Δ (((pqq, X, t), 0) + θ • Δ)|
        = |fderivWithin ℝ (full A) K (((pqq, X, t), 0) + θ • Δ) Δ| := rfl
      _ ≤ ‖fderivWithin ℝ (full A) K (((pqq, X, t), 0) + θ • Δ)‖ * ‖Δ‖ := by
          simpa only [Real.norm_eq_abs] using
            (ContinuousLinearMap.le_opNorm (fderivWithin ℝ (full A) K (((pqq, X, t), 0) + θ • Δ)) Δ)
      _ ≤ Cfd * ‖Δ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hval : ((pqq, X, t), 0) + Δ = ((u, X, t), s) := by
    have hpu : pqq + d = u := by dsimp only [d]; ring
    simp [Δ, hpu]
  have hMVT' : |full A ((u, X, t), s) - full A ((pqq, X, t), 0)|
      ≤ Cfd * ‖Δ‖ := by
    rw [Real.norm_eq_abs] at hMVT
    simpa [hval, Real.norm_eq_abs, abs_one, mul_one] using hMVT
  calc |full A ((u, X, t), s) - full A ((pqq, X, t), 0)|
      ≤ Cfd * ‖Δ‖ := hMVT'
    _ ≤ Cfd * (s * (R + Q + 1)) := mul_le_mul_of_nonneg_left hΔnorm hCfd0
    _ = Cfd * (R + Q + 1) * s := by ring
end DiplomPhysical.Pullback.Rev113DeltaCoeff
